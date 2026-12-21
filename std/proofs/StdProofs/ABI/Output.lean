import StdProofs.ABI.Encode

/-! The loaded continuation of do_exec reads back the buffer before ending the frame. -/
namespace Solcore.Prove.StdLaws
open Frontend SourceInference SourceSemantics Dynamic Eval UnitABI
open Core (Word wordModulus)
open Tactic (storageRef)

local notation "w32" => Word.ofNatModulo 32
local notation "memBytes" => storageRef Sol.Std.std.memory.id (TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Std.std.bytes.id))

/- Compose the four calls in the result path of do_exec, including the reread of the length. -/
solcore_data encodeAndReturn : Program → EvalM Value → EvalM Value := fun p encode => do
  let buf ← encode
  let ptr ← invokeBody p (MemBytesPtr.body p) [] [buf]
  let len ← invokeBody p (MemBytesLen.body p) [] [buf]
  applyFunction p OpReturn.instantiation [] [ptr, len]

private def returnedBuffer : Option Word × Evm.State → Evm.Halt × Evm.State
  | (none, final) => (.invalid, final)
  | (some ptr, final) =>
    frameOutput (ptr.add w32) (Evm.readWord final.memory ptr.val) (grow final (ptr.val + 32))

def wordDispatchEnd (s : Evm.State) (w : Word) := returnedBuffer (wordAllocation s w)

theorem wordEncoded_free (s : Evm.State) (v : Word) :
    freePtr (wordEncoded s v) = ((freePtr s).add w32).add w32 := Evm.readWord_writeWord ..

theorem wordEncoded_length (s : Evm.State) (v : Word) (above : 96 ≤ (freePtr s).val) :
    Evm.readWord (wordEncoded s v).memory (freePtr s).val = w32 := by
  change Evm.readWord (Evm.writeWord (Evm.writeWord _ _ _) 64 _) _ = _
  rw [Evm.readWord_writeWord_disjoint _ _ _ _ (.inr above), Evm.readWord_writeWord]

theorem wordEncoded_payload (s : Evm.State) (v : Word) (above : 96 ≤ (freePtr s).val) :
    Evm.readBytes (wordEncoded s v).memory ((freePtr s).val + 32) 32 = Evm.wordBytes v := by
  change Evm.readBytes (Evm.writeWord (Evm.writeWord (Evm.writeWord _ _ _) _ _) 64 _) _ _ = _
  rw [Evm.readBytes_writeWord_disjoint _ _ _ _ _ (.inr (by omega)), Evm.readBytes_writeWord_disjoint _ _ _ _ _ (.inr (by omega))]
  unfold Evm.writeWord
  rw [← Evm.wordBytes_length v, Evm.readBytes_writeBytes]

theorem wordEncoded_outside (s : Evm.State) (v : Word) (i : Nat)
    (header : i < 64 ∨ 96 ≤ i) (buffer : i < (freePtr s).val ∨ (freePtr s).val + 64 ≤ i) :
    (wordEncoded s v).memory i = s.memory i := by
  have free : ¬ (64 ≤ i ∧ i < 64 + 32) := by omega
  have len : ¬ ((freePtr s).val ≤ i ∧ i < (freePtr s).val + 32) := by omega
  have payload : ¬ ((freePtr s).val + 32 ≤ i ∧ i < (freePtr s).val + 32 + 32) := by omega
  simp [wordEncoded, wordBufferAt, storeAt, grow, Evm.writeWord, Evm.writeBytes, free, len, payload]

private theorem return_word_buffer (ptr : Word) (encoded : Evm.State) (v : Word)
    (fits : ptr.val + 64 ≤ wordModulus) (length : Evm.readWord encoded.memory ptr.val = w32)
    (bytes : Evm.readBytes encoded.memory (ptr.val + 32) 32 = Evm.wordBytes v)
    (header : grow encoded (ptr.val + 32) = encoded) (payload : grow encoded (ptr.val + 32 + 32) = encoded) :
    returnedBuffer (some ptr, encoded) = (.output (Evm.wordBytes v), encoded) := by
  have start : (ptr.add w32).val = ptr.val + 32 :=
    Nat.mod_eq_of_lt (show ptr.val + 32 < wordModulus by omega)
  change frameOutput (ptr.add w32) (Evm.readWord encoded.memory ptr.val) (grow encoded (ptr.val + 32)) = _
  rw [length, header]
  simp only [frameOutput, show (w32).val = 32 by rfl, ite_eq_right (show 32 ≠ 0 by decide), start, ite_eq_left fits, bytes, payload]

private theorem wordBuffer_header (ptr : Word) (s : Evm.State) (v : Word) :
    grow (wordBufferAt ptr s v) (ptr.val + 32) = wordBufferAt ptr s v := by
  simp [grow, wordBufferAt, storeAt, Nat.max_comm, Nat.max_left_comm] <;> omega

private theorem wordBuffer_payload (ptr : Word) (s : Evm.State) (v : Word) :
    grow (wordBufferAt ptr s v) (ptr.val + 32 + 32) = wordBufferAt ptr s v := by
  simp [grow, wordBufferAt, storeAt, Nat.max_comm, Nat.max_left_comm] <;> omega

/-- The usual allocated region is disjoint from the free-pointer word. RETURN keeps the full encoded state. -/
theorem wordDispatchEnd_output (s : Evm.State) (v : Word) (above : 96 ≤ (freePtr s).val)
    (fits : (freePtr s).val + 64 ≤ wordModulus) :
    wordDispatchEnd s v = (.output (Evm.wordBytes v), wordEncoded s v) := by
  calc
    _ = returnedBuffer (some (freePtr s), wordEncoded s v) := congrArg returnedBuffer (wordAllocation_fits s v fits)
    _ = _ := return_word_buffer (freePtr s) (wordEncoded s v) v fits (wordEncoded_length s v above)
      (wordEncoded_payload s v above) (wordBuffer_header _ s v) (wordBuffer_payload _ s v)

private theorem allocation_length_fits {s : Evm.State} {start v ptr : Word} {final : Evm.State}
    (allocated : wordAllocationAt start s v = (some ptr, final)) : ptr.val + 32 ≤ wordModulus := by
  by_cases df : (start.add w32).val + 32 ≤ wordModulus
  · by_cases hf : start.val + 32 ≤ wordModulus
    · simp only [wordAllocationAt, ite_eq_left df, ite_eq_left hf, Prod.mk.injEq, Option.some.injEq] at allocated
      exact allocated.1 ▸ hf
    · simp [wordAllocationAt, df, hf] at allocated
  · simp [wordAllocationAt, df] at allocated

theorem encodeAndReturn_buffer {p : Program} (ext : Sol.Std.program.Extends p) {action : EvalM Value} {h : Heap}
    {ptr : Word} {final : Evm.State} (encode : CallOutcome action h (.ok (memBytes ptr)) final)
    (fits : ptr.val + 32 ≤ wordModulus) :
    let finish := frameOutput (ptr.add w32) (Evm.readWord final.memory ptr.val) (grow final (ptr.val + 32))
    CallOutcome (encodeAndReturn p action) h (.error (.fault (.halted finish.1))) finish.2 := by
  have pos (cells : List Cell) := memoryBytes_ptr ext ptr ⟨cells,final⟩
  have len (cells : List Cell) := memoryBytes_len ext ptr ⟨cells,final⟩ fits
  apply callOutcome_of_append
  simp [encodeAndReturn, EvalM.outcome_bind, encode, pos, len, return_law ext, List.append_assoc]

theorem encodeAndReturn_fault {p : Program} {action : EvalM Value} {h : Heap} {reason : SemanticFault}
    {final : Evm.State} (encode : CallOutcome action h (.error (.fault reason)) final) :
    CallOutcome (encodeAndReturn p action) h (.error (.fault reason)) final := by
  apply callOutcome_of_append
  simp [encodeAndReturn, EvalM.outcome_bind, encode]

private theorem encodeAndReturn_after {p : Program} (ext : Sol.Std.program.Extends p)
    (action : EvalM Value) (h : Heap) (a : Option Word × Evm.State)
    (encode : CallOutcome action h (bufferResult a.1) a.2)
    (valid : ∀ ptr final, a = (some ptr, final) → ptr.val + 32 ≤ wordModulus) :
    CallOutcome (encodeAndReturn p action) h (.error (.fault (.halted (returnedBuffer a).1))) (returnedBuffer a).2 := by
  obtain ⟨ptr,final⟩ := a
  cases ptr with
  | none => exact encodeAndReturn_fault (p := p) (action := action) (h := h) (reason := .halted .invalid) (final := final) encode
  | some ptr => exact encodeAndReturn_buffer ext (action := action) (h := h) (ptr := ptr) (final := final) encode (valid ptr final rfl)

/-- A caller may have overwritten the free pointer. The general end reads the bytes and length in that state. -/
theorem encodeAndReturn_word {p : Program} (ext : Sol.Std.program.Extends p)
    (action : EvalM Value) (h : Heap) (v : Word)
    (encode : CallOutcome action h (bufferResult (wordAllocation h.evm v).1) (wordAllocation h.evm v).2) :
    let finish := wordDispatchEnd h.evm v
    CallOutcome (encodeAndReturn p action) h (.error (.fault (.halted finish.1))) finish.2 :=
  encodeAndReturn_after ext action h (wordAllocation h.evm v) encode fun _ _ eqn =>
    allocation_length_fits (start := freePtr h.evm) (s := h.evm) (v := v) eqn

@[solcore_law] theorem encodeAndReturn_unit {p} (ext : Sol.Std.program.Extends p) (h : Heap) :
    let finish := unitDispatchEnd h.evm
    CallOutcome (encodeAndReturn p (applyFunction p EncodeUnit.instantiation EncodeUnit.evidence [.unit])) h
      (.error (.fault (.halted finish.1))) finish.2 := by
  by_cases fits : (freePtr h.evm).val + 32 ≤ wordModulus
  · simpa only [unitDispatchEnd, ite_eq_left fits] using encodeAndReturn_buffer ext (ptr := freePtr h.evm) (final := unitEncoded h.evm) (h := h) (abiEncodeUnit_law ext h fits) fits
  · simpa only [unitDispatchEnd, ite_eq_right fits] using encodeAndReturn_fault (p := p) (abiEncodeUnit_invalid ext h fits)

@[solcore_law] theorem boolDispatchEnd {p} (ext : Sol.Std.program.Extends p) (b : Bool) (h : Heap) :
    let finish := wordDispatchEnd h.evm (flagWord b)
    CallOutcome (encodeAndReturn p (applyFunction p EncodeBool.instantiation EncodeBool.evidence [.bool b])) h
      (.error (.fault (.halted finish.1))) finish.2 :=
  encodeAndReturn_word ext _ h (flagWord b) (abiEncodeBool_all ext b h)

@[solcore_law] theorem uintDispatchEnd {p} (ext : Sol.Std.program.Extends p) (w : Word) (h : Heap) :
    let finish := wordDispatchEnd h.evm w
    CallOutcome (encodeAndReturn p (applyFunction p EncodeUint.instantiation EncodeUint.evidence [uintValue w])) h
      (.error (.fault (.halted finish.1))) finish.2 :=
  encodeAndReturn_word ext _ h w (abiEncodeUint_all ext w h)

end Solcore.Prove.StdLaws

