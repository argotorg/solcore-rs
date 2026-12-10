import StdProofs.Outside
import StdProofs.Keccak

/-! Calls to the outside: `gas`, the outside's gas answer at the cursor, `staticcall` over the EVM
call model, and `ecrecover`, a STATICCALL to precompile 1 whose reply is the outside's answer, as
every call's is. A method's premise names that reply as `ecrecoverReply`. -/

namespace Solcore.Prove.StdLaws
open Tactic Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word wordModulus)
open UnitABI (storeAt grow)

solcore_prepare Sol.Std.opcodes.gas.definition as Gas
solcore_prepare Sol.Std.opcodes.staticcall.definition as Staticcall
solcore_prepare Sol.Std.std.ecrecover.definition as Ecrecover

local notation "w32" => Word.ofNatModulo 32
local notation "w64" => Word.ofNatModulo 64
local notation "w96" => Word.ofNatModulo 96

/-- A state whose outside cursor moved to the next answer. -/
def advanced (s : Evm.State) : Evm.State := { s with outside := s.outside.advance }

/-- The largest `s` that `ecrecover` admits, `secp256k1n / 2`. -/
def malleableBound : Word :=
  Word.ofNatModulo 0x7FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF5D576E7357A4501DDFE92F46681B20A0

/-- `MalleableSignatureRejected()`, `ECRecoverCallFailed()`, `ECRecoverFailed()`. -/
def malleableSignature : Word := Word.ofNatModulo 0x25260b20
def recoverCallFailed : Word := Word.ofNatModulo 0x578763f7
def recoverFailed : Word := Word.ofNatModulo 0x4fbfae63

/-- `ecrecover`'s four input words at the free pointer. -/
def ecrecoverWrites (digest v r sig : Word) (s : Evm.State) : Evm.State :=
  storeAt (storeAt (storeAt (storeAt (grow s 96) (freePtr s).val digest) ((freePtr s).add w32).val v)
    ((freePtr s).add w64).val r) ((freePtr s).add w96).val sig

/-- Then the scratch word at 0 cleared: the state `ecrecover` calls from. -/
def ecrecoverInput (digest v r sig : Word) (s : Evm.State) : Evm.State :=
  { ecrecoverWrites digest v r sig s with
    memory := Evm.writeWord (ecrecoverWrites digest v r sig s).memory 0 Word.zero
    memorySize := max (ecrecoverWrites digest v r sig s).memorySize 32 }

/-- The STATICCALL to address 1 with the outside's gas answer at the cursor: 128 bytes from the
free pointer in, 32 bytes at 0 out. -/
def ecrecoverCall (digest v r sig : Word) (s : Evm.State) : Evm.CallArgs :=
  ⟨.staticcall, (ecrecoverWrites digest v r sig s).outside.gasAt (ecrecoverWrites digest v r sig s).outside.cursor,
    Word.ofNatModulo 1, Word.zero, freePtr s, Word.ofNatModulo 128, Word.zero, w32⟩

/-- The outside's reply to that call: `callAt` at the cursor after `gas`, if the call is admitted. -/
def ecrecoverReply (digest v r sig : Word) (s : Evm.State) : Evm.Answer :=
  (ecrecoverCall digest v r sig s).reply (advanced (ecrecoverInput digest v r sig s))

/-- The parent after the call. -/
def ecrecoverCalled (digest v r sig : Word) (s : Evm.State) : Evm.State :=
  (ecrecoverCall digest v r sig s).after (advanced (ecrecoverInput digest v r sig s))

/-- The state `ecrecover` returns in: the call's parent, after `mload(0)`. -/
def ecrecoverAfter (digest v r sig : Word) (s : Evm.State) : Evm.State :=
  grow (ecrecoverCalled digest v r sig s) 32

/-- A reply's first 32 bytes over a cleared word, read as a word. -/
def recoveredWord (out : Evm.Bytes) : Word :=
  Evm.readWord (Evm.writeBytes (fun _ => 0) 0 (out.take 32)) 0

/-- The word `ecrecover` reads back at 0 after the reply. -/
def ecrecoverSigner (digest v r sig : Word) (s : Evm.State) : Word :=
  recoveredWord (ecrecoverReply digest v r sig s).bytes

theorem add_val (w : Word) (k : Nat) (fits : w.val + k < wordModulus) :
    (w.add (Word.ofNatModulo k)).val = w.val + k := by
  simp only [Word.add, Word.ofNatModulo, Fin.val_add]
  rw [Nat.mod_eq_of_lt (show k < wordModulus by omega)]
  exact Nat.mod_eq_of_lt fits

theorem wordBytes_zero : Evm.wordBytes Word.zero = List.replicate 32 0 := by decide +kernel

/-- The word at 0 after the reply's bytes are copied over the cleared word. -/
theorem readWord_cleared (m : Nat → Evm.Byte) (out : Evm.Bytes) :
    Evm.readWord (Evm.writeBytes (Evm.writeWord m 0 Word.zero) 0 (out.take 32)) 0 = recoveredWord out := by
  unfold recoveredWord Evm.readWord Evm.readBytes
  congr 1
  apply List.map_congr_left
  intro i hi
  simp only [List.mem_range] at hi
  simp only [Evm.writeBytes, Evm.writeWord, wordBytes_zero, List.length_replicate]
  split
  · rfl
  · rw [dif_pos (by omega), List.getElem_replicate]

/-- An admitted call's reply is the outside's answer at the cursor. -/
theorem ecrecoverReply_asked (digest v r sig : Word) (s : Evm.State)
    (asked : (ecrecoverCall digest v r sig s).admitted (advanced (ecrecoverInput digest v r sig s)) = true) :
    ecrecoverReply digest v r sig s =
      (advanced (ecrecoverInput digest v r sig s)).outside.callAt
        (advanced (ecrecoverInput digest v r sig s)).outside.cursor
        ((ecrecoverCall digest v r sig s).question (advanced (ecrecoverInput digest v r sig s))) := by
  rw [ecrecoverReply]
  exact Evm.CallArgs.reply_asked _ _ asked

theorem ecrecoverCalled_read (digest v r sig : Word) (s : Evm.State) :
    Evm.readWord (ecrecoverCalled digest v r sig s).memory (Word.zero : Word).val =
      ecrecoverSigner digest v r sig s :=
  readWord_cleared _ _

/-- What `ecrecover` gives: a malleable `sig` reverts; then a failed call, or a zero word read
back, reverts; else the address of the word read back. -/
noncomputable def ecrecoverResult (digest v r sig : Word) (s : Evm.State) : Except Stop Value :=
  if sig ≤ malleableBound then
    if (ecrecoverReply digest v r sig s).word = Word.zero then
      .error (.fault (.halted (.revert (errorBytes recoverCallFailed))))
    else if ecrecoverSigner digest v r sig s = Word.zero then
      .error (.fault (.halted (.revert (errorBytes recoverFailed))))
    else .ok (addressValue (ecrecoverSigner digest v r sig s))
  else .error (.fault (.halted (.revert (errorBytes malleableSignature))))

/-- The state it leaves, in the same cases. -/
def ecrecoverState (digest v r sig : Word) (s : Evm.State) : Evm.State :=
  if sig ≤ malleableBound then
    if (ecrecoverReply digest v r sig s).word = Word.zero then
      errorState recoverCallFailed (ecrecoverCalled digest v r sig s)
    else if ecrecoverSigner digest v r sig s = Word.zero then
      errorState recoverFailed (ecrecoverAfter digest v r sig s)
    else ecrecoverAfter digest v r sig s
  else errorState malleableSignature s

/-! What a run reads after `ecrecover` and after `hash1`: both write scratch memory only. -/

private theorem storage_grow (s : Evm.State) (n : Nat) : (grow s n).storage = s.storage := rfl
private theorem storage_storeAt (s : Evm.State) (o : Nat) (v : Word) : (storeAt s o v).storage = s.storage := rfl
private theorem storage_advanced (s : Evm.State) : (advanced s).storage = s.storage := rfl
private theorem storage_memory (s : Evm.State) (m : Nat → Evm.Byte) (n : Nat) :
    ({ s with memory := m, memorySize := n } : Evm.State).storage = s.storage := rfl

/-- Each step rewrites with a law over variables: a definitional check of the concrete states
compares their memories, which does not finish. -/
@[solcore_eval] theorem storage_ecrecoverAfter (digest v r sig : Word) (s : Evm.State) :
    (ecrecoverAfter digest v r sig s).storage = s.storage := by
  rw [ecrecoverAfter, storage_grow, ecrecoverCalled, Evm.CallArgs.static_storage (ecrecoverCall digest v r sig s)
    (advanced (ecrecoverInput digest v r sig s)) rfl, storage_advanced, ecrecoverInput, storage_memory,
    ecrecoverWrites, storage_storeAt, storage_storeAt, storage_storeAt, storage_storeAt, storage_grow]

@[solcore_eval] theorem storage_hashWordMemory (x : Word) (s : Evm.State) :
    (hashWordMemory x s).storage = s.storage := rfl

@[solcore_eval] theorem caller_hashWordMemory (x : Word) (s : Evm.State) :
    Evm.caller (hashWordMemory x s) = Evm.caller s := rfl

@[solcore_eval] theorem freePtr_hashWordMemory (x : Word) (s : Evm.State) :
    freePtr (hashWordMemory x s) = freePtr s :=
  Evm.readWord_writeWord_disjoint _ 64 0 x (Or.inr (by decide))

instance Allocated.hashWordMemory {s t : Evm.State} {c : Nat} [at_ : Allocated s t c] (x : Word) :
    Allocated (hashWordMemory x s) t c :=
  ⟨(freePtr_hashWordMemory x s).trans at_.ptr⟩

/-- Name a `bytes32` a body builds, as `ecrecover`'s law takes it. -/
theorem bytes32_constructed (w : Word) :
    Value.constructed ⟨⟨Sol.Std.std.bytes32.id, 0⟩, [], [.constructor (.builtin .word)],
      .constructor (.declaration Sol.Std.std.bytes32.id)⟩ [.word w] = wrapped Sol.Std.std.bytes32.id w := rfl

/-- A free pointer that instance search places `c` bytes above that of a state with
`FreeMemory t n` leaves `ecrecover` its 128 bytes when `c + 128 ≤ n`. -/
theorem ecrecover_room (s t : Evm.State) (c n : Nat) [at_ : Allocated s t c] [free : FreeMemory t n]
    (room : c + 128 ≤ n) : (freePtr s).val + 128 ≤ wordModulus := by
  have above := free.fits
  rw [at_.ptr]
  show (_ % wordModulus) + 128 ≤ wordModulus
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

section
variable {p : SourceSemantics.Program} (ext : Sol.Std.program.Extends p)
include ext

@[solcore_law] theorem gas_op (h : Heap) :
    CallOutcome (applyFunction p Gas.instantiation [] []) h
      (.ok (.word (h.evm.outside.gasAt h.evm.outside.cursor))) (advanced h.evm) := by
  solcore_opcode Gas at 0 [advanced]

theorem staticcall_step (gas target i n o k : Word) (h : Heap) (flag : Word) (final : Evm.State)
    (step : Evm.staticcall gas target i n o k h.evm = .next (some flag) final) :
    CallOutcome (applyFunction p Staticcall.instantiation []
      [.word gas, .word target, .word i, .word n, .word o, .word k]) h (.ok (.word flag)) final := by
  have run : Evm.Opcode.staticcall.run [gas, target, i, n, o, k] h.evm = .next (some flag) final := step
  solcore_opcode (maxSteps := 240000) Staticcall at 0 [↓run]

/-- STATICCALL's word is its reply's, and its state the model's `after`: the reply's bytes copied
to the output range, `returndata`, and the cursor advanced when admitted. -/
@[solcore_law] theorem staticcall_law (gas target i n o k : Word) (h : Heap)
    (valid : (Evm.CallArgs.mk .staticcall gas target Word.zero i n o k).extent ≤ wordModulus) :
    CallOutcome (applyFunction p Staticcall.instantiation []
      [.word gas, .word target, .word i, .word n, .word o, .word k]) h
      (.ok (.word ((Evm.CallArgs.mk .staticcall gas target Word.zero i n o k).reply h.evm).word))
      ((Evm.CallArgs.mk .staticcall gas target Word.zero i n o k).after h.evm) :=
  staticcall_step ext _ _ _ _ _ _ h _ _ (Evm.CallArgs.run_valid _ _ valid)

/-- STATICCALL at an admitted question: the outside's answer at the cursor gives its word, the
bytes copied to the output range, `returndata` and the advanced cursor. -/
theorem staticcall_answer (gas target i n o k : Word) (h : Heap) (answer : Evm.Answer)
    (valid : (Evm.CallArgs.mk .staticcall gas target Word.zero i n o k).extent ≤ wordModulus)
    (asked : (Evm.CallArgs.mk .staticcall gas target Word.zero i n o k).admitted h.evm = true)
    (response : h.evm.outside.callAt h.evm.outside.cursor
      ((Evm.CallArgs.mk .staticcall gas target Word.zero i n o k).question h.evm) = answer) :
    CallOutcome (applyFunction p Staticcall.instantiation []
      [.word gas, .word target, .word i, .word n, .word o, .word k]) h
      (.ok (.word answer.word)) ((Evm.CallArgs.mk .staticcall gas target Word.zero i n o k).applyReply h.evm answer) := by
  let m := Evm.CallArgs.mk .staticcall gas target Word.zero i n o k
  have step : Evm.staticcall gas target i n o k h.evm = .next (some answer.word) (m.applyReply h.evm answer) := by
    change m.run h.evm = _
    rw [m.run_answer h.evm answer valid asked response, Evm.CallArgs.after, m.reply_asked h.evm asked, response]
  exact staticcall_step ext _ _ _ _ _ _ h _ _ step

/-- `ecrecover` from a state whose free pointer has 128 bytes above it. -/
theorem ecrecover_fits (digest v r sig : Word) (h : Heap) (fits : (freePtr h.evm).val + 128 ≤ wordModulus) :
    CallOutcome (applyFunction p Ecrecover.instantiation [] [wrapped Sol.Std.std.bytes32.id digest,
      uintValue v, wrapped Sol.Std.std.bytes32.id r, wrapped Sol.Std.std.bytes32.id sig]) h
      (ecrecoverResult digest v r sig h.evm) (ecrecoverState digest v r sig h.evm) := by
  have p0 (v : Word) (h' : Heap) := mstore_law ext (freePtr h.evm) v h' (by omega)
  have p32 (v : Word) (h' : Heap) := mstore_law ext ((freePtr h.evm).add w32) v h'
    (by rw [add_val _ 32 (by omega)]; omega)
  have p64 (v : Word) (h' : Heap) := mstore_law ext ((freePtr h.evm).add w64) v h'
    (by rw [add_val _ 64 (by omega)]; omega)
  have p96 (v : Word) (h' : Heap) := mstore_law ext ((freePtr h.evm).add w96) v h'
    (by rw [add_val _ 96 (by omega)]; omega)
  have call (g : Word) (h' : Heap) := staticcall_law ext g (Word.ofNatModulo 1) (freePtr h.evm)
    (Word.ofNatModulo 128) Word.zero w32 h' (by
      simp [Evm.CallArgs.extent, Evm.rangeEnd, show (Word.ofNatModulo 128).val = 128 from rfl,
        show (w32).val = 32 from rfl, show Word.zero.val = 0 from rfl]
      omega)
  have read := ecrecoverCalled_read digest v r sig h.evm
  simp only [ecrecoverCalled, ecrecoverCall, ecrecoverInput, ecrecoverWrites] at read
  by_cases bound : sig ≤ malleableBound
  · have bound' : sig ≤ Word.ofNatModulo
        57896044618658097711785492504343953926418782139537452191302581570759080747168 := bound
    by_cases called : (ecrecoverReply digest v r sig h.evm).word = Word.zero
    · have called' := called
      simp only [ecrecoverReply, ecrecoverCall, ecrecoverInput, ecrecoverWrites] at called'
      solcore_run Ecrecover [bound, bound', guardedResult, guardedState, called', called, ecrecoverResult,
        ecrecoverState, ecrecoverCalled, ecrecoverCall, ecrecoverInput, ecrecoverWrites, recoverCallFailed]
    · have called' := called
      simp only [ecrecoverReply, ecrecoverCall, ecrecoverInput, ecrecoverWrites] at called'
      have word0 : (Word.zero : Word).val + 32 = 32 := rfl
      by_cases zero : ecrecoverSigner digest v r sig h.evm = Word.zero
      · solcore_run Ecrecover [bound, bound', guardedResult, guardedState, called', called, read, zero,
          ecrecoverResult, ecrecoverState, ecrecoverAfter, ecrecoverCalled, ecrecoverCall, ecrecoverInput,
          ecrecoverWrites, recoverFailed, word0]
      · solcore_run Ecrecover [bound, bound', guardedResult, guardedState, called', called, read, zero,
          ecrecoverResult, ecrecoverState, ecrecoverAfter, ecrecoverCalled, ecrecoverCall, ecrecoverInput,
          ecrecoverWrites, address_constructed, word0]
  · have bound' : ¬ sig ≤ Word.ofNatModulo
        57896044618658097711785492504343953926418782139537452191302581570759080747168 := bound
    solcore_run Ecrecover [bound, bound', guardedResult, guardedState, ecrecoverResult, ecrecoverState,
      malleableSignature]

/-- The run's form of `ecrecover_fits`, from a method's `FreeMemory` premise. -/
@[solcore_law] theorem ecrecover_law (digest v r sig : Word) (h : Heap) {t : Evm.State} {c n : Nat}
    [Allocated h.evm t c] [FreeMemory t n] (room : c + 128 ≤ n) :
    CallOutcome (applyFunction p Ecrecover.instantiation [] [wrapped Sol.Std.std.bytes32.id digest,
      uintValue v, wrapped Sol.Std.std.bytes32.id r, wrapped Sol.Std.std.bytes32.id sig]) h
      (ecrecoverResult digest v r sig h.evm) (ecrecoverState digest v r sig h.evm) :=
  ecrecover_fits ext digest v r sig h (ecrecover_room h.evm t c n room)
end
end Solcore.Prove.StdLaws
