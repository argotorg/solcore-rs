import StdProofs.Opcodes
import StdProofs.Opcodes.Env
import StdProofs.Strings
import StdProofs.Signatures
import StdProofs.Keccak
import StdProofs.Hashes
import StdProofs.Conversion
import StdProofs.Reps
import StdProofs.Arithmetic
import StdProofs.Memory
import StdProofs.MemoryWords
import StdProofs.MemoryBytes
import StdProofs.ConcatBytes32
import StdProofs.Calls
import StdProofs.RawCall
import StdProofs.UnitDispatch
import StdProofs.ABI.Reader
import StdProofs.ABI.MemoryGuard
import StdProofs.ABI.MemoryReader
import StdProofs.ABI.EncodeAny
import StdProofs.ABI.Canonical

/-!
# `std.external`

Typed calls to another contract: `thisAddress`, `hasCode`, `selectorOf`, `callOrRevert`,
`externalCall` and `externalCallUnit`. The Lean library does not know the callee's code. A CALL
asks the state's outside, and its answer (`typedCallReply`) is the callee's result, so a law about
a call that reaches the CALL names the answer it is about. The laws here are for a successful
answer, of at least 32 bytes for a `uint256` result. A failed answer, which `callOrRevert` passes
on as its revert, and a shorter reply, whose decoding reverts, have no law here.

The theorems `…_of` state each body over its callees' outcomes, with every state a parameter. The
theorems `…_step` are `callOrRevert`'s steps, each over the state it starts from. From them come
the laws of a call with one `address` argument and a `uint256` result
(`externalCallAddressUint_returns`) and of a call without arguments or result
(`externalCallUnit_returns`). `externalCallUnit_noCode` runs `externalCallUnit` to its revert when
the target has no code, before any CALL.
-/

namespace Solcore.Prove.StdLaws
open Tactic Frontend SourceInference SourceSemantics Dynamic Eval UnitABI
open Core (Word wordModulus)
open Tactic (implEvidence evidenceDictionary storageRef nominalWord)
open StdTypes

local notation "memBytes" => storageRef Sol.Std.std.memory.id bytesTy

solcore_prepare Sol.Std.external.thisAddress.definition as ThisAddress
solcore_prepare Sol.Std.external.hasCode.definition as HasCode
solcore_prepare Sol.Std.external.«impl#ToAddress<address>».toAddress.definition as ToAddressAddress

solcore_prepare Sol.Std.std.to_bytes.definition as MemToBytesBytes32 at [bytes32Ty]
  with evidenceDictionary [implEvidence Sol.Std.std.«impl#MemorySize<bytes32>».signature [] [],
    implEvidence Sol.Std.std.«impl#MemoryEncode<bytes32>».signature [] []]
solcore_prepare Sol.Std.std.concat.definition as MemConcatRefBytes at [memoryRefTy, memBytesTy]
  with evidenceDictionary [refSize, refEncode, bytesSize, bytesEncode]

section
variable {p : SourceSemantics.Program} (ext : Sol.Std.program.Extends p)
include ext

@[solcore_law] theorem thisAddress_law (h : Heap) :
    CallOutcome (applyFunction p ThisAddress.instantiation [] []) h
      (guardedResult (decide (AddressClean (Evm.address h.evm))) (addressValue (Evm.address h.evm)) dirtyAddress)
      (guardedState (decide (AddressClean (Evm.address h.evm))) dirtyAddress h.evm) := by
  by_cases clean : AddressClean (Evm.address h.evm) <;>
    solcore_run ThisAddress [guardedResult, guardedState, AddressClean, clean, dirtyAddress, addressValue, nominalWord]

@[solcore_law] theorem hasCode_law (a : Word) (h : Heap) :
    CallOutcome (applyFunction p HasCode.instantiation [] [addressValue a]) h
      (.ok (.bool (decide (Evm.extcodesize a h.evm ≠ Word.zero)))) h.evm := by
  solcore_run HasCode

@[solcore_law] theorem toAddressAddress_law (a : Word) (h : Heap) :
    CallOutcome (invokeBody p (ToAddressAddress.body p) [] [addressValue a]) h
      (.ok (addressValue a)) h.evm := by
  solcore_run ToAddressAddress

/-- `to_bytes(bytes32(v))` allocates 64 bytes, writes the length 32 and then the word. -/
@[solcore_law] theorem memToBytesBytes32_law (v : Word) (h : Heap)
    (ok : (freePtr h.evm).val + 64 < wordModulus) :
    CallOutcome (applyFunction p MemToBytesBytes32.instantiation MemToBytesBytes32.evidence [RepBytes32.encode v]) h
      (.ok (memBytes (freePtr h.evm)))
      (storeAt (storeAt (allocState true (Word.ofNatModulo 64) h.evm) (freePtr h.evm).val (Word.ofNatModulo 32))
        ((freePtr h.evm).val + 32) v) := by
  have size : ((Word.ofNatModulo 32 : Word).add (Word.ofNatModulo 32)) = Word.ofNatModulo 64 := rfl
  have w32 : (Word.ofNatModulo 32 : Word).val = 32 := rfl
  have fits : AddFits (freePtr h.evm) (Word.ofNatModulo 64) := (addFits_iff _ _).mpr (by
    show _ + 64 < _; omega)
  have tgt : ((freePtr h.evm).add (Word.ofNatModulo 32)).val = (freePtr h.evm).val + 32 :=
    cursor_add_val _ _ (by omega)
  have store (cells : List Cell) := mstore_law ext (freePtr h.evm) (Word.ofNatModulo 32)
    ⟨cells, allocState true (Word.ofNatModulo 64) h.evm⟩ (by omega)
  have enc (h' : Heap) := memBytes32Encode_law ext v ((freePtr h.evm).add (Word.ofNatModulo 32)) h' (by rw [tgt]; omega)
  solcore_run MemToBytesBytes32 [size, fits, allocResult, tgt]
end

/-- The state `concat(x, y)` leaves for `x = memory_ref(px, lx)` and the `memory<bytes>` `y` at `o`,
whose length word is `L`: `32 + lx + L` bytes allocated at the free pointer, the length `lx + L`
stored there, then `lx` bytes copied from `px` and `L` bytes from `o + 32`, each read after the
writes before it. The copies are `x`'s and `y`'s bytes when their sources lie apart from the output
and the free-pointer word at 64. `concatRefBytes_law` does not ask that; the premises of
`callOrRevertAddress_returns` and `callOrRevertUnit_returns` give it. -/
def concatRefBytesState (px lx o : Word) (s : Evm.State) : Evm.State :=
  let L := Evm.readWord s.memory o.val
  copyState (grow (copyState (storeAt (allocState true (((Word.ofNatModulo 32).add lx).add L) (grow s (o.val + 32)))
      (freePtr s).val (lx.add L)) ((freePtr s).val + 32) px.val lx.val) (o.val + 32))
    ((freePtr s).val + 32 + lx.val) (o.val + 32) L.val

section
variable {p : SourceSemantics.Program} (ext : Sol.Std.program.Extends p)
include ext

/-- `concat(memory_ref(px, lx), y)` of the `memory<bytes>` `y` at `o`, whose length word lies below
the free pointer and above the scratch words. -/
theorem concatRefBytes_law (px lx o : Word) (h : Heap) (low : 96 ≤ o.val)
    (below : o.val + 32 ≤ (freePtr h.evm).val) (src : px.val + lx.val ≤ wordModulus)
    (ok : (freePtr h.evm).val + 32 + lx.val + (Evm.readWord h.evm.memory o.val).val < wordModulus) :
    CallOutcome (applyFunction p MemConcatRefBytes.instantiation MemConcatRefBytes.evidence
      [memoryRef px lx, memBytes o]) h
      (.ok (memBytes (freePtr h.evm))) (concatRefBytesState px lx o h.evm) := by
  have v32 : (Word.ofNatModulo 32 : Word).val = 32 := rfl
  have one : ((Word.ofNatModulo 32 : Word).add lx).val = 32 + lx.val := by
    rw [cursor_add_val _ _ (by rw [v32]; omega), v32]
  have size : (((Word.ofNatModulo 32 : Word).add lx).add (Evm.readWord h.evm.memory o.val)).val =
      32 + lx.val + (Evm.readWord h.evm.memory o.val).val := by rw [cursor_add_val _ _ (by rw [one]; omega), one]
  have fits : AddFits (freePtr h.evm) (((Word.ofNatModulo 32).add lx).add (Evm.readWord h.evm.memory o.val)) :=
    (addFits_iff _ _).mpr (by rw [size]; omega)
  have fg : freePtr (grow h.evm (o.val + 32)) = freePtr h.evm := rfl
  have t32 : ((freePtr h.evm).add (Word.ofNatModulo 32)).val = (freePtr h.evm).val + 32 := add_val _ 32 (by omega)
  have tx : (((freePtr h.evm).add (Word.ofNatModulo 32)).add lx).val = (freePtr h.evm).val + 32 + lx.val := by
    rw [cursor_add_val _ _ (by rw [t32]; omega), t32]
  have r0 : (freePtr h.evm).val + 32 ≤ wordModulus := by omega
  have inside : o.val + 32 < wordModulus := by omega
  have o32 : o.val + 32 ≤ wordModulus := by omega
  have store (cells : List Cell) := mstore_law ext (freePtr h.evm) (lx.add (Evm.readWord h.evm.memory o.val))
    ⟨cells, allocState true (((Word.ofNatModulo 32).add lx).add (Evm.readWord h.evm.memory o.val)) (grow h.evm (o.val + 32))⟩ r0
  have xfits : max ((freePtr h.evm).add (Word.ofNatModulo 32)).val px.val + lx.val ≤ wordModulus := by
    rw [t32]; simp only [Nat.max_def]; split <;> omega
  have encx (h' : Heap) := memRefEncode_law ext px lx ((freePtr h.evm).add (Word.ofNatModulo 32)) h' xfits
  simp only [t32] at encx
  have keep : Evm.readWord (copyState (storeAt (allocState true (((Word.ofNatModulo 32).add lx).add (Evm.readWord h.evm.memory o.val))
      (grow h.evm (o.val + 32))) (freePtr h.evm).val (lx.add (Evm.readWord h.evm.memory o.val)))
      ((freePtr h.evm).val + 32) px.val lx.val).memory o.val = Evm.readWord h.evm.memory o.val := by
    rw [readWord_copyState_disjoint _ _ _ _ _ (by omega)]
    simp only [storeAt, allocState, ite_true, grow]
    rw [Evm.readWord_writeWord_disjoint _ _ _ _ (by omega), Evm.readWord_writeWord_disjoint _ _ _ _ (by omega)]
  have yfits : max (((freePtr h.evm).add (Word.ofNatModulo 32)).add lx).val (o.val + 32) +
      (Evm.readWord h.evm.memory o.val).val ≤ wordModulus := by
    rw [tx]; simp only [Nat.max_def]; split <;> omega
  have copy (cells : List Cell) := memBytesEncode_law ext o (((freePtr h.evm).add (Word.ofNatModulo 32)).add lx)
    ⟨cells, copyState (storeAt (allocState true (((Word.ofNatModulo 32).add lx).add (Evm.readWord h.evm.memory o.val))
      (grow h.evm (o.val + 32))) (freePtr h.evm).val (lx.add (Evm.readWord h.evm.memory o.val)))
      ((freePtr h.evm).val + 32) px.val lx.val⟩ inside (by simp only; rw [keep]; exact yfits)
  simp only [keep, tx] at copy
  solcore_run MemConcatRefBytes [fits, fg, allocResult, t32, tx, r0, inside, o32, keep, concatRefBytesState]
end

/-! ## A typed call -/

solcore_abi_encode_result AddressEnc as TypedArgsAddress
solcore_prepare Sol.Std.external.callOrRevert.definition as CallOrRevertAddress at [addressTy]
  with evidenceDictionary [AddressEnc.attrs, AddressEnc.member]

/-- `to_bytes(bytes32(sel))`'s state from `s`: 64 bytes at the free pointer, the length 32, then
`sel`. -/
def selectorBufferState (sel : Word) (s : Evm.State) : Evm.State :=
  storeAt (storeAt (allocState true (Word.ofNatModulo 64) s) (freePtr s).val (Word.ofNatModulo 32))
    ((freePtr s).val + 32) sel

/-- The state the arguments are encoded from: the selector's buffer, its length word read. -/
def typedEncodeFrom (sel : Word) (s : Evm.State) : Evm.State :=
  grow (selectorBufferState sel s) ((freePtr s).val + 32)

/-- The state before the CALL, for the arguments' encoding `run`: after `run`, `concat` copies four
bytes from the selector's buffer, then the bytes from the arguments' buffer. -/
def typedPayloadState (run : Evm.State → Word × Evm.State) (sel : Word) (s : Evm.State) : Evm.State :=
  concatRefBytesState ((freePtr s).add (Word.ofNatModulo 32)) (Word.ofNatModulo 4)
    (freePtr (typedEncodeFrom sel s)) (run (typedEncodeFrom sel s)).2

/-- Where the payload lies. -/
def typedPayload (run : Evm.State → Word × Evm.State) (sel : Word) (s : Evm.State) : Word :=
  freePtr (run (typedEncodeFrom sel s)).2

/-! ### Where the buffers lie -/

theorem freePtr_copyState_above (s : Evm.State) (d src n : Nat) (above : 96 ≤ d) :
    freePtr (copyState s d src n) = freePtr s :=
  readWord_copyState_disjoint s d src n 64 (.inl above)

theorem freePtr_storeAt_above (s : Evm.State) (o : Nat) (v : Word) (above : 96 ≤ o) :
    freePtr (storeAt s o v) = freePtr s :=
  Evm.readWord_writeWord_disjoint _ _ _ _ (.inl above)

theorem freePtr_grow_advanced (t : Evm.State) (n : Nat) : freePtr (grow (advanced t) n) = freePtr t := rfl

theorem freePtr_allocState (n : Word) (s : Evm.State) : freePtr (allocState true n s) = (freePtr s).add n := by
  simp only [allocState, ite_true]
  exact Evm.readWord_writeWord _ _ _

theorem add32_sub (a : Word) : (a.add (Word.ofNatModulo 32)).sub a = Word.ofNatModulo 32 := by
  apply Fin.ext
  change ((wordModulus - a.val) + ((a.val + 32) % wordModulus)) % wordModulus = 32
  rw [Nat.add_mod_mod, show wordModulus - a.val + (a.val + 32) = wordModulus + 32 by have := a.isLt; omega]
  rfl

/-- `freePtr` after the selector's buffer: the old pointer plus 64 in word arithmetic. -/
theorem freePtr_selectorBufferState (sel : Word) (s : Evm.State) (low : 96 ≤ (freePtr s).val) :
    freePtr (selectorBufferState sel s) = (freePtr s).add (Word.ofNatModulo 64) := by
  unfold selectorBufferState
  rw [freePtr_storeAt_above _ _ _ (by omega), freePtr_storeAt_above _ _ _ (by omega), freePtr_allocState]

/-- The selector's buffer holds the length 32. -/
theorem lengthWord_selectorBufferState (sel : Word) (s : Evm.State) :
    Evm.readWord (selectorBufferState sel s).memory (freePtr s).val = Word.ofNatModulo 32 := by
  simp only [selectorBufferState, storeAt]
  rw [Evm.readWord_writeWord_disjoint _ _ _ _ (by omega), Evm.readWord_writeWord]

/-- `concat` adds the buffer size to the free pointer in word arithmetic. -/
theorem freePtr_concatRefBytesState (px lx o : Word) (s : Evm.State) (low : 96 ≤ (freePtr s).val) :
    freePtr (concatRefBytesState px lx o s) =
      (freePtr s).add (((Word.ofNatModulo 32).add lx).add (Evm.readWord s.memory o.val)) := by
  simp only [concatRefBytesState]
  rw [freePtr_copyState_above _ _ _ _ (by omega), freePtr_grow, freePtr_copyState_above _ _ _ _ (by omega),
    freePtr_storeAt_above _ _ _ (by omega), freePtr_allocState, freePtr_grow]

/-- `concat`'s buffer holds the length `lx + L`. -/
theorem lengthWord_concatRefBytesState (px lx o : Word) (s : Evm.State) :
    Evm.readWord (concatRefBytesState px lx o s).memory (freePtr s).val =
      lx.add (Evm.readWord s.memory o.val) := by
  simp only [concatRefBytesState]
  rw [readWord_copyState_disjoint _ _ _ _ _ (by omega)]
  show Evm.readWord (copyState _ _ _ _).memory _ = _
  rw [readWord_copyState_disjoint _ _ _ _ _ (by omega)]
  exact Evm.readWord_writeWord _ _ _

/-- Encoding one address adds 64 to the free pointer in word arithmetic. -/
theorem freePtr_typedArgsAddress (a : Word) (s : Evm.State) :
    freePtr (TypedArgsAddress.run a s).2 = ((freePtr s).add (Word.ofNatModulo 32)).add (Word.ofNatModulo 32) := by
  simp only [TypedArgsAddress.run, resultRun]
  exact Evm.readWord_writeWord _ _ _

/-- And its length word is 32. -/
theorem lengthWord_typedArgsAddress (a : Word) (s : Evm.State) (low : 96 ≤ (freePtr s).val) :
    Evm.readWord (TypedArgsAddress.run a s).2.memory (freePtr s).val = Word.ofNatModulo 32 := by
  rw [show (TypedArgsAddress.run a s).2 = (resultRun (AddressEnc.run a) AddressEnc.width s).2 from rfl,
    resultRun_lengthWord _ _ _ low]
  exact add32_sub _

/-- The reply of the CALL `callOrRevert` makes from `s`, for the arguments' encoding `run`. -/
def typedCallReply (run : Evm.State → Word × Evm.State) (target sel : Word) (s : Evm.State) : Evm.Answer :=
  let t := typedPayloadState run sel s
  let o := typedPayload run sel s
  rawCallReply (t.outside.gasAt t.outside.cursor) target Word.zero (o.add (Word.ofNatModulo 32))
    (Evm.readWord t.memory o.val) (grow (advanced t) (o.val + 32))

/-- The state after it: the reply's effects committed and its bytes copied to a `memory<bytes>`. -/
def typedCallState (run : Evm.State → Word × Evm.State) (target sel : Word) (s : Evm.State) : Evm.State :=
  let t := typedPayloadState run sel s
  let o := typedPayload run sel s
  rawCallState (t.outside.gasAt t.outside.cursor) target Word.zero (o.add (Word.ofNatModulo 32))
    (Evm.readWord t.memory o.val) (grow (advanced t) (o.val + 32))

/-! ### The payload, for any encoding of the arguments

`run` starts after the selector's buffer. `writes` gives the length word `n` at that state's free
pointer and `moves` gives the new free pointer `k` bytes on. -/

theorem payloadLength_of (run : Evm.State → Word × Evm.State) (sel : Word) (s : Evm.State) (n : Nat)
    (writes : Evm.readWord (run (typedEncodeFrom sel s)).2.memory (freePtr (typedEncodeFrom sel s)).val =
      Word.ofNatModulo n) :
    Evm.readWord (typedPayloadState run sel s).memory (typedPayload run sel s).val =
      (Word.ofNatModulo 4).add (Word.ofNatModulo n) := by
  unfold typedPayloadState typedPayload
  rw [lengthWord_concatRefBytesState, writes]

theorem freePtr_typedPayloadState_of (run : Evm.State → Word × Evm.State) (sel : Word) (s : Evm.State) (k n : Nat)
    (room : (freePtr s).val + 64 + k + 36 + n < wordModulus)
    (moves : (freePtr (run (typedEncodeFrom sel s)).2).val = (freePtr s).val + 64 + k)
    (writes : Evm.readWord (run (typedEncodeFrom sel s)).2.memory (freePtr (typedEncodeFrom sel s)).val =
      Word.ofNatModulo n) (low : 96 ≤ (freePtr s).val) :
    (freePtr (typedPayloadState run sel s)).val = (freePtr s).val + 64 + k + 36 + n := by
  have v36 : ((Word.ofNatModulo 32 : Word).add (Word.ofNatModulo 4)).val = 36 := rfl
  have lv : (((Word.ofNatModulo 32 : Word).add (Word.ofNatModulo 4)).add (Word.ofNatModulo n)).val = 36 + n := by
    rw [add_val _ n (by rw [v36]; omega), v36]
  unfold typedPayloadState
  rw [freePtr_concatRefBytesState _ _ _ _ (by rw [moves]; omega), writes,
    cursor_add_val _ _ (by rw [lv, moves]; omega), lv, moves]
  all_goals omega

/-- The free pointer of the state the arguments are encoded from: 64 bytes on. -/
theorem freePtr_typedEncodeFrom_val (sel : Word) (s : Evm.State) (low : 96 ≤ (freePtr s).val)
    (room : (freePtr s).val + 64 < wordModulus) :
    (freePtr (typedEncodeFrom sel s)).val = (freePtr s).val + 64 := by
  unfold typedEncodeFrom
  rw [freePtr_grow, freePtr_selectorBufferState sel s low]
  all_goals exact add_val _ 64 room

/-! ### The address encoding and the unit encoding -/

theorem moves_address (a sel : Word) (s : Evm.State) (low : 96 ≤ (freePtr s).val)
    (room : (freePtr s).val + 128 < wordModulus) :
    (freePtr (TypedArgsAddress.run a (typedEncodeFrom sel s)).2).val = (freePtr s).val + 64 + 64 := by
  have e := freePtr_typedEncodeFrom_val sel s low (by omega)
  rw [freePtr_typedArgsAddress, add_val _ 32 (by rw [add_val _ 32 (by rw [e]; omega), e]; omega),
    add_val _ 32 (by rw [e]; omega), e]
  all_goals omega

theorem writes_address (a sel : Word) (s : Evm.State) (low : 96 ≤ (freePtr s).val)
    (room : (freePtr s).val + 128 < wordModulus) :
    Evm.readWord (TypedArgsAddress.run a (typedEncodeFrom sel s)).2.memory (freePtr (typedEncodeFrom sel s)).val =
      Word.ofNatModulo 32 := by
  have e := freePtr_typedEncodeFrom_val sel s low (by omega)
  exact lengthWord_typedArgsAddress _ _ (by rw [e]; omega)

/-- `abi_encode(())` as a run: it writes length 0 at the old free pointer, then the new pointer
at 64. -/
def unitRun (s : Evm.State) : Word × Evm.State := (freePtr s, unitEncoded s)

theorem moves_unit (sel : Word) (s : Evm.State) (low : 96 ≤ (freePtr s).val)
    (room : (freePtr s).val + 96 < wordModulus) :
    (freePtr (unitRun (typedEncodeFrom sel s)).2).val = (freePtr s).val + 64 + 32 := by
  have e := freePtr_typedEncodeFrom_val sel s low (by omega)
  have f : freePtr (unitRun (typedEncodeFrom sel s)).2 =
      (freePtr (typedEncodeFrom sel s)).add (Word.ofNatModulo 32) := by
    simp only [unitRun, unitEncoded, storeAt]; exact Evm.readWord_writeWord _ _ _
  rw [f, add_val _ 32 (by rw [e]; omega), e]
  all_goals omega

theorem writes_unit (sel : Word) (s : Evm.State) (low : 96 ≤ (freePtr s).val)
    (room : (freePtr s).val + 96 < wordModulus) :
    Evm.readWord (unitRun (typedEncodeFrom sel s)).2.memory (freePtr (typedEncodeFrom sel s)).val =
      Word.ofNatModulo 0 := by
  have e := freePtr_typedEncodeFrom_val sel s low (by omega)
  simp only [unitRun, unitEncoded, storeAt]
  rw [Evm.readWord_writeWord_disjoint _ _ _ _ (.inr (by rw [e]; omega)), Evm.readWord_writeWord]
  all_goals rfl

/-! ### The selector -/

/-- The selector word `selectorOf(name, @args)` computes: the high four bytes of the Keccak-256 of
`name(args)`, in the word's high bytes. -/
def typedSelector (name args : Evm.Bytes) : Word :=
  (methodSelector name args).shiftLeft (Word.ofNatModulo 224)

solcore_prepare Sol.Std.external.selectorOf.definition as SelectorOfAddress at [addressTy]
  with evidenceDictionary [FieldsAddress.member]
solcore_prepare Sol.Std.external.selectorOf.definition as SelectorOfUnit at [.unit]
  with evidenceDictionary [FieldsUnit.member]

section
variable {p : SourceSemantics.Program} (ext : Sol.Std.program.Extends p)
include ext

@[solcore_law] theorem selectorOfAddress_law (name : Evm.Bytes) (proxy : Value) (h : Heap) :
    CallOutcome (applyFunction p SelectorOfAddress.instantiation SelectorOfAddress.evidence [.string name, proxy]) h
      (.ok (.word (typedSelector name FieldsAddress.bytes))) h.evm := by
  solcore_run SelectorOfAddress [typedSelector, methodSelector, List.append_assoc]

@[solcore_law] theorem selectorOfUnit_law (name : Evm.Bytes) (proxy : Value) (h : Heap) :
    CallOutcome (applyFunction p SelectorOfUnit.instantiation SelectorOfUnit.evidence [.string name, proxy]) h
      (.ok (.word (typedSelector name FieldsUnit.bytes))) h.evm := by
  solcore_run SelectorOfUnit [typedSelector, methodSelector, List.append_assoc]
end

/-! ### The bodies of a call, over their callees' outcomes -/

solcore_prepare Sol.Std.external.callOrRevert.definition as CallOrRevertUnit at [.unit]
  with evidenceDictionary [implEvidence Sol.Std.std.«impl#ABIAttribs<()>».signature [] [],
    implEvidence Sol.Std.std.«impl#ABIEncode<()>».signature [] []]
solcore_prepare Sol.Std.external.externalCallUnit.definition as ExternalCallUnit at [.unit]
  with evidenceDictionary [FieldsUnit.member, implEvidence Sol.Std.std.«impl#ABIAttribs<()>».signature [] [],
    implEvidence Sol.Std.std.«impl#ABIEncode<()>».signature [] []]

solcore_abi_memory_word_decode Sol.Std.std.uint256 as UintDecodeMemory giving uintValue named uintDecodeMemory_law
solcore_prepare Sol.Std.std.abi_decode.definition as AbiDecodeMemUint at [memBytesTy, memoryReaderTy, uintTy, uintTy]
  with evidenceDictionary [implEvidence Sol.Std.std.«impl#HasWordReader<memory(bytes),MemoryWordReader>».signature [] [],
    implEvidence Sol.Std.std.«impl#ABIDecode<ABIDecoder(uint256,$0),uint256>».signature [memoryReaderTy]
      [memoryReaderMember]]
solcore_prepare Sol.Std.external.externalCall.definition as ExternalCallAddressUint at [addressTy, uintTy]
  with evidenceDictionary [FieldsAddress.member, AddressEnc.attrs, AddressEnc.member,
    implEvidence Sol.Std.std.«impl#ABIDecode<ABIDecoder(uint256,$0),uint256>».signature [memoryReaderTy]
      [memoryReaderMember]]

section
variable {p : SourceSemantics.Program} (ext : Sol.Std.program.Extends p)
include ext

/-- `callOrRevert(target, sel, a)` for one address argument, over its callees' outcomes: the
selector's buffer `S₁`, its first four bytes, the arguments' encoding at `o`, their `concat` at
`q`, and a CALL that succeeds with its reply at `r`. -/
theorem callOrRevertAddress_of (target sel a f px o q r : Word) (h : Heap) (S₁ S₂ S₃ T U : Evm.State)
    (tb : ∀ cells, CallOutcome (applyFunction p MemToBytesBytes32.instantiation MemToBytesBytes32.evidence
      [RepBytes32.encode sel]) ⟨cells, h.evm⟩ (.ok (memBytes f)) S₁)
    (tr : ∀ cells, CallOutcome (applyFunction p MemTruncateBytes.instantiation MemTruncateBytes.evidence
      [memBytes f, .word (Word.ofNatModulo 4)]) ⟨cells, S₁⟩ (.ok (memoryRef px (Word.ofNatModulo 4))) S₂)
    (enc : ∀ cells, CallOutcome (applyFunction p TypedArgsAddress.instantiation TypedArgsAddress.evidence
      [addressValue a]) ⟨cells, S₂⟩ (.ok (memBytes o)) S₃)
    (cat : ∀ cells, CallOutcome (applyFunction p MemConcatRefBytes.instantiation MemConcatRefBytes.evidence
      [memoryRef px (Word.ofNatModulo 4), memBytes o]) ⟨cells, S₃⟩ (.ok (memBytes q)) T)
    (call : ∀ cells, CallOutcome (applyFunction p RawCallBytes.instantiation RawCallBytes.evidence
      [addressValue target, uintValue Word.zero, memBytes q]) ⟨cells, T⟩
      (.ok (.product (.bool true) (memBytes r))) U) :
    CallOutcome (applyFunction p CallOrRevertAddress.instantiation CallOrRevertAddress.evidence
      [addressValue target, .word sel, addressValue a]) h (.ok (memBytes r)) U := by
  have b32 : Value.constructed ⟨⟨Sol.Std.std.bytes32.id, 0⟩, [], [wordTy], bytes32Ty⟩ [.word sel] =
      RepBytes32.encode sel := rfl
  have u0 : Value.constructed ⟨⟨Sol.Std.std.uint256.id, 0⟩, [], [wordTy], uintTy⟩ [.word Word.zero] =
      uintValue Word.zero := rfl
  solcore_run CallOrRevertAddress [b32, u0]

/-- `callOrRevert(target, sel, ())` for no arguments, over its callees' outcomes: the selector's
buffer `S₁`, its first four bytes, the empty encoding at `o`, their `concat` at `q`, and a CALL that
succeeds with its reply at `r`. -/
theorem callOrRevertUnit_of (target sel f px o q r : Word) (h : Heap) (S₁ S₂ S₃ T U : Evm.State)
    (tb : ∀ cells, CallOutcome (applyFunction p MemToBytesBytes32.instantiation MemToBytesBytes32.evidence
      [RepBytes32.encode sel]) ⟨cells, h.evm⟩ (.ok (memBytes f)) S₁)
    (tr : ∀ cells, CallOutcome (applyFunction p MemTruncateBytes.instantiation MemTruncateBytes.evidence
      [memBytes f, .word (Word.ofNatModulo 4)]) ⟨cells, S₁⟩ (.ok (memoryRef px (Word.ofNatModulo 4))) S₂)
    (enc : ∀ cells, CallOutcome (applyFunction p EncodeUnit.instantiation EncodeUnit.evidence [.unit])
      ⟨cells, S₂⟩ (.ok (memBytes o)) S₃)
    (cat : ∀ cells, CallOutcome (applyFunction p MemConcatRefBytes.instantiation MemConcatRefBytes.evidence
      [memoryRef px (Word.ofNatModulo 4), memBytes o]) ⟨cells, S₃⟩ (.ok (memBytes q)) T)
    (call : ∀ cells, CallOutcome (applyFunction p RawCallBytes.instantiation RawCallBytes.evidence
      [addressValue target, uintValue Word.zero, memBytes q]) ⟨cells, T⟩
      (.ok (.product (.bool true) (memBytes r))) U) :
    CallOutcome (applyFunction p CallOrRevertUnit.instantiation CallOrRevertUnit.evidence
      [addressValue target, .word sel, .unit]) h (.ok (memBytes r)) U := by
  have b32 : Value.constructed ⟨⟨Sol.Std.std.bytes32.id, 0⟩, [], [wordTy], bytes32Ty⟩ [.word sel] =
      RepBytes32.encode sel := rfl
  have u0 : Value.constructed ⟨⟨Sol.Std.std.uint256.id, 0⟩, [], [wordTy], uintTy⟩ [.word Word.zero] =
      uintValue Word.zero := rfl
  solcore_run CallOrRevertUnit [b32, u0]

/-- `externalCallUnit(target, name, ())` when `target` has code, over `callOrRevert`'s outcome. -/
theorem externalCallUnit_of (target : Word) (name : Evm.Bytes) (h : Heap) (r : Word) (U : Evm.State)
    (code : Evm.extcodesize target h.evm ≠ Word.zero)
    (cr : ∀ cells, CallOutcome (applyFunction p CallOrRevertUnit.instantiation CallOrRevertUnit.evidence
      [addressValue target, .word (typedSelector name FieldsUnit.bytes), .unit]) ⟨cells, h.evm⟩ (.ok (memBytes r)) U) :
    CallOutcome (applyFunction p ExternalCallUnit.instantiation ExternalCallUnit.evidence
      [addressValue target, .string name, .unit]) h (.ok .unit) U := by
  solcore_run ExternalCallUnit [code]

/-- `externalCallUnit(target, name, ())` reverts with empty data when `target` has no code. -/
theorem externalCallUnit_noCode (target : Word) (name : Evm.Bytes) (h : Heap)
    (none : Evm.extcodesize target h.evm = Word.zero) :
    CallOutcome (applyFunction p ExternalCallUnit.instantiation ExternalCallUnit.evidence
      [addressValue target, .string name, .unit]) h (.error (.fault (.halted (.revert [])))) h.evm := by
  have step : Evm.revert Word.zero Word.zero h.evm = .halt (.revert []) h.evm := rfl
  have rev (cells : List Cell) := OpcodeLaw.revertOp ext Word.zero Word.zero ⟨cells, h.evm⟩ [] h.evm step
  solcore_run ExternalCallUnit [none]

/-- `externalCall(target, name, a, @uint256)`, over `callOrRevert`'s outcome and the decoding's. -/
theorem externalCallAddressUint_of (target a : Word) (name : Evm.Bytes) (proxy : Value) (h : Heap) (r : Word)
    (U V : Evm.State) (v : Value)
    (cr : ∀ cells, CallOutcome (applyFunction p CallOrRevertAddress.instantiation CallOrRevertAddress.evidence
      [addressValue target, .word (typedSelector name FieldsAddress.bytes), addressValue a]) ⟨cells, h.evm⟩
      (.ok (memBytes r)) U)
    (dec : ∀ cells (proxy reader : Value), CallOutcome (applyFunction p AbiDecodeMemUint.instantiation
      AbiDecodeMemUint.evidence [memBytes r, proxy, reader]) ⟨cells, U⟩ (.ok v) V) :
    CallOutcome (applyFunction p ExternalCallAddressUint.instantiation ExternalCallAddressUint.evidence
      [addressValue target, .string name, addressValue a, proxy]) h (.ok v) V := by
  solcore_run ExternalCallAddressUint

/-- `abi_decode` of a `uint256` from the `memory<bytes>` at `base` that holds at least a word. -/
@[solcore_law] theorem abiDecodeMemUint_law (base : Word) (proxy reader : Value) (h : Heap)
    (ok : base.val + 32 + (Evm.readWord h.evm.memory base.val).val < wordModulus)
    (word : 32 ≤ (Evm.readWord h.evm.memory base.val).val) :
    CallOutcome (applyFunction p AbiDecodeMemUint.instantiation AbiDecodeMemUint.evidence
      [memBytes base, proxy, reader]) h
      (.ok (uintValue (Evm.readWord h.evm.memory (base.val + 32))))
      (grow (grow h.evm (base.val + 32)) (base.val + 32 + 32)) := by
  have b32 : (base.add (Word.ofNatModulo 32)).val = base.val + 32 := add_val _ 32 (by omega)
  have z : (Word.zero : Word).val = 0 := rfl
  have rv : ((base.add (Word.ofNatModulo 32)).add (Evm.readWord h.evm.memory base.val)).val =
      base.val + 32 + (Evm.readWord h.evm.memory base.val).val := by
    rw [cursor_add_val _ _ (by rw [b32]; omega), b32]
  have dec (cells : List Cell) := uintDecodeMemory_law ext (base.add (Word.ofNatModulo 32))
    ((base.add (Word.ofNatModulo 32)).add (Evm.readWord h.evm.memory base.val)) Word.zero
    ⟨cells, grow h.evm (base.val + 32)⟩ (by rw [rv, b32, z]; omega)
  simp only [b32, z, Nat.add_zero, memoryDecoderValue, memoryReaderTy, TypeSystem.Ty.nominal,
    TypeSystem.Ty.applyMany, List.foldl] at dec
  solcore_run AbiDecodeMemUint [memoryDecoderValue]
end

/-! ### The reply in memory after the CALL -/

theorem copySlice_whole (bs : Evm.Bytes) : copySlice bs 0 bs.length = bs := by
  simp [copySlice, List.rightpad]

/-- The `memory<bytes>` `raw_call` leaves at the old free pointer holds the reply's length. -/
theorem lengthWord_rawCallState (g target value ptr len : Word) (t : Evm.State)
    (fits : (freePtr t).val + 32 < wordModulus) :
    Evm.readWord (rawCallState g target value ptr len t).memory (freePtr t).val =
      rawCallLength g target value ptr len t := by
  have t32 : ((freePtr t).add (Word.ofNatModulo 32)).val = (freePtr t).val + 32 := add_val _ 32 fits
  simp only [rawCallState, memoryWritten]
  rw [Evm.readWord_writeBytes_disjoint _ _ _ _ (.inl (by rw [t32]; all_goals omega))]
  exact Evm.readWord_writeWord _ _ _

/-- And then the reply's bytes: its first word is that of the first 32 bytes. -/
theorem dataWord_rawCallState (g target value ptr len : Word) (t : Evm.State)
    (fits : (freePtr t).val + 32 < wordModulus)
    (short : (rawCallReply g target value ptr len t).bytes.length < wordModulus)
    (word : 32 ≤ (rawCallReply g target value ptr len t).bytes.length) :
    Evm.readWord (rawCallState g target value ptr len t).memory ((freePtr t).val + 32) =
      Evm.wordOfBytes ((rawCallReply g target value ptr len t).bytes.take 32) := by
  have t32 : ((freePtr t).add (Word.ofNatModulo 32)).val = (freePtr t).val + 32 := add_val _ 32 fits
  have n : (rawCallLength g target value ptr len t).val = (rawCallReply g target value ptr len t).bytes.length :=
    Nat.mod_eq_of_lt short
  have z : (Word.zero : Word).val = 0 := rfl
  have inner := readBytes_writeBytes_inner (storeAt (storeAt (grow (rawCalled g target value ptr len t) 96) 64
      ((freePtr t).add ((Word.ofNatModulo 32).add (rawCallLength g target value ptr len t))))
      (freePtr t).val (rawCallLength g target value ptr len t)).memory ((freePtr t).val + 32) 0 32
    (rawCallReply g target value ptr len t).bytes (by omega)
  simp only [Nat.add_zero, List.drop_zero] at inner
  simp only [rawCallState, memoryWritten]
  rw [t32, n, z, copySlice_whole]
  unfold Evm.readWord
  rw [inner]

/-- The state after the CALL holds the reply's length at the old free pointer. -/
theorem lengthWord_typedCallState (run : Evm.State → Word × Evm.State) (target sel : Word) (s : Evm.State)
    (bs : Evm.Bytes) (e : Evm.Effects)
    (fits : (freePtr (typedPayloadState run sel s)).val + 32 < wordModulus)
    (answer : typedCallReply run target sel s = .success bs e) :
    Evm.readWord (typedCallState run target sel s).memory (freePtr (typedPayloadState run sel s)).val =
      Word.ofNatModulo bs.length := by
  have l := lengthWord_rawCallState ((typedPayloadState run sel s).outside.gasAt (typedPayloadState run sel s).outside.cursor) target Word.zero
    ((typedPayload run sel s).add (Word.ofNatModulo 32)) (Evm.readWord (typedPayloadState run sel s).memory (typedPayload run sel s).val)
    (grow (advanced (typedPayloadState run sel s)) ((typedPayload run sel s).val + 32)) (by rw [freePtr_grow_advanced]; exact fits)
  rw [freePtr_grow_advanced] at l
  simp only [typedCallReply] at answer
  rw [rawCallLength, answer] at l
  simp only [typedCallState]
  exact l

/-- And the word of the reply's first 32 bytes after it. -/
theorem dataWord_typedCallState (run : Evm.State → Word × Evm.State) (target sel : Word) (s : Evm.State)
    (bs : Evm.Bytes) (e : Evm.Effects)
    (fits : (freePtr (typedPayloadState run sel s)).val + 32 < wordModulus)
    (short : bs.length < wordModulus) (word : 32 ≤ bs.length)
    (answer : typedCallReply run target sel s = .success bs e) :
    Evm.readWord (typedCallState run target sel s).memory ((freePtr (typedPayloadState run sel s)).val + 32) =
      Evm.wordOfBytes (bs.take 32) := by
  simp only [typedCallReply] at answer
  simp only [typedCallState]
  rw [← freePtr_grow_advanced (typedPayloadState run sel s) ((typedPayload run sel s).val + 32),
    dataWord_rawCallState _ _ _ _ _ _ (by rw [freePtr_grow_advanced]; exact fits)
      (by rw [answer]; exact short) (by rw [answer]; exact word), answer]
  all_goals rfl

/-- The state after a typed call that returns one word: the reply's buffer read. -/
def typedCallDecoded (run : Evm.State → Word × Evm.State) (target sel : Word) (s : Evm.State) : Evm.State :=
  let r := (freePtr (typedPayloadState run sel s)).val
  grow (grow (typedCallState run target sel s) (r + 32)) (r + 32 + 32)

/-! ### The steps of `callOrRevert`

Each step is its own theorem over the state it starts from, with the facts it needs as premises.
That two states have the same free pointer is rewritten with a lemma (`freePtr_grow_advanced`,
`freePtr_typedEncodeFrom_val`): left to unfolding at a concrete state, the kernel's check of it
runs out of memory. -/

section
variable {p : SourceSemantics.Program} (ext : Sol.Std.program.Extends p)
include ext

/-- `to_bytes(bytes32(sel))`: the selector's buffer. -/
theorem selectorBuffer_step (sel : Word) (s : Evm.State) (r64 : (freePtr s).val + 64 < wordModulus)
    (cells : List Cell) :
    CallOutcome (applyFunction p MemToBytesBytes32.instantiation MemToBytesBytes32.evidence
      [RepBytes32.encode sel]) ⟨cells, s⟩ (.ok (memBytes (freePtr s))) (selectorBufferState sel s) :=
  memToBytesBytes32_law ext sel ⟨cells, s⟩ r64

/-- `truncate(…, 4)`: the selector's four bytes, a `memory_ref` into the buffer. -/
theorem truncateSelector_step (sel : Word) (s : Evm.State) (r64 : (freePtr s).val + 64 < wordModulus)
    (cells : List Cell) :
    CallOutcome (applyFunction p MemTruncateBytes.instantiation MemTruncateBytes.evidence
      [memBytes (freePtr s), .word (Word.ofNatModulo 4)]) ⟨cells, selectorBufferState sel s⟩
      (.ok (memoryRef ((freePtr s).add (Word.ofNatModulo 32)) (Word.ofNatModulo 4)))
      (typedEncodeFrom sel s) := by
  have four : decide ((Word.ofNatModulo 32 : Word) ≥ Word.ofNatModulo 4) = true := by decide
  have l := memTruncateBytes_law ext (freePtr s) (Word.ofNatModulo 4) ⟨cells, selectorBufferState sel s⟩
    (by omega)
  simp only [lengthWord_selectorBufferState, four, guardedResult, guardedState, ite_true] at l
  exact l

/-- `abi_encode(())` from the state after the selector's four bytes. -/
theorem encodeUnit_step (sel : Word) (s : Evm.State) (low : 96 ≤ (freePtr s).val)
    (room : (freePtr s).val + 96 < wordModulus) (cells : List Cell) :
    CallOutcome (applyFunction p EncodeUnit.instantiation EncodeUnit.evidence [.unit])
      ⟨cells, typedEncodeFrom sel s⟩ (.ok (memBytes (freePtr (typedEncodeFrom sel s))))
      (unitRun (typedEncodeFrom sel s)).2 := by
  have ev := freePtr_typedEncodeFrom_val sel s low (by omega)
  exact abiEncodeUnit_law ext ⟨cells, typedEncodeFrom sel s⟩ (by rw [ev]; all_goals omega)

/-- `abi_encode(a)` for one address from the state after the selector's four bytes. -/
theorem encodeAddress_step (a sel : Word) (s : Evm.State) (low : 96 ≤ (freePtr s).val)
    (room : (freePtr s).val + 128 < wordModulus) (cells : List Cell) :
    CallOutcome (applyFunction p TypedArgsAddress.instantiation TypedArgsAddress.evidence [addressValue a])
      ⟨cells, typedEncodeFrom sel s⟩ (.ok (memBytes (freePtr (typedEncodeFrom sel s))))
      (TypedArgsAddress.run a (typedEncodeFrom sel s)).2 := by
  have ev := freePtr_typedEncodeFrom_val sel s low (by omega)
  refine TypedArgsAddress.law ext a ⟨cells, typedEncodeFrom sel s⟩ ⟨?_, ?_⟩
  · rw [ev]; all_goals omega
  · show (((freePtr (typedEncodeFrom sel s)).add (Word.ofNatModulo 32)).add Word.zero).val + 32 ≤ wordModulus
    rw [Word.add_zero, add_val _ 32 (by rw [ev]; omega), ev]; all_goals omega

/-- `concat` copies from the selector and argument buffers after `run` leaves the length word `n`
and moves the free pointer `k` bytes on. -/
theorem concat_step (run : Evm.State → Word × Evm.State) (sel : Word) (s : Evm.State) (k n : Nat)
    (low : 96 ≤ (freePtr s).val) (room : (freePtr s).val + 64 + k + 36 + n < wordModulus) (big : 32 ≤ k)
    (moves : (freePtr (run (typedEncodeFrom sel s)).2).val = (freePtr s).val + 64 + k)
    (writes : Evm.readWord (run (typedEncodeFrom sel s)).2.memory (freePtr (typedEncodeFrom sel s)).val =
      Word.ofNatModulo n) (cells : List Cell) :
    CallOutcome (applyFunction p MemConcatRefBytes.instantiation MemConcatRefBytes.evidence
      [memoryRef ((freePtr s).add (Word.ofNatModulo 32)) (Word.ofNatModulo 4),
        memBytes (freePtr (typedEncodeFrom sel s))])
      ⟨cells, (run (typedEncodeFrom sel s)).2⟩ (.ok (memBytes (typedPayload run sel s)))
      (typedPayloadState run sel s) := by
  have ev := freePtr_typedEncodeFrom_val sel s low (by omega)
  have v4 : (Word.ofNatModulo 4 : Word).val = 4 := rfl
  have vn : (Word.ofNatModulo n : Word).val = n := Nat.mod_eq_of_lt (by omega)
  exact concatRefBytes_law ext ((freePtr s).add (Word.ofNatModulo 32)) (Word.ofNatModulo 4)
    (freePtr (typedEncodeFrom sel s)) ⟨cells, (run (typedEncodeFrom sel s)).2⟩
    (by rw [ev]; all_goals omega) (by rw [ev, moves]; all_goals omega)
    (by rw [add_val _ 32 (by omega), v4]; all_goals omega)
    (by rw [moves, writes, v4, vn]; all_goals omega)

/-- The CALL `raw_call` makes with the payload `memory<bytes>` at `o`, from any state `T`, when the
outside's answer succeeds with `bs`: `raw_call` gives `true` and the reply at the free pointer. -/
theorem callAt_step (target o : Word) (T : Evm.State) (bs : Evm.Bytes) (e : Evm.Effects)
    (fits : o.val + 32 + (Evm.readWord T.memory o.val).val < wordModulus)
    (room : (freePtr T).val + 32 + bs.length < wordModulus)
    (answer : rawCallReply (T.outside.gasAt T.outside.cursor) target Word.zero (o.add (Word.ofNatModulo 32))
      (Evm.readWord T.memory o.val) (grow (advanced T) (o.val + 32)) = .success bs e) (cells : List Cell) :
    CallOutcome (applyFunction p RawCallBytes.instantiation RawCallBytes.evidence
      [addressValue target, uintValue Word.zero, memBytes o]) ⟨cells, T⟩
      (.ok (.product (.bool true) (memBytes (freePtr T))))
      (rawCallState (T.outside.gasAt T.outside.cursor) target Word.zero (o.add (Word.ofNatModulo 32))
        (Evm.readWord T.memory o.val) (grow (advanced T) (o.val + 32))) := by
  have l := rawCall_bytes_law ext target Word.zero o ⟨cells, T⟩ fits
    (by rw [answer]; simp only [Evm.Answer.bytes]; all_goals omega)
  rw [rawCallResult, answer, freePtr_grow_advanced] at l
  simp only [Evm.Answer.word] at l
  exact l

/-- The CALL with the payload `callOrRevert` builds, when its answer succeeds with `bs`. -/
theorem call_step (run : Evm.State → Word × Evm.State) (target sel : Word) (s : Evm.State) (k n : Nat)
    (bs : Evm.Bytes) (e : Evm.Effects)
    (low : 96 ≤ (freePtr s).val) (room : (freePtr s).val + 64 + k + 36 + n + 32 + bs.length < wordModulus)
    (big : 32 ≤ k)
    (moves : (freePtr (run (typedEncodeFrom sel s)).2).val = (freePtr s).val + 64 + k)
    (writes : Evm.readWord (run (typedEncodeFrom sel s)).2.memory (freePtr (typedEncodeFrom sel s)).val =
      Word.ofNatModulo n)
    (answer : typedCallReply run target sel s = .success bs e) (cells : List Cell) :
    CallOutcome (applyFunction p RawCallBytes.instantiation RawCallBytes.evidence
      [addressValue target, uintValue Word.zero, memBytes (typedPayload run sel s)])
      ⟨cells, typedPayloadState run sel s⟩
      (.ok (.product (.bool true) (memBytes (freePtr (typedPayloadState run sel s)))))
      (typedCallState run target sel s) := by
  have pl := payloadLength_of run sel s n writes
  have fpt := freePtr_typedPayloadState_of run sel s k n (by omega) moves writes low
  have tp : (typedPayload run sel s).val = (freePtr s).val + 64 + k := by unfold typedPayload; exact moves
  have v4 : (Word.ofNatModulo 4 : Word).val = 4 := rfl
  have v4n : ((Word.ofNatModulo 4 : Word).add (Word.ofNatModulo n)).val = 4 + n := by
    rw [add_val _ n (by rw [v4]; omega), v4]
  unfold typedCallReply at answer
  unfold typedCallState
  exact callAt_step ext target (typedPayload run sel s) (typedPayloadState run sel s) bs e
    (by rw [pl, tp, v4n]; all_goals omega) (by rw [fpt]; all_goals omega) answer cells
end

/-! ### Calls whose callee returns -/

section
variable {p : SourceSemantics.Program} (ext : Sol.Std.program.Extends p)
include ext

/-- `callOrRevert(target, sel, ())` when the callee returns `bs`. -/
theorem callOrRevertUnit_returns (target sel : Word) (h : Heap) (bs : Evm.Bytes) (e : Evm.Effects)
    (low : 96 ≤ (freePtr h.evm).val) (room : (freePtr h.evm).val + 164 + bs.length < wordModulus)
    (answer : typedCallReply unitRun target sel h.evm = .success bs e) :
    CallOutcome (applyFunction p CallOrRevertUnit.instantiation CallOrRevertUnit.evidence
      [addressValue target, .word sel, .unit]) h
      (.ok (memBytes (freePtr (typedPayloadState unitRun sel h.evm))))
      (typedCallState unitRun target sel h.evm) := by
  have mv := moves_unit sel h.evm low (by omega)
  have wr := writes_unit sel h.evm low (by omega)
  exact callOrRevertUnit_of ext target sel (freePtr h.evm) ((freePtr h.evm).add (Word.ofNatModulo 32))
    (freePtr (typedEncodeFrom sel h.evm)) (typedPayload unitRun sel h.evm)
    (freePtr (typedPayloadState unitRun sel h.evm)) h
    (selectorBufferState sel h.evm) (typedEncodeFrom sel h.evm) (unitRun (typedEncodeFrom sel h.evm)).2
    (typedPayloadState unitRun sel h.evm) (typedCallState unitRun target sel h.evm)
    (selectorBuffer_step ext sel h.evm (by omega))
    (truncateSelector_step ext sel h.evm (by omega))
    (encodeUnit_step ext sel h.evm low (by omega))
    (concat_step ext unitRun sel h.evm 32 0 low (by omega) (by omega) mv wr)
    (call_step ext unitRun target sel h.evm 32 0 bs e low (by omega) (by omega) mv wr answer)

/-- `externalCallUnit(target, name, ())` when `target` has code and the callee returns `bs`. -/
theorem externalCallUnit_returns (target : Word) (name : Evm.Bytes) (h : Heap) (bs : Evm.Bytes) (e : Evm.Effects)
    (code : Evm.extcodesize target h.evm ≠ Word.zero)
    (low : 96 ≤ (freePtr h.evm).val) (room : (freePtr h.evm).val + 164 + bs.length < wordModulus)
    (answer : typedCallReply unitRun target (typedSelector name FieldsUnit.bytes) h.evm = .success bs e) :
    CallOutcome (applyFunction p ExternalCallUnit.instantiation ExternalCallUnit.evidence
      [addressValue target, .string name, .unit]) h (.ok .unit)
      (typedCallState unitRun target (typedSelector name FieldsUnit.bytes) h.evm) :=
  externalCallUnit_of ext target name h
    (freePtr (typedPayloadState unitRun (typedSelector name FieldsUnit.bytes) h.evm))
    (typedCallState unitRun target (typedSelector name FieldsUnit.bytes) h.evm) code
    (fun cells => callOrRevertUnit_returns ext target (typedSelector name FieldsUnit.bytes) ⟨cells, h.evm⟩ bs e
      low room answer)

/-- `callOrRevert(target, sel, a)` for one address argument when the callee returns `bs`. -/
theorem callOrRevertAddress_returns (target sel a : Word) (h : Heap) (bs : Evm.Bytes) (e : Evm.Effects)
    (low : 96 ≤ (freePtr h.evm).val) (room : (freePtr h.evm).val + 228 + bs.length < wordModulus)
    (answer : typedCallReply (TypedArgsAddress.run a) target sel h.evm = .success bs e) :
    CallOutcome (applyFunction p CallOrRevertAddress.instantiation CallOrRevertAddress.evidence
      [addressValue target, .word sel, addressValue a]) h
      (.ok (memBytes (freePtr (typedPayloadState (TypedArgsAddress.run a) sel h.evm))))
      (typedCallState (TypedArgsAddress.run a) target sel h.evm) := by
  have mv := moves_address a sel h.evm low (by omega)
  have wr := writes_address a sel h.evm low (by omega)
  exact callOrRevertAddress_of ext target sel a (freePtr h.evm) ((freePtr h.evm).add (Word.ofNatModulo 32))
    (freePtr (typedEncodeFrom sel h.evm)) (typedPayload (TypedArgsAddress.run a) sel h.evm)
    (freePtr (typedPayloadState (TypedArgsAddress.run a) sel h.evm)) h
    (selectorBufferState sel h.evm) (typedEncodeFrom sel h.evm) (TypedArgsAddress.run a (typedEncodeFrom sel h.evm)).2
    (typedPayloadState (TypedArgsAddress.run a) sel h.evm) (typedCallState (TypedArgsAddress.run a) target sel h.evm)
    (selectorBuffer_step ext sel h.evm (by omega))
    (truncateSelector_step ext sel h.evm (by omega))
    (encodeAddress_step ext a sel h.evm low (by omega))
    (concat_step ext (TypedArgsAddress.run a) sel h.evm 64 32 low (by omega) (by omega) mv wr)
    (call_step ext (TypedArgsAddress.run a) target sel h.evm 64 32 bs e low (by omega) (by omega) mv wr answer)
end

section
variable {p : SourceSemantics.Program} (ext : Sol.Std.program.Extends p)
include ext

/-- `externalCall(target, name, a, @uint256)` when the callee returns at least a word: the word of
its first 32 bytes. -/
theorem externalCallAddressUint_returns (target a : Word) (name : Evm.Bytes) (proxy : Value) (h : Heap)
    (bs : Evm.Bytes) (e : Evm.Effects)
    (low : 96 ≤ (freePtr h.evm).val) (room : (freePtr h.evm).val + 228 + bs.length < wordModulus)
    (word : 32 ≤ bs.length)
    (answer : typedCallReply (TypedArgsAddress.run a) target (typedSelector name FieldsAddress.bytes) h.evm =
      .success bs e) :
    CallOutcome (applyFunction p ExternalCallAddressUint.instantiation ExternalCallAddressUint.evidence
      [addressValue target, .string name, addressValue a, proxy]) h
      (.ok (uintValue (Evm.wordOfBytes (bs.take 32))))
      (typedCallDecoded (TypedArgsAddress.run a) target (typedSelector name FieldsAddress.bytes) h.evm) := by
  refine externalCallAddressUint_of ext target a name proxy h
    (freePtr (typedPayloadState (TypedArgsAddress.run a) (typedSelector name FieldsAddress.bytes) h.evm))
    (typedCallState (TypedArgsAddress.run a) target (typedSelector name FieldsAddress.bytes) h.evm)
    (typedCallDecoded (TypedArgsAddress.run a) target (typedSelector name FieldsAddress.bytes) h.evm)
    (uintValue (Evm.wordOfBytes (bs.take 32)))
    (fun cells => callOrRevertAddress_returns ext target (typedSelector name FieldsAddress.bytes) a ⟨cells, h.evm⟩
      bs e low room answer)
    (fun cells proxy reader => ?_)
  have fpt := freePtr_typedPayloadState_of (TypedArgsAddress.run a) (typedSelector name FieldsAddress.bytes) h.evm
    64 32 (by omega) (moves_address a _ h.evm low (by omega)) (writes_address a _ h.evm low (by omega)) low
  have lw := lengthWord_typedCallState (TypedArgsAddress.run a) target (typedSelector name FieldsAddress.bytes) h.evm
    bs e (by rw [fpt]; omega) answer
  have dw := dataWord_typedCallState (TypedArgsAddress.run a) target (typedSelector name FieldsAddress.bytes) h.evm
    bs e (by rw [fpt]; omega) (by omega) word answer
  have lv : (Word.ofNatModulo bs.length : Word).val = bs.length := Nat.mod_eq_of_lt (by omega)
  have l := abiDecodeMemUint_law ext
    (freePtr (typedPayloadState (TypedArgsAddress.run a) (typedSelector name FieldsAddress.bytes) h.evm)) proxy reader
    ⟨cells, typedCallState (TypedArgsAddress.run a) target (typedSelector name FieldsAddress.bytes) h.evm⟩
    (by rw [lw, lv, fpt]; all_goals omega) (by rw [lw, lv]; all_goals exact word)
  rw [dw] at l
  exact l
end

end Solcore.Prove.StdLaws
