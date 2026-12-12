import StdProofs.Outside
import StdProofs.Keccak

/-! The precompile calls std makes, and `std.ecrecover`, by `solcore_run`.

A precompile call is a STATICCALL to a fixed address (`ecrecoverAddress`, `sha256Address`,
`ripemd160Address`, `p256VerifyAddress`) with the outside's gas answer, its input in memory and
32 bytes at 0 out (`precompileCall`); its reply is the outside's answer, as every call's is
(`Opcodes/Calls`). `precompileCall_extent` gives the call's range premise from the input's,
`freePtr_room` the input's from a method's `FreeMemory` premise, and `solcore_mstore_laws` the
`mstore` laws at the words that write the input. `ecrecover_law` is `std.ecrecover`'s law; a
method's premise names its reply as `ecrecoverReply`. -/

namespace Solcore.Prove.StdLaws
open Tactic Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word wordModulus)
open UnitABI (storeAt grow)

solcore_prepare Sol.Std.std.ecrecover.definition as Ecrecover

local notation "w32" => Word.ofNatModulo 32
local notation "w64" => Word.ofNatModulo 64
local notation "w96" => Word.ofNatModulo 96

/-! ## Precompile calls -/

/-- The precompiles std calls: `ecrecover` (1), `sha256` (2), `ripemd160` (3), `p256verify` (0x100). -/
abbrev ecrecoverAddress : Word := Word.ofNatModulo 1
abbrev sha256Address : Word := Word.ofNatModulo 2
abbrev ripemd160Address : Word := Word.ofNatModulo 3
abbrev p256VerifyAddress : Word := Word.ofNatModulo 0x100

/-- The STATICCALL std makes to the precompile at `target`, with the outside's gas answer at the
cursor of `s`: `len` bytes at `ptr` in, 32 bytes at 0 out. -/
def precompileCall (target ptr len : Word) (s : Evm.State) : Evm.CallArgs :=
  ⟨.staticcall, s.outside.gasAt s.outside.cursor, target, Word.zero, ptr, len, Word.zero, w32⟩

/-- `s` with its scratch word at 0 cleared, active memory over it: the state `ecrecover` and
`p256verify` call from. -/
def scratchCleared (s : Evm.State) : Evm.State :=
  { s with memory := Evm.writeWord s.memory 0 Word.zero, memorySize := max s.memorySize 32 }

/-- A precompile STATICCALL's ranges fit when its input does: the output is the scratch word. -/
theorem precompileCall_extent (g target ptr len : Word) (fits : ptr.val + len.val ≤ wordModulus) :
    (Evm.CallArgs.mk .staticcall g target Word.zero ptr len Word.zero w32).extent ≤ wordModulus := by
  simp [Evm.CallArgs.extent, Evm.rangeEnd, show (w32).val = 32 from rfl, show Word.zero.val = 0 from rfl]
  have big : 32 < wordModulus := by decide
  split <;> omega

/-- A free pointer that instance search places `c` bytes above that of a state with
`FreeMemory t n` leaves `k` bytes above it when `c + k ≤ n`. -/
theorem freePtr_room (k : Nat) (s t : Evm.State) (c n : Nat) [at_ : Allocated s t c] [free : FreeMemory t n]
    (room : c + k ≤ n) : (freePtr s).val + k ≤ wordModulus := by
  have above := free.fits
  rw [at_.ptr]
  show (_ % wordModulus) + k ≤ wordModulus
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

/-- A word plus `k` that does not wrap. -/
theorem add_val (w : Word) (k : Nat) (fits : w.val + k < wordModulus) :
    (w.add (Word.ofNatModulo k)).val = w.val + k := by
  simp only [Word.add, Word.ofNatModulo, Fin.val_add]
  rw [Nat.mod_eq_of_lt (show k < wordModulus by omega)]
  exact Nat.mod_eq_of_lt fits

open Lean in
/-- `solcore_mstore_laws ext at base [k₁, …]`: `mstore_law` at `base` (for `0`) and at `base + k`
(for each other `k`), as laws a run takes from the context; `omega` discharges each word's range
from the context, which bounds `base`. -/
macro "solcore_mstore_laws " ext:term:max " at " base:term:max " [" ks:num,* "]" : tactic => do
  let haves ← ks.getElems.mapM fun k => do
    let offset := k.raw.isNatLit?.getD 0
    let name := mkIdent (Name.mkSimple s!"mstoreAt{offset}")
    if offset == 0 then
      `(tactic| have $name:ident (v : Word) (h' : Heap) := mstore_law $ext $base v h' (by omega))
    else
      `(tactic| have $name:ident (v : Word) (h' : Heap) :=
          mstore_law $ext (($base).add (Word.ofNatModulo $k)) v h' (by rw [add_val _ $k (by omega)]; omega))
  `(tactic| ($[$haves]*))

/-! ## `std.ecrecover` -/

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
  scratchCleared (ecrecoverWrites digest v r sig s)

/-- The STATICCALL to `ecrecoverAddress`: 128 bytes from the free pointer in. -/
def ecrecoverCall (digest v r sig : Word) (s : Evm.State) : Evm.CallArgs :=
  precompileCall ecrecoverAddress (freePtr s) (Word.ofNatModulo 128) (ecrecoverWrites digest v r sig s)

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
    (advanced (ecrecoverInput digest v r sig s)) rfl, storage_advanced, ecrecoverInput, scratchCleared, storage_memory,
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

@[deprecated freePtr_room (since := "2026-12-12")]
theorem ecrecover_room (s t : Evm.State) (c n : Nat) [Allocated s t c] [FreeMemory t n]
    (room : c + 128 ≤ n) : (freePtr s).val + 128 ≤ wordModulus :=
  freePtr_room 128 s t c n room

section
variable {p : SourceSemantics.Program} (ext : Sol.Std.program.Extends p)
include ext

/-- `ecrecover` from a state whose free pointer has 128 bytes above it. -/
theorem ecrecover_fits (digest v r sig : Word) (h : Heap) (fits : (freePtr h.evm).val + 128 ≤ wordModulus) :
    CallOutcome (applyFunction p Ecrecover.instantiation [] [wrapped Sol.Std.std.bytes32.id digest,
      uintValue v, wrapped Sol.Std.std.bytes32.id r, wrapped Sol.Std.std.bytes32.id sig]) h
      (ecrecoverResult digest v r sig h.evm) (ecrecoverState digest v r sig h.evm) := by
  solcore_mstore_laws ext at (freePtr h.evm) [0, 32, 64, 96]
  have call (g : Word) (h' : Heap) := staticcall_law ext g ecrecoverAddress (freePtr h.evm) (Word.ofNatModulo 128)
    Word.zero w32 h' (precompileCall_extent _ _ _ _
      (by rw [show (Word.ofNatModulo 128 : Word).val = 128 from rfl]; omega))
  have read := ecrecoverCalled_read digest v r sig h.evm
  simp only [ecrecoverCalled, ecrecoverCall, ecrecoverInput, ecrecoverWrites, precompileCall, scratchCleared] at read
  by_cases bound : sig ≤ malleableBound
  · have bound' := bound
    unfold malleableBound at bound'
    by_cases called : (ecrecoverReply digest v r sig h.evm).word = Word.zero
    · have called' := called
      simp only [ecrecoverReply, ecrecoverCall, ecrecoverInput, ecrecoverWrites, precompileCall,
        scratchCleared] at called'
      solcore_run Ecrecover [bound, bound', guardedResult, guardedState, called', called, ecrecoverResult,
        ecrecoverState, ecrecoverCalled, ecrecoverCall, ecrecoverInput, ecrecoverWrites, precompileCall,
        scratchCleared, recoverCallFailed]
    · have called' := called
      simp only [ecrecoverReply, ecrecoverCall, ecrecoverInput, ecrecoverWrites, precompileCall,
        scratchCleared] at called'
      have word0 : (Word.zero : Word).val + 32 = 32 := rfl
      by_cases zero : ecrecoverSigner digest v r sig h.evm = Word.zero
      · solcore_run Ecrecover [bound, bound', guardedResult, guardedState, called', called, read, zero,
          ecrecoverResult, ecrecoverState, ecrecoverAfter, ecrecoverCalled, ecrecoverCall, ecrecoverInput,
          ecrecoverWrites, precompileCall, scratchCleared, recoverFailed, word0]
      · solcore_run Ecrecover [bound, bound', guardedResult, guardedState, called', called, read, zero,
          ecrecoverResult, ecrecoverState, ecrecoverAfter, ecrecoverCalled, ecrecoverCall, ecrecoverInput,
          ecrecoverWrites, precompileCall, scratchCleared, address_constructed, word0]
  · have bound' := bound
    unfold malleableBound at bound'
    solcore_run Ecrecover [bound, bound', guardedResult, guardedState, ecrecoverResult, ecrecoverState,
      malleableSignature]

/-- The run's form of `ecrecover_fits`, from a method's `FreeMemory` premise. -/
@[solcore_law] theorem ecrecover_law (digest v r sig : Word) (h : Heap) {t : Evm.State} {c n : Nat}
    [Allocated h.evm t c] [FreeMemory t n] (room : c + 128 ≤ n) :
    CallOutcome (applyFunction p Ecrecover.instantiation [] [wrapped Sol.Std.std.bytes32.id digest,
      uintValue v, wrapped Sol.Std.std.bytes32.id r, wrapped Sol.Std.std.bytes32.id sig]) h
      (ecrecoverResult digest v r sig h.evm) (ecrecoverState digest v r sig h.evm) :=
  ecrecover_fits ext digest v r sig h (freePtr_room 128 h.evm t c n room)
end
end Solcore.Prove.StdLaws
