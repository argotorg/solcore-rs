import StdProofs.Opcodes
import StdProofs.Outside
import StdProofs.Values
import StdProofs.Derive
import StdProofs.WordStorage
import StdProofs.Strings
import StdProofs.Frame
import StdProofs.Pure
import StdProofs.Scalar
import StdProofs.Comparison
import StdProofs.Panic
import StdProofs.Arithmetic
import StdProofs.MulDiv
import StdProofs.Conversion
import StdProofs.Generic
import StdProofs.Basics
import StdProofs.Instances
import StdProofs.PairOrder
import StdProofs.Signatures
import StdProofs.Storage
import StdProofs.Layout
import StdProofs.Mapping
import StdProofs.Clear
import StdProofs.StorageGeneric
import StdProofs.Invoke
import StdProofs.Dispatch
import StdProofs.UnitDispatch
import StdProofs.ABI
import StdProofs.ABI.Callback
import StdProofs.ABI.Heads
import StdProofs.ABI.Guards
import StdProofs.Context
import StdProofs.ABI.MemoryGuard
import StdProofs.ABI.CheckedCall
import StdProofs.ABI.Reader
import StdProofs.ABI.Encode
import StdProofs.ABI.Output
import StdProofs.ABI.Compose
import StdProofs.ABI.Decode
import StdProofs.ABI.Pairs
import StdProofs.ABI.Arguments
import StdProofs.ABI.Wire
import StdProofs.ABI.Truncated
import StdProofs.EntryFallback
import StdProofs.EntryWire
import StdProofs.EntryDispatch
import StdProofs.ABI.Selected
import StdProofs.Field
import StdProofs.Entry
import StdProofs.Entry.Observation
import StdProofs.Entry.Command
import StdProofs.Events
import StdProofs.Messages
import StdProofs.MessageReverts
import StdProofs.Transient
import StdProofs.Keccak
import StdProofs.Calls
import StdProofs.OpcodesMore
import StdProofs.OpcodesMemory
import StdProofs.OpcodesCalls
import StdProofs.Eip712
import StdProofs.Hashes

/-!
# `eip7951.p256verify`

The five words at the free pointer, a STATICCALL to the precompile at 0x100 with the outside's gas
answer at the cursor, and the word it leaves at 0, in its three cases: a failed call reverts with
`P256VerifyCallFailed()` (`p256verify_failed`), a call that leaves the word one gives `true` (`p256verify_one`), and a call
that leaves another word gives `false` (`p256verify_other`). `p256verify_fits` puts the three
together as `p256Result` and `p256State`.

`p256verify_other` takes the word as a variable `w` with `p256Word … = w` as a premise: with
`p256Word …` itself in the run, the kernel's check of `match mload(0) { case 1 … default … }`
unfolds the reply while comparing it with one and stops with "deep recursion".
-/

namespace Solcore.Prove.StdLaws
open Tactic Frontend SourceInference SourceSemantics Dynamic Eval UnitABI
open Core (Word wordModulus)

solcore_prepare Sol.Std.eip7951.p256verify.definition as P256Verify

local notation "w32" => Word.ofNatModulo 32
local notation "w64" => Word.ofNatModulo 64
local notation "w96" => Word.ofNatModulo 96
local notation "w128" => Word.ofNatModulo 128

/-- `P256VerifyCallFailed()`. -/
def p256CallFailed : Word := Word.ofNatModulo 0x1fb6bf04

/-- `p256verify`'s five input words at the free pointer. -/
def p256Writes (digest r sig qx qy : Word) (s : Evm.State) : Evm.State :=
  storeAt (storeAt (storeAt (storeAt (storeAt (grow s 96) (freePtr s).val digest) ((freePtr s).add w32).val r)
    ((freePtr s).add w64).val sig) ((freePtr s).add w96).val qx) ((freePtr s).add w128).val qy

/-- Then the scratch word at 0 cleared: the state `p256verify` calls from. -/
def p256Input (digest r sig qx qy : Word) (s : Evm.State) : Evm.State :=
  { p256Writes digest r sig qx qy s with
    memory := Evm.writeWord (p256Writes digest r sig qx qy s).memory 0 Word.zero
    memorySize := max (p256Writes digest r sig qx qy s).memorySize 32 }

/-- The STATICCALL to address 0x100 with the outside's gas answer at the cursor: 160 bytes from
the free pointer in, 32 bytes at 0 out. -/
def p256Call (digest r sig qx qy : Word) (s : Evm.State) : Evm.CallArgs :=
  ⟨.staticcall, (p256Writes digest r sig qx qy s).outside.gasAt (p256Writes digest r sig qx qy s).outside.cursor,
    Word.ofNatModulo 0x100, Word.zero, freePtr s, Word.ofNatModulo 160, Word.zero, w32⟩

/-- The outside's reply to that call: `callAt` at the cursor after `gas`, if the call is admitted. -/
def p256Reply (digest r sig qx qy : Word) (s : Evm.State) : Evm.Answer :=
  (p256Call digest r sig qx qy s).reply (advanced (p256Input digest r sig qx qy s))

/-- The parent after the call. -/
def p256Called (digest r sig qx qy : Word) (s : Evm.State) : Evm.State :=
  (p256Call digest r sig qx qy s).after (advanced (p256Input digest r sig qx qy s))

/-- The state `p256verify` returns in: the call's parent, after `mload(0)`. -/
def p256After (digest r sig qx qy : Word) (s : Evm.State) : Evm.State :=
  grow (p256Called digest r sig qx qy s) 32

/-- The word `p256verify` reads back at 0 after the reply. -/
def p256Word (digest r sig qx qy : Word) (s : Evm.State) : Word :=
  recoveredWord (p256Reply digest r sig qx qy s).bytes

/-- What `p256verify` gives: a failed call reverts; else whether the word read back is one. -/
noncomputable def p256Result (digest r sig qx qy : Word) (s : Evm.State) : Except Stop Value :=
  if (p256Reply digest r sig qx qy s).word = Word.zero then
    .error (.fault (.halted (.revert (errorBytes p256CallFailed))))
  else .ok (.bool (decide (p256Word digest r sig qx qy s = Word.ofNatModulo 1)))

/-- The state it leaves, in the same cases. -/
def p256State (digest r sig qx qy : Word) (s : Evm.State) : Evm.State :=
  if (p256Reply digest r sig qx qy s).word = Word.zero then
    errorState p256CallFailed (p256Called digest r sig qx qy s)
  else p256After digest r sig qx qy s

theorem p256Called_read (digest r sig qx qy : Word) (s : Evm.State) :
    Evm.readWord (p256Called digest r sig qx qy s).memory (Word.zero : Word).val =
      p256Word digest r sig qx qy s :=
  readWord_cleared _ _

/-- A free pointer `c` bytes above that of a state with `FreeMemory t n` leaves `p256verify` its
160 bytes when `c + 160 ≤ n`. -/
theorem p256_room (s t : Evm.State) (c n : Nat) [at_ : Allocated s t c] [free : FreeMemory t n]
    (room : c + 160 ≤ n) : (freePtr s).val + 160 ≤ wordModulus := by
  have above := free.fits
  rw [at_.ptr]
  show (_ % wordModulus) + 160 ≤ wordModulus
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

section
variable {p : SourceSemantics.Program} (ext : Sol.Std.program.Extends p)
include ext

/-- A STATICCALL that failed reverts with `P256VerifyCallFailed()`. -/
theorem p256verify_failed (digest r sig qx qy : Word) (h : Heap) (fits : (freePtr h.evm).val + 160 ≤ wordModulus)
    (called : (p256Reply digest r sig qx qy h.evm).word = Word.zero) :
    CallOutcome (applyFunction p P256Verify.instantiation [] [wrapped Sol.Std.std.bytes32.id digest,
      wrapped Sol.Std.std.bytes32.id r, wrapped Sol.Std.std.bytes32.id sig, wrapped Sol.Std.std.bytes32.id qx,
      wrapped Sol.Std.std.bytes32.id qy]) h
      (p256Result digest r sig qx qy h.evm) (p256State digest r sig qx qy h.evm) := by
  have p0 (v : Word) (h' : Heap) := mstore_law ext (freePtr h.evm) v h' (by omega)
  have p32 (v : Word) (h' : Heap) := mstore_law ext ((freePtr h.evm).add w32) v h'
    (by rw [add_val _ 32 (by omega)]; omega)
  have p64 (v : Word) (h' : Heap) := mstore_law ext ((freePtr h.evm).add w64) v h'
    (by rw [add_val _ 64 (by omega)]; omega)
  have p96 (v : Word) (h' : Heap) := mstore_law ext ((freePtr h.evm).add w96) v h'
    (by rw [add_val _ 96 (by omega)]; omega)
  have p128 (v : Word) (h' : Heap) := mstore_law ext ((freePtr h.evm).add w128) v h'
    (by rw [add_val _ 128 (by omega)]; omega)
  have call (g : Word) (h' : Heap) := staticcall_law ext g (Word.ofNatModulo 0x100) (freePtr h.evm)
    (Word.ofNatModulo 160) Word.zero w32 h' (by
      simp [Evm.CallArgs.extent, Evm.rangeEnd, show (Word.ofNatModulo 160).val = 160 from rfl,
        show (w32).val = 32 from rfl, show Word.zero.val = 0 from rfl]
      omega)
  have read := p256Called_read digest r sig qx qy h.evm
  simp only [p256Called, p256Call, p256Input, p256Writes] at read
  have called' := called
  simp only [p256Reply, p256Call, p256Input, p256Writes] at called'
  solcore_run P256Verify [guardedResult, guardedState, called', called, p256Result, p256State, p256Called,
    p256Call, p256Input, p256Writes, p256CallFailed]

/-- A STATICCALL that answered and left the word one gives `true`. -/
theorem p256verify_one (digest r sig qx qy : Word) (h : Heap) (fits : (freePtr h.evm).val + 160 ≤ wordModulus)
    (called : (p256Reply digest r sig qx qy h.evm).word ≠ Word.zero)
    (one : p256Word digest r sig qx qy h.evm = Word.ofNatModulo 1) :
    CallOutcome (applyFunction p P256Verify.instantiation [] [wrapped Sol.Std.std.bytes32.id digest,
      wrapped Sol.Std.std.bytes32.id r, wrapped Sol.Std.std.bytes32.id sig, wrapped Sol.Std.std.bytes32.id qx,
      wrapped Sol.Std.std.bytes32.id qy]) h
      (p256Result digest r sig qx qy h.evm) (p256State digest r sig qx qy h.evm) := by
  have p0 (v : Word) (h' : Heap) := mstore_law ext (freePtr h.evm) v h' (by omega)
  have p32 (v : Word) (h' : Heap) := mstore_law ext ((freePtr h.evm).add w32) v h'
    (by rw [add_val _ 32 (by omega)]; omega)
  have p64 (v : Word) (h' : Heap) := mstore_law ext ((freePtr h.evm).add w64) v h'
    (by rw [add_val _ 64 (by omega)]; omega)
  have p96 (v : Word) (h' : Heap) := mstore_law ext ((freePtr h.evm).add w96) v h'
    (by rw [add_val _ 96 (by omega)]; omega)
  have p128 (v : Word) (h' : Heap) := mstore_law ext ((freePtr h.evm).add w128) v h'
    (by rw [add_val _ 128 (by omega)]; omega)
  have call (g : Word) (h' : Heap) := staticcall_law ext g (Word.ofNatModulo 0x100) (freePtr h.evm)
    (Word.ofNatModulo 160) Word.zero w32 h' (by
      simp [Evm.CallArgs.extent, Evm.rangeEnd, show (Word.ofNatModulo 160).val = 160 from rfl,
        show (w32).val = 32 from rfl, show Word.zero.val = 0 from rfl]
      omega)
  have read := p256Called_read digest r sig qx qy h.evm
  simp only [p256Called, p256Call, p256Input, p256Writes] at read
  have called' := called
  simp only [p256Reply, p256Call, p256Input, p256Writes] at called'
  have word0 : (Word.zero : Word).val + 32 = 32 := rfl
  solcore_run P256Verify [guardedResult, guardedState, called', called, read, one, p256Result, p256State,
    p256After, p256Called, p256Call, p256Input, p256Writes, word0]
/-- A STATICCALL that answered and left a word `w` other than one gives `false`. The word is a
variable here, so that the kernel compares `w` with one without unfolding the reply. -/
theorem p256verify_other (digest r sig qx qy w : Word) (h : Heap) (fits : (freePtr h.evm).val + 160 ≤ wordModulus)
    (called : (p256Reply digest r sig qx qy h.evm).word ≠ Word.zero)
    (word : p256Word digest r sig qx qy h.evm = w) (other : w ≠ Word.ofNatModulo 1) :
    CallOutcome (applyFunction p P256Verify.instantiation [] [wrapped Sol.Std.std.bytes32.id digest,
      wrapped Sol.Std.std.bytes32.id r, wrapped Sol.Std.std.bytes32.id sig, wrapped Sol.Std.std.bytes32.id qx,
      wrapped Sol.Std.std.bytes32.id qy]) h
      (.ok (.bool false)) (p256After digest r sig qx qy h.evm) := by
  have p0 (v : Word) (h' : Heap) := mstore_law ext (freePtr h.evm) v h' (by omega)
  have p32 (v : Word) (h' : Heap) := mstore_law ext ((freePtr h.evm).add w32) v h'
    (by rw [add_val _ 32 (by omega)]; omega)
  have p64 (v : Word) (h' : Heap) := mstore_law ext ((freePtr h.evm).add w64) v h'
    (by rw [add_val _ 64 (by omega)]; omega)
  have p96 (v : Word) (h' : Heap) := mstore_law ext ((freePtr h.evm).add w96) v h'
    (by rw [add_val _ 96 (by omega)]; omega)
  have p128 (v : Word) (h' : Heap) := mstore_law ext ((freePtr h.evm).add w128) v h'
    (by rw [add_val _ 128 (by omega)]; omega)
  have call (g : Word) (h' : Heap) := staticcall_law ext g (Word.ofNatModulo 0x100) (freePtr h.evm)
    (Word.ofNatModulo 160) Word.zero w32 h' (by
      simp [Evm.CallArgs.extent, Evm.rangeEnd, show (Word.ofNatModulo 160).val = 160 from rfl,
        show (w32).val = 32 from rfl, show Word.zero.val = 0 from rfl]
      omega)
  have read := p256Called_read digest r sig qx qy h.evm
  simp only [p256Called, p256Call, p256Input, p256Writes] at read
  have called' := called
  simp only [p256Reply, p256Call, p256Input, p256Writes] at called'
  have word0 : (Word.zero : Word).val + 32 = 32 := rfl
  have read' := read.trans word
  solcore_run P256Verify [guardedResult, guardedState, called', called, read', other, p256After, p256Called,
    p256Call, p256Input, p256Writes, word0]

/-- All three cases at once: `p256verify`'s outcome is `p256Result` in the state `p256State`. -/
theorem p256verify_fits (digest r sig qx qy : Word) (h : Heap) (fits : (freePtr h.evm).val + 160 ≤ wordModulus) :
    CallOutcome (applyFunction p P256Verify.instantiation [] [wrapped Sol.Std.std.bytes32.id digest,
      wrapped Sol.Std.std.bytes32.id r, wrapped Sol.Std.std.bytes32.id sig, wrapped Sol.Std.std.bytes32.id qx,
      wrapped Sol.Std.std.bytes32.id qy]) h
      (p256Result digest r sig qx qy h.evm) (p256State digest r sig qx qy h.evm) := by
  by_cases failed : (p256Reply digest r sig qx qy h.evm).word = Word.zero
  · exact p256verify_failed ext digest r sig qx qy h fits failed
  by_cases one : p256Word digest r sig qx qy h.evm = Word.ofNatModulo 1
  · exact p256verify_one ext digest r sig qx qy h fits failed one
  have result : p256Result digest r sig qx qy h.evm = .ok (.bool false) := by
    simp only [p256Result, if_neg failed, decide_eq_false one]
  have state : p256State digest r sig qx qy h.evm = p256After digest r sig qx qy h.evm := by
    simp only [p256State, if_neg failed]
  rw [result, state]
  exact p256verify_other ext digest r sig qx qy _ h fits failed rfl one

end

end Solcore.Prove.StdLaws
