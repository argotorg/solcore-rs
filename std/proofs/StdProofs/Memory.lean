import StdProofs.Mapping
import StdProofs.Context
import StdProofs.Basics
import StdProofs.MulDiv
import StdProofs.ABI
import StdProofs.Invoke
import StdProofs.Calls
import StdProofs.Field
import StdProofs.Clear
import StdProofs.StorageGeneric
import StdProofs.Transient
import StdProofs.PairOrder
import StdProofs.Entry.Command
import StdProofs.Opcodes.Memory

/-! Memory: the free pointer's allocations (`allocate_memory`, `allocate_zeroed_memory`,
`zeroize_memory`, `round_up_to_mul_of_32`) and the layout of a memory array of words
(`HoldsWords`), which the array laws of `MemoryArrays` state their results in. Each law is one
`solcore_run` of the prepared body over the opcode laws of `OpcodesMemory` and `UnitDispatch`.

An allocation returns the free pointer and moves it up by the size; when the end wraps it panics
with `0x41`. `zeroize_memory` copies from past the end of calldata, which reads zeros while the
calldata is shorter than `2^256` bytes (the model's calldata is a list without that bound).

`deprecatedAlias` keeps a law's old name for a command that renamed it. -/

namespace Solcore.Prove.StdLaws
open Lean Elab Command in
/-- Declare `old` as a deprecated alias of the theorem `new` (both in the current namespace): the
name a command's law had before the command named it `N.law`. -/
def deprecatedAlias (old new : Ident) : CommandElabM Unit := do
  let ns ← getCurrNamespace
  let newName := ns ++ new.getId
  let oldName := ns ++ old.getId
  let some info := (← getEnv).find? newName | throwErrorAt new "unknown theorem {newName}"
  let alias : TheoremVal := { name := oldName, levelParams := info.levelParams, type := info.type,
                              value := mkConst newName (info.levelParams.map mkLevelParam) }
  liftCoreM <| addDecl (Declaration.thmDecl alias)
  elabCommand (← `(attribute [deprecated $(mkIdent newName) (since := "2026-12-12")] $(mkIdent oldName)))

open Tactic Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word wordModulus)
open UnitABI (grow storeAt)

solcore_prepare Sol.Std.std.zeroize_memory.definition as ZeroizeMemory
solcore_prepare Sol.Std.std.round_up_to_mul_of_32.definition as RoundUp32
solcore_prepare Sol.Std.std.allocate_memory.definition as AllocateMemory
solcore_prepare Sol.Std.std.allocate_zeroed_memory.definition as AllocateZeroed

/-- Solidity's panic code of a failed memory allocation. -/
def allocationCode := Word.ofNatModulo 0x41

/-- An allocation's outcome: the old free pointer when the new end does not wrap. -/
def allocResult (fits : Bool) (ptr : Word) : Except Stop Value :=
  if fits then .ok (.word ptr) else .error (.fault (.halted (.revert (panicBytes allocationCode))))

/-- The state `allocate_memory(size)` leaves: the free pointer moved up by `size`, or the panic. -/
def allocState (fits : Bool) (size : Word) (s : Evm.State) : Evm.State :=
  if fits then storeAt (grow s 96) 64 ((freePtr s).add size) else panicState allocationCode (grow s 96)

/-- Memory after `len` zero bytes are written at `ptr`, active up to their end. -/
def zeroFill (s : Evm.State) (ptr len : Nat) : Evm.State :=
  if len = 0 then s
  else {s with memory := Evm.writeBytes s.memory ptr (List.replicate len 0),
               memorySize := Evm.expandedSize s.memorySize (ptr + len)}

/-- The state `allocate_zeroed_memory(size)` leaves: the allocation, then its bytes zeroed. -/
def zeroedState (fits : Bool) (size : Word) (s : Evm.State) : Evm.State :=
  if fits then zeroFill (storeAt (grow s 96) 64 ((freePtr s).add size)) (freePtr s).val size.val
  else panicState allocationCode (grow s 96)

/-- A copy from the end of calldata writes zeros: `calldatacopy_op`'s state at the source
`calldatasize` is `zeroFill`. -/
theorem written_past_calldata (dst size : Word) (s : Evm.State) (short : s.call.calldata.length < wordModulus) :
    memoryWritten s dst.val (Evm.rangeEnd dst.val size.val)
      (copySlice s.call.calldata (Evm.calldatasize s).val size.val) = zeroFill s dst.val size.val := by
  have src : (Evm.calldatasize s).val = s.call.calldata.length := Nat.mod_eq_of_lt short
  rw [src]
  by_cases zero : size.val = 0
  · simp [memoryWritten, zeroFill, copySlice, Evm.rangeEnd, zero, List.rightpad]
  · simp [memoryWritten, zeroFill, copySlice, Evm.rangeEnd, zero, List.rightpad]

section
variable {p : Program} (ext : Sol.Std.program.Extends p)
include ext

/-- `zeroize_memory(ptr, len)` writes `len` zeros at `ptr`. -/
@[solcore_law] theorem zeroizeMemory_law (ptr len : Word) (h : Heap)
    (short : h.evm.call.calldata.length < wordModulus) (fits : ptr.val + len.val ≤ wordModulus) :
    CallOutcome (applyFunction p ZeroizeMemory.instantiation [] [.word ptr, .word len]) h (.ok .unit)
      (zeroFill h.evm ptr.val len.val) := by
  have copy (cells : List Cell) := calldatacopy_op ext ptr (Evm.calldatasize h.evm) len ⟨cells, h.evm⟩ fits
  simp only [written_past_calldata ptr len h.evm short] at copy
  solcore_run ZeroizeMemory

/-- `round_up_to_mul_of_32(v)` is `(v + 31) & ~31`. -/
@[solcore_law] theorem roundUp32_law (v : Word) (h : Heap) :
    CallOutcome (applyFunction p RoundUp32.instantiation [] [.word v]) h
      (.ok (.word ((v.add (Word.ofNatModulo 31)).bitAnd (Word.ofNatModulo 31).bitNot))) h.evm := by
  solcore_run RoundUp32

/-- `allocate_memory(size)` returns the free pointer and moves it up by `size`, or panics with
`0x41` when the end wraps. -/
@[solcore_law] theorem allocateMemory_law (size : Word) (h : Heap) :
    let fits := decide (AddFits (freePtr h.evm) size)
    CallOutcome (applyFunction p AllocateMemory.instantiation [] [.word size]) h
      (allocResult fits (freePtr h.evm)) (allocState fits size h.evm) := by
  dsimp only
  have branch : decide ((freePtr h.evm).add size < freePtr h.evm) = !decide (AddFits (freePtr h.evm) size) := by
    simp only [AddFits, ← Fin.not_lt, decide_not, Bool.not_not]
  by_cases ok : AddFits (freePtr h.evm) size <;>
    solcore_run AllocateMemory [branch, ok, allocResult, allocState, allocationCode]

/-- `allocate_zeroed_memory(size)` allocates as `allocate_memory` and zeroes the bytes. -/
@[solcore_law] theorem allocateZeroed_law (size : Word) (h : Heap)
    (short : h.evm.call.calldata.length < wordModulus) :
    let fits := decide (AddFits (freePtr h.evm) size)
    CallOutcome (applyFunction p AllocateZeroed.instantiation [] [.word size]) h
      (allocResult fits (freePtr h.evm)) (zeroedState fits size h.evm) := by
  dsimp only
  by_cases ok : AddFits (freePtr h.evm) size
  · have room : (freePtr h.evm).val + size.val ≤ wordModulus := by
      have := (addFits_iff _ _).mp ok; omega
    have zero (cells : List Cell) := zeroizeMemory_law ext (freePtr h.evm) size
      ⟨cells, storeAt (grow h.evm 96) 64 ((freePtr h.evm).add size)⟩ short room
    solcore_run AllocateZeroed [ok, allocResult, allocState, zeroedState]
  · solcore_run AllocateZeroed [ok, allocResult, allocState, zeroedState]
end

/-! The layout of a memory array of words. -/

/-- The address of element `i` of the array at `ptr`, as std's index lookup computes it:
`ptr + 32 + i * 32` in word arithmetic. -/
def elementAt (ptr i : Word) : Word := (ptr.add (Word.ofNatModulo 32)).add (i.mul (Word.ofNatModulo 32))

/-- The layout of a memory array `memory(DynArray(t))` whose element type `t` is one word
(`t: Typedef<word>`): memory holds the words `xs` at `ptr` when the length word is at `ptr` and
element `i` is the word at `ptr + 32 + 32 * i`, the whole array below `2^256`. Element `i`'s
value is `t`'s `Typedef.abs` of `xs[i]`; a nested array holds its inner arrays' pointers. As
`HoldsString` for a string, whose bytes follow its length word packed. -/
structure HoldsWords (mem : Nat → Evm.Byte) (ptr : Word) (xs : List Word) : Prop where
  length : Evm.readWord mem ptr.val = Word.ofNatModulo xs.length
  elements : ∀ i (lt : i < xs.length), Evm.readWord mem (ptr.val + 32 + 32 * i) = xs[i]
  fits : ptr.val + 32 * (1 + xs.length) ≤ wordModulus

/-- An index inside the array is below its length word. -/
theorem HoldsWords.inside {mem ptr xs} (holds : HoldsWords mem ptr xs) (i : Nat) (lt : i < xs.length) :
    Word.ofNatModulo i < Evm.readWord mem ptr.val := by
  have := holds.fits
  rw [holds.length]
  show (Word.ofNatModulo i).val < (Word.ofNatModulo xs.length).val
  simp only [Word.ofNatModulo]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  exact lt

/-- An index at or past the length is not below the length word. -/
theorem HoldsWords.outside {mem ptr xs} (holds : HoldsWords mem ptr xs) (i : Word) (ge : xs.length ≤ i.val) :
    ¬ i < Evm.readWord mem ptr.val := by
  have := holds.fits
  rw [holds.length]
  intro lt
  have : i.val < (Word.ofNatModulo xs.length).val := lt
  simp only [Word.ofNatModulo] at this
  rw [Nat.mod_eq_of_lt (by omega)] at this
  omega

/-- The array's size bound in the form the index laws take it. -/
theorem HoldsWords.room {mem ptr xs} (holds : HoldsWords mem ptr xs) :
    ptr.val + 32 * (1 + (Evm.readWord mem ptr.val).val) ≤ wordModulus := by
  have := holds.fits
  rw [holds.length]
  show ptr.val + 32 * (1 + xs.length % wordModulus) ≤ wordModulus
  rw [Nat.mod_eq_of_lt (by omega)]
  exact this

/-- Inside an array of `n` elements that fits, the code's element address is `ptr + 32 + 32 * i`. -/
theorem elementAt_val (ptr i : Word) (n : Nat) (lt : i.val < n) (fits : ptr.val + 32 * (1 + n) ≤ wordModulus) :
    (elementAt ptr i).val = ptr.val + 32 + 32 * i.val := by
  have mul : (i.mul (Word.ofNatModulo 32)).val = 32 * i.val := by
    show (i.val * ((32 : Nat) % wordModulus)) % wordModulus = _
    rw [Nat.mod_eq_of_lt (a := 32) (by decide), Nat.mod_eq_of_lt (by omega)]; omega
  have add : (ptr.add (Word.ofNatModulo 32)).val = ptr.val + 32 := cursor_add_val ptr _ (by
    show ptr.val + (32 : Nat) % wordModulus < wordModulus
    rw [Nat.mod_eq_of_lt (a := 32) (by decide)]; omega)
  show ((ptr.add (Word.ofNatModulo 32)).val + (i.mul (Word.ofNatModulo 32)).val) % wordModulus = _
  rw [mul, add, Nat.mod_eq_of_lt (by omega)]

/-- Element `i` of a held array is the word the index laws read. -/
theorem HoldsWords.read {mem ptr xs} (holds : HoldsWords mem ptr xs) (i : Nat) (lt : i < xs.length) :
    Evm.readWord mem (ptr.val + 32 + 32 * (Word.ofNatModulo i).val) = xs[i] := by
  have := holds.fits
  have small : (Word.ofNatModulo i).val = i := Nat.mod_eq_of_lt (by omega)
  rw [small, holds.elements i lt]

/-- Writing element `i` of a held array holds the array with that element replaced. -/
theorem HoldsWords.write {mem ptr xs} (holds : HoldsWords mem ptr xs) (i : Nat) (lt : i < xs.length) (v : Word) :
    HoldsWords (Evm.writeWord mem (ptr.val + 32 + 32 * i) v) ptr (xs.set i v) := by
  have fits := holds.fits
  refine ⟨?_, ?_, by simpa using fits⟩
  · rw [Evm.readWord_writeWord_disjoint _ _ _ _ (by omega), holds.length, List.length_set]
  · intro j lt'
    rw [List.length_set] at lt'
    by_cases same : j = i
    · subst same; simp
    · rw [Evm.readWord_writeWord_disjoint _ _ _ _ (by omega), holds.elements j lt',
        List.getElem_set_ne (Ne.symm same)]

end Solcore.Prove.StdLaws
