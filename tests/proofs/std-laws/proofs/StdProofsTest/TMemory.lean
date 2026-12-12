import StdProofs
import Sol.Main

/-! std's memory laws over a program that extends std: an allocation's two outcomes, a zeroed
allocation, an array's element and length read through the layout `HoldsWords`, a new nested array's
elements, a member access's base, a memory reader's read, a `slice_` past the end, and `HoldsWords`
under a write. -/

namespace Solcore.Prove.StdProofsTest.TMemory
open StdLaws SourceSemantics Dynamic Eval
open Core (Word wordModulus)
open UnitABI (grow storeAt)

section
variable {p : Program} (ext : Sol.Main.program.Extends p)
include ext

/-- An allocation that fits returns the free pointer and moves it up by the size. -/
theorem allocate_returns (size : Word) (s : Evm.State) (ok : AddFits (freePtr s) size) :
    Returns p (AllocateMemory.body p) [] [.word size] s (.word (freePtr s))
      (storeAt (grow s 96) 64 ((freePtr s).add size)) := by
  solcore_project AllocateMemory [allocResult, allocState, ok]

/-- An allocation whose end wraps reverts with `Panic(0x41)`. -/
theorem allocate_reverts (size : Word) (s : Evm.State) (over : ¬ AddFits (freePtr s) size) :
    Reverts p (AllocateMemory.body p) [] [.word size] s (panicBytes allocationCode) := by
  solcore_project AllocateMemory [allocResult, allocState, over]

/-- A zeroed allocation that fits leaves zeros where it allocated. -/
theorem allocateZeroed_returns (size : Word) (s : Evm.State) (ok : AddFits (freePtr s) size)
    (short : s.call.calldata.length < wordModulus) :
    Returns p (AllocateZeroed.body p) [] [.word size] s (.word (freePtr s))
      (zeroFill (storeAt (grow s 96) 64 ((freePtr s).add size)) (freePtr s).val size.val) := by
  solcore_project AllocateZeroed [allocResult, zeroedState, ok]

/-- Element `i` of an array of `uint256` that holds `xs` reads as `xs[i]`. -/
theorem get_holds (ptr : Word) (xs : List Word) (s : Evm.State) (holds : HoldsWords s.memory ptr xs)
    (i : Nat) (lt : i < xs.length) :
    Returns p (MemGetUint.body p) MemGetUint.evidence [memArray uintTy ptr, uintValue (Word.ofNatModulo i)] s
      (uintValue xs[i])
      (grow (grow s (ptr.val + 32)) (ptr.val + 32 + 32 * (Word.ofNatModulo i).val + 32)) := by
  have fits := holds.room
  have inside := holds.inside i lt
  rw [← holds.read i lt]
  solcore_project MemGetUint [indexResult, indexState, inside]

/-- An index at or past the length reverts with `Panic(0x32)`. -/
theorem get_reverts (ptr : Word) (xs : List Word) (s : Evm.State) (holds : HoldsWords s.memory ptr xs)
    (i : Word) (ge : xs.length ≤ i.val) :
    Reverts p (MemGetUint.body p) MemGetUint.evidence [memArray uintTy ptr, uintValue i] s (panicBytes boundsCode) := by
  have fits := holds.room
  have out := holds.outside i ge
  solcore_project MemGetUint [indexResult, indexState, out]

/-- The length of an array that holds `xs` is `xs.length`. -/
theorem length_holds (ptr : Word) (xs : List Word) (s : Evm.State) (holds : HoldsWords s.memory ptr xs) :
    Returns p (MemLengthUint.body p) [] [memArray uintTy ptr] s (uintValue (Word.ofNatModulo xs.length))
      (grow s (ptr.val + 32)) := by
  have room : ptr.val + 32 ≤ wordModulus := by have := holds.fits; omega
  rw [← holds.length]
  solcore_project MemLengthUint []

/-- `newNestedArray(n)` that allocates returns the new array, whose `n` elements all hold `0x60`. -/
theorem nested_holds (n : Word) (h : Heap) (calldata : h.evm.call.calldata.length < wordModulus)
    (short : n < arrayLimit) (ok : AddFits (freePtr h.evm) (arraySize n)) :
    let s := nestedFill (freePtr h.evm) n.val Word.zero (newArrayState true true n h.evm)
    CallOutcome (applyFunction p MemNestedArrayUint.instantiation [] [uintValue n]) h
        (.ok (memArray (TypeSystem.Ty.application
          (TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Std.std.memory.id))
          (TypeSystem.Ty.application
            (TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Std.std.DynArray.id))
            uintTy)) (freePtr h.evm))) s ∧
      HoldsWords s.memory (freePtr h.evm) (List.replicate n.val (Word.ofNatModulo 0x60)) := by
  have std : Sol.Std.program.Extends p := by solcore_extension
  have law := memNestedArrayUint_law std n h calldata
  simp only [short, ok, decide_true, Bool.and_self, if_true, arrayResult] at law
  have size := arraySize_val n short
  have fits := (addFits_iff _ _).mp ok
  refine ⟨law, nestedFill_all _ _ _ ?_ (by omega)⟩
  simp [newArrayState, storeAt]

/-- `memberAccessBase` returns the proxy's base. -/
theorem memberBase_returns (y z : Value) (s : Evm.State) :
    Returns p (MemMemberBaseUint.body p) [] [memberProxy uintTy uintTy uintTy uintTy y z] s y s := by
  solcore_project MemMemberBaseUint []

/-- A memory reader within its end reads the word at its pointer. -/
theorem reader_reads (ptr last : Word) (s : Evm.State) (bound : ptr.val + 32 ≤ last.val) :
    Returns p (MemReaderRead.body p) [] [memoryReader ptr last] s
      (.word (Evm.readWord s.memory ptr.val)) (grow s (ptr.val + 32)) := by
  solcore_project MemReaderRead []

/-- `slice_` of a `memory_ref` past its length reverts with `OutOfBounds()`. -/
theorem slice_reverts (ptr len start : Word) (s : Evm.State) (over : ¬ len ≥ start) :
    Reverts p (MemSliceRef.body p) MemSliceRef.evidence [memoryRef ptr len, .word start] s
      (errorBytes outOfBoundsSelector) := by
  solcore_project MemSliceRef [guardedResult, guardedState, over]
end

/-- After a write of element `i`, the array holds the new word there and keeps its length. -/
theorem write_then_read (mem : Nat → Evm.Byte) (ptr : Word) (xs : List Word)
    (holds : HoldsWords mem ptr xs) (i : Nat) (lt : i < xs.length) (v : Word) :
    Evm.readWord (Evm.writeWord mem (ptr.val + 32 + 32 * i) v) (ptr.val + 32 + 32 * i) = v ∧
      HoldsWords (Evm.writeWord mem (ptr.val + 32 + 32 * i) v) ptr (xs.set i v) :=
  ⟨by simp, holds.write i lt v⟩

end Solcore.Prove.StdProofsTest.TMemory
