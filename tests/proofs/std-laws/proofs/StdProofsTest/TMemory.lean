import StdProofs
import Sol.Main

/-! std's memory laws over a program that extends std: an allocation's two outcomes and a zeroed
allocation, from the registered laws alone, a memory reader's read, a `slice_` past the end, and
the array layout `HoldsWords` under a write. -/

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
  solcore_result AllocateMemory [allocResult, allocState, ok]

/-- An allocation whose end wraps reverts with `Panic(0x41)`. -/
theorem allocate_reverts (size : Word) (s : Evm.State) (over : ¬ AddFits (freePtr s) size) :
    Reverts p (AllocateMemory.body p) [] [.word size] s (panicBytes allocationCode) := by
  solcore_result AllocateMemory [allocResult, allocState, over]

/-- A zeroed allocation that fits leaves zeros where it allocated. -/
theorem allocateZeroed_returns (size : Word) (s : Evm.State) (ok : AddFits (freePtr s) size)
    (short : s.call.calldata.length < wordModulus) :
    Returns p (AllocateZeroed.body p) [] [.word size] s (.word (freePtr s))
      (zeroFill (storeAt (grow s 96) 64 ((freePtr s).add size)) (freePtr s).val size.val) := by
  solcore_result AllocateZeroed [allocResult, zeroedState, ok]

/-- A memory reader within its end reads the word at its pointer. -/
theorem reader_reads (ptr last : Word) (s : Evm.State) (bound : ptr.val + 32 ≤ last.val) :
    Returns p (MemReaderRead.body p) [] [memoryReader ptr last] s
      (.word (Evm.readWord s.memory ptr.val)) (grow s (ptr.val + 32)) := by
  solcore_result MemReaderRead []

/-- `slice_` of a `memory_ref` past its length reverts with `OutOfBounds()`. -/
theorem slice_reverts (ptr len start : Word) (s : Evm.State) (over : ¬ len ≥ start) :
    Reverts p (MemSliceRef.body p) MemSliceRef.evidence [memoryRef ptr len, .word start] s
      (errorBytes outOfBoundsSelector) := by
  solcore_result MemSliceRef [guardedResult, guardedState, over]
end

/-- After a write of element `i`, the array holds the new word there and keeps its length. -/
theorem write_then_read (mem : Nat → Evm.Byte) (ptr : Word) (xs : List Word)
    (holds : HoldsWords mem ptr xs) (i : Nat) (lt : i < xs.length) (v : Word) :
    Evm.readWord (Evm.writeWord mem (ptr.val + 32 + 32 * i) v) (ptr.val + 32 + 32 * i) = v ∧
      HoldsWords (Evm.writeWord mem (ptr.val + 32 + 32 * i) v) ptr (xs.set i v) :=
  ⟨by simp, holds.write i lt v⟩

end Solcore.Prove.StdProofsTest.TMemory
