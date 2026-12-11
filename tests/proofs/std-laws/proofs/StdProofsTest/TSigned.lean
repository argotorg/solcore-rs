import StdProofs
import Sol.Main

/-! Lane N2's laws in use: the signed opcodes, std's checked signed arithmetic and
`std.unchecked`. -/

namespace Solcore.Prove.StdProofsTest.TSigned
open StdLaws SourceSemantics Dynamic Eval
open Core (Word)

/-- The word of `-128`, the least `int8`. -/
private def m128 : Word := Word.ofNatModulo (2 ^ 256 - 128)

section
variable {p : Program} (ext : Sol.Std.program.Extends p)
include ext

-- `slt(-1, 0)` is 1: the maximum word holds -1.
example (h : Heap) :
    CallOutcome (applyFunction p SltOp.instantiation [] [.word Word.maximum, .word Word.zero]) h
      (.ok (.word (Word.ofNatModulo 1))) h.evm := by
  have run := slt_op ext Word.maximum Word.zero h
  have lt : signedInt Word.maximum < signedInt Word.zero := by decide
  simpa [lt, flagWord] using run

-- `sAddChecked(100, 27, -128, 127)` is 127, and `sAddChecked(100, 28, -128, 127)` reverts.
example (h : Heap) :
    CallOutcome (applyFunction p SAddChecked.instantiation []
      [.word (Word.ofNatModulo 100), .word (Word.ofNatModulo 27), .word m128, .word (Word.ofNatModulo 127)]) h
      (.ok (.word (Word.ofNatModulo 127))) h.evm := by
  have run := sAddChecked_law ext (Word.ofNatModulo 100) (Word.ofNatModulo 27) m128 (Word.ofNatModulo 127) h
  have fits : SAddFits (Word.ofNatModulo 100) (Word.ofNatModulo 27) m128 (Word.ofNatModulo 127) := by decide
  have sum : (Word.ofNatModulo 100).add (Word.ofNatModulo 27) = Word.ofNatModulo 127 := by decide
  simpa [StdLaws.checkedResult, checkedState, fits, sum] using run

example (h : Heap) :
    CallOutcome (applyFunction p SAddChecked.instantiation []
      [.word (Word.ofNatModulo 100), .word (Word.ofNatModulo 28), .word m128, .word (Word.ofNatModulo 127)]) h
      (.error (.fault (.halted (.revert (panicBytes arithmeticCode))))) (panicState arithmeticCode h.evm) := by
  have run := sAddChecked_law ext (Word.ofNatModulo 100) (Word.ofNatModulo 28) m128 (Word.ofNatModulo 127) h
  have over : ¬ SAddFits (Word.ofNatModulo 100) (Word.ofNatModulo 28) m128 (Word.ofNatModulo 127) := by decide
  simpa [StdLaws.checkedResult, checkedState, over] using run

-- `sSubChecked(-128, 1, -128, 127)` reverts: -129 is below the bound.
example (h : Heap) :
    CallOutcome (applyFunction p SSubChecked.instantiation []
      [.word m128, .word (Word.ofNatModulo 1), .word m128, .word (Word.ofNatModulo 127)]) h
      (.error (.fault (.halted (.revert (panicBytes arithmeticCode))))) (panicState arithmeticCode h.evm) := by
  have run := sSubChecked_law ext m128 (Word.ofNatModulo 1) m128 (Word.ofNatModulo 127) h
  have under : ¬ SSubFits m128 (Word.ofNatModulo 1) m128 (Word.ofNatModulo 127) := by decide
  simpa [StdLaws.checkedResult, checkedState, under] using run

-- `sDivChecked(-128, -1, -128)` reverts with `Panic(0x11)`.
example (h : Heap) :
    CallOutcome (applyFunction p SDivChecked.instantiation [] [.word m128, .word Word.maximum, .word m128]) h
      (.error (.fault (.halted (.revert (panicBytes arithmeticCode))))) (panicState arithmeticCode h.evm) := by
  have run := sDivChecked_law ext m128 Word.maximum m128 h
  have nonzero : Word.maximum ≠ Word.zero := by decide
  have over : ¬ SDivFits m128 Word.maximum m128 := fun fits => fits ⟨rfl, rfl⟩
  simpa [sdivResult, sdivState, StdLaws.checkedResult, checkedState, nonzero, over] using run

-- Unchecked `word` addition wraps: the maximum word plus 1 is 0.
example (h : Heap) :
    CallOutcome (invokeBody p (UncheckedAddWord.body p) [] [.word Word.maximum, .word (Word.ofNatModulo 1)]) h
      (.ok (.word Word.zero)) h.evm := by
  have run := uncheckedAddWord_law ext Word.maximum (Word.ofNatModulo 1) h
  rwa [show Word.maximum.add (Word.ofNatModulo 1) = Word.zero by decide] at run

-- Unchecked `int256` division by zero still reverts with `Panic(0x12)`.
example (a : Word) (h : Heap) :
    CallOutcome (invokeBody p (UncheckedDivInt256.body p) [] [int256Value a, int256Value Word.zero]) h
      (.error (.fault (.halted (.revert (panicBytes divisionCode))))) (panicState divisionCode h.evm) := by
  have run := uncheckedDivInt256_law ext a Word.zero h
  simpa [divCheckedResult, divCheckedState] using run
end

end Solcore.Prove.StdProofsTest.TSigned
