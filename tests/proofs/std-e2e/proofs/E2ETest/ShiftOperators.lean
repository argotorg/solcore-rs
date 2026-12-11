import StdProofs
import Sol.Main

/-! `tests/e2e/shift-operators`, the module `shift_operators` of `Sol.Main`, proved with std's laws:
the shifts by a `word` or `uint256` amount (lane Q's `solcore_shifts_by` laws), the `uint8` amount's
dirty-word revert, `+`'s overflow before a shift, and the comparisons. The methods that shift by a
`uint256` integer literal (`literalAmount`, `compound`, `neverReverts`, `precedence`'s returning
case) are not here: the evaluator refuses an integer literal at `uint256` ("literal outside a
builtin integer type"). `narrowAmount`'s clean case needs `Shr<uint256,$0>` at a `uint8` amount,
which has no law yet. -/
namespace Solcore.Prove.E2ETest.ShiftOperators
open StdLaws SourceSemantics Dynamic Eval
open Core (Word)

solcore_prepare Sol.Main.shift_operators.ShiftOperators.contract["literalAmount"] as LiteralAmount
solcore_prepare Sol.Main.shift_operators.ShiftOperators.contract["narrowAmount"] as NarrowAmount
solcore_prepare Sol.Main.shift_operators.ShiftOperators.contract["wordShift"] as WordShift
solcore_prepare Sol.Main.shift_operators.ShiftOperators.contract["compound"] as Compound
solcore_prepare Sol.Main.shift_operators.ShiftOperators.contract["neverReverts"] as NeverReverts
solcore_prepare Sol.Main.shift_operators.ShiftOperators.contract["insideUnchecked"] as InsideUnchecked
solcore_prepare Sol.Main.shift_operators.ShiftOperators.contract["precedence"] as Precedence
solcore_prepare Sol.Main.shift_operators.ShiftOperators.contract["comparisons"] as Comparisons

section
variable {p : Program} (ext : Sol.Main.program.Extends p)
include ext

theorem narrowAmount_dirty (x n : Word) (s : Evm.State) (dirty : ¬ U8Clean n) :
    Reverts p (NarrowAmount.body p) [] [uintValue x, uintValue n] s (errorBytes dirtyInteger) := by
  apply reverts_of_found_fault
  intro h start
  subst s
  solcore_run NarrowAmount [guardedResult, guardedState, dirty]

theorem wordShift_returns (x n : Word) (s : Evm.State) :
    Returns p (WordShift.body p) [] [uintValue x, uintValue n] s (uintValue (x.shiftLeft n)) s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run WordShift [uint_constructed]

theorem insideUnchecked_returns (x n : Word) (s : Evm.State) :
    Returns p (InsideUnchecked.body p) [] [uintValue x, uintValue n] s (uintValue (x.shiftLeft n)) s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run InsideUnchecked

theorem precedence_reverts (a b : Word) (s : Evm.State) (over : ¬ AddFits a b) :
    Reverts p (Precedence.body p) [] [uintValue a, uintValue b] s (panicBytes arithmeticCode) := by
  apply reverts_of_found_fault
  intro h start
  subst s
  solcore_run Precedence [StdLaws.checkedResult, checkedState, over]

theorem comparisons_returns (a b : Word) (s : Evm.State) :
    Returns p (Comparisons.body p) [] [uintValue a, uintValue b] s (.bool (decide (a > b))) s := by
  apply returns_of_outcome
  intro h start
  subst s
  by_cases gt : b < a
  · have ge : b ≤ a := Fin.le_of_lt gt
    solcore_run Comparisons [gt, ge]
  · solcore_run Comparisons [gt]
end
end Solcore.Prove.E2ETest.ShiftOperators
