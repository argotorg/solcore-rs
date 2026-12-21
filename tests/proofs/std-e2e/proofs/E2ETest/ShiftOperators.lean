import StdProofs
import Sol.Main

/-! `tests/e2e/shift-operators`, the module `shift_operators` of `Sol.Main`, proved with std's laws:
the shifts by a `word`, `uint256` or `uint8` amount (`solcore_shifts_by`'s laws), the `uint8`
amount's dirty-word revert, `+`'s overflow before a shift, and the comparisons. A `uint256` integer
literal (`literalAmount`, `compound`, `neverReverts`, `precedence`) is the constant its
`fromInteger` gives, so those runs read it as a word. -/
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

theorem literalAmount_returns (x : Word) (s : Evm.State) :
    Returns p (LiteralAmount.body p) [] [uintValue x] s (uintValue (x.shiftLeft (Word.ofNatModulo 3))) s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run LiteralAmount [uint_constructed]

theorem narrowAmount_returns (x n : Word) (s : Evm.State) (clean : U8Clean n) :
    Returns p (NarrowAmount.body p) [] [uintValue x, uintValue n] s (uintValue (x.shiftRight n)) s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run NarrowAmount [guardedResult, guardedState, U8Clean, clean]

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

theorem compound_returns (x n : Word) (s : Evm.State) :
    Returns p (Compound.body p) [] [uintValue x, uintValue n] s
      (uintValue ((x.shiftLeft n).shiftRight (Word.ofNatModulo 1))) s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run Compound [uint_constructed]

theorem neverReverts_returns (x : Word) (s : Evm.State) :
    Returns p (NeverReverts.body p) [] [uintValue x] s (uintValue (x.shiftLeft (Word.ofNatModulo 255))) s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run NeverReverts [uint_constructed]

theorem insideUnchecked_returns (x n : Word) (s : Evm.State) :
    Returns p (InsideUnchecked.body p) [] [uintValue x, uintValue n] s (uintValue (x.shiftLeft n)) s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run InsideUnchecked

theorem precedence_returns (a b : Word) (s : Evm.State) (fits : AddFits a b) :
    Returns p (Precedence.body p) [] [uintValue a, uintValue b] s
      (uintValue (((a.add b).shiftLeft (Word.ofNatModulo 2)).bitAnd (Word.ofNatModulo 255))) s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run Precedence [StdLaws.checkedResult, checkedState, fits, uint_constructed]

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
