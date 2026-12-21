import StdProofs
import Sol.Main

/-! `tests/e2e/unchecked-scope`, the module `unchecked_scope` of `Sol.Main`, proved with std's
laws: an operator written in an `unchecked` block wraps, and one after the block or in a called
function stays checked and reverts with `Panic(0x11)`; an unchecked division by zero still reverts
with `Panic(0x12)`. The module's `checkedSum` is prepared and named among the facts, so it runs
inline. `lambdaBody` is not here: its `apply` calls the closure through the prelude's `invoke` at
`function (uint256) returns (uint256)`, which has no law in std's proofs. -/

namespace Solcore.Prove.E2ETest.UncheckedScope
open StdLaws SourceSemantics Dynamic Eval
open Core (Word)

solcore_prepare Sol.Main.unchecked_scope.UncheckedScope.contract["outside"] as Outside
solcore_prepare Sol.Main.unchecked_scope.UncheckedScope.contract["inside"] as Inside
solcore_prepare Sol.Main.unchecked_scope.UncheckedScope.contract["compoundInside"] as CompoundInside
solcore_prepare Sol.Main.unchecked_scope.UncheckedScope.contract["afterBlock"] as AfterBlock
solcore_prepare Sol.Main.unchecked_scope.UncheckedScope.contract["calledFunction"] as CalledFunction
solcore_prepare Sol.Main.unchecked_scope.UncheckedScope.contract["divisionByZero"] as DivisionByZero
solcore_prepare Sol.Main.unchecked_scope.checkedSum.definition as CheckedSum

section
variable {p : Program} (ext : Sol.Main.program.Extends p)
include ext

theorem outside_returns (a b : Word) (s : Evm.State) (ok : AddFits a b) :
    Returns p (Outside.body p) [] [uintValue a, uintValue b] s (uintValue (a.add b)) s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run Outside [StdLaws.checkedResult, checkedState, ok]

theorem outside_reverts (a b : Word) (s : Evm.State) (over : ¬ AddFits a b) :
    Reverts p (Outside.body p) [] [uintValue a, uintValue b] s (panicBytes arithmeticCode) := by
  apply reverts_of_found_fault
  intro h start
  subst s
  solcore_run Outside [StdLaws.checkedResult, checkedState, over]

theorem inside_returns (a b : Word) (s : Evm.State) :
    Returns p (Inside.body p) [] [uintValue a, uintValue b] s (uintValue (a.add b)) s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run Inside

theorem compoundInside_returns (a b : Word) (s : Evm.State) :
    Returns p (CompoundInside.body p) [] [uintValue a, uintValue b] s (uintValue (a.sub b)) s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run CompoundInside

theorem afterBlock_returns (a b : Word) (s : Evm.State) (first : AddFits (a.add b) a)
    (second : AddFits ((a.add b).add a) b) :
    Returns p (AfterBlock.body p) [] [uintValue a, uintValue b] s (uintValue (((a.add b).add a).add b)) s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run AfterBlock [uint_constructed, StdLaws.checkedResult, checkedState, first, second]

theorem afterBlock_reverts (a b : Word) (s : Evm.State) (over : ¬ AddFits (a.add b) a) :
    Reverts p (AfterBlock.body p) [] [uintValue a, uintValue b] s (panicBytes arithmeticCode) := by
  apply reverts_of_found_fault
  intro h start
  subst s
  solcore_run AfterBlock [uint_constructed, StdLaws.checkedResult, checkedState, over]

theorem calledFunction_returns (a b : Word) (s : Evm.State) (ok : AddFits a b) :
    Returns p (CalledFunction.body p) [] [uintValue a, uintValue b] s (uintValue (a.add b)) s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run CalledFunction [CheckedSum, StdLaws.checkedResult, checkedState, ok]

theorem calledFunction_reverts (a b : Word) (s : Evm.State) (over : ¬ AddFits a b) :
    Reverts p (CalledFunction.body p) [] [uintValue a, uintValue b] s (panicBytes arithmeticCode) := by
  apply reverts_of_found_fault
  intro h start
  subst s
  solcore_run CalledFunction [CheckedSum, StdLaws.checkedResult, checkedState, over]

theorem divisionByZero_returns (a b : Word) (s : Evm.State) (nonzero : b ≠ Word.zero) :
    Returns p (DivisionByZero.body p) [] [uintValue a, uintValue b] s (uintValue (a.udiv b)) s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run DivisionByZero [divCheckedResult, divCheckedState, nonzero]

theorem divisionByZero_reverts (a : Word) (s : Evm.State) :
    Reverts p (DivisionByZero.body p) [] [uintValue a, uintValue Word.zero] s (panicBytes divisionCode) := by
  apply reverts_of_found_fault
  intro h start
  subst s
  solcore_run DivisionByZero [divCheckedResult, divCheckedState]
end
end Solcore.Prove.E2ETest.UncheckedScope
