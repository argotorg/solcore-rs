import StdProofs
import Sol.Main

/-! `tests/e2e/checked-arith`, the module `checked_arith` of `Sol.Main`, proved with std's laws: each
`uint256` and `uint8` method returns the checked result, or reverts with `Panic(0x11)` when it does
not fit (`AddFits`, `SubFits`, `MulFits`, `U8Fits`) and with `Panic(0x12)` on a zero divisor. Each
theorem is one `solcore_run` over the method's body, whose operator calls run on the registered
laws of `Add`, `Sub`, `Mul`, `Div` and `Mod` at the width. The `int256` and `int8` methods are not
here: their operators' impls in `std.signed` have no laws yet. -/

namespace Solcore.Prove.E2ETest.CheckedArith
open StdLaws SourceSemantics Dynamic Eval
open Core (Word)

solcore_prepare Sol.Main.checked_arith.CheckedArith.contract["addU256"] as AddU256
solcore_prepare Sol.Main.checked_arith.CheckedArith.contract["subU256"] as SubU256
solcore_prepare Sol.Main.checked_arith.CheckedArith.contract["mulU256"] as MulU256
solcore_prepare Sol.Main.checked_arith.CheckedArith.contract["divU256"] as DivU256
solcore_prepare Sol.Main.checked_arith.CheckedArith.contract["modU256"] as ModU256
solcore_prepare Sol.Main.checked_arith.CheckedArith.contract["addU8"] as AddU8
solcore_prepare Sol.Main.checked_arith.CheckedArith.contract["subU8"] as SubU8
solcore_prepare Sol.Main.checked_arith.CheckedArith.contract["mulU8"] as MulU8
solcore_prepare Sol.Main.checked_arith.CheckedArith.contract["divU8"] as DivU8
solcore_prepare Sol.Main.checked_arith.CheckedArith.contract["modU8"] as ModU8

section
variable {p : Program} (ext : Sol.Main.program.Extends p)
include ext

theorem addU256_returns (a b : Word) (s : Evm.State) (ok : AddFits a b) :
    Returns p (AddU256.body p) [] [uintValue a, uintValue b] s (uintValue (a.add b)) s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run AddU256 [StdLaws.checkedResult, checkedState, ok]

theorem addU256_reverts (a b : Word) (s : Evm.State) (over : ¬ AddFits a b) :
    Reverts p (AddU256.body p) [] [uintValue a, uintValue b] s (panicBytes arithmeticCode) := by
  apply reverts_of_found_fault
  intro h start
  subst s
  solcore_run AddU256 [StdLaws.checkedResult, checkedState, over]

theorem subU256_returns (a b : Word) (s : Evm.State) (ok : SubFits a b) :
    Returns p (SubU256.body p) [] [uintValue a, uintValue b] s (uintValue (a.sub b)) s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run SubU256 [StdLaws.checkedResult, checkedState, ok]

theorem subU256_reverts (a b : Word) (s : Evm.State) (over : ¬ SubFits a b) :
    Reverts p (SubU256.body p) [] [uintValue a, uintValue b] s (panicBytes arithmeticCode) := by
  apply reverts_of_found_fault
  intro h start
  subst s
  solcore_run SubU256 [StdLaws.checkedResult, checkedState, over]

theorem mulU256_returns (a b : Word) (s : Evm.State) (ok : MulFits a b Word.maximum) :
    Returns p (MulU256.body p) [] [uintValue a, uintValue b] s (uintValue (a.mul b)) s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run MulU256 [StdLaws.checkedResult, checkedState, ok]

theorem mulU256_reverts (a b : Word) (s : Evm.State) (over : ¬ MulFits a b Word.maximum) :
    Reverts p (MulU256.body p) [] [uintValue a, uintValue b] s (panicBytes arithmeticCode) := by
  apply reverts_of_found_fault
  intro h start
  subst s
  solcore_run MulU256 [StdLaws.checkedResult, checkedState, over]

theorem divU256_returns (a b : Word) (s : Evm.State) (nonzero : b ≠ Word.zero) :
    Returns p (DivU256.body p) [] [uintValue a, uintValue b] s (uintValue (a.udiv b)) s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run DivU256 [divCheckedResult, divCheckedState, nonzero]

theorem divU256_reverts (a : Word) (s : Evm.State) :
    Reverts p (DivU256.body p) [] [uintValue a, uintValue Word.zero] s (panicBytes divisionCode) := by
  apply reverts_of_found_fault
  intro h start
  subst s
  solcore_run DivU256 [divCheckedResult, divCheckedState]

theorem modU256_returns (a b : Word) (s : Evm.State) (nonzero : b ≠ Word.zero) :
    Returns p (ModU256.body p) [] [uintValue a, uintValue b] s (uintValue (a.umod b)) s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run ModU256 [divCheckedResult, divCheckedState, nonzero]

theorem modU256_reverts (a : Word) (s : Evm.State) :
    Reverts p (ModU256.body p) [] [uintValue a, uintValue Word.zero] s (panicBytes divisionCode) := by
  apply reverts_of_found_fault
  intro h start
  subst s
  solcore_run ModU256 [divCheckedResult, divCheckedState]

theorem addU8_returns (a b : Word) (s : Evm.State) (ok : U8Fits a b) :
    Returns p (AddU8.body p) [] [u8Value a, u8Value b] s (u8Value (a.add b)) s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run AddU8 [StdLaws.checkedResult, checkedState, ok]

theorem addU8_reverts (a b : Word) (s : Evm.State) (over : ¬ U8Fits a b) :
    Reverts p (AddU8.body p) [] [u8Value a, u8Value b] s (panicBytes arithmeticCode) := by
  apply reverts_of_found_fault
  intro h start
  subst s
  solcore_run AddU8 [StdLaws.checkedResult, checkedState, over]

theorem subU8_returns (a b : Word) (s : Evm.State) (ok : SubFits a b) :
    Returns p (SubU8.body p) [] [u8Value a, u8Value b] s (u8Value (a.sub b)) s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run SubU8 [StdLaws.checkedResult, checkedState, ok]

theorem subU8_reverts (a b : Word) (s : Evm.State) (over : ¬ SubFits a b) :
    Reverts p (SubU8.body p) [] [u8Value a, u8Value b] s (panicBytes arithmeticCode) := by
  apply reverts_of_found_fault
  intro h start
  subst s
  solcore_run SubU8 [StdLaws.checkedResult, checkedState, over]

theorem mulU8_returns (a b : Word) (s : Evm.State) (ok : MulFits a b u8Max) :
    Returns p (MulU8.body p) [] [u8Value a, u8Value b] s (u8Value (a.mul b)) s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run MulU8 [StdLaws.checkedResult, checkedState, ok]

theorem mulU8_reverts (a b : Word) (s : Evm.State) (over : ¬ MulFits a b u8Max) :
    Reverts p (MulU8.body p) [] [u8Value a, u8Value b] s (panicBytes arithmeticCode) := by
  apply reverts_of_found_fault
  intro h start
  subst s
  solcore_run MulU8 [StdLaws.checkedResult, checkedState, over]

theorem divU8_returns (a b : Word) (s : Evm.State) (nonzero : b ≠ Word.zero) :
    Returns p (DivU8.body p) [] [u8Value a, u8Value b] s (u8Value (a.udiv b)) s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run DivU8 [divCheckedResult, divCheckedState, nonzero]

theorem divU8_reverts (a : Word) (s : Evm.State) :
    Reverts p (DivU8.body p) [] [u8Value a, u8Value Word.zero] s (panicBytes divisionCode) := by
  apply reverts_of_found_fault
  intro h start
  subst s
  solcore_run DivU8 [divCheckedResult, divCheckedState]

theorem modU8_returns (a b : Word) (s : Evm.State) (nonzero : b ≠ Word.zero) :
    Returns p (ModU8.body p) [] [u8Value a, u8Value b] s (u8Value (a.umod b)) s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run ModU8 [divCheckedResult, divCheckedState, nonzero]

theorem modU8_reverts (a : Word) (s : Evm.State) :
    Reverts p (ModU8.body p) [] [u8Value a, u8Value Word.zero] s (panicBytes divisionCode) := by
  apply reverts_of_found_fault
  intro h start
  subst s
  solcore_run ModU8 [divCheckedResult, divCheckedState]

end
end Solcore.Prove.E2ETest.CheckedArith
