import StdProofs
import Sol.Main

/-! `tests/e2e/abi-boundaries`, the module `abi_boundaries` of `Sol.Main` (its contract
`AbiBoundaries`): the identity methods over `uint256`, `address` and `bytes32`, and the checked
`uint256` addition, its return and its revert. -/
namespace Solcore.Prove.E2ETest.AbiBoundaries
open StdLaws SourceSemantics Dynamic Eval
open Core (Word)

solcore_prepare Sol.Main.abi_boundaries.AbiBoundaries.contract["echoUint"] as EchoUint
solcore_prepare Sol.Main.abi_boundaries.AbiBoundaries.contract["checkedAdd"] as CheckedAdd
solcore_prepare Sol.Main.abi_boundaries.AbiBoundaries.contract["echoAddress"] as EchoAddress
solcore_prepare Sol.Main.abi_boundaries.AbiBoundaries.contract["echoBytes32"] as EchoBytes32

section
variable {p : Program} (ext : Sol.Main.program.Extends p)
include ext

theorem echoUint_returns (w : Word) (s : Evm.State) :
    Returns p (EchoUint.body p) [] [uintValue w] s (uintValue w) s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run EchoUint

theorem checkedAdd_returns (x y : Word) (s : Evm.State) (ok : AddFits x y) :
    Returns p (CheckedAdd.body p) [] [uintValue x, uintValue y] s (uintValue (x.add y)) s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run CheckedAdd [StdLaws.checkedResult, checkedState, ok]

theorem checkedAdd_reverts (x y : Word) (s : Evm.State) (over : ¬ AddFits x y) :
    Reverts p (CheckedAdd.body p) [] [uintValue x, uintValue y] s (panicBytes arithmeticCode) := by
  apply reverts_of_found_fault
  intro h start
  subst s
  solcore_run CheckedAdd [StdLaws.checkedResult, checkedState, over]

theorem echoAddress_returns (w : Word) (s : Evm.State) :
    Returns p (EchoAddress.body p) [] [addressValue w] s (addressValue w) s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run EchoAddress

theorem echoBytes32_returns (w : Word) (s : Evm.State) :
    Returns p (EchoBytes32.body p) [] [bytes32Value w] s (bytes32Value w) s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run EchoBytes32

end
end Solcore.Prove.E2ETest.AbiBoundaries
