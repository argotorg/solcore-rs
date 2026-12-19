import StdProofs
import Sol.Main

/-! `tests/e2e/nonpayable-ctor`, the module `nonpayable_ctor` of `Sol.Main`, proved with std's laws: `balance` returns the contract's own balance. The constructor's refusal of a payment is the deployment entry's, not a method body's. -/
namespace Solcore.Prove.E2ETest.NonpayableCtor
open StdLaws SourceSemantics Dynamic Eval
open Core (Word)

solcore_prepare Sol.Main.nonpayable_ctor.NonPayableCtor.contract["balance"] as Balance

section
variable {p : Program} (ext : Sol.Main.program.Extends p)
include ext

theorem balance_returns (s : Evm.State) :
    Returns p (Balance.body p) [] [] s (uintValue (Evm.selfbalance s)) s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_opcode Balance fuel 0 [Evm.selfbalance, uint_constructed]

end
end Solcore.Prove.E2ETest.NonpayableCtor
