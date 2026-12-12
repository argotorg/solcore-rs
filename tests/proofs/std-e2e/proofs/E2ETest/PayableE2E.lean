import StdProofs
import Sol.Main

/-! `tests/e2e/payable`, the module `payable_e2e` of `Sol.Main` (`payable` is a keyword, so the copy's module name has a suffix), proved with std's laws: `deposit` returns the call value, `balance` the contract's own balance, and the fallback's body returns when the call carries value and reverts with the bytes of "fallback-was-called-no-value" when it does not. Whether a method or the fallback accepts a payment is the dispatcher's, not a method body's. -/
namespace Solcore.Prove.E2ETest.PayableE2E
open StdLaws SourceSemantics Dynamic Eval
open Core (Word)

solcore_prepare Sol.Main.payable_e2e.PayableTest.contract["deposit"] as Deposit
solcore_prepare Sol.Main.payable_e2e.PayableTest.contract["balance"] as Balance
solcore_prepare Sol.Main.payable_e2e.PayableTest.contract["fallback"] as Fallback

/-- The bytes of "fallback-was-called-no-value". -/
def noValueMessage : Evm.Bytes := [102, 97, 108, 108, 98, 97, 99, 107, 45, 119, 97, 115, 45, 99, 97, 108, 108, 101, 100, 45, 110, 111, 45, 118, 97, 108, 117, 101]

section
variable {p : Program} (ext : Sol.Main.program.Extends p)
include ext

theorem deposit_returns (s : Evm.State) :
    Returns p (Deposit.body p) [] [] s (uintValue (Evm.callvalue s)) s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_opcode Deposit fuel 0 [Evm.callvalue, uint_constructed]

theorem balance_returns (s : Evm.State) :
    Returns p (Balance.body p) [] [] s (uintValue (Evm.selfbalance s)) s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_opcode Balance fuel 0 [Evm.selfbalance, uint_constructed]

theorem fallback_returns (s : Evm.State) (paid : Evm.callvalue s ≠ Word.zero) :
    Returns p (Fallback.body p) [] [] s .unit s := by
  apply returns_of_outcome
  intro h start
  subst s
  have paid' : h.evm.call.callvalue ≠ Word.zero := paid
  solcore_opcode Fallback fuel 0 [Evm.callvalue, paid']

theorem fallback_reverts (s : Evm.State) (unpaid : Evm.callvalue s = Word.zero) :
    Reverts p (Fallback.body p) [] [] s noValueMessage := by
  apply reverts_of_found_fault
  intro h start
  subst s
  have unpaid' : h.evm.call.callvalue = Word.zero := unpaid
  solcore_opcode Fallback fuel 0 [Evm.callvalue, unpaid', noValueMessage]

end
end Solcore.Prove.E2ETest.PayableE2E
