import StdProofs
import Sol.Main

/-! `tests/e2e/msg-context`, the module `msg_context` of `Sol.Main`, proved with std's laws: the
caller, the stored deployer (a dirty stored address reverts) and the call value. -/

namespace Solcore.Prove.E2ETest.MsgContext
open StdLaws SourceSemantics Dynamic Eval
open Core (Word)

solcore_field Sol.Main.msg_context.MsgContext.contract["deployer"] as Deployer, deployerSlot
solcore_prepare Sol.Main.msg_context.MsgContext.contract["sender"] as Sender
solcore_prepare Sol.Main.msg_context.MsgContext.contract["deployer"] as DeployerGet
solcore_prepare Sol.Main.msg_context.MsgContext.contract["value"] as ValueGet

section
variable {p : Program} (ext : Sol.Main.program.Extends p)
include ext

theorem sender_returns (s : Evm.State) :
    Returns p (Sender.body p) [] [] s (addressValue (Evm.caller s)) s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run Sender

theorem deployer_returns (s : Evm.State) (clean : AddressClean (s.storage deployerSlot)) :
    Returns p (DeployerGet.body p) [] [] s (addressValue (s.storage deployerSlot)) s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run DeployerGet [guardedResult, guardedState, AddressClean, clean]

theorem deployer_dirty (s : Evm.State) (dirty : ¬ AddressClean (s.storage deployerSlot)) :
    Reverts p (DeployerGet.body p) [] [] s (errorBytes dirtyAddress) := by
  apply reverts_of_found_fault
  intro h start
  subst s
  solcore_run DeployerGet [guardedResult, guardedState, dirty]

theorem value_returns (s : Evm.State) :
    Returns p (ValueGet.body p) [] [] s (uintValue (Evm.callvalue s)) s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run ValueGet
end
end Solcore.Prove.E2ETest.MsgContext
