import Solcore.Prove.Tactic.ERC20.Approve
import Solcore.Prove.Tactic.ERC20.Assembly

namespace Solcore.Prove.Tactic.Test.ERC20
open Solcore.Prove.Tactic.ERC20
open SourceSemantics Dynamic
open Core (Word)

/-- Project the prototype's allowance observation from the exact state at the loaded program. -/
example (ops : AssemblyLaws Sol.Main.program) (spender amount : Word) (h : Heap) :
    ∃ after, BodyInvokes Sol.Main.program (Approve.body Sol.Main.program) [] h
      [addressValue spender, uintValue amount] (.bool true) after ∧
      Evm.sload (allowanceSlot (Evm.caller h.evm) spender) after.evm = amount := by
  obtain ⟨after, ran, final, _⟩ :=
    approve_returns (Program.Extends.refl _) ops.toApproveAssembly _ spender amount h.evm rfl h rfl
  exact ⟨after, ran, by simp [final]⟩

#print axioms approve_law
#print axioms approve_returns
#print axioms Reverts.noSuccess

end Solcore.Prove.Tactic.Test.ERC20
