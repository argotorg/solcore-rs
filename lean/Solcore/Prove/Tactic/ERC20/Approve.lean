import Solcore.Prove.Tactic.ERC20.Assembly
import Solcore.Prove.Tactic.ERC20.Fields
import Solcore.Prove.Tactic.ERC20.Mapping

namespace Solcore.Prove.Tactic.ERC20
open SourceSemantics Dynamic Eval
open Core (Word)

variable {p : SourceSemantics.Program} (ext : Sol.Main.program.Extends p) (ops : ApproveAssembly p)
include ext ops

@[solcore_law] theorem approve_law (spender amount : Word) (h : Heap) :
    CallOutcome (applyFunction p Approve.instantiation [] [addressValue spender, uintValue amount]) h
      (.ok (.bool true)) (afterApprove h.evm (Evm.caller h.evm) spender amount) := by
  have std := Sol.Main.extends.trans ext
  obtain ⟨caller, add, mem, hash, store⟩ := ops
  solcore_run Approve [afterApprove, allowanceSlot]

theorem AssumingAssembly.approve_returns (caller spender amount : Word) (s : Evm.State) (calledBy : Evm.caller s = caller) :
    Returns p (Approve.body p) [] [addressValue spender, uintValue amount] s (.bool true)
      (Evm.sstore (allowanceSlot caller spender) amount
        (hashMemory (mapSlot (Word.ofNatModulo 5) caller) spender (hashMemory (Word.ofNatModulo 5) caller s))) := by
  subst caller
  solcore_result Approve [afterApprove] <;> rfl

omit ops

-- Earlier callers can still pass their own assembly laws explicitly.
export AssumingAssembly (approve_returns)

/-- Approving an amount replaces exactly one allowance. Both hash computations are visible
in this frame's scratch memory. The outside caller is the EVM caller of the entering state. -/
theorem approve_returns (caller spender amount : Word) (s : Evm.State) (calledBy : Evm.caller s = caller) :
    Returns p (Approve.body p) [] [addressValue spender, uintValue amount] s (.bool true)
      (Evm.sstore (allowanceSlot caller spender) amount
        (hashMemory (mapSlot (Word.ofNatModulo 5) caller) spender (hashMemory (Word.ofNatModulo 5) caller s))) :=
  AssumingAssembly.approve_returns ext (AssemblyLaws.of_extends ext).toApproveAssembly
    caller spender amount s calledBy

end Solcore.Prove.Tactic.ERC20
