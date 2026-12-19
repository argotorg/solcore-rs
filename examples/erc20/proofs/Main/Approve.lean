import Main.State
import Main.Calls

open Solcore Solcore.Prove

namespace MiniERC20
open StdLaws SourceSemantics Dynamic Eval
open Core (Word)

solcore_prepare Sol.Main.main.MiniERC20.contract["approve"] as Approve

variable {p : SourceSemantics.Program} (ext : Sol.Main.program.Extends p)
include ext

/-- Approving an amount replaces exactly one allowance. Both hash computations are visible
in this frame's scratch memory. The outside caller is the EVM caller of the entering state. -/
theorem approve_returns (caller spender amount : Word) (s : Evm.State) (calledBy : Evm.caller s = caller) :
    Returns p (Approve.body p) [] [addressValue spender, uintValue amount] s (.bool true)
      (Evm.sstore (allowanceSlot caller spender) amount
        (hashMemory (mapSlot (Word.ofNatModulo 5) caller) spender (hashMemory (Word.ofNatModulo 5) caller s))) := by
  subst caller
  change Returns p (Approve.body p) [] _ _ _ (afterApprove s (Evm.caller s) spender amount)
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run Approve [afterApprove, allowanceSlot]

end MiniERC20
