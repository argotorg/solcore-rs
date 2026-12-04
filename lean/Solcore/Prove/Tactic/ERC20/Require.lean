import Solcore.Prove.Tactic.ERC20.Assembly

namespace Solcore.Prove.Tactic.ERC20
open StdLaws SourceSemantics Dynamic Eval
open Core (Word)

solcore_prepare Sol.Main.main.myrequire.definition as Require

variable {p : SourceSemantics.Program} (ext : Sol.Main.program.Extends p)
include ext

@[solcore_law] theorem require_true (msg : Word) (h : Heap) :
    CallOutcome (applyFunction p Require.instantiation [] [.bool true, .word msg]) h (.ok .unit) h.evm := by
  solcore_run Require

@[solcore_law] theorem require_false (rev : MessageRevertLaw p) (msg : Word) (h : Heap) :
    CallOutcome (applyFunction p Require.instantiation [] [.bool false, .word msg]) h
      (.error (.fault (.halted (.revert (Evm.wordBytes msg))))) (messageState msg h.evm) := by
  solcore_run Require

theorem myrequire_reverts (rev : MessageRevertLaw p) (msg : Word) (s : Evm.State) :
    Reverts p (Require.body p) [] [.bool false, .word msg] s (Evm.wordBytes msg) := by
  solcore_result Require

end Solcore.Prove.Tactic.ERC20
