import StdProofs
import Sol.Main

/-! A payable fallback that returns source unit stops: the module `returning` of `Sol.Main`
(moved from solcore-lean's `Project/Test/Returning.lean`; unchanged). -/

namespace Solcore.Prove.StdProofsTest.Returning
open SourceSemantics Dynamic Eval StdLaws.Entry

solcore_prepare_entry Sol.Main.returning.Returning.contract as Token
solcore_prepare Sol.Main.returning.Returning.fallback.definition as Callback

/-- The user body returns source unit; the fallback wrapper then executes STOP. -/
theorem stops {p : Program} (ext : Sol.Main.program.Extends p) (s : Evm.State)
    (fits : s.call.calldata.length < Core.wordModulus) :
    Halts (invokeBody p (Token.Runtime.body p) [] []) s (.halted .stop) (enter s) := by
  apply Token.routed ext s fits
  have miss : route Token.rows s = none := by simp [route, Token.rows, pick]
  rw [miss]
  have guard := Token.certificate.fallback_guard ext (enter s)
  have payable : Sol.Main.returning.Returning.contract.fallback.any (·.payable) = true := rfl
  rw [if_pos (Or.inl payable)] at guard
  apply guard
  intro cells
  change CallOutcome (applyFunction p Callback.instantiation [] []) _ _ _
  solcore_run Callback

end Solcore.Prove.StdProofsTest.Returning
