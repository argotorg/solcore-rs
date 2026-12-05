import Solcore.Prove.Project.Entry

solcore_load Sol.Returning from "fixtures/returning/main.sail.json"
  hash "cab88d93bed3f1b45faa837e0d077b7c723ae2903189e40632b9dc06ebdcadd1"

namespace Solcore.Prove.Project.Test.Returning
open SourceSemantics Dynamic Eval StdLaws.Entry

solcore_prepare_entry Sol.Returning.main.Returning.contract as Token
solcore_prepare Sol.Returning.main.Returning.fallback.definition as Callback

/-- The user body returns source unit; the fallback wrapper then executes STOP. -/
theorem stops {p : Program} (ext : Sol.Returning.program.Extends p) (s : Evm.State)
    (fits : s.call.calldata.length < Core.wordModulus) :
    Halts (invokeBody p (Token.Runtime.body p) [] []) s (.halted .stop) (enter s) := by
  apply Token.routed ext s fits
  have miss : route Token.rows s = none := by simp [route, Token.rows, pick]
  rw [miss]
  have guard := Token.certificate.fallback_guard ext (enter s)
  have payable : Sol.Returning.main.Returning.contract.fallback.any (·.payable) = true := rfl
  rw [if_pos (Or.inl payable)] at guard
  apply guard
  intro cells
  change CallOutcome (applyFunction p Callback.instantiation [] []) _ _ _
  solcore_run Callback

end Solcore.Prove.Project.Test.Returning
