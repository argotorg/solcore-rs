import Solcore.Prove.Project.Entry
import Solcore.Prove.Project.Entry.Observation
import Solcore.Prove.Tactic.Test.SecondContract

solcore_certify Sol.Ownable

namespace Solcore.Prove.Project.Test.Ownable
open StdLaws StdLaws.Entry

solcore_prepare_entry Sol.Ownable.main.Ownable.contract as Token

local notation "main" => Sol.Ownable.program
local notation "AtRuntime" => EntryRevertsExact main (Token.Runtime.body main) [] []

theorem fallback_zero (s : Evm.State) (fits : s.call.calldata.length < Core.wordModulus)
    (miss : Misses Token.rows s) (zero : Evm.callvalue s = Core.Word.zero) :
    AtRuntime s [0x49, 0x24, 0xae, 0xf0] :=
  Token.certificate.revertsExact (.refl _) Sol.Ownable.faultCatalog (Token.default_zero (.refl _) s fits miss zero)

/-- Both methods and the default fallback reject payment, for every calldata prefix. -/
theorem nonpayable (s : Evm.State) (fits : s.call.calldata.length < Core.wordModulus)
    (paid : Evm.callvalue s ≠ Core.Word.zero) : AtRuntime s [0xb5, 0x98, 0x8e, 0xa3] := by
  apply Token.certificate.allRevert (.refl _) Sol.Ownable.faultCatalog fits (Token.Fallback.rejects_value (.refl _) (enter s) paid)
  intro row member
  change row ∈ Token.rows at member
  simp only [Token.rows, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact Token.Methods.getOwner.rejects_value (.refl _) (enter s) paid
  · exact Token.Methods.changeOwner.rejects_value (.refl _) (enter s) paid

end Solcore.Prove.Project.Test.Ownable
