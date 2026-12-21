import StdProofs
import Sol.Main

/-! `tests/e2e/abi-sum-roundtrip`, the module `abi_sum_roundtrip` of `Sol.Main` (its contract
`SumRoundtrip`): each method returns its argument, any value of its enum. -/
namespace Solcore.Prove.E2ETest.AbiSumRoundtrip
open StdLaws SourceSemantics Dynamic Eval

solcore_prepare Sol.Main.abi_sum_roundtrip.SumRoundtrip.contract["rtD2"] as RtD2
solcore_prepare Sol.Main.abi_sum_roundtrip.SumRoundtrip.contract["rtD3"] as RtD3
solcore_prepare Sol.Main.abi_sum_roundtrip.SumRoundtrip.contract["rtS3"] as RtS3
solcore_prepare Sol.Main.abi_sum_roundtrip.SumRoundtrip.contract["rtS2"] as RtS2

section
variable {p : Program} (ext : Sol.Main.program.Extends p)
include ext

theorem rtD2_returns (v : Value) (s : Evm.State) : Returns p (RtD2.body p) [] [v] s v s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run RtD2

theorem rtD3_returns (v : Value) (s : Evm.State) : Returns p (RtD3.body p) [] [v] s v s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run RtD3

theorem rtS3_returns (v : Value) (s : Evm.State) : Returns p (RtS3.body p) [] [v] s v s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run RtS3

theorem rtS2_returns (v : Value) (s : Evm.State) : Returns p (RtS2.body p) [] [v] s v s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run RtS2

end

section Entry
open StdLaws.Entry
open Core (Word wordModulus)

solcore_prepare_entry Sol.Main.abi_sum_roundtrip.SumRoundtrip.contract as RtEntry

local notation "main" => Sol.Main.program
local notation "AtRuntime" => EntryRevertsExact main (RtEntry.Runtime.body main) [] []

/-- A selector no row matches, without payment, reverts with the default fallback's selector. -/
theorem fallback_zero (s : Evm.State) (fits : s.call.calldata.length < wordModulus)
    (miss : Misses RtEntry.rows s) (zero : Evm.callvalue s = Word.zero) :
    AtRuntime s [0x49, 0x24, 0xae, 0xf0] :=
  RtEntry.certificate.revertsExact (.refl _) Sol.Main.faultCatalog (RtEntry.default_zero (.refl _) s fits miss zero)

/-- Every method and the default fallback reject payment, for every calldata prefix. -/
theorem nonpayable (s : Evm.State) (fits : s.call.calldata.length < wordModulus)
    (paid : Evm.callvalue s ≠ Word.zero) : AtRuntime s [0xb5, 0x98, 0x8e, 0xa3] := by
  apply RtEntry.certificate.allRevert (.refl _) Sol.Main.faultCatalog fits
    (RtEntry.Fallback.rejects_value (.refl _) (enter s) paid)
  intro row member
  change row ∈ RtEntry.rows at member
  simp only [RtEntry.rows, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact RtEntry.Methods.rtD2.rejects_value (.refl _) (enter s) paid
  · exact RtEntry.Methods.rtD3.rejects_value (.refl _) (enter s) paid
  · exact RtEntry.Methods.rtS3.rejects_value (.refl _) (enter s) paid
  · exact RtEntry.Methods.rtS2.rejects_value (.refl _) (enter s) paid

end Entry

end Solcore.Prove.E2ETest.AbiSumRoundtrip
