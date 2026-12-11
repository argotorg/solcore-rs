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
end Solcore.Prove.E2ETest.AbiSumRoundtrip
