import Lake
open Lake DSL

package ContractMembers where
  leanOptions := #[⟨`warningAsError, true⟩]

require ProducerComparison from "../ProducerComparison"

target observeMaps pkg : System.FilePath := do
  let input ← inputFile (pkg.dir / "../ProducerComparison/observe_maps.c") true
  buildLeanO (pkg.buildDir / "ir" / "observe_maps.o") input

@[default_target] lean_exe memberCheck where
  root := `MemberCheck
  moreLinkObjs := #[observeMaps]

@[default_target] lean_exe memberSail where
  root := `SailCheck
  moreLinkObjs := #[observeMaps]
