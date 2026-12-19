import Lake
open Lake DSL

package DispatchComparison where
  leanOptions := #[⟨`warningAsError, true⟩]

require ProducerComparison from "../ProducerComparison"

lean_lib Fixture

target observer pkg : System.FilePath := do
  let src ← inputFile (pkg.dir / "../ProducerComparison/observe_maps.c") true
  buildLeanO (pkg.buildDir / "ir" / "observe_maps.o") src

@[default_target] lean_exe dispatchComparison where
  root := `Main
  moreLinkObjs := #[observer]
