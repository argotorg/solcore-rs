import Lake
open Lake DSL

package ProducerComparison where
  buildDir := match get_config? producer with
    | some "native" => ".lake/native"
    | some "sail" => ".lake/sail"
    | _ => ".lake/build"
  leanOptions := #[⟨`warningAsError, true⟩]

require «solcore-lean» from "../.."

lean_lib Comparison

target observeMaps pkg : System.FilePath := do
  let src ← inputFile (pkg.dir / "observe_maps.c") true
  buildLeanO (pkg.buildDir / "ir" / "observe_maps.o") src

@[default_target] lean_exe compareNative where
  root := `Native
  moreLinkObjs := #[observeMaps]

@[default_target] lean_exe compareSail where
  root := `Sail
  moreLinkObjs := #[observeMaps]
