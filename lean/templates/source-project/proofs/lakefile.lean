import Lake
open Lake DSL

package ExampleSourceProofs where
  -- A proof that keeps computing can exhaust memory. Limit each Lean process in MiB.
  weakLeanArgs := #["-M", "8192"]

require «solcore-lean» from "../../.."

target projectSources pkg : Array System.FilePath := do
  let root := pkg.dir / "../src"
  (← inputDir root false (·.extension == some "sol")).mapM fun files => do
    addPureTrace (files.map fun p => mkRelPathString (relPathFrom root p)) "project module paths"
    return files

input_file projectManifest where
  path := "../solcore.toml"

lean_lib StdLoader where
  roots := #[`Sol.Std]

lean_lib Sol where
  roots := #[`Sol.Main]
  needs := #[projectSources, projectManifest]
  plugins := #[`@«solcore-lean»/sourceChecker]

-- Also re-elaborate proofs for a byte-only edit that preserves the checked program.
@[default_target] lean_lib Main where
  needs := #[projectSources, projectManifest]
