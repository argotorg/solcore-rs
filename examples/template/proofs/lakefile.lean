import Lake
open Lake DSL

package ExampleProofs where
  leanOptions := #[⟨`warningAsError, true⟩]

/-- Your solcore-lean checkout: `SOLCORE_LEAN` names it (absolute, or relative to this
directory), here and in std's proofs, which `solcore prove` copies to `.solcore/StdProofs`.
Lake keeps the path in `lake-manifest.json`: after changing it, remove that file and run
`lake build -R` once. -/
require «solcore-lean» from run_io do
  match ← IO.getEnv "SOLCORE_LEAN" with
  | some path => return System.FilePath.mk path
  | none => throw <| IO.userError "set SOLCORE_LEAN to your solcore-lean checkout"

/-- std's loader `SolStd.Std` and std's laws: `solcore prove` copies them from the compiler's
std. -/
require StdProofs from ".solcore/StdProofs"

/-- Your proofs: `Main.lean` and every module under `Main/`, imported or not. `solcore prove`
checks every `.lean` file of this directory outside `.lake` and `.solcore`, so each must be a
module of a library here. -/
@[default_target]
lean_lib Main where
  globs := #[.andSubmodules `Main]

/-- The documents the generated loaders read: an input of each of their modules, so that a
changed document rebuilds them. -/
input_dir solcoreDocuments where
  path := ".solcore/Sol"
  filter := .extension "json"

/-- The project's generated loaders, which `solcore prove` writes. -/
@[default_target]
lean_lib Sol where
  srcDir := ".solcore"
  globs := #[.submodules `Sol]
  needs := #[solcoreDocuments]
