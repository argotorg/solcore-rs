import Lake
open Lake DSL

package VaultProofs where
  leanOptions := #[⟨`warningAsError, true⟩]

/-- solcore-lean is the sibling checkout of this solcore-rs checkout, unless `SOLCORE_LEAN`
names it (absolute, or relative to this directory). Lake reads the variable when it
configures the package and keeps the path in `lake-manifest.json`: after changing it,
remove that file and run `lake build -R` once. -/
require «solcore-lean» from run_io do
  return System.FilePath.mk ((← IO.getEnv "SOLCORE_LEAN").getD "../../../../solcore-lean")

/-- std's loader `SolStd.Std` and std's laws: `solcore prove` copies them from the compiler's
std. -/
require StdProofs from ".solcore/StdProofs"

/-- The proofs about the contract. -/
@[default_target]
lean_lib Vault where
  globs := #[.andSubmodules `Vault]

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
