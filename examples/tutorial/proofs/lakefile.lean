import Lake
open Lake DSL

package VaultProofs where
  leanOptions := #[⟨`warningAsError, true⟩]

/-- `solcore prove` supplies the absolute package path for this project and its
dependencies. The relative default is for this directory in the source tree.
After moving the package, remove the stale Lake manifest and rerun `solcore prove`. -/
require «solcore-lean» from run_io do
  return System.FilePath.mk ((← IO.getEnv "SOLCORE_LEAN").getD "../../../lean")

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
