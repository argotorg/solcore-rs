import Lake
open Lake DSL

package «playground-derived» where
  leanOptions := #[⟨`warningAsError, true⟩]

/-- `solcore prove` supplies the absolute package path for this project and its
dependencies. The relative default is for this directory in the source tree.
After moving the package, remove the stale Lake manifest and rerun `solcore prove`. -/
require «solcore-lean» from run_io do
  return System.FilePath.mk ((← IO.getEnv "SOLCORE_LEAN").getD "../../../../lean")

/-- std's loader `SolStd.Std` and std's laws: `solcore prove` copies them from the compiler's
std. -/
require StdProofs from ".solcore/StdProofs"

/-- The documents the generated loaders read, so that a changed document rebuilds them. -/
input_dir solcoreDocuments where
  path := ".solcore/Sol"
  filter := .extension "json"

/-- The project's generated loader `Sol.Main`, from `src/main.sol`. -/
@[default_target]
lean_lib Sol where
  srcDir := ".solcore"
  globs := #[.submodules `Sol]
  needs := #[solcoreDocuments]

/-- The method theorems of workshop-solution's token and of LightSwitch, over the modules `Token`
and `LightSwitch` of `src/main.sol`. -/
@[default_target]
lean_lib DerivedTest where
  globs := #[.submodules `DerivedTest]
