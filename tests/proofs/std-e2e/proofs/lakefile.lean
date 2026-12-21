import Lake
open Lake DSL

package «std-e2e» where
  leanOptions := #[⟨`warningAsError, true⟩]
  -- A proof that keeps computing can exhaust memory. Limit each Lean process in MiB.
  -- E2ETest/AbiTupleWire.lean has reached 6214 MiB: more room than the template's 8192.
  weakLeanArgs := #["-M", "12288"]

/-- `solcore prove` supplies the absolute path of `lean/` beside std so copied
projects and std's proofs use the same library. The relative path works in this tree. -/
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

/-- The method theorems of the tests/e2e contracts copied into `src/`, one module each. -/
@[default_target]
lean_lib E2ETest where
  globs := #[.submodules `E2ETest]
