import Lake
open Lake DSL

package outcomes where
  leanOptions := #[⟨`warningAsError, true⟩]
  -- A proof that keeps computing can exhaust memory. Limit each Lean process in MiB.
  weakLeanArgs := #["-M", "8192"]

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

/-- The outcomes `solcore_outcomes` finds for the tutorial's Vault, with the tutorial's results
proved from them (one under the contract's premise), the slot facts `solcore_apart` gives for
the ERC20 example, the outcomes of two contracts that index other mappings, those of a
method whose string message needs a premise on free memory, with its entry theorems, and those of
a constructor with an argument and a check. -/
@[default_target]
lean_lib OutcomesTest where
  globs := #[.submodules `OutcomesTest]
