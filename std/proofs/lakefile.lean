import Lake
open Lake DSL

package StdProofs where
  leanOptions := #[⟨`warningAsError, true⟩]

/-- solcore-lean is the sibling checkout of this solcore-rs checkout, unless `SOLCORE_LEAN`
names it (absolute, or relative to this directory). Lake reads the variable when it
configures the package and keeps the path in `lake-manifest.json`: after changing it,
remove that file and run `lake build -R` once. -/
require «solcore-lean» from run_io do
  return System.FilePath.mk ((← IO.getEnv "SOLCORE_LEAN").getD "../../../solcore-lean")

@[default_target]
lean_lib StdProofs where
  globs := #[.andSubmodules `StdProofs]

/-- The documents the generated loader reads: an input of each of its modules, so that a
changed document rebuilds them. -/
input_dir solcoreDocuments where
  path := ".solcore/SolStd"
  filter := .extension "json"

/-- std's generated loader `SolStd.Std`, which loads std as the namespace `Sol.Std`;
`solcore prove` writes it, here and in a project's copy of this directory
(`.solcore/StdProofs`). A project's loaders are under the root `Sol`. Lean finds a module root
in the first `LEAN_PATH` entry that has it, so a root shared by the project and the copy would
hide one of them from `lake env lean`: std's loader has the root `SolStd` to itself. -/
@[default_target]
lean_lib SolStd where
  srcDir := ".solcore"
  globs := #[.one `SolStd.Std]
  needs := #[solcoreDocuments]

/-- The contract documents the entry tests load: an input of each test module, so that a
regenerated document rebuilds them. -/
input_dir stdProofsTestFixtures where
  path := "StdProofsTest/fixtures"
  filter := .extension "json"

/-- The entry commands' tests, over three contracts compiled at this std
(`StdProofsTest/fixtures/regenerate.sh`). A default target, so `solcore prove` checks it. -/
@[default_target]
lean_lib StdProofsTest where
  globs := #[.submodules `StdProofsTest]
  needs := #[stdProofsTestFixtures]
