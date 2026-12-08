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
  path := ".solcore/Sol"
  filter := .extension "json"

/-- std's generated loader `Sol.Std`; `solcore prove` writes it, here and in a project's copy
of this directory (`.solcore/StdProofs`). The project's own library `Sol` holds the project's
loaders, and Lake gives a module to the first library whose globs match it, so this library
globs `Sol.Std` alone. -/
@[default_target]
lean_lib Sol where
  srcDir := ".solcore"
  globs := #[.one `Sol.Std]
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
