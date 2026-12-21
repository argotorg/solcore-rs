import Lake
open Lake DSL

package StdProofs where
  leanOptions := #[⟨`warningAsError, true⟩]
  -- A proof that keeps computing can exhaust memory. Limit each Lean process in MiB.
  weakLeanArgs := #["-M", "8192"]

/-- `solcore prove` supplies the absolute path of `lean/` beside std so copied
projects and std's proofs use the same library. The relative path works in this tree. -/
require «solcore-lean» from run_io do
  return System.FilePath.mk ((← IO.getEnv "SOLCORE_LEAN").getD "../../lean")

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
