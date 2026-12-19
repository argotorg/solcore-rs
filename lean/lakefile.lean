import Lake

open Lake DSL

package «solcore-lean» where
  leanOptions := #[
    ⟨`warningAsError, true⟩
  ]

@[default_target]
lean_lib Solcore where
  globs := `Solcore.*

@[test_driver]
lean_exe solcoreTests where
  root := `Tests.Main
  exeName := "solcore-tests"

target probeStorageKeys pkg : System.FilePath := do
  let src ← inputFile (pkg.dir / "Tests" / "Prove" / "storage_keys.c") true
  buildLeanO (pkg.buildDir / "ir" / "Tests" / "Prove" / "storage_keys.o") src

lean_exe «sail-runtime» where
  root := `Tests.Prove.Evaluator
  moreLinkObjs := #[probeStorageKeys]

-- Link just the checker's transitive native objects into an elaborator plugin.
target sourceChecker pkg : Dynlib := do
  let some mod := pkg.findModule? `Solcore.Frontend.StandardWorkspace.Command
    | error "cannot locate the source workspace elaborator"
  let plugin := pkg.buildDir / "sourceChecker" / s!"{mod.dynlibName}.{sharedLibExt}"
  (← mod.linkInfoExport.fetch).mapM fun info =>
    buildLeanSharedLibSync mod.dynlibName plugin info.objs info.libs info.args (plugin := true)

-- A content-only directory trace misses a rename that preserves sort order.
target standardSources pkg : Array System.FilePath := do
  let choice := (← IO.getEnv "SOLCORE_SOURCE_STD_ROOT").getD "../std"
  let root ← IO.FS.realPath (pkg.dir / choice)
  -- Match StandardWorkspace.readStandard, pruning directories before walking them.
  let entries ← root.walkDir fun dir => do
    let name := dir.fileName.getD ""
    return dir == root || (name != "proofs" && !name.startsWith ".")
  let paths ← entries.filterM fun p => do
    return p.extension == some "sol" && !(← p.isDir)
  let relative := fun p => mkRelPathString (relPathFrom root p)
  let jobs ← (paths.qsort (relative · < relative ·)).mapM (inputFile · false)
  (Job.collectArray jobs).mapM fun files => do
    addPureTrace choice "std source root"
    addPureTrace (files.map relative) "std module paths"
    return files

lean_lib SolcoreSource where
  roots := #[`SolcoreSource.Std]
  needs := #[standardSources]
  plugins := #[sourceChecker]

-- std checked alone. It reads std only through `SolcoreSource.Std`, so a std that `SolcoreSource.Std`
-- reads to the same module file, from either root, is not checked again.
lean_lib SolcoreSourceChecked where
  roots := #[`SolcoreSource.Checked]
  plugins := #[sourceChecker]

-- std published for proofs over `SolcoreSourceChecked`'s checked program, without checking it again.
lean_lib SolcoreSourcePublished where
  roots := #[`SolcoreSource.Published]
  plugins := #[sourceChecker]
