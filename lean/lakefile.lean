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

lean_exe semanticCaseTool where
  root := `Tests.SemanticCaseTool
  exeName := "semantic-case-tool"

lean_exe semanticStorageTool where
  root := `Tests.SemanticStorageTool
  exeName := "semantic-storage-tool"

lean_exe semanticStorageRollbackTool where
  root := `Tests.SemanticStorageRollbackTool
  exeName := "semantic-storage-rollback-tool"

lean_exe semanticCallTool where
  root := `Tests.SemanticCallTool
  exeName := "semantic-call-tool"

lean_exe rustHullCallScenario where
  root := `Tests.RustHullCallScenarioRun
  exeName := "rust-hull-call-scenario"

lean_exe rustHullStorageScenario where
  root := `Tests.RustHullStorageScenarioRun
  exeName := "rust-hull-storage-scenario"

lean_exe rustHullScenario where
  root := `Tests.RustHullScenarioRun
  exeName := "rust-hull-scenario"

lean_exe rustHullContract where
  root := `Tests.RustHullContractRun
  exeName := "rust-hull-contract"

lean_exe semanticKeyedStorageTool where
  root := `Tests.SemanticKeyedStorageTool
  exeName := "semantic-keyed-storage-tool"

lean_exe rustHullKeyedStorageScenario where
  root := `Tests.RustHullKeyedStorageScenarioRun
  exeName := "rust-hull-keyed-storage-scenario"

lean_exe semanticDynamicArrayTool where
  root := `Tests.SemanticDynamicArrayTool
  exeName := "semantic-dynamic-array-tool"

lean_exe semanticMalformedCalldataTool where
  root := `Tests.SemanticMalformedCalldataTool
  exeName := "semantic-malformed-calldata-tool"

lean_exe semanticMalformedNestedArrayTool where
  root := `Tests.SemanticMalformedNestedArrayTool
  exeName := "semantic-malformed-nested-array-tool"

lean_exe semanticMalformedBytesTool where
  root := `Tests.SemanticMalformedBytesTool
  exeName := "semantic-malformed-bytes-tool"

lean_exe semanticMethodsTool where
  root := `Tests.SemanticMethodsTool
  exeName := "semantic-methods-tool"

lean_exe semanticStorageLoopTool where
  root := `Tests.SemanticStorageLoopTool
  exeName := "semantic-storage-loop-tool"

lean_exe semanticKeccakLoopTool where
  root := `Tests.SemanticKeccakLoopTool
  exeName := "semantic-keccak-loop-tool"

lean_exe semanticTupleReturnTool where
  root := `Tests.SemanticTupleReturnTool
  exeName := "semantic-tuple-return-tool"

lean_exe semanticAssemblyStorageLoopTool where
  root := `Tests.SemanticAssemblyStorageLoopTool
  exeName := "semantic-assembly-storage-loop-tool"

lean_exe semanticAssemblyKeccakLoopTool where
  root := `Tests.SemanticAssemblyKeccakLoopTool
  exeName := "semantic-assembly-keccak-loop-tool"

lean_exe semanticBytesReturnTool where
  root := `Tests.SemanticBytesReturnTool
  exeName := "semantic-bytes-return-tool"

lean_exe semanticAdtStorageTool where
  root := `Tests.SemanticAdtStorageTool
  exeName := "semantic-adt-storage-tool"

lean_exe semanticEnumReturnTool where
  root := `Tests.SemanticEnumReturnTool
  exeName := "semantic-enum-return-tool"

lean_exe semanticEnumArgumentTool where
  root := `Tests.SemanticEnumArgumentTool
  exeName := "semantic-enum-argument-tool"

lean_exe semanticEnumArrayTool where
  root := `Tests.SemanticEnumArrayTool
  exeName := "semantic-enum-array-tool"

lean_exe semanticArrayReturnTool where
  root := `Tests.SemanticArrayReturnTool
  exeName := "semantic-array-return-tool"

lean_exe semanticConstructorArgumentTool where
  root := `Tests.SemanticConstructorArgumentTool
  exeName := "semantic-constructor-argument-tool"

lean_exe semanticCallReturnTool where
  root := `Tests.SemanticCallReturnTool
  exeName := "semantic-call-return-tool"

lean_exe rustHullCallReturnScenario where
  root := `Tests.RustHullCallReturnScenarioRun
  exeName := "rust-hull-call-return-scenario"

lean_exe semanticCallSequenceTool where
  root := `Tests.SemanticCallSequenceTool
  exeName := "semantic-call-sequence-tool"

lean_exe semanticCallBranchTool where
  root := `Tests.SemanticCallBranchTool
  exeName := "semantic-call-branch-tool"

lean_exe semanticEventLogTool where
  root := `Tests.SemanticEventLogTool
  exeName := "semantic-log-tool"

lean_exe semanticCallValueTool where
  root := `Tests.SemanticCallValueTool
  exeName := "semantic-call-value-tool"

lean_exe rustHullValueScenario where
  root := `Tests.RustHullValueScenarioRun
  exeName := "rust-hull-value-scenario"

lean_exe semanticBytesTool where
  root := `Tests.SemanticBytesTool
  exeName := "semantic-bytes-tool"

lean_exe semanticForwardTool where
  root := `Tests.SemanticForwardTool
  exeName := "semantic-forward-tool"

lean_exe rustHullForwardScenario where
  root := `Tests.RustHullForwardScenarioRun
  exeName := "rust-hull-forward-scenario"

lean_exe semanticMappingTool where
  root := `Tests.SemanticMappingTool
  exeName := "semantic-mapping-tool"

lean_exe semanticLedgerTool where
  root := `Tests.SemanticLedgerTool
  exeName := "semantic-ledger-tool"

lean_exe rustHullLedgerScenario where
  root := `Tests.RustHullLedgerScenarioRun
  exeName := "rust-hull-ledger-scenario"

lean_exe semanticLongBytesTool where
  root := `Tests.SemanticLongBytesTool
  exeName := "semantic-long-bytes-tool"

lean_exe semanticNestedArrayTool where
  root := `Tests.SemanticNestedArrayTool
  exeName := "semantic-nested-array-tool"

-- Not in prepare-semantic-tools.py's receipt: scripts/semantic-native.py checks its identity itself.
lean_exe semanticNativeTool where
  root := `Tests.SemanticNativeTool
  exeName := "semantic-native-tool"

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
