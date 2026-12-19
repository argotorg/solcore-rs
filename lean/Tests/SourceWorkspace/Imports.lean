import SolcoreSource.Std

open Lean Elab Command Solcore Solcore.Frontend StandardWorkspace

-- Exercise the import checker on every std module, including isolated modules.
run_cmd do
  let #[standard] := standardLibraries.getState (← getEnv) | throwError "missing std"
  let loaded ← loadProject "../../src/main.sol"
  let env := loaded.environment
  let paths := standard.files.map (·.source.path)
  let sources := standard.sources.map (·.path)
  let expected := (standardModulePaths.filterMap StandardReach.standardPath?).map fun parts =>
    "/".intercalate parts ++ ".sol"
  unless sources == expected.mergeSort && paths == sources ++ [builtinSumPath ++ ".solc"] &&
      standard.files.all (·.source.origin == .standard) do
    throwError "wrong std source identities"
  let ids := standard.files.filterMap (workspaceModuleOfSyntaxSource? ·.source)
  unless ids.length == paths.length && ids.all (fun id => standard.interfaces.entries.any (·.1 == id)) do
    throwError "missing std module interface"
  for (_, iface) in standard.interfaces.entries do
    unless iface.standard.isEmpty do throwError "an export still uses a placeholder std interface"
  let mainImports ← IO.ofExcept ((buildProgramImports env loaded.workspace.entry.toModuleId).mapError reprStr)
  unless mainImports.types.any (fun t => t.localName == "uint256" &&
      t.declaration.id.moduleId.library == .standard && t.declaration.id.moduleId.path.render == "std") do
    throwError "the glob import did not resolve std.uint256"
  for m in env.modules do
    let imports ← IO.ofExcept ((buildProgramImports env m.id).mapError reprStr)
    let mustImport := match m.id.path.render with
      | "dispatch" => ["callvalue", "calldatasize"]
      | "StorageGeneric" => ["sload", "sstore"]
      | _ => []
    for name in mustImport do
      unless imports.values.any (fun v => v.localName == name &&
          v.declaration.id.moduleId.library == .standard && v.declaration.id.moduleId.path.render == "opcodes") do
        throwError "missing std.opcodes.{name} in {m.id.path.render}"
