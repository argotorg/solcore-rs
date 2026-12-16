import Lean
import Solcore.Frontend.FullSourceChecking
import Solcore.Frontend.StandardWorkspace

/-! Elaboration boundary for projects with a native source tree. -/

namespace Solcore.Frontend.StandardWorkspace

open Lean Elab Command System

initialize standardLibraries : SimplePersistentEnvExtension Standard (Array Standard) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun entries => entries.foldl (· ++ ·) #[] }

/-- std checked on its own: the program every project check extends. -/
initialize checkedStandards : SimplePersistentEnvExtension CheckedProgram (Array CheckedProgram) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun entries => entries.foldl (· ++ ·) #[] }

/-- Each checked project's part after std, by name. `checkedProject?` reads the whole program. -/
initialize checkedProjects :
    SimplePersistentEnvExtension (Name × FullSourceChecking.CheckedPart)
      (NameMap FullSourceChecking.CheckedPart) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun state (name, checked) => state.insert name checked
    addImportedFn := fun entries => entries.foldl (fun state rows =>
      rows.foldl (fun state (name, checked) => state.insert name checked) state) {} }

/-- The full-source std of the environment, if exactly one is imported: its parsed files and the
bytes they were parsed from (`Standard.sources`). -/
def importedStandard? (env : Environment) : Option Standard :=
  match standardLibraries.getState env with
  | #[std] => some std
  | _ => none

/-- The checked std of the environment, if exactly one is imported. -/
def checkedStandard? (env : Environment) : Option CheckedProgram :=
  match checkedStandards.getState env with
  | #[std] => some std
  | _ => none

/-- A checked project's whole program: the checked std, then the project's part. This is what the
native checker produced for the project. -/
def checkedProject? (env : Environment) (name : Name) : Option CheckedProgram := do
  let part ← (checkedProjects.getState env).find? name
  return part.extend (← checkedStandard? env)

private def fromLoader (path : FilePath) : CommandElabM FilePath := do
  let file := FilePath.mk (← getFileName)
  return file.parent.getD "." / path

/-- Read an explicitly located std against the same pin as the shipped module. -/
elab "solcore_source_std" : command => do
  unless (standardLibraries.getState (← getEnv)).isEmpty do
    throwError "a full-source std is already imported"
  let choice := (← IO.getEnv "SOLCORE_SOURCE_STD_ROOT").getD "SolcoreSource/std"
  let root := (← fromLoader "..") / choice
  let sources ← readStandard root
  let standard ← IO.ofExcept ((prepareStandard sources).mapError reprStr)
  modifyEnv fun env => standardLibraries.addEntry env standard

/-- Check the imported std on its own, entered at its root module, and keep the result. -/
elab "solcore_check_source_std" : command => do
  unless (checkedStandards.getState (← getEnv)).isEmpty do
    throwError "a checked full-source std is already imported"
  let #[standard] := standardLibraries.getState (← getEnv)
    | throwError "import one full-source standard library (SolcoreSource.Std)"
  let (environment, root) ← IO.ofExcept (standard.environment.mapError IO.userError)
  match FullSourceChecking.checkEnvironment environment root with
  | .ok checked => modifyEnv fun env => checkedStandards.addEntry env checked
  | .error errors => throwError (String.intercalate "\n" (errors.map reprStr))

/-- A stable loader in proofs/Sol resolves its entry relative to its own file and
all main module identities relative to the project's src/. -/
def loadProject (entry : String) : CommandElabM LoadedProgram := do
  let #[standard] := standardLibraries.getState (← getEnv)
    | throwError "import one full-source standard library (SolcoreSource.Std)"
  let raw ← readProject (← fromLoader "../../src") (← fromLoader entry)
  IO.ofExcept ((load raw standard).mapError reprStr)

/-- A successful check reaches this hook with the project's part of the native CheckedProgram. -/
def registerCheckedProject (name : Name) (part : FullSourceChecking.CheckedPart) :
    CommandElabM Unit := do
  if (checkedProjects.getState (← getEnv)).contains name then
    throwError "a checked source project named {name} is already loaded"
  modifyEnv fun env => checkedProjects.addEntry env (name, part)

/-- Check the project after the imported checked std in the full-source profile and keep the
project's part. std's bodies are not checked again. -/
elab "solcore_load_project_source " name:ident " from " entry:str : command => do
  let some std := checkedStandard? (← getEnv)
    | throwError "import one checked full-source std (SolcoreSource.Checked)"
  let raw ← readProject (← fromLoader "../../src") (← fromLoader entry.getString)
  let (workspace, project) ← IO.ofExcept ((loadOwn raw).mapError reprStr)
  match FullSourceChecking.checkProject std project workspace.entry.toModuleId with
  | .ok part => registerCheckedProject name.getId { part with sources := raw.mainSources }
  | .error errors => throwError (FullSourceChecking.report raw.mainSources errors)

end Solcore.Frontend.StandardWorkspace
