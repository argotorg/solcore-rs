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

/-- Native checker results retained for the proof publisher. -/
initialize checkedProjects : SimplePersistentEnvExtension (Name × CheckedProgram) (NameMap CheckedProgram) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun state (name, checked) => state.insert name checked
    addImportedFn := fun entries => entries.foldl (fun state rows =>
      rows.foldl (fun state (name, checked) => state.insert name checked) state) {} }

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

/-- A stable loader in proofs/Sol resolves its entry relative to its own file and
all main module identities relative to the project's src/. -/
def loadProject (entry : String) : CommandElabM LoadedProgram := do
  let #[standard] := standardLibraries.getState (← getEnv)
    | throwError "import one full-source standard library (SolcoreSource.Std)"
  let raw ← readProject (← fromLoader "../../src") (← fromLoader entry)
  IO.ofExcept ((load raw standard).mapError reprStr)

/-- A successful check reaches this hook with the actual native CheckedProgram. -/
def registerCheckedProject (name : Name) (checked : CheckedProgram) : CommandElabM Unit := do
  if (checkedProjects.getState (← getEnv)).contains name then
    throwError "a checked source project named {name} is already loaded"
  modifyEnv fun env => checkedProjects.addEntry env (name, checked)

/-- Check std and the project together in the full-source profile and keep the result. -/
elab "solcore_load_project_source " name:ident " from " entry:str : command => do
  let loaded ← loadProject entry.getString
  match FullSourceChecking.checkProgram loaded with
  | .ok checked => registerCheckedProject name.getId checked
  | .error errors => throwError (String.intercalate "\n" (errors.map reprStr))

end Solcore.Frontend.StandardWorkspace
