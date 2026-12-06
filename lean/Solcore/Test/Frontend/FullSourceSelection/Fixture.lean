import Solcore.Frontend.FullSource.Selection
import Solcore.Frontend.SourceTypeIdentity

/-! Exercise the opt-in selection boundary on self-contained source fixtures. -/
namespace Solcore.Test.FullSourceSelection
open Solcore Frontend

private def check (raw : Workspace.RawWorkspace) (base : Option CheckedProgram) :
    Except String CheckedProgram := do
  let loaded ← (loadProgram raw).mapError reprStr
  let env := (loaded.withSourceProfile .fullSource).environment
  let imports := programImportErrors env loaded.workspace.entry.toModuleId
  unless imports.isEmpty do throw (reprStr imports)
  let s ← (buildSourceProfileSignatures env).mapError reprStr
  let _ ← (validateProgramSignatureFormation s).mapError reprStr
  let errors := FullSourceEvidence.superclassErrors env s
  unless errors.isEmpty do throw (reprStr errors)
  if let some previous := base then
    unless previous.signatures.resolutionRules.isPrefixOf s.resolutionRules do
      throw "the new rule catalog does not extend the checked prefix"
  let functions ← s.functions.mapM fun f => do
    if let some old := base.bind (fun prev => prev.functions.find? (·.declaration == f.id)) then return old
    (SourceInference.checkFullSourceFunctionBody env s f).mapError reprStr
  let methods ← (implementationMethodCheckTargets s).mapM fun t => do
    if let some old := base.bind (fun prev => prev.methods.find? (·.id == t.method.id)) then return old
    (FullSourceEvidence.checkMethodBody env s t).mapError reprStr
  let ambiguous := ambiguousGivenErrors s functions methods
  unless ambiguous.isEmpty do throw (reprStr ambiguous)
  return ⟨env, s, functions, methods⟩

/-- The optional dependency is checked in a separate workspace before its new
client is added. Its original typed methods and pinned headers are reused. -/
def fixture (raw : Workspace.RawWorkspace) (dependency : Option String := none) :
    Except String CheckedProgram := do
  let base ← dependency.mapM fun dep => do
    let some file := raw.mainSources.find? (·.path == dep) | throw s!"missing fixture prefix {dep}"
    check {raw with entry := dep, mainSources := [file]} none
  check raw base

end Solcore.Test.FullSourceSelection
