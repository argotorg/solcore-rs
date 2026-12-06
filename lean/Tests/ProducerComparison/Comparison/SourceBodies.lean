import Comparison.Survey
import Solcore.Frontend.StandardWorkspace

open Solcore Solcore.Frontend Solcore.Frontend.SourceInference

namespace Comparison

private def evidenceIds : TypedTraitResolution.Evidence → List Resolved.DeclarationId
  | .byAssumption _ => []
  | .byImpl _ id premises =>
    (match id with | .declaration d => [d] | .builtin _ => []) ++ premises.flatMap evidenceIds

private def dependencies (f : CheckedFunction) : List Resolved.DeclarationId :=
  let calls := f.typedBody.nodes.filterMap fun
    | .expression {form := .reference _ (.declaration i), ..} => some i.declaration
    | _ => none
  calls ++ f.solvedRequirements.flatMap fun row => match row.evidence with
    | .implementation e => evidenceIds e
    | .assumption _ => []

/-- Check the project and the std bodies reached through its calls and dictionaries.
Return the diagnostic if a reached body fails inference. -/
def checkSourceBodies (raw : Workspace.RawWorkspace) (std : List Workspace.RawSourceFile) :
    Except String CheckedProgram := do
  let standard ← (StandardWorkspace.prepareStandard std).mapError reprStr
  let loaded ← (StandardWorkspace.load raw standard).mapError reprStr
  let env := (loaded.withSourceProfile .fullSource).environment
  let errors := programImportErrors env loaded.workspace.entry.toModuleId
  unless errors.isEmpty do throw (reprStr errors)
  -- The survey retains formable std headers. Every project header must pass
  -- the ordinary checker, including its coherence checks.
  let sigs ← match buildProgramSignatures env with
    | .ok sigs => pure sigs
    | .error diagnostics => do
      let own := diagnostics.filter fun error =>
        ((collector% Solcore.Frontend.programSignatureErrorDeclaration) error).moduleId.library != .standard
      unless own.isEmpty do throw (reprStr own)
      pure (surveySignatures env)
  let mut result : CheckedProgram := ⟨env, sigs, [], []⟩
  let mut pending := env.declarations.filterMap fun d =>
    if d.id.moduleId.library != .standard then some d.id else none
  let mut seen := []
  -- Every nonempty round checks at least one previously unseen declaration.
  for _ in [:env.declarations.length + 1] do
    if pending.isEmpty then return result
    seen := pending ++ seen
    let mut next := []
    for id in pending do
      if let some f := sigs.functions.find? (·.id == id) then
        let body ← (checkFullSourceFunctionBody env sigs f).mapError fun e => f.name ++ ": " ++ reprStr e
        next := dependencies body ++ next
        result := {result with functions := body :: result.functions}
      if let some impl := sigs.implementations.find? (·.id == id) then
        for m in impl.methods do
          let f := match sigs.trait? m.traitMethod.trait with
            | some t => impl.functionSignatureOfMethodWithTrait t m
            | none => impl.functionSignatureOfMethod m
          let body ← (checkFullSourceFunctionBody env sigs f).mapError fun e =>
            f.name ++ ": " ++ reprStr e
          next := dependencies body ++ next
          result := {result with methods := ⟨m.id, body, sigs.resolutionRules⟩ :: result.methods}
    pending := next.eraseDups.filter fun id => !seen.contains id
  throw "source dependency closure exceeded the declaration catalog"

end Comparison
