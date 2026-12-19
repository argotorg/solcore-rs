import Lean
import Solcore.Frontend.FullSource.Selection
import Solcore.Frontend.StandardWorkspace
import Solcore.Frontend.SourceTypeIdentity

/-! Survey formable std declarations independently of the strict load's first header error.
With `--ordinary`, use the ordinary body entry for comparison with the earlier survey. -/
open Solcore Frontend Lean

def main (args : List String) : IO Unit := do
  let file := System.FilePath.mk (by_elab return Lean.mkStrLit (← Lean.getFileName))
  let files ← StandardWorkspace.readStandard (file.parent.getD "." / "../../../std")
  let std ← IO.ofExcept <| (StandardWorkspace.prepareStandard files).mapError reprStr
  let raw := Workspace.RawWorkspace.mk "client.sol" [⟨"client.sol", "pragma solcore; import * from std;"⟩] []
  let loaded ← IO.ofExcept <| (StandardWorkspace.load raw std).mapError reprStr
  let env := (loaded.withSourceProfile .fullSource).environment
  for e in programImportErrors env loaded.workspace.entry.toModuleId do
    IO.println (json% {imports: $(reprStr e)}).compress
  let (s, errors) := fullSourceSignatureReport env
  for e in errors do IO.println (json% {header: $(reprStr e)}).compress
  for e in FullSourceEvidence.superclassErrors env s do IO.println (json% {superclass: $(reprStr e)}).compress
  if args.contains "--headers" then return
  let bodies := s.functions ++ s.implementations.flatMap fun i => i.methods.map fun m =>
    match s.trait? m.traitMethod.trait with
    | some tr => i.functionSignatureOfMethodWithTrait tr m
    | none => i.functionSignatureOfMethod m
  let check := if args.contains "--ordinary" then SourceInference.checkFunctionBody
    else SourceInference.checkFullSourceFunctionBody
  for f in bodies do
    let firstError := match check env s f with
      | .ok _ => "" | .error e => reprStr e
    IO.println (json% {file: $(f.source.span.source.path), name: $(f.name), owner: $(f.id.declarationIndex),
      first: $(f.source.span.startByte), reason: $(firstError)}).compress
