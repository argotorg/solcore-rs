import Comparison.Survey
import Solcore.Frontend.SourcePrelude.Check
import Solcore.Frontend.SourcePrelude.Environment
import Solcore.Frontend.StandardWorkspace
import Solcore.Prove.Load.SourcePrelude.Data

namespace Comparison.Prelude
open Solcore Frontend SourceInference SourceSemantics Prove.Load

/-- The isolated string and callable corpus checks every project definition against the
formable pinned standard headers, plus the standard definitions exercised by its cases. -/
def check (raw : Workspace.RawWorkspace) (standard : List Workspace.RawSourceFile) :
    Except String CheckedProgram := do
  let std ← (StandardWorkspace.prepareStandard standard).mapError reprStr
  let loaded ← (StandardWorkspace.load raw std).mapError reprStr
  let env ← Frontend.SourcePrelude.prepareEnvironment (loaded.withSourceProfile .fullSource).environment
  let sig := Prove.Load.SourcePrelude.withInheritedImplementations
    Prove.Load.SourcePrelude.fragment.program.signatures.implementations (surveySignatures env)
  let functions ← (sig.functions.filter (fun f => f.id.moduleId.library == .main ||
    (Frontend.SourcePrelude.Strings.intrinsic? env f).isSome)).mapM fun f =>
      (Frontend.SourcePrelude.checkFunctionBody env sig f).mapError fun e => s!"{f.name}: {repr e}"
  let mut methods := []
  for t in implementationMethodCheckTargets sig do
    unless t.implementation.id.moduleId.library == .main ||
        t.implementation.head.trait == .declaration Prove.Load.SourcePrelude.strId do continue
    let some trait := sig.trait? t.method.traitMethod.trait | throw "missing trait"
    let f := t.implementation.functionSignatureOfMethodWithTrait trait t.method
    let body ← (Frontend.SourcePrelude.checkFunctionBody env sig f).mapError fun e => s!"{f.name}: {repr e}"
    methods := methods ++ [⟨t.method.id, body, sig.resolutionRules⟩]
  return ⟨env, sig, functions, methods⟩

def program (checked : CheckedProgram) : Program := Id.run do
  let p := Program.ofChecked checked
  let pre := Prove.Load.SourcePrelude.fragment
  let fragment := Prove.Load.SourcePrelude.extendFragment {pre with program := p, names := ⟨#[], #[]⟩}
    pre.names.declarations.toList
  let p := fragment.program
  return {p with methods := pre.program.methods ++ p.methods}

end Comparison.Prelude
