import Solcore.Frontend.Prepared.Contract

/-! Resolving written bodies in the scope of the prepared function heads. -/

set_option autoImplicit false

namespace Solcore.Frontend.Prepared

open Syntax

private def Module.writtenHead? (m : Module) (d : Declaration) : Option ProgramDeclaration := do
  let .function sig recipe := d.head | none
  let (body, lets) ← match recipe with
    | .written block lets => some (block, lets)
    | .initializer ⟨[], some ctor⟩ => some (ctor.value.body, [])
    | _ => none
  return m.functionDecl d sig body lets (← m.declarationId? d.origin.key)

inductive CheckError where
  | absent (key : Key)
  | requiresFieldAssignments (initializer : Key)
  | signatures (errors : List ProgramSignatureError)
  | inference (error : SourceInference.Error)
  | contract (error : Contract.Error)
  deriving Repr

/-- Check a written function against every visible source function in the
prepared module. Prepared name types and contract-local types enter the same
scope. Other declarations and imported impls come from the caller's environment. The compiler profile's
ordinary body checker supplies diagnostics and the typed result. -/
def Module.checkWritten (m : Module) (env : ProgramEnvironment) (caller : Key) :
    Except CheckError SourceInference.CheckedFunction := do
  if env.profile == .fullSource then
    let owner : Key := ⟨⟨caller.anchor.item, none⟩, none⟩
    if let some {head := .contract .., ..} := m.find? owner then
      let scope ← (Contract.surface m env owner).mapError .contract
      let some member := scope.members.find? (·.key == caller) | throw (.absent caller)
      let program ← (buildSourceProfileSignatures env).mapError .signatures
      let signatures ← (scope.catalog program).mapError .signatures
      return (← (scope.checkMember signatures member).mapError .contract).checked
  let some callerId := m.declarationId? caller | throw (.absent caller)
  if let some { head := .function _ (.initializer ⟨_ :: _, _⟩), .. } := m.find? caller then
    throw (.requiresFieldAssignments caller)
  let visible := m.functionsInScope caller
  let selected := if caller.generated == some .constructorInit then
    (m.find? caller).toList ++ visible else visible
  let heads := selected.filterMap m.writtenHead?
  unless heads.any (·.id == callerId) do throw (.absent caller)
  let declarations := heads ++ m.declarations.filterMap (m.additionalType? caller)
  let ids := declarations.map (·.id)
  let retained := env.declarations.filter fun d =>
    !ids.contains d.id && !(d.id.moduleId == m.written.id && d.kind == .function &&
      (m.written.source.items[d.id.declarationIndex]?).any fun i => match i.value with
        | .function _ => true | _ => false)
  let env := { env with declarations := retained ++ declarations }
  let signatures ← (buildSourceProfileSignatures env).mapError CheckError.signatures
  let some sig := signatures.functions.find? (fun s => s.id == callerId) | throw (.absent caller)
  let check := if env.profile == .fullSource then SourceInference.checkFullSourceFunctionBody
    else SourceInference.checkFunctionBody
  (check env signatures sig).mapError CheckError.inference

end Solcore.Frontend.Prepared
