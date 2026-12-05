import Solcore.Frontend.Prepared.Declaration
import Solcore.Frontend.SourceInference.Program

/-! Resolving written bodies in the scope of the prepared function heads. -/

set_option autoImplicit false

namespace Solcore.Frontend.Prepared

open Syntax

/-- Reconstitute a native declaration without printing syntax. Contract
parameters enclose the member's own parameters. -/
private def functionDecl (m : Module) (d : Declaration) (sig : FunctionSignature)
    (block : Block) (lets : List SourceSpan) (id : Resolved.DeclarationId) : ProgramDeclaration :=
  let source := FunctionDeclValue.mk sig block lets
  let item := TopItem.mk d.origin.span [] (.function ⟨d.origin.span, source⟩)
  let params := (sig.genericParameters.map fun ps => ps.elements.toList.map (·.value)).getD []
  let outer := match m.written.source.items[d.origin.key.anchor.item]? with
    | some { value := .contract c, .. } =>
      (c.value.genericParameters.map fun ps => ps.elements.toList.map (·.value)).getD []
    | _ => []
  ⟨id, .function, some .value, some sig.name.value, outer ++ params, item⟩

private def Module.writtenHead? (m : Module) (d : Declaration) : Option ProgramDeclaration := do
  let .function sig recipe := d.head | none
  let (body, lets) ← match recipe with
    | .written block lets => some (block, lets)
    | .initializer ⟨[], some ctor⟩ => some (ctor.value.body, [])
    | _ => none
  return functionDecl m d sig body lets (← m.declarationId? d.origin.key)

/-- Additional types brought into the caller's scope by preparation. -/
private def Module.additionalType? (m : Module) (caller : Key) (d : Declaration) :
    Option ProgramDeclaration := do
  if d.origin.key.generated == some .dispatchName then return ← m.dataHead? d
  guard (d.origin.key.anchor.item == caller.anchor.item)
  match d.head with
  | .localData _ => m.dataHead? d
  | .localAlias a =>
    let id ← m.declarationId? d.origin.key
    programDeclarationOfTopItem? m.written.id id.declarationIndex ⟨a.span, [], .typeAlias a⟩
  | _ => none

inductive CheckError where
  | absent (key : Key)
  | requiresFieldAssignments (initializer : Key)
  | signatures (errors : List ProgramSignatureError)
  | inference (error : SourceInference.Error)
  deriving Repr

/-- Check a written function against every visible source function in the
prepared module. Prepared name types and contract-local types enter the same
scope. Other declarations and imported impls come from the caller's environment. The compiler profile's
ordinary body checker supplies diagnostics and the typed result. -/
def Module.checkWritten (m : Module) (env : ProgramEnvironment) (caller : Key) :
    Except CheckError SourceInference.CheckedFunction := do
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
  let signatures ← (buildProgramSignatures env).mapError CheckError.signatures
  let some sig := signatures.functions.find? (fun s => s.id == callerId) | throw (.absent caller)
  (SourceInference.checkFunctionBody env signatures sig).mapError CheckError.inference

end Solcore.Frontend.Prepared
