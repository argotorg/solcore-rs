import Solcore.Frontend.Prepared.Module

/-! The `Generic` implementations a prepared module derives, after its data types' signatures are
formed: `Module.withGenerics`. -/

set_option autoImplicit false

namespace Solcore.Frontend.Prepared

inductive DeriveError where
  | imports (errors : List ProgramImportError)
  | missingData (id : Resolved.DeclarationId)
  | emptyResolvedAdt (id : Resolved.DeclarationId)
  | derive (error : Generic.Error)
  deriving Repr

/-- Append the eligible instances and both typed method heads in ADT order,
after forming type/impl signatures and before resolving bodies. -/
def Module.withGenerics (m : Module) (env : ProgramEnvironment)
    (signatures : ProgramSignatures) (sumId : Resolved.DeclarationId) :
    Except DeriveError Module := do
  let m := { m with declarations := m.declarations.filter fun d => match d.head with
    | .genericImpl _ | .genericMethod .. => false | _ => true }
  let scope ← (Generic.Scope.ofModule env m.written signatures.implementations).mapError .imports
  if scope.generic.isNone then return m
  let mut extra := #[]
  for d in m.declarations do
    let some head := m.dataHead? d | continue
    let .enum e := head.source.value | continue
    let captured := match d.head, m.written.source.items[d.origin.key.anchor.item]? with
      | .localData _, some { value := .contract c, .. } =>
        (c.value.genericParameters.map fun ps => ps.elements.toList.length).getD 0
      | _, _ => 0
    let some generic ← (scope.classFor head.id e.value.name.value
      e.value.constructors.isEmpty captured).mapError DeriveError.derive | continue
    -- A contract-local type is not in the module's catalog: its signature is formed in its
    -- contract's type scope.
    let adt := (signatures.dataTypes.find? (fun s => s.id == head.id)).orElse fun _ =>
      match d.head with
      | .localData _ => match appendSourceProfileSignatures (m.localTypeScope env d.origin.key)
          signatures [head] with
        | .ok inScope => inScope.dataTypes.find? (fun s => s.id == head.id)
        | .error _ => none
      | _ => none
    let some adt := adt | throw (.missingData head.id)
    let some p := Generic.plan generic sumId adt | throw (.emptyResolvedAdt head.id)
    let path := d.path ++ ["impl#Generic"]
    let make := fun kind name head => Declaration.mk name
      ⟨⟨d.origin.key.anchor, some kind⟩, adt.source.span⟩ head
    extra := extra.push (make .genericImpl path (.genericImpl p))
    extra := extra.push (make .genericFrom (path ++ ["from"]) (.genericMethod p .fromAdt))
    extra := extra.push (make .genericTo (path ++ ["to"]) (.genericMethod p .toAdt))
  return { m with declarations := m.declarations ++ extra.toList }

end Solcore.Frontend.Prepared
