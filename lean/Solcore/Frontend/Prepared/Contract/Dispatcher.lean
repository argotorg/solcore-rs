import Solcore.Frontend.Prepared.Generics
import Solcore.Frontend.Prepared.DerivedAbi
import Solcore.Frontend.Prepared.Dispatch
import Solcore.Frontend.SourcePrelude.Head
import Solcore.Frontend.SourcePrelude.Callable.Evidence

/-!
# A contract's generated dispatcher, checked in the contract's scope

The compiler checks the body it generates for a contract's runtime like a written one. That body
passes every public method, as a descriptor, to std's `RunContract.exec`. So a contract is
refused when one of its public signatures cannot cross the external ABI, or when the descriptors
have no `RunContract` implementation: a parameter type without `ABIDecode`, say.

`checkDispatcher` does the same in the contract's scope (`Prepared.Contract.surface`):
- the contract's external surface (`Dispatch.surface`): each public position's ABI, and the
  duplicate signatures and selector collisions;
- each dispatch name type's `SigString` implementation (`Dispatch.marker`), added to the catalog;
- the generated body (`Dispatch.runtimeBody`), whose `RunContract.exec` goal is selected in that
  catalog (`Dispatch.selectRuntime`).

A data type in a public position is spelled through its derived ABI evidence: the `Generic`
plans of the program's own modules (`Module.withGenerics`), where the derivation is visible
(`Dispatch.visibleABIPlans`). The `RunContract` goal is selected with the ABI implementations those
modules derive (`Module.withDerivedAbi`) in the catalog, as the compiler's clauses are, when the
environment does not hold them already. They are appended to the catalog after it, as the
compiler leaves its derived clauses out of the implementation checks: only their heads take part.
-/

set_option autoImplicit false

namespace Solcore.Frontend.Prepared.Contract

open TypeSystem SourceInference

/-- A declaration a module derives is numbered past its written items. -/
private def derivedId (env : ProgramEnvironment) (id : Resolved.DeclarationId) : Bool :=
  (env.modules.find? (·.id == id.moduleId)).any (id.declarationIndex ≥ ·.source.items.length)

/-- The `Generic` plans of the program's modules outside std, for the ABI positions. A module
that cannot be prepared adds none: its own checks report it. The plans are formed over the
written implementations, as preparation forms them: a derived one would conflict with its plan. -/
private def genericModules (env : ProgramEnvironment) (sigs : ProgramSignatures) : List Module := Id.run do
  let some sum := (env.builtinTypesNamed "sum").head? | return []
  let sigs := { sigs with implementations := sigs.implementations.filter (!derivedId env ·.id) }
  let mut out := #[]
  for module in env.modules do
    if module.id.library == .standard then continue
    let prepared : Except Unit Module := do
      let m ← (prepareModule module).mapError fun _ => ()
      let m ← (Dispatch.withAdapters m env).mapError fun _ => ()
      (m.withGenerics env sigs sum.id).mapError fun _ => ()
    if let .ok m := prepared then out := out.push m
  return out.toList

/-- The derived ABI implementations of `modules` (each prepared with its adapters and `Generic`
plans) that `env` does not hold, as declarations of the program. -/
private def derivedAbi (env : ProgramEnvironment) (modules : List Module) : List ProgramDeclaration :=
  modules.flatMap fun m => match m.withDerivedAbi env (exempt := true) with
    | .error _ => []
    | .ok m => m.declarations.filterMap fun d => do
      let .derivedAbi plan := d.head | none
      let id ← m.declarationId? d.origin.key
      guard !(env.declarations.any (·.id == id))
      programDeclarationOfTopItem? m.written.id id.declarationIndex
        ⟨d.origin.span, [], .impl (DerivedAbi.impl plan)⟩

/-- Check the dispatcher of `contract`, whose generated runtime is `runtime`, in `scope` (the
contract's environment) against `sigs` (the contract's catalog). `m` is the contract's module,
prepared with its adapters, whose identities the catalog uses. -/
def checkDispatcher (scope : ProgramEnvironment) (sigs : ProgramSignatures) (m : Module)
    (contract runtime : Key) : Except Dispatch.Error CheckedFunction := do
  let modules := genericModules scope sigs
  let derived := derivedAbi scope modules
  let sigs ← (appendSourceProfileSignatures scope sigs derived).mapError fun e =>
    Dispatch.Error.unresolved ("derived ABI implementations: " ++ reprStr e)
  let scope := { scope with declarations := scope.declarations ++ derived }
  let std ← Dispatch.Standard.resolve sigs
  -- An implementation the program derives is not a written one: it leaves the plan in.
  let written := sigs.implementations.filter (!derivedId scope ·.id)
  let plans ← Dispatch.visibleABIPlans scope m.written.id modules written
  let b ← Dispatch.Bindings.native m (fun _ => scope) contract plans
  let surface ← Dispatch.surface m b contract
  let mut markers := #[]
  for d in m.declarations do
    if d.origin.key.anchor.item != contract.anchor.item then continue
    if let .nameType := d.head then markers := markers.push (← Dispatch.marker m b std d.origin.key)
  let impls := markers.toList.map (·.implementation)
  let data := markers.toList.filterMap fun mk =>
    if sigs.dataTypes.any (·.id == mk.dataType.id) then none else some mk.dataType
  let catalog : ProgramSignatures := { sigs with
    dataTypes := sigs.dataTypes ++ data
    implementations := sigs.implementations ++ impls
    implRules := sigs.implRules ++ impls.map (·.implRule) }
  let runtimeSig ← Dispatch.runtimeSignature m b runtime
  let some invokable := catalog.traits.find? (fun (t : ProgramTraitSignature) =>
      isBuiltinSumModule t.id.moduleId && t.name == "invokable")
    | throw (Dispatch.Error.unresolved "missing the prelude's invokable trait")
  -- The prelude's `invokable` dictionaries are not in a catalog: the checker forms one at a call's
  -- arity (`SourcePrelude.Callable.selectedDictionary`). The runtime selects at its callbacks'.
  let callbacks := surface.methods.filterMap fun (row : Dispatch.Method) =>
    catalog.functions.find? (·.id == row.adapter.getD row.row.function)
  let arities := ((callbacks.map fun (f : ProgramFunctionSignature) => f.parameters.length) ++ [0, 1]).eraseDups
  let dictionary := fun (n : Nat) =>
    let id := SourcePrelude.Callable.dictionaryId invokable.id n
    (⟨.declaration id, SourcePrelude.Callable.head invokable.id id n, [], false⟩ : ProgramImplRule)
  let ctx : Context := { environment := scope, signatures := { catalog with
                           implRules := catalog.implRules ++ arities.map dictionary },
                         scope := ⟨m.written.id, runtimeSig.id, []⟩ }
  let select := Dispatch.selectRuntime ctx invokable.id fun arity =>
    some (.declaration (SourcePrelude.Callable.dictionaryId invokable.id arity))
  Dispatch.runtimeBody std surface runtimeSig (fun id => catalog.functions.find? (·.id == id)) select

end Solcore.Frontend.Prepared.Contract
