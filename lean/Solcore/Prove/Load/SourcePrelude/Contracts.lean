import Solcore.Frontend.FullSourceChecking
import Solcore.Frontend.Prepared.Dispatch.Selection
import Solcore.Frontend.SourcePrelude.Head

/-! What a checked project's contracts add to its published program, as the compiler's writer
publishes them: each member the contract check checked (written methods, field references, the
constructor's initializer, the argument copier, the deployment entry, dispatch adapters), the
generated runtime dispatch, the `SigString` implementation of each dispatch name type, and the
contract's metadata (`ContractInfo`). -/

set_option autoImplicit false

namespace Solcore.Prove.Load.SourcePrelude.Contracts
open Frontend Frontend.Prepared Frontend.SourceInference TypeSystem

/-- A generated body's origin as the writer gives it: its kind and the item it is generated
from, without the module (`C` for a contract's, `C.f` for a field reference's). -/
structure GeneratedOrigin where
  kind : String
  item : String

/-- The contracts' part of a published program. Member signatures carry the contract path the
writer spells (`C.f`). -/
structure Part where
  functions : List ProgramFunctionSignature := []
  dataTypes : List ProgramDataSignature := []
  implementations : List ProgramImplementationSignature := []
  bodies : List CheckedFunction := []
  methods : List CheckedImplementationMethod := []
  contracts : List ContractInfo := []
  /-- Generated bodies and implementations by their declaration. -/
  generated : List (Resolved.DeclarationId × GeneratedOrigin) := []

/-- `checked` with the contracts' part appended. -/
def Part.extend (part : Part) (checked : CheckedProgram) : CheckedProgram :=
  let s := checked.signatures
  { checked with
    signatures := { s with
      functions := s.functions ++ part.functions
      dataTypes := s.dataTypes ++ part.dataTypes
      implementations := s.implementations ++ part.implementations
      implRules := s.implRules ++ part.implementations.map (·.implRule) }
    functions := checked.functions ++ part.bodies
    methods := checked.methods ++ part.methods }

private def need {α : Type} (o : Option α) (why : String) : Except String α :=
  match o with
  | some a => .ok a
  | none => .error why

private def get {ε α : Type} [Repr ε] (what : String) (v : Except ε α) : Except String α :=
  v.mapError fun e => s!"{what}: {reprStr e}"

/-- The origin `Prepared.Module.publishedOrigin` gives a generated declaration, if it is one. -/
private def generatedOrigin (m : Module) (d : Declaration) : Option GeneratedOrigin :=
  match m.publishedOrigin d with
  | some (.generated kind owner) => some ⟨kind, ".".intercalate owner⟩
  | _ => none

/-- The part one checked contract adds, in the module `prepared` (prepared as the contract check
prepares it: `prepareModule`, then `Dispatch.withAdapters`). `environment` and `signatures` are
the checked program's; `plans` are the `Generic` plans whose derived ABI evidence the contract
sees. -/
def ofContract (environment : ProgramEnvironment) (signatures : ProgramSignatures)
    (std : Dispatch.Standard) (prepared : Module) (plans : List Generic.Plan)
    (contract : FullSourceChecking.CheckedContract) : Except String Part := do
  let some d := prepared.declarations.find? fun d =>
      prepared.declarationId? d.origin.key == some contract.id && match d.head with
        | .contract .. => true
        | _ => false
    | throw s!"{contract.name}: no prepared contract"
  let .contract _ entry := d.head | throw s!"{contract.name}: no prepared contract"
  let owner := d.origin.key
  -- The contract's scope and catalog, as the contract check formed them.
  let scope := { environment with declarations :=
    environment.declarations.filter (!contract.hidden.contains ·.id) ++ contract.added }
  let catalog ← get contract.name <| appendSourceProfileSignatures scope { signatures with
    functions := signatures.functions.filter (!contract.hidden.contains ·.id)
    dataTypes := signatures.dataTypes.filter (!contract.hidden.contains ·.id) } contract.added
  let paths := contract.members.map fun m => (m.member.id, m.member.path)
  let members ← paths.mapM fun (id, path) => do
    let f ← need (catalog.functions.find? (·.id == id)) s!"{contract.name}: no signature for {path}"
    return { f with name := ".".intercalate path }
  let known := signatures.dataTypes.map (·.id)
  let dataTypes := catalog.dataTypes.filter fun t =>
    contract.added.any (·.id == t.id) && !known.contains t.id
  let bindings ← get contract.name (Dispatch.Bindings.native prepared (fun _ => scope) owner plans)
  let surface : Dispatch.Surface ← get contract.name (Dispatch.surface prepared bindings owner)
  -- Each dispatch name type's `SigString` implementation.
  let markers ← (prepared.declarations.filter fun e =>
      e.origin.key.anchor.item == owner.anchor.item && match e.head with
        | .nameType => true
        | _ => false).mapM fun e =>
    get contract.name (Dispatch.marker prepared bindings std e.origin.key)
  let impls := markers.map (·.implementation)
  let mut functions := members
  let mut bodies := contract.members.map (·.checked)
  if let some runtime := surface.info.runtime then
    let signature ← get contract.name (Dispatch.runtimeSignature prepared bindings entry)
    unless signature.id == runtime do throw s!"{contract.name}: the runtime is not its entry"
    -- The runtime selects `RunContract.exec` over the members' heads, the markers' instances
    -- and the prelude's invocation dictionary at each callback's arity.
    let selection : ProgramSignatures := { catalog with
      functions := catalog.functions.map fun (f : ProgramFunctionSignature) => (members.find? (·.id == f.id)).getD f
      implementations := catalog.implementations ++ impls
      implRules := catalog.implRules ++ impls.map (·.implRule) }
    let some invokable := selection.traits.find? fun (t : ProgramTraitSignature) =>
        isBuiltinSumModule t.id.moduleId && t.name == "invokable"
      | throw s!"{contract.name}: no invocation trait"
    let callbacks := surface.methods.map fun (m : Dispatch.Method) => m.adapter.getD m.row.function
    let fallback := (surface.info.fallback.map fun (f : ContractFallback) => f.function).getD std.defaultFallback.id
    let arityOf := fun (id : Resolved.DeclarationId) =>
      (selection.functions.find? (·.id == id)).map fun (f : ProgramFunctionSignature) => f.parameters.length
    let arities := ((callbacks ++ [fallback]).filterMap arityOf).eraseDups
    let dictionaries := arities.map fun n =>
      let id := Frontend.SourcePrelude.Callable.dictionaryId invokable.id n
      (⟨.declaration id, Frontend.SourcePrelude.Callable.head invokable.id id n, [], false⟩ : ProgramImplRule)
    let selection : ProgramSignatures := { selection with implRules := selection.implRules ++ dictionaries }
    let context : Context := { environment := scope, signatures := selection
                               scope := ⟨prepared.written.id, runtime, []⟩ }
    let select := Dispatch.selectRuntime context invokable.id fun n =>
      some (.declaration (Frontend.SourcePrelude.Callable.dictionaryId invokable.id n))
    let body ← get contract.name (Dispatch.runtimeBody std surface signature
      (fun id => selection.functions.find? (·.id == id)) select)
    functions := functions ++ [signature]
    bodies := bodies ++ [body]
  let rules := ({ signatures with
    implementations := signatures.implementations ++ impls
    implRules := signatures.implRules ++ impls.map (·.implRule) } : ProgramSignatures).resolutionRules
  -- A `SigString` method's origin is kept under its implementation, whose methods publish it.
  let generated := prepared.declarations.filterMap fun e => do
    guard (e.origin.key.anchor.item == owner.anchor.item && e.origin.key.generated != some .sigStringImpl)
    let origin ← generatedOrigin prepared e
    let key := if e.origin.key.generated == some .sigStringMethod
      then { e.origin.key with generated := some .sigStringImpl } else e.origin.key
    let id ← prepared.declarationId? key
    return (id, origin)
  return { functions, dataTypes, implementations := impls, bodies
           methods := markers.map (·.checkedMethod rules)
           contracts := [surface.info], generated }

/-- The part the checked contracts of `modules` add to `checked`, in module and declaration
order. Each module is prepared as the contract check prepares it. -/
def ofChecked (checked : CheckedProgram) (modules : List ProgramModule)
    (contracts : List FullSourceChecking.CheckedContract) : Except String Part := do
  if contracts.isEmpty then return {}
  let environment := checked.environment
  let signatures := checked.signatures
  let std ← get "dispatch" (Dispatch.Standard.resolve signatures)
  let sum ← need (environment.builtinTypesNamed "sum").head? "no builtin sum"
  let written := fun (id : Resolved.DeclarationId) =>
    (environment.modules.find? (·.id == id.moduleId)).all fun m =>
      id.declarationIndex < m.source.items.length
  let generics := { signatures with
    implementations := signatures.implementations.filter (written ·.id) }
  -- The project's modules with their `Generic` plans, for the derived ABI evidence a contract sees.
  let derived := modules.filterMap fun m => do
    let p ← (Prepared.prepareModule m).toOption
    let p ← (Dispatch.withAdapters p environment).toOption
    (p.withGenerics environment generics sum.id).toOption
  let mut part : Part := {}
  for module in modules do
    let own := contracts.filter (·.id.moduleId == module.id)
    if own.isEmpty then continue
    let prepared ← get "preparation" (Prepared.prepareModule module)
    let prepared ← get "adapters" (Dispatch.withAdapters prepared environment)
    let plans ← get "ABI plans" (Dispatch.visibleABIPlans environment module.id derived
      signatures.implementations)
    for contract in own do
      let one ← ofContract environment signatures std prepared plans contract
      part := { functions := part.functions ++ one.functions
                dataTypes := part.dataTypes ++ one.dataTypes
                implementations := part.implementations ++ one.implementations
                bodies := part.bodies ++ one.bodies
                methods := part.methods ++ one.methods
                contracts := part.contracts ++ one.contracts
                generated := part.generated ++ one.generated }
  return part

end Solcore.Prove.Load.SourcePrelude.Contracts
