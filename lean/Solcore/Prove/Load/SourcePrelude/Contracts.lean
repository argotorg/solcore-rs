import Solcore.Frontend.FullSourceChecking
import Solcore.Frontend.Prepared.Dispatch.Selection
import Solcore.Frontend.SourcePrelude.Head
import Solcore.Prove.Load.NativeNames
import Solcore.SourceSemantics.Instantiation

/-! What a checked project's contracts add to its published program, as in the Rust compiler's
SAIL output. This includes the representable members (written methods, field references, the
constructor's initializer, the argument copier, the deployment entry, dispatch adapters and the
generated runtime dispatch), the `SigString` implementation of each dispatch name type, and the
contract's metadata (`ContractInfo`). A refused layout and each body that needs it are named
in `Part.leftOut`. The contract and those functions keep their identities. -/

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
  leftOut : List LeftOut := []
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

/-- The outer parameters of a local type are implicit at a use. A phantom slot can
remain flexible even after the call and its argument agree, as in `use(Chain.End)`.
Use the corresponding enclosing slot there. A concrete instantiation stays concrete. -/
private def captured (owner : Resolved.DeclarationId) (count : Nat)
    (locals : List Resolved.DeclarationId) (n : Node) : Substitution := Id.run do
  let .expression e := n | return []
  let source : Option (Resolved.DeclarationId × ParameterSubstitution) := match e.form with
    | .reference _ (.declaration i) | .call _ _ (.declaration i) =>
      some (i.declaration, i.parameterSubstitution)
    | .constructor i _ => some (i.constructor.dataType, i.parameterSubstitution)
    | _ => none
  let some (id, bindings) := source | return []
  unless locals.contains id do return []
  return bindings.filterMap fun (p, ty) => do
    guard (p.index < count)
    let .variable v := ty | none
    return (v, .parameter ⟨owner, p.index⟩)

/-- An ordinary type occurrence takes the enclosing arguments. In a reference to a
function its declared type is instantiated instead, including those arguments. -/
private def atUse (owner : Resolved.DeclarationId) (count : Nat)
    (data : List Resolved.DeclarationId) : Ty → Ty
  | .application f arg =>
    let index := (typeArguments f).length
    let outer := decide (index < count) && (SourceInference.Detail.nominalTypeParts? f).any (fun p => data.contains p.1)
    .application (atUse owner count data f)
      (if outer then .parameter ⟨owner, index⟩ else atUse owner count data arg)
  | .product x y => .product (atUse owner count data x) (atUse owner count data y)
  | .mapping x y => .mapping (atUse owner count data x) (atUse owner count data y)
  | .function x y => .function (atUse owner count data x) (atUse owner count data y)
  | .proxy t => .proxy (atUse owner count data t)
  | .comptime t => .comptime (atUse owner count data t)
  | t => t

private def publishedBody (count : Nat) (data members refs : List Resolved.DeclarationId)
    (f : CheckedFunction) : CheckedFunction := Id.run do
  if count == 0 then return f
  let sub := f.typedBody.nodes.flatMap (captured f.declaration count (data ++ members))
  let typed := if sub.isEmpty then f.typedBody else f.typedBody.applySubstitution sub
  let ordinary := atUse f.declaration count data
  -- The layout and its field references have no binders. The other calls retain
  -- the instantiation selected by inference, in declaration order.
  let call := fun (i : DeclarationInstantiation) =>
    if refs.contains i.declaration then {i with parameterSubstitution := []} else i
  let publish : Node → Node := fun n =>
    match n with
    | .expression e => match e.form with
      | .reference name (.declaration i) =>
        .expression {e with form := .reference name (.declaration (call i))}
      | .call head args (.declaration i) => .expression {e with
          type := ordinary e.type, form := .call head args (.declaration (call i))}
      | _ => .expression {e with type := ordinary e.type}
    | .statement s => match s.form with
      | .letDecl b init =>
        let binder := {b with scheme := {b.scheme with body := ordinary b.scheme.body}}
        .statement {s with form := .letDecl binder init}
      | _ => n
  return {f with
    substitution := Substitution.compose sub f.substitution
    inferredBodyType := Substitution.apply sub f.inferredBodyType
    solvedRequirements := f.solvedRequirements.map (SourceSemantics.FlexibleSubstitution.applySolvedRequirement sub)
    typedBody := {typed with nodes := typed.nodes.map publish}}

/-- An omitted layout has no helpers. Only bodies that actually name one are
omitted, including initializers and accesses to other fields of the contract. -/
private def usesField (refs : List Resolved.DeclarationId) (f : CheckedFunction) : Bool :=
  f.typedBody.nodes.any fun n => match n with
    | .expression e => match e.form with
      | .reference _ (.declaration i) | .call _ _ (.declaration i) => refs.contains i.declaration
      | _ => false
    | _ => false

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
  let .contract source _ := d.head | throw s!"{contract.name}: no prepared contract"
  let count := (source.value.genericParameters.map (·.elements.toList.length)).getD 0
  let owner := d.origin.key
  -- The contract's scope and catalog, as the contract check formed them.
  let visible :=
    environment.declarations.filter (!contract.hidden.contains ·.id) ++ contract.added
  let scope := prepared.localTypeScope { environment with declarations := visible } owner
  let catalog ← get contract.name <| appendSourceProfileSignatures scope { signatures with
    functions := signatures.functions.filter (!contract.hidden.contains ·.id)
    dataTypes := signatures.dataTypes.filter (!contract.hidden.contains ·.id) } contract.added
  let paths := contract.members.map fun m => (m.member.id, m.member.path)
  let members ← paths.mapM fun (id, path) => do
    let f ← need (catalog.functions.find? (·.id == id)) s!"{contract.name}: no signature for {path}"
    return { f with name := ".".intercalate path }
  let known := signatures.dataTypes.map (·.id)
  let localNames := prepared.declarations.filterMap fun e => do
    guard (e.origin.key.anchor.item == owner.anchor.item)
    let .localData _ := e.head | none
    return (← prepared.declarationId? e.origin.key, ".".intercalate e.path)
  let dataTypes := catalog.dataTypes.filterMap fun t => do
    guard (contract.added.any (·.id == t.id) && !known.contains t.id)
    return {t with name := (localNames.lookup t.id).getD t.name}
  let bindings ← get contract.name (Dispatch.Bindings.native prepared (fun _ => scope) owner plans)
  let surface : Dispatch.Surface ← get contract.name (Dispatch.surface prepared bindings owner)
  -- Each dispatch name type's `SigString` implementation.
  let markers ← (prepared.declarations.filter fun e =>
      e.origin.key.anchor.item == owner.anchor.item && match e.head with
        | .nameType => true
        | _ => false).mapM fun e =>
    get contract.name (Dispatch.marker prepared bindings std e.origin.key)
  let impls := markers.map (·.implementation)
  -- The generated runtime is one of the members, checked by the contract check.
  if let some runtime := surface.info.runtime then
    unless contract.members.any (·.member.id == runtime) do
      throw s!"{contract.name}: the runtime is not a checked member"
  -- Local ADTs already carry every enclosing parameter, even if no field
  -- of the ADT uses it. The resolved field type also expands aliases.
  let refused := count != 0 && surface.info.fields.any (fun field => mentionsParameter field.type)
  let refs := surface.info.fields.map (·.ref)
  let functions := members.filterMap fun f =>
    if !refs.contains f.id then some f
    else if refused then none
    else some {f with scheme := {f.scheme with parameters := []}}
  let reason := "refused by the writer: a field of a contract with type parameters"
  let mut leftOut : Array LeftOut := #[]
  if refused then leftOut := leftOut.push ⟨surface.info.name, "contract", reason⟩
  let mut bodies := #[]
  for m in contract.members do
    if refused && refs.contains m.member.id then continue
    if refused && usesField refs m.checked then
      leftOut := leftOut.push ⟨NativeNames.qualify m.member.id m.member.path, "body", reason⟩
    else
      bodies := bodies.push (publishedBody count (localNames.map Prod.fst) (paths.map Prod.fst) refs m.checked)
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
    guard (!refused || !refs.contains id)
    return (id, origin)
  return { functions, dataTypes, implementations := impls, bodies := bodies.toList
           methods := markers.map (·.checkedMethod rules)
           contracts := if refused then [] else [surface.info]
           leftOut := leftOut.toList, generated }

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
    -- An implementation the program derives is not a written one: it leaves the plan in, as in
    -- the contract check (`Contract.checkDispatcher`).
    let plans ← get "ABI plans" (Dispatch.visibleABIPlans environment module.id derived
      generics.implementations)
    for contract in own do
      let one ← ofContract environment signatures std prepared plans contract
      part := { functions := part.functions ++ one.functions
                dataTypes := part.dataTypes ++ one.dataTypes
                implementations := part.implementations ++ one.implementations
                bodies := part.bodies ++ one.bodies
                methods := part.methods ++ one.methods
                contracts := part.contracts ++ one.contracts
                leftOut := part.leftOut ++ one.leftOut
                generated := part.generated ++ one.generated }
  return part

end Solcore.Prove.Load.SourcePrelude.Contracts
