import Solcore.Frontend.Prepared.Dispatch.ABI
import Solcore.Frontend.Prepared.Module
import Solcore.Prove.Load.Fragment

/-! Declaration and metadata pass for a prepared contract. -/

set_option autoImplicit false

namespace Solcore.Frontend.Prepared.Dispatch

open Syntax TypeSystem Prove.Load

/-- A join supplies the same declaration identities and scoped type resolver as the
member checker. A separate name table is needed only when comparing two ID spaces. -/
structure Bindings where
  id : Key → Except Error Resolved.DeclarationId
  resolve : Key → TypeExpr → Except Error Ty
  abi : ABIContext

def nativeId (m : Module) (key : Key) : Except Error Resolved.DeclarationId :=
  match m.declarationId? key with
  | some id => .ok id
  | none => .error (.unresolved s!"missing prepared declaration {repr key}")

private def declName (env : ProgramEnvironment) (id : Resolved.DeclarationId) : Option String := do
  let d ← env.declaration? id
  return qualifiedName id.moduleId [← d.name]

private def headDeclaration : Ty → Option Resolved.DeclarationId
  | .constructor (.declaration id) => some id
  | .application f _ => headDeclaration f
  | _ => none

inductive ArrayPosition where
  | value | memoryTag | storageTag
  deriving BEq

/-- Expand bracket syntax using the canonical std definitions. A bracket under
a location denotes its tag. A bracket in a parameter or result denotes a memory value. -/
def lowerArrayType (env : ProgramEnvironment) (pos : ArrayPosition) : Ty → Except Error Ty
  | .application (.constructor (.builtin .memoryArray)) elem => do
    let wrap (item : SourceTypeItem) (ty : Ty) := do
      let some d := item.declaration? env | throw (.unresolved ("array syntax requires std." ++ item.name))
      pure (Ty.nominal d.id [ty])
    if pos == .storageTag then wrap .array (← lowerArrayType env .storageTag elem)
    else
      let tag ← wrap .dynArray (← lowerArrayType env .value elem)
      if pos == .value then wrap .memory tag else pure tag
  | .application f a => do
    let name := (headDeclaration f).bind (declName env)
    let child := if name == some "std:std.memory" then .memoryTag else
      if ["std:std.calldata", "std:std.storage", "std:std.mapping"].contains (name.getD "") then
        .storageTag else .value
    return .application (← lowerArrayType env .value f) (← lowerArrayType env child a)
  | .product a b => return .product (← lowerArrayType env .value a) (← lowerArrayType env .value b)
  | .function a b => return .function (← lowerArrayType env .value a) (← lowerArrayType env .value b)
  | .comptime t => return .comptime (← lowerArrayType env .value t)
  | t => pure t

/-- The compiler profile's array predicate runs after alias expansion and its
diagnostic contains the entire normalized type. Full-source bracket types use
std's location-specific tags at that boundary. All resolution errors propagate. -/
def resolvePositionType (env : ProgramEnvironment) (scope : ProgramTypeScope)
    (pos : ArrayPosition) (t : TypeExpr) : Except Error Ty := do
  unless env.profile == .fullSource do throw (.unresolved "ABI types require the full-source profile")
  let ty ← match resolveProgramTypeExpr env scope t with
    | .ok ty | .error (.unsupportedArrayType ty) => pure ty
    | .error err => throw (.unresolved (reprStr err))
  lowerArrayType env pos ty

/-- Select definition-side Generic plans reachable from the contract. The same
five interface heads enable the compiler's derived ABI clauses. A use-site import
cannot enable a derivation on a type defined elsewhere. -/
def visibleABIPlans (env : ProgramEnvironment) (caller : Workspace.ModuleId) (modules : List Module)
    (writtenImpls : List ProgramImplementationSignature) : Except Error (List Generic.Plan) := do
  let visible := reachableProgramModules env caller
  let manual := writtenImpls.filter (fun i => visible.contains i.id.moduleId)
  let mut plans := #[]
  for m in modules do
    let id := m.written.id
    unless visible.contains id do continue
    let generated := m.declarations.filterMap fun d => match d.head with
      | .genericImpl p => some p | _ => none
    if generated.isEmpty then continue
    let imports ← (buildProgramImports env id).mapError (fun e => Error.unresolved (reprStr e))
    let classVisible := fun n =>
      let d := (env.localTrait? id n).orElse fun _ => ProgramEnvironment.uniqueDeclaration? (imports.traitsNamed n)
      d.any (·.name == some n)
    let decoders := env.localTypesNamed id "ABIDecoder"
    let decoder := ProgramEnvironment.uniqueDeclaration? (if decoders.isEmpty then imports.typesNamed "ABIDecoder" else decoders)
    if ["ABIDeriving", "ABIAttribs", "ABIDecode", "WordReader"].all classVisible &&
        decoder.any (fun d => d.kind == .enum && d.name == some "ABIDecoder") then
      plans := plans ++ generated.toArray.filter fun p =>
        !manual.any (fun i => i.head.trait == .declaration p.generic &&
          headDeclaration i.head.subject == some p.dataType.id)
  return plans.toList

/-- The environment is the member's lexical type scope, including contract-local
aliases. The join passes eligible Generic plans for which derived ABI evidence is visible. -/
def Bindings.native (m : Module) (envAt : Key → ProgramEnvironment) (owner : Key)
    (derived : List Generic.Plan := []) : Except Error Bindings := do
  let env := envAt owner
  unless env.profile == .fullSource do throw (.unresolved "dispatch requires the full-source profile")
  return {
    id := nativeId m
    abi := ⟨declName env, derived⟩
    resolve := fun k t => do
      let env := envAt k
      let some contract := m.written.source.items[k.anchor.item]? | throw (.unresolved "missing contract")
      let .contract c := contract.value | throw (.unresolved "expected a contract member")
      let outer := (c.value.genericParameters.map (·.elements.toList.map (·.value))).getD []
      let inner := match m.find? k with
        | some {head := .function s _, ..} => (s.genericParameters.map (·.elements.toList.map (·.value))).getD []
        | _ => []
      let pos := if k.generated == some .fieldRef then .storageTag else .value
      resolvePositionType env ⟨m.written.id, ← nativeId m k, outer ++ inner⟩ pos t }

structure Method where
  anchor : Anchor
  row : ContractMethod
  nameType : Resolved.DeclarationId
  inputs : List ABIValue
  outputs : List ABIValue
  /-- The method's adapter, which the runtime passes in its place. -/
  adapter : Option Resolved.DeclarationId := none
  deriving Repr

structure Surface where
  info : ContractInfo
  effectiveRuntime : Resolved.DeclarationId
  methods : List Method
  constructorInputs : List ABIValue
  abi : Lean.Json

private def abiEntries (c : ContractDecl) (methods : List Method) (constructorInputs : List ABIValue) : Lean.Json := Id.run do
  let value := ABIValue.toJson
  -- A sole unit result publishes no output.
  let results := fun (outputs : List ABIValue) => match outputs with
    | [one] => if one.type == Ty.constructor (.builtin .unit) then [] else outputs
    | _ => outputs
  let payment := fun (p : Bool) => if p then "payable" else "nonpayable"
  let mut entries := #[]
  for member in c.value.members, index in [:c.value.members.length] do
    let entry ← match member.value with
      | .constructor f => pure (json% {type:"constructor", inputs:$(constructorInputs.map value),
          stateMutability:$(payment f.value.payableMarker.isSome)})
      | .fallback f => pure (json% {type:"fallback", stateMutability:$(payment f.value.payableMarker.isSome)})
      | .function _ =>
        let some m := methods.find? (·.anchor.member == some index) | continue
        pure (json% {type:"function", name:$(m.row.name), inputs:$(m.inputs.map value), outputs:$((results m.outputs).map value),
          stateMutability:$(payment m.row.payable)})
      | _ => continue
    entries := entries.push entry
  return .arr entries

private def position (b : Bindings) (key : Key) (p : Position) (t : TypeExpr) : Except Error ABIValue := do
  abiPosition b.abi p t.span (← b.resolve key t)

private def inputs (b : Bindings) (key : Key) (p : Position) (params : List FunctionParameter) : Except Error (List ABIValue) :=
  params.mapM fun param => match param.value with
    | .typed _ name t => do return { (← position b key p t) with parameterName := name.value }
    | .error => throw (.unresolved "invalid ABI parameter")

private def methodRows (module : Module) (b : Bindings) (plan : RuntimePlan) : Except Error (List Method) := do
  let mut methods : Array Method := #[]
  for m in plan.methods do
    let key : Key := ⟨m.member, none⟩
    let name := m.signature.name.value
    let args ← inputs b key .argument m.signature.parameters.elements
    let results ← ((m.signature.returnsClause.map (·.types.elements)).getD []).mapM (position b key .result)
    let signature := name ++ "(" ++ ",".intercalate (args.map (·.signature)) ++ ")"
    let selector := methodSelector signature
    if let some first := methods.find? (·.row.signature == signature) then
      throw (.duplicateSignature signature first.anchor m.member)
    if let some first := methods.find? (·.row.selector == selector) then
      throw (.selectorCollision selector first.row.signature signature)
    let row := ⟨name, ← b.id key, selector, signature, m.signature.modifiers.payableMarker.isSome⟩
    let adapterKey : Key := ⟨m.member, some .dispatchAdapter⟩
    let adapter ← (module.find? adapterKey).mapM fun _ => b.id adapterKey
    methods := methods.push ⟨m.member, row, ← b.id m.nameType, args, results, adapter⟩
  return methods.toList

/-- Field and deployment references use the prepared keys. Their bodies belong
to the member checker. A written main is the effective entry and has no generated runtime row. -/
def surface (m : Module) (b : Bindings) (owner : Key) : Except Error Surface := do
  let some d := m.find? owner | throw (.unresolved "missing contract")
  let .contract c entry := d.head | throw (.unresolved "expected the prepared contract key")
  let mut fields : Array Prove.Load.ContractField := #[]
  let mut members := #[]
  let mut ctor := none
  let mut ctorArgs := []
  let mut methods := []
  let mut fallback : Option ContractFallback := none
  let mut deploy := none
  let mut runtime := none
  for h in m.declarations do
    if h.origin.key.anchor.item != owner.anchor.item then continue
    let k := h.origin.key
    match h.head with
    | .function _ (.fieldRef f) =>
      fields := fields.push ⟨f.field.value.name.value, ← b.resolve k f.field.value.type, ← b.id k⟩
    | .function _ (.written ..) =>
      let some leaf := h.path.getLast? | throw (.unresolved "unnamed contract member")
      members := members.push (leaf, ← b.id k)
    | .function _ (.initializer init) =>
      ctor := some (← b.id k)
      if let some c := init.constructor then ctorArgs ← inputs b k .constructorArgument c.value.parameters.elements
    | .function _ (.deployment ..) => deploy := some (← b.id k)
    | .function _ (.runtime plan) =>
      runtime := some (← b.id k)
      methods ← methodRows m b plan
      if let some (a, f) := plan.fallback then
        fallback := some ⟨← b.id ⟨a, none⟩, f.value.payableMarker.isSome⟩
    | _ => pure ()
  let some deployment := deploy | throw (.unresolved "missing deployment head")
  let name := qualifiedName m.written.id d.path
  let info : ContractInfo := ⟨← b.id owner, name, fields.toList, ctor, deployment, runtime, methods.map (·.row), fallback, members.toList⟩
  return ⟨info, ← b.id entry, methods, ctorArgs, abiEntries c methods ctorArgs⟩

/-- Publisher names for the requested contracts, grouped by section in module
preparation order. SigString's method identity belongs to its implementation. -/
def publicNames (m : Module) (b : Bindings) (contracts : List Key) : Except Error PublicNames := do
  let mut names : Array (String × Kind × Resolved.DeclarationId) := #[]
  let mut methods := #[]
  for d in m.declarations do
    let k := d.origin.key
    unless contracts.any (·.anchor.item == k.anchor.item) do continue
    let name := qualifiedName m.written.id d.path
    let kind ← match d.head with
      | .nameType | .localData _ => pure Kind.data
      | .sigStringImpl .. => pure .implementation
      | .contract .. => pure .contract
      | .function _ (.sigString _) =>
        methods := methods.push (name, ⟨← b.id ⟨k.anchor, some .sigStringImpl⟩, 0⟩)
        continue
      | .function .. => pure .function
      | _ => continue
    if names.any (fun r => r.1 == name && r.2.1 == kind) then
      throw (.unresolved ("duplicate published " ++ kind.word ++ " " ++ name))
    names := names.push (name, kind, ← b.id k)
  let kinds := [Kind.data, .implementation, .function, .contract]
  return ⟨kinds.toArray.flatMap (fun kind => names.filter (·.2.1 == kind)), methods⟩

end Solcore.Frontend.Prepared.Dispatch
