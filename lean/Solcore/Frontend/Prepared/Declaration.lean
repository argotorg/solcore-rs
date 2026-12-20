import Solcore.Frontend.Prepared.Generic

/-! Declaration heads and source anchors of a prepared module. -/

set_option autoImplicit false

namespace Solcore.Frontend.Prepared

open Syntax

/-- An index into the written module, independent of byte offsets and body contents. -/
structure Anchor where
  item : Nat
  member : Option Nat := none
  deriving Repr, DecidableEq

/-- The ABI implementations the Rust compiler derives beside a `Generic` one. -/
inductive AbiFamily where
  | attribs | encode | decode | methodFields
  deriving Repr, DecidableEq

/-- The family's name in the Rust compiler's published origins and paths (`impl#AbiAttribs`). -/
def AbiFamily.name : AbiFamily → String
  | .attribs => "AbiAttribs"
  | .encode => "AbiEncode"
  | .decode => "AbiDecode"
  | .methodFields => "MethodFields"

inductive GeneratedKind where
  | dispatchName | sigStringImpl | sigStringMethod | fieldRef
  | constructorInit | copyArguments | deployment | runtime
  | genericImpl | genericFrom | genericTo
  | dispatchAdapter
  | derivedAbi (family : AbiFamily)
  deriving Repr, DecidableEq

/-- Generated siblings of a written declaration have distinct keys even if the
published spelling of one of them is also a legal source identifier. -/
structure Key where
  anchor : Anchor
  generated : Option GeneratedKind := none
  deriving Repr, DecidableEq

structure Origin where
  key : Key
  span : SourceSpan
  deriving Repr

structure FieldPlace where
  field : ContractField
  preceding : List TypeExpr
  deriving Repr

/-- The exact storage layout prefix, including its trailing unit. The checker
and generated source use the same type tree. -/
def FieldPlace.layout {M : Type → Type} [Monad M] {α : Type} (place : FieldPlace)
    (resolve : TypeExpr → M α) (pair : α → α → α) (unit : α) : M α := do
  return (← place.preceding.mapM resolve).foldr pair unit

/-- Argument to StorageSize.size, after the defining scope resolves each field type. -/
def FieldPlace.offsetType {ε : Type} (place : FieldPlace)
    (resolve : TypeExpr → Except ε TypeSystem.Ty) : Except ε TypeSystem.Ty :=
  place.layout resolve TypeSystem.Ty.product TypeSystem.Ty.unit

/-- An initializer expression retains its field's lexical parent. Constructor
parameters enter scope only in the written block following these assignments. -/
structure FieldAssignment where
  field : Anchor
  name : Identifier
  value : Expr
  deriving Repr

def FieldAssignment.target (a : FieldAssignment) : Key := ⟨a.field, some .fieldRef⟩

def FieldAssignment.scope (a : FieldAssignment) : Key := ⟨⟨a.field.item, none⟩, none⟩

structure InitializerPlan where
  assignments : List FieldAssignment
  constructor : Option ConstructorDecl
  deriving Repr

structure MethodRow where
  member : Anchor
  signature : FunctionSignature
  /-- Overloads share the name type and its SigString instance. -/
  nameType : Key
  deriving Repr

structure RuntimePlan where
  methods : List MethodRow
  fallback : Option (Anchor × FallbackDecl)
  deriving Repr

/-- How an adapter converts one position between its type in the method (native) and its type in the
adapter (wire), as in the Rust compiler's `ValueConversion`. -/
inductive UnitConversion where
  | identity
  /-- The native `t` travels as `TupleValue<t'>`, `t'` converted from `t` by `inner`. -/
  | wrap (inner : UnitConversion)
  /-- A pair converted component by component. -/
  | product (left right : UnitConversion)
  /-- A written `TupleValue<t>` whose `t` is converted by `inner`. -/
  | rewrap (inner : UnitConversion)
  deriving Repr, BEq, Inhabited

def UnitConversion.isIdentity : UnitConversion → Bool
  | .identity => true
  | _ => false

/-- A public method whose ABI positions travel as `TupleValue<t>`: how the adapter converts each
argument and each written result, in order. Converted results replace the method's result list. -/
structure AdapterPlan where
  method : Key
  arguments : List UnitConversion
  results : List UnitConversion
  deriving Repr

inductive Body where
  | written (block : Block) (comptimeLets : List SourceSpan)
  | fieldRef (place : FieldPlace)
  | sigString (methodName : String)
  | initializer (plan : InitializerPlan)
  | copyArguments (constructor : Option ConstructorDecl)
  | deployment (initializer copier : Key) (payable : Bool)
  | runtime (dispatch : RuntimePlan)
  | adapter (plan : AdapterPlan)
  deriving Repr

/-- How a derived codec reaches its type's representation: the one constructor's fields framed
as std's `ABITuple`, each of several constructors tagged by its signature, or the whole
representation (`bare`: several constructors where std's `ABIEncode` is absent). -/
inductive AbiCodec where
  | tuple | variant | bare
  deriving Repr, DecidableEq

/-- A derived ABI implementation of the type `generic` plans. `shape` is `MethodFields`'
assumption, as written: each constructor's fields with every `()` as `TupleValue<()>`, the
constructors as nested `sum`s, framed as `TupleValue` for one constructor. -/
structure AbiPlan where
  family : AbiFamily
  generic : Generic.Plan
  codec : AbiCodec
  /-- The non-variant bodies reach the representation framed as std's `ABITuple`, which the Rust
  compiler does wherever `ABITuple` is loaded, a bare codec included. -/
  framed : Bool
  shape : Option TypeExpr := none
  hasSignature : Bool := false
  deriving Repr

/-- Source items keep their full syntax (including impl methods and trait
signatures). A generated function has a real signature and a body recipe. -/
inductive Head where
  | source (item : TopItem)
  /-- The effective runtime can be either a written member or a generated body. -/
  | contract (decl : ContractDecl) (runtime : Key)
  | localAlias (decl : TypeAliasDecl)
  | localData (decl : EnumDecl)
  | genericImpl (plan : Generic.Plan)
  | genericMethod (plan : Generic.Plan) (direction : Generic.Direction)
  | derivedAbi (plan : AbiPlan)
  | nameType
  | sigStringImpl (subject method : Key)
  | function (signature : FunctionSignature) (body : Body)
  deriving Repr

structure Declaration where
  /-- Name components inside the module. Source impls acquire their display
  name from their resolved head. -/
  path : List String
  origin : Origin
  head : Head
  deriving Repr

/-- The written file and the complete declaration order before body resolution. -/
structure Module where
  written : ProgramModule
  declarations : List Declaration
  deriving Repr

def Module.find? (m : Module) (key : Key) : Option Declaration :=
  m.declarations.find? fun d => decide (d.origin.key = key)

/-- Contract fields visible to an initializer or member, including later fields. -/
def Module.fieldNamed? (m : Module) (scope : Key) (name : String) : Option Declaration :=
  m.declarations.find? fun d => d.origin.key.anchor.item == scope.anchor.item &&
    match d.head with
    | .function _ (.fieldRef place) => place.field.value.name.value == name
    | _ => false

/-- Written public rows in source order, including a public runtime main.
The contract head supplies the effective runtime key. -/
def Module.publicMembers (m : Module) (contract : Key) : List (Key × FunctionSignature) :=
  m.declarations.filterMap fun d => do
    guard (d.origin.key.anchor.item == contract.anchor.item && d.origin.key.anchor.member.isSome &&
      d.origin.key.generated.isNone)
    let .function sig (.written ..) := d.head | none
    guard (sig.modifiers.publicMarker.isSome && sig.name.value != "fallback")
    return (d.origin.key, sig)

/-- The identity and declaration of the contract's written fallback. -/
def Module.fallbackMember? (m : Module) (contract : Key) : Option (Key × FallbackDecl) := do
  let d ← m.find? contract
  let .contract source _ := d.head | none
  source.value.members.zipIdx.findSome? fun (member, i) => match member.value with
    | .fallback f => some (⟨⟨contract.anchor.item, some i⟩, none⟩, f)
    | _ => none

inductive PublishedOrigin where
  | source
  | generated (kind : String) (owner : List String)
  deriving Repr, DecidableEq

/-- Provenance at the publication boundary. SAIL leaves name-type provenance
off the ADT and publishes both initializer forms with source origin. The
internal key and span retain those distinctions. -/
def Module.publishedOrigin (m : Module) (d : Declaration) : Option PublishedOrigin := do
  let some gen := d.origin.key.generated | match d.head with
    | .contract .. | .source { value := .enum _, .. }
    | .source { value := .trait _, .. } | .localData _ => none
    | _ => return .source
  let item ← m.written.source.items[d.origin.key.anchor.item]?
  let owner := match item.value with
    | .contract c => [c.value.name.value]
    | .enum e => [e.value.name.value]
    | _ => []
  match gen with
  | .fieldRef => return .generated "fieldRef" d.path.dropLast
  | .sigStringImpl => return .generated "ContractDispatchSigStringInstance" owner
  | .sigStringMethod => return .generated "ContractDispatchSigStringMethod" owner
  | .copyArguments => return .generated "ContractConstructorCopyArguments" owner
  | .deployment => return .generated "ContractDeploymentMain" owner
  | .runtime => return .generated "ContractDispatchMain" owner
  | .dispatchAdapter => return .generated "ContractDispatchAdapter" owner
  | .genericImpl => return .generated "DerivedGeneric" d.path.dropLast
  | .genericFrom | .genericTo => return .generated "DerivedGeneric" d.path.dropLast.dropLast
  | .derivedAbi family => return .generated ("Derived" ++ family.name) d.path.dropLast
  | .dispatchName => none
  | .constructorInit => return .source

/-- For native signatures retain the existing IDs of written top-level items.
All other IDs lie in a disjoint range and are allocated before checking. -/
def Module.declarationId? (m : Module) (key : Key) : Option Resolved.DeclarationId := do
  let i ← m.declarations.findIdx? fun d => decide (d.origin.key = key)
  return ⟨m.written.id, if key.generated.isNone && key.anchor.member.isNone
    then key.anchor.item else m.written.source.items.length + i⟩

/-- A local type binds the enclosing parameters before its written ones, as a
member function does. A shadowed outer slot still has its original position. -/
private def Module.inContract (m : Module) (key : Key) (d : ProgramDeclaration) :
    ProgramDeclaration :=
  match m.written.source.items[key.anchor.item]? with
  | some { value := .contract c, .. } =>
    let params := (c.value.genericParameters.map (·.elements.toList)).getD []
    let outer := params.zipIdx.map fun (p, i) =>
      if d.genericParameters.contains p.value then "$outer" ++ toString i else p.value
    {d with genericParameters := outer ++ d.genericParameters}
  | _ => d

/-- The native data head for type resolution, including a constructorless
dispatch-name type. Input spans remain anchored in the written file.
Contract-local heads belong in the scope of the owning contract. -/
def Module.dataHead? (m : Module) (d : Declaration) : Option ProgramDeclaration := do
  let e ← match d.head with
    | .localData e | .source { value := .enum e, .. } => some e
    | .nameType => do
      let name ← d.path.getLast?
      let s := d.origin.span
      pure (⟨s, ⟨none, ⟨s, name⟩, none, s, []⟩⟩ : EnumDecl)
    | _ => none
  let declId ← m.declarationId? d.origin.key
  let item := TopItem.mk d.origin.span [] (.enum e)
  let head ← programDeclarationOfTopItem? m.written.id declId.declarationIndex item
  match d.head with
  | .localData _ => return m.inContract d.origin.key head
  | _ => return head

/-- Reconstitute a native declaration without printing syntax. Contract
parameters enclose the member's own parameters. -/
def Module.functionDecl (m : Module) (d : Declaration) (sig : FunctionSignature)
    (block : Block) (lets : List SourceSpan) (id : Resolved.DeclarationId) : ProgramDeclaration :=
  let source := FunctionDeclValue.mk sig block lets
  let item := TopItem.mk d.origin.span [] (.function ⟨d.origin.span, source⟩)
  let params := (sig.genericParameters.map fun ps => ps.elements.toList.map (·.value)).getD []
  let outer := match m.written.source.items[d.origin.key.anchor.item]? with
    | some { value := .contract c, .. } =>
      (c.value.genericParameters.map fun ps => ps.elements.toList.map (·.value)).getD []
    | _ => []
  ⟨id, .function, some .value, some sig.name.value, outer ++ params, item⟩

/-- Additional types brought into the caller's scope by preparation. -/
def Module.additionalType? (m : Module) (caller : Key) (d : Declaration) :
    Option ProgramDeclaration := do
  if d.origin.key.generated == some .dispatchName then return ← m.dataHead? d
  guard (d.origin.key.anchor.item == caller.anchor.item)
  match d.head with
  | .localData _ => m.dataHead? d
  | .localAlias a =>
    let id ← m.declarationId? d.origin.key
    let head ← programDeclarationOfTopItem? m.written.id id.declarationIndex ⟨a.span, [], .typeAlias a⟩
    return m.inContract d.origin.key head
  | _ => none

/-- `env` as the members of `caller`'s contract see its types: the contract's local types and
aliases (and the dispatch name types) in place of their top-level forms. A local type shadows a type
of the module of its name, the contract itself included, as the Rust compiler looks in the
contract's scope first; the shadowed declaration stays, unnamed, for the lookups by identity. -/
def Module.localTypeScope (m : Module) (env : ProgramEnvironment) (caller : Key) : ProgramEnvironment :=
  let data := m.declarations.filterMap (m.additionalType? caller)
  let ids := data.map (·.id)
  let names := data.filterMap (·.name)
  let shadowed := fun (f : ProgramDeclaration) => f.id.moduleId == m.written.id &&
    f.nameSpace == some .type && f.name.any names.contains
  { env with declarations := ((env.declarations.filter (!ids.contains ·.id)).map fun f =>
      if shadowed f then { f with name := none } else f) ++ data }

private def Declaration.sourceFunctionName? (d : Declaration) : Option String := do
  guard d.origin.key.generated.isNone
  let .function sig _ := d.head | none
  return sig.name.value

/-- Visible written functions in declaration order. A contract term of a given
name shadows the module's overload set of that name. Compiler-private calls
look up their key. -/
def Module.functionsInScope (m : Module) (caller : Key) : List Declaration :=
  let members := m.declarations.filterMap fun d =>
    if d.origin.key.anchor.member.isSome && d.origin.key.anchor.item == caller.anchor.item then
      d.sourceFunctionName?
    else none
  m.declarations.filter fun d => d.sourceFunctionName?.any fun name =>
    if d.origin.key.anchor.member.isNone then !members.contains name
    else d.origin.key.anchor.item == caller.anchor.item

def Module.functionsNamed (m : Module) (caller : Key) (name : String) : List Declaration :=
  (m.functionsInScope caller).filter (·.sourceFunctionName? == some name)

end Solcore.Frontend.Prepared
