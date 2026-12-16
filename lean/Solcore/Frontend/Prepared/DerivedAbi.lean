import Solcore.Frontend.Prepared.Contract.Syntax
import Solcore.Frontend.Prepared.Dispatch.ABI

/-!
# The ABI implementations derived beside `Generic`

Where a module sees `ABIDeriving`, `ABIAttribs`, `ABIDecode`, `WordReader` and `ABIDecoder` by
those names, the compiler derives ABI implementations for each type whose `Generic`
implementation it derives (`hir-ty`'s `push_derived_abi_clauses`), unless the type's
representation mentions the type:
- `MethodFields<T>` under `MethodFields<shape>`, where std's `MethodFields` is loaded;
- `ABIAttribs<T>` under `p: ABIAttribs` for each type parameter `p`.

`Module.withDerivedAbi` puts their rows after the `Generic` ones: every `ABIAttribs`
implementation in type order, then every `MethodFields` one, as the compiler orders its document.
`DerivedAbi.impl` writes one as source syntax with the bodies the compiler writes (`specialize`'s
`sail/derived_storage.rs`, `sail/derived_abi_variants.rs`, `sail/derived_method_fields.rs`), to
be checked as an ordinary implementation. The syntax names std's declarations, so each name it
uses must denote std's declaration in the module (`Error.unnamed`).
-/

set_option autoImplicit false

namespace Solcore.Frontend.Prepared

open Syntax TypeSystem

namespace DerivedAbi

/-- Why a module's derived ABI implementations could not be formed. -/
inductive Error where
  | imports (errors : List ProgramImportError)
  /-- The syntax names `name`, which does not denote std's `expected` in the module. -/
  | unnamed (name expected : String) (span : SourceSpan)
  /-- `MethodFields`' shape rewrites a `()` inside a tuple type that a field reaches through an
  alias, whose parts the field does not spell. -/
  | aliasedUnit (span : SourceSpan)
  deriving Repr

/-- The names a module sees. -/
structure Scope where
  environment : ProgramEnvironment
  moduleId : Workspace.ModuleId
  imports : ProgramImports

private def Scope.named (scope : Scope) (space : ProgramDeclarationNamespace) (name : String) :
    List ProgramDeclaration :=
  let local_ := scope.environment.localDeclarationsNamed scope.moduleId space name
  if !local_.isEmpty then local_ else match space with
    | .type => scope.imports.typesNamed name
    | .trait => scope.imports.traitsNamed name
    | .value => scope.imports.valuesNamed name

/-- The one declaration `name` denotes, declared under that name. -/
private def Scope.unique? (scope : Scope) (space : ProgramDeclarationNamespace) (name : String) :
    Option ProgramDeclaration := do
  let [d] := scope.named space name | none
  guard (d.name == some name)
  return d

private def stdName (d : ProgramDeclaration) : String :=
  Dispatch.qualifiedName d.id.moduleId [d.name.getD ""]

/-- Whether `name` denotes std's `expected` in the module. -/
private def Scope.denotes (scope : Scope) (space : ProgramDeclarationNamespace) (name expected : String) :
    Bool :=
  match scope.named space name with
  | [] => false
  | ds => ds.all (stdName · == expected)

private def Scope.require (scope : Scope) (s : SourceSpan) (space : ProgramDeclarationNamespace)
    (name expected : String) : Except Error Unit :=
  unless scope.denotes space name expected do throw (.unnamed name expected s)

/-- A builtin type's name denotes the builtin unless the module declares or imports a type of
that name. -/
private def Scope.requireBuiltin (scope : Scope) (s : SourceSpan) (name : String) :
    Except Error Unit :=
  unless (scope.named .type name).isEmpty do throw (.unnamed name ("the builtin " ++ name) s)

/-- Whether the environment holds std's declaration `qualified`. -/
private def loaded (env : ProgramEnvironment) (qualified : String) : Bool :=
  env.declarations.any fun d => d.id.moduleId.library == .standard && stdName d == qualified

private def mentions (id : Resolved.DeclarationId) : Ty → Bool
  | .constructor (.declaration d) => d == id
  | .application f a | .function f a | .product f a | .mapping f a => mentions id f || mentions id a
  | .proxy t | .comptime t => mentions id t
  | _ => false

private def unitInside : Ty → Bool
  | .product a b => a == Ty.unit || b == Ty.unit || unitInside a || unitInside b
  | _ => false

private def tupleType (s : SourceSpan) : List TypeExpr → TypeExpr
  | [] => ⟨s, .tuple []⟩
  | [t] => t
  | t :: ts => ⟨s, .tuple [t, tupleType s ts]⟩

private def sumType (s : SourceSpan) : List TypeExpr → TypeExpr
  | [] => ⟨s, .tuple []⟩
  | [t] => t
  | t :: ts => Contract.namedType s "sum" [t, sumType s ts]

private def tupleValue (s : SourceSpan) (t : TypeExpr) : TypeExpr :=
  Contract.namedType s "TupleValue" [t]

private def fieldTypes (c : ProgramDataConstructorSignature) : List TypeExpr :=
  (c.source.value.fields.map (·.elements)).getD []

private def productTy : List Ty → Ty
  | [] => Ty.unit
  | [t] => t
  | t :: ts => .product t (productTy ts)

/-- The written parts of a right-nested product, part by part
(`MethodFieldsShape::declared_field`): `()` as `TupleValue<()>`, a written tuple by its parts,
anything else as written. Each step takes a part or a nesting of the written type. -/
private def declared (s : SourceSpan) : Nat → List TypeExpr → Ty → Except Error TypeExpr
  | _, [], _ => return ⟨s, .tuple []⟩
  | 0, written :: _, _ => throw (.aliasedUnit written.span)
  | fuel + 1, [written], ty =>
    if ty == Ty.unit then return tupleValue s ⟨s, .tuple []⟩ else
    match written.value with
    | .tuple elements => declared s fuel elements ty
    | _ => if unitInside ty then throw (.aliasedUnit written.span) else return written
  | fuel + 1, written :: rest, .product a b => do
    return ⟨s, .tuple [← declared s fuel [written] a, ← declared s fuel rest b]⟩
  | _ + 1, written :: _, _ => throw (.aliasedUnit written.span)

/-- `MethodFields`' shape: each constructor's fields (`()` for none), the constructors as nested
`sum`s, framed as `TupleValue` for one constructor. -/
def shape (s : SourceSpan) (adt : ProgramDataSignature) : Except Error TypeExpr := do
  let arms ← adt.constructors.mapM fun c =>
    if c.payloadTypes.isEmpty then pure ⟨s, .tuple []⟩
    else declared s 64 (fieldTypes c) (productTy c.payloadTypes)
  let sum := sumType s arms
  return if adt.constructors.length == 1 then tupleValue s sum else sum

/-- What the module sees of the compiler's derivation: `none` when it does not derive. -/
structure Source where
  scope : Scope
  /-- `ABIEncode` is visible: several constructors take the variant codec. -/
  encode : Bool

/-- The compiler's `visible_abi_clause_source`: the five declarations by name and kind. -/
def source? (env : ProgramEnvironment) (module : ProgramModule) : Except Error (Option Source) := do
  let imports ← (buildProgramImports env module.id).mapError .imports
  let scope : Scope := ⟨env, module.id, imports⟩
  let trait := fun name => (scope.unique? .trait name).any (·.kind == .trait)
  let data := (scope.unique? .type "ABIDecoder").any (·.kind == .enum)
  unless ["ABIDeriving", "ABIAttribs", "ABIDecode", "WordReader"].all trait && data do return none
  return some ⟨scope, trait "ABIEncode"⟩

/-- The plans of one type, in the families' order; empty when its representation mentions it.
`MethodFields` is planned only when `methodFields` is set. -/
def plans (env : ProgramEnvironment) (src : Source) (generic : Generic.Plan)
    (methodFields : Bool) : Except Error (List AbiPlan) := do
  let adt := generic.dataType
  if mentions adt.id generic.representation then return []
  let s := adt.source.span
  let count := adt.constructors.length
  let codec : AbiCodec :=
    if count == 1 && loaded env "std:std.ABITuple" then .tuple
    else if count ≥ 2 && src.encode then .variant else .bare
  let names : List (ProgramDeclarationNamespace × String × String) :=
    [(.trait, "ABIAttribs", "std:std.ABIAttribs"), (.type, "Proxy", "std:std.Proxy")] ++
    match codec with
    | .tuple => [(.type, "ABITuple", "std:std.ABITuple")]
    | .variant => [(.value, "and", "std:std.and"), (.value, "maxWord", "std:std.maxWord")]
    | .bare => []
  for (space, name, expected) in names do src.scope.require s space name expected
  for name in ["word", "bool"] ++ (if count ≥ 2 then ["sum"] else []) do
    src.scope.requireBuiltin s name
  let attribs : AbiPlan := ⟨.attribs, generic, codec, none⟩
  unless methodFields && loaded env "std:dispatch.MethodFields" do return [attribs]
  let shape ← shape s adt
  let names : List (ProgramDeclarationNamespace × String × String) :=
    [(.trait, "MethodFields", "std:dispatch.MethodFields"), (.type, "string", "std:std.string")]
  for (space, name, expected) in names do
    src.scope.require s space name expected
  if (adt.constructors.length == 1 || adt.constructors.any (·.payloadTypes.any (· == Ty.unit)) ||
      adt.constructors.any fun c => c.payloadTypes.any unitInside) then
    src.scope.require s .type "TupleValue" "std:dispatch.TupleValue"
  return [attribs, ⟨.methodFields, generic, codec, some shape⟩]

private def lit (s : SourceSpan) (n : Nat) : Expr := ⟨s, .literal ⟨s, .decimal (toString n)⟩⟩

private def add (s : SourceSpan) (a b : Expr) : Expr := ⟨s, .binary a ⟨s, .add⟩ b⟩

private def proxy (s : SourceSpan) (t : TypeExpr) : Expr := ⟨s, .proxy s t⟩

private def implMethod (s : SourceSpan) (name : String) (params : List (String × TypeExpr))
    (result : TypeExpr) (body : List Statement) : ImplMethod :=
  let parameters := params.map fun (n, t) => (⟨s, .typed none ⟨s, n⟩ t⟩ : FunctionParameter)
  let signature : FunctionSignature :=
    ⟨s, ⟨s, name⟩, none, ⟨s, parameters⟩, ⟨none, none⟩, some ⟨s, ⟨s, [result]⟩⟩, none⟩
  ⟨s, ⟨[], ⟨s, ⟨signature, ⟨s, body⟩, []⟩⟩⟩⟩

/-- `ABIAttribs`' two methods. A framed or bare codec asks the representation's
(`ABITuple<rep>` or `rep`). The variant codec's payloads are the constructors' field products:
`isStatic` is `and` of theirs, and `headSize` is `32 +` their widest head when static, else 32. -/
private def attribsMethods (s : SourceSpan) (plan : AbiPlan) (nominal : TypeExpr) :
    List ImplMethod :=
  let adt := plan.generic.dataType
  let reps := adt.constructors.map fun c => tupleType s (fieldTypes c)
  let ask := fun (name : String) (t : TypeExpr) => Contract.method s "ABIAttribs" name [proxy s t]
  let param := [("ty", Contract.namedType s "Proxy" [nominal])]
  let word := Contract.namedType s "word"
  let bool := Contract.namedType s "bool"
  let method := fun (name : String) (result : TypeExpr) (body : List Statement) =>
    implMethod s name param result body
  match plan.codec, reps with
  | .variant, first :: rest =>
    let isStatic := rest.foldl (fun acc r => Contract.call s "and" [acc, ask "isStatic" r])
      (ask "isStatic" first)
    let widest := rest.foldl (fun acc r => Contract.call s "maxWord" [acc, ask "headSize" r])
      (ask "headSize" first)
    let headSize : Statement := ⟨s, .ifThen isStatic ⟨s, [Contract.ret (add s (lit s 32) widest)]⟩
      (some ⟨s, [Contract.ret (lit s 32)]⟩)⟩
    [method "headSize" word [headSize], method "isStatic" bool [Contract.ret isStatic]]
  | codec, _ =>
    let wire := if codec == .tuple then Contract.namedType s "ABITuple" [tupleType s reps]
      else sumType s reps
    [method "headSize" word [Contract.ret (ask "headSize" wire)],
     method "isStatic" bool [Contract.ret (ask "isStatic" wire)]]

/-- `MethodFields.methodFields` asks the shape's. -/
private def methodFieldsMethods (s : SourceSpan) (shape nominal : TypeExpr) : List ImplMethod :=
  [implMethod s "methodFields" [("p", Contract.namedType s "Proxy" [nominal])]
    (Contract.namedType s "string")
    [Contract.ret (Contract.method s "MethodFields" "methodFields" [proxy s shape])]]

/-- A derived ABI implementation, as written syntax at its type's span. -/
def impl (plan : AbiPlan) : ImplDecl :=
  let source := plan.generic.dataType.source
  let s := source.span
  let parameters := (source.value.parameters.map fun ps => ps.elements.head :: ps.elements.tail).getD []
  let nominal := Contract.namedType s source.value.name.value
    (parameters.map fun p => Contract.namedType s p.value)
  let predicate := fun (subject : TypeExpr) (trait : String) =>
    (⟨s, subject, ⟨s, trait⟩, none⟩ : Predicate)
  let (trait, predicates, methods) := match plan.family, plan.shape with
    | .methodFields, some shape =>
      ("MethodFields", [predicate shape "MethodFields"], methodFieldsMethods s shape nominal)
    | _, _ =>
      ("ABIAttribs", parameters.map fun p => predicate (Contract.namedType s p.value) "ABIAttribs",
        attribsMethods s plan nominal)
  ⟨s, {
    defaultMarker := none
    genericParameters := source.value.parameters
    traitName := ⟨s, trait⟩
    headArguments := ⟨s, ⟨nominal, []⟩⟩
    whereClause := match predicates with
      | [] => none
      | p :: ps => some ⟨s, ⟨p, ps⟩⟩
    bodySpan := s
    methods }⟩

end DerivedAbi

/-- Append the derived ABI implementations after the `Generic` ones (`withGenerics`): every
`ABIAttribs` implementation in type order, then every `MethodFields` one.

`MethodFields` is left out unless `methodFields` is set: its assumption `MethodFields<shape>` is
no smaller than its head, so the signature checks refuse it by the Patterson condition (SC0213)
unless the module lifts it. The compiler's derived implementations are not instances and do not
meet that check; the checks here must leave derived implementations out of it first. -/
def Module.withDerivedAbi (m : Module) (env : ProgramEnvironment) (methodFields : Bool := false) :
    Except DerivedAbi.Error Module := do
  let m := { m with declarations := m.declarations.filter fun d => match d.head with
    | .derivedAbi _ => false | _ => true }
  let some src ← DerivedAbi.source? env m.written | return m
  let mut attribs := #[]
  let mut fields := #[]
  for d in m.declarations do
    let .genericImpl generic := d.head | continue
    for plan in ← DerivedAbi.plans env src generic methodFields do
      let row : Declaration := ⟨d.path.dropLast ++ ["impl#" ++ plan.family.name],
        ⟨⟨d.origin.key.anchor, some (.derivedAbi plan.family)⟩, d.origin.span⟩, .derivedAbi plan⟩
      if plan.family == .methodFields then fields := fields.push row else attribs := attribs.push row
  return { m with declarations := m.declarations ++ attribs.toList ++ fields.toList }

end Solcore.Frontend.Prepared
