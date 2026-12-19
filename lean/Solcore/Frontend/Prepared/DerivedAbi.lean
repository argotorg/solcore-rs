import Solcore.Frontend.Prepared.Contract.Syntax
import Solcore.Frontend.Prepared.Dispatch.ABI

/-!
# The ABI implementations derived beside `Generic`

Where a module sees std’s `ABIDeriving` and `Generic`, including through aliases and namespace
imports, the Rust compiler derives ABI implementations for each type whose `Generic` implementation
it derives (`hir-ty`'s `push_derived_abi_clauses`), unless the type's representation mentions the
type:
- `MethodFields<T>` under `MethodFields<shape>`, where std's `MethodFields` is loaded;
- `ABIAttribs<T>` under `p: ABIAttribs` for each type parameter `p`;
- `ABIEncode<T>` for several constructors where std’s `ABIEncode` is loaded (the variant codec, each
  constructor tagged by its signature), or for one constructor framed as std's `ABITuple`;
- `ABIDecode<ABIDecoder<T, reader>, T>` under `reader: WordReader` and each parameter's decoder.

`Module.withDerivedAbi` puts their rows after the `Generic` ones in the Rust compiler's SAIL order.
Each type's `ABIAttribs`, `ABIEncode` and `ABIDecode` come in type order, followed by all the
`MethodFields` rows. `DerivedAbi.impl` writes each implementation as source syntax for the ordinary
checker, with the bodies from `crates/specialize/src/specialize/sail/derived_storage.rs`,
`crates/specialize/src/specialize/sail/derived_abi_variants.rs` and
`crates/specialize/src/specialize/sail/derived_method_fields.rs`. The generated names select std's
definitions directly. Lean uses equivalent syntax where a body cannot be written directly:
- a constructor pattern names its type (`T.C(…)`), which the checker requires of source;
- `ABIDecode` fixes its decoder's type and its decoded value's type with typed `let`s.
-/

set_option autoImplicit false

namespace Solcore.Frontend.Prepared

open Syntax TypeSystem

namespace DerivedAbi

/-- Why a module's derived ABI implementations could not be formed. -/
inductive Error where
  | imports (errors : List ProgramImportError)
  /-- `MethodFields`' shape rewrites a `()` inside a tuple type that a field reaches through an
  alias, whose parts the field does not spell. -/
  | aliasedUnit (span : SourceSpan)
  deriving Repr

/-- The names a module sees. -/
structure Scope where
  environment : ProgramEnvironment
  moduleId : Workspace.ModuleId
  imports : ProgramImports

/-- The workspace can contain the entire standard library. Only the modules
reached from this program supply optional ABI definitions. -/
private def Scope.has (scope : Scope) (path name : String) (kind : ProgramDeclarationKind) : Bool :=
  let env := scope.environment
  let entry := env.sourceEntry?.getD scope.moduleId
  let reached := reachableProgramModules env entry
  env.declarations.any fun d =>
    d.id.moduleId.library == .standard && d.id.moduleId.path.render == path &&
      d.name == some name && d.kind == kind && reached.contains d.id.moduleId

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
  Contract.namedType s "$derive.dispatch.TupleValue" [t]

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

private def tySize : Ty → Nat
  | .application f a | .function f a | .product f a | .mapping f a => tySize f + tySize a + 1
  | .proxy t | .comptime t => tySize t + 1
  | _ => 1

/-- `MethodFields`' shape: each constructor's fields (`()` for none), the constructors as nested
`sum`s, framed as `TupleValue` for one constructor. Each step of `declared` takes a part or a
nesting of the payload's type, so its size bounds the steps. -/
def shape (s : SourceSpan) (adt : ProgramDataSignature) : Except Error TypeExpr := do
  let arms ← adt.constructors.mapM fun c =>
    if c.payloadTypes.isEmpty then pure ⟨s, .tuple []⟩
    else
      let ty := productTy c.payloadTypes
      declared s (2 * tySize ty + (fieldTypes c).length + 1) (fieldTypes c) ty
  let sum := sumType s arms
  return if adt.constructors.length == 1 then tupleValue s sum else sum

/-- What the module sees of the Rust compiler's derivation: `none` when it does not derive. -/
structure Source where
  scope : Scope
  /-- Std’s `ABIEncode` is loaded: several constructors take the variant codec. -/
  encode : Bool

/-- The layout and decoder definitions, in diagnostic order. The encoder is optional. -/
private def Scope.missingItem (scope : Scope) : Option String :=
  ["ABIAttribs", "ABIDecode", "WordReader", "ABIDecoder"].find? fun name =>
    !scope.has "std" name (if name == "ABIDecoder" then .enum else .trait)

private def Scope.marker (scope : Scope) : Bool :=
  (scope.imports.visibleStandardTrait? scope.environment scope.moduleId
    "ABIGeneric" "ABIDeriving").isSome

/-- Only the marker must be imported in addition to the representation trait.
The caller supplies the type's automatic representation plan. -/
def source? (env : ProgramEnvironment) (module : ProgramModule) : Except Error (Option Source) := do
  let imports ← (buildProgramImports env module.id).mapError .imports
  let scope : Scope := ⟨env, module.id, imports⟩
  unless scope.marker && scope.missingItem.isNone do return none
  return some ⟨scope, scope.has "std" "ABIEncode" .trait⟩

/-- Explain a missing ABI plan in the scope that could have derived it. -/
def missingReason (env : ProgramEnvironment) (id : Resolved.DeclarationId) : Option String := do
  let d ← env.declaration? id
  let name ← d.name
  let m ← env.modules.find? (·.id == id.moduleId)
  let imports ← (buildProgramImports env m.id).toOption
  let scope : Scope := ⟨env, m.id, imports⟩
  let generic ← (Generic.Scope.ofModule env m []).toOption
  if generic.excluded.contains name then
    return "manual or excluded Generic representations are not canonical ABI layouts"
  if generic.generic.isNone then
    let both := if scope.marker then "" else " and `ABIDeriving` from std.ABIGeneric"
    return "its defining module must import `Generic` from std.Generic" ++ both
  unless scope.marker do return "its defining module must import `ABIDeriving` from std.ABIGeneric"
  if let some item := scope.missingItem then
    return "compiler-owned ABI derivation requires std's `" ++ item ++ "`"
  return "compiler-owned ABIAttribs and ABIDecode evidence is not visible from the contract module"

/-- The plans of one type, in the families' order; empty when its representation mentions it. -/
def plans (_env : ProgramEnvironment) (src : Source) (generic : Generic.Plan) :
    Except Error (List AbiPlan) := do
  let adt := generic.dataType
  if mentions adt.id generic.representation then return []
  let s := adt.source.span
  let count := adt.constructors.length
  let codec : AbiCodec :=
    if count == 1 && src.scope.has "std" "ABITuple" .enum then .tuple
    else if count ≥ 2 && src.encode then .variant else .bare
  let framed := codec != .variant && src.scope.has "std" "ABITuple" .enum
  let signature := src.scope.has "dispatch" "SigString" .trait
  let codecs : List AbiPlan := [⟨.attribs, generic, codec, framed, none, signature⟩] ++
    (if codec == .variant || (codec == .tuple && src.encode) then [⟨.encode, generic, codec, framed, none, signature⟩]
      else []) ++ [⟨.decode, generic, codec, framed, none, signature⟩]
  unless src.scope.has "dispatch" "MethodFields" .trait do return codecs
  let shape ← shape s adt
  return codecs ++ [⟨.methodFields, generic, codec, framed, some shape, signature⟩]

private def lit (s : SourceSpan) (n : Nat) : Expr := ⟨s, .literal ⟨s, .decimal (toString n)⟩⟩

private def add (s : SourceSpan) (a b : Expr) : Expr := ⟨s, .binary a ⟨s, .add⟩ b⟩

private def proxy (s : SourceSpan) (t : TypeExpr) : Expr := ⟨s, .proxy s t⟩

private def implMethod (s : SourceSpan) (name : String) (params : List (String × TypeExpr))
    (result : TypeExpr) (body : List Statement) : ImplMethod :=
  let parameters := params.map fun (n, t) => (⟨s, .typed none ⟨s, n⟩ t⟩ : FunctionParameter)
  let signature : FunctionSignature :=
    ⟨s, ⟨s, name⟩, none, ⟨s, parameters⟩, ⟨none, none⟩, some ⟨s, ⟨s, [result]⟩⟩, none⟩
  ⟨s, ⟨[], ⟨s, ⟨signature, ⟨s, body⟩, []⟩⟩⟩⟩

/-- `ABIAttribs`' two methods. A non-variant codec asks the representation's, framed
(`ABITuple<rep>`) or not (`rep`). The variant codec's payloads are the constructors' field products:
`isStatic` is `and` of theirs, and `headSize` is `32 +` their widest head when static, else 32. -/
private def attribsMethods (s : SourceSpan) (plan : AbiPlan) (nominal : TypeExpr) :
    List ImplMethod :=
  let adt := plan.generic.dataType
  let reps := adt.constructors.map fun c => tupleType s (fieldTypes c)
  let ask := fun (name : String) (t : TypeExpr) => Contract.method s "$derive.std.ABIAttribs" name [proxy s t]
  let param := [("ty", Contract.namedType s "$derive.std.Proxy" [nominal])]
  let word := Contract.namedType s "word"
  let bool := Contract.namedType s "bool"
  let method := fun (name : String) (result : TypeExpr) (body : List Statement) =>
    implMethod s name param result body
  match plan.codec, reps with
  | .variant, first :: rest =>
    let isStatic := rest.foldl (fun acc r => Contract.call s "$derive.std.and" [acc, ask "isStatic" r])
      (ask "isStatic" first)
    let widest := rest.foldl (fun acc r => Contract.call s "$derive.std.maxWord" [acc, ask "headSize" r])
      (ask "headSize" first)
    let headSize : Statement := ⟨s, .ifThen isStatic ⟨s, [Contract.ret (add s (lit s 32) widest)]⟩
      (some ⟨s, [Contract.ret (lit s 32)]⟩)⟩
    [method "headSize" word [headSize], method "isStatic" bool [Contract.ret isStatic]]
  | _, _ =>
    let wire := if plan.framed then Contract.namedType s "$derive.std.ABITuple" [sumType s reps] else sumType s reps
    [method "headSize" word [Contract.ret (ask "headSize" wire)],
     method "isStatic" bool [Contract.ret (ask "isStatic" wire)]]

/-- `MethodFields.methodFields` asks the shape's. -/
private def methodFieldsMethods (s : SourceSpan) (shape nominal : TypeExpr) : List ImplMethod :=
  [implMethod s "methodFields" [("p", Contract.namedType s "$derive.std.Proxy" [nominal])]
    (Contract.namedType s "$derive.std.string")
    [Contract.ret (Contract.method s "$derive.dispatch.MethodFields" "methodFields" [proxy s shape])]]

private def str (s : SourceSpan) (text : String) : Expr :=
  ⟨s, .literal ⟨s, .string ("\"" ++ text ++ "\"")⟩⟩

private def binder (s : SourceSpan) (name : String) : Pattern := ⟨s, .binder ⟨s, name⟩⟩

/-- A constructor pattern, qualified by its type's name (`T.C(…)`) when `qualifier` is given. -/
private def ctorPattern (s : SourceSpan) (qualifier : Option String) (name : String) :
    List Pattern → Pattern
  | [] => ⟨s, .constructor none (qualifier.toList.map (⟨s, ·⟩)) ⟨s, name⟩ none⟩
  | p :: ps => ⟨s, .constructor none (qualifier.toList.map (⟨s, ·⟩)) ⟨s, name⟩ (some ⟨s, ⟨p, ps⟩⟩)⟩

private def productExpr (s : SourceSpan) : List Expr → Expr
  | [] => Contract.unit s
  | [e] => e
  | e :: es => ⟨s, .tuple ⟨s, [e, productExpr s es]⟩⟩

private def matchWith (s : SourceSpan) (scrutinee : Expr) (cases : List (Pattern × List Statement)) :
    Statement :=
  ⟨s, .matchWith ⟨s, ⟨scrutinee, []⟩⟩
    ⟨s, ⟨cases.map fun (p, body) => ⟨s, ⟨p, ⟨s, body⟩⟩⟩, none⟩⟩⟩

/-- The variant codec's `isStatic`: `and` of the payloads', folded from the left. -/
private def variantIsStatic (s : SourceSpan) (reps : List TypeExpr) : Expr :=
  let ask := fun (t : TypeExpr) => Contract.method s "$derive.std.ABIAttribs" "isStatic" [proxy s t]
  match reps with
  | [] => ask ⟨s, .tuple []⟩
  | first :: rest => rest.foldl (fun acc r => Contract.call s "$derive.std.and" [acc, ask r]) (ask first)

/-- The variant codec's inner head: `32 +` the payloads' widest head. -/
private def variantInnerHead (s : SourceSpan) (reps : List TypeExpr) : Expr :=
  let ask := fun (t : TypeExpr) => Contract.method s "$derive.std.ABIAttribs" "headSize" [proxy s t]
  match reps with
  | [] => lit s 32
  | first :: rest =>
    add s (lit s 32) (rest.foldl (fun acc r => Contract.call s "$derive.std.maxWord" [acc, ask r]) (ask first))

/-- A constructor's tag: `keccakLit("C(" + SigString.sigStr(@rep) + ")")`. -/
private def tag (s : SourceSpan) (ctor : String) (rep : TypeExpr) : Expr :=
  Contract.call s "$derive.std.keccakLit"
    [add s (add s (str s (ctor ++ "(")) (Contract.method s "$derive.dispatch.SigString" "sigStr" [proxy s rep]))
      (str s ")")]

/-- `ABIEncode.encodeInto`. One constructor frames the representation:
`ABIEncode.encodeInto(ABITuple(Generic.from(x)), basePtr, offset, tail)`. The variant codec
matches each constructor and encodes its fields' product after its tag with std's
`encodeVariant`; the fields are bound as `f0`, `f1`, … across the constructors. -/
private def encodeMethods (s : SourceSpan) (plan : AbiPlan) (nominal : TypeExpr) :
    List ImplMethod :=
  let adt := plan.generic.dataType
  let word := Contract.namedType s "word"
  let params := [("x", nominal), ("basePtr", word), ("offset", word), ("tail", word)]
  let rest := ["basePtr", "offset", "tail"].map (Contract.ident s)
  let body : List Statement := match plan.codec with
    | .variant =>
      let reps := adt.constructors.map fun c => tupleType s (fieldTypes c)
      let (cases, _) := adt.constructors.foldl (fun (acc : List (Pattern × List Statement) × Nat) c =>
        let (cases, next) := acc
        let names := (List.range (fieldTypes c).length).map fun i => "f" ++ toString (next + i)
        let rep := tupleType s (fieldTypes c)
        let encoded := Contract.call s "$derive.ABIGeneric.encodeVariant"
          ([tag s c.name rep, productExpr s (names.map (Contract.ident s)), variantIsStatic s reps,
            variantInnerHead s reps] ++ rest)
        (cases ++ [(ctorPattern s (some adt.source.value.name.value) c.name (names.map (binder s)),
            [Contract.ret encoded])],
          next + names.length)) ([], 0)
      [matchWith s (Contract.ident s "x") cases]
    | _ =>
      let framed := Contract.method s "$derive.std.ABITuple" "ABITuple" [Contract.method s "$derive.Generic.Generic" "from" [Contract.ident s "x"]]
      [Contract.ret (Contract.method s "$derive.std.ABIEncode" "encodeInto" (framed :: rest))]
  [implMethod s "encodeInto" params word body]

/-- `ABIDecode.decode` at `ABIDecoder<T, reader>`. Its decoder's type is fixed by a typed `let`, as
std writes it, since an expression cannot spell `ABIDecoder<rep, reader>(rdr)`: the Rust compiler's
body passes that constructor application directly. The decoded value's type is fixed by a second
one: with it open, std's `default impl<t, reader> ABIDecode<ABIDecoder<t, reader>,
t>` would decide the goal before `Generic.to` fixes it. One constructor or none decodes the wire
(`ABITuple<rep>` or `rep`) at the head offset; the variant codec reads the tag after `abiSumReader`
and decodes the matching payload at 32, injected into the representation's sums. -/
private def decodeMethods (s : SourceSpan) (plan : AbiPlan) (nominal : TypeExpr) :
    List ImplMethod :=
  let adt := plan.generic.dataType
  let word := Contract.namedType s "word"
  let readerT := Contract.namedType s "$reader"
  let decoder := fun (t : TypeExpr) => Contract.namedType s "$derive.std.ABIDecoder" [t, readerT]
  let params := [("ptr", decoder nominal), ("currentHeadOffset", word)]
  let reps := adt.constructors.map fun c => tupleType s (fieldTypes c)
  let decodeAt : String → TypeExpr → TypeExpr → Expr → Expr → (Expr → Expr) → List Statement :=
    fun local_ t decoded rdr offset k =>
      [Contract.bind s local_ (some (decoder t)) (some (Contract.method s "$derive.std.ABIDecoder" "ABIDecoder" [rdr])),
       Contract.bind s (local_ ++ "Value") (some decoded)
         (some (Contract.method s "$derive.std.ABIDecode" "decode" [Contract.ident s local_, offset])),
       Contract.ret (Contract.method s "$derive.Generic.Generic" "to" [k (Contract.ident s (local_ ++ "Value"))])]
  let body : List Statement := match plan.codec with
    | .variant =>
      let count := reps.length
      let inject := fun (i : Nat) (e : Expr) =>
        let inner := if i + 1 < count then Contract.call s "inl" [e] else e
        (List.range i).foldl (fun acc _ => Contract.call s "inr" [acc]) inner
      let arms := (adt.constructors.zip reps).zipIdx
      let dispatch := arms.foldr (fun ((c, rep), i) (otherwise : List Statement) =>
        let cond : Expr := ⟨s, .binary (Contract.ident s "tag") ⟨s, .equal⟩ (tag s c.name rep)⟩
        let yes := decodeAt ("decoder" ++ toString i) rep rep (Contract.ident s "sumRdr") (lit s 32)
          (inject i)
        [⟨s, .ifThen cond ⟨s, yes⟩ (some ⟨s, otherwise⟩)⟩])
        [Contract.ret (Contract.call s "$derive.std.absurd" [])]
      [Contract.bind s "sumRdr" none (some (Contract.call s "$derive.ABIGeneric.abiSumReader"
          [Contract.ident s "rdr", Contract.ident s "currentHeadOffset", variantIsStatic s reps])),
        Contract.bind s "tag" none (some (Contract.method s "$derive.std.WordReader" "read" [Contract.ident s "sumRdr"]))] ++
        dispatch
    | _ =>
      let rep := sumType s reps
      decodeAt "decoder" (if plan.framed then Contract.namedType s "$derive.std.ABITuple" [rep] else rep) rep
        (Contract.ident s "rdr") (Contract.ident s "currentHeadOffset") id
  [implMethod s "decode" params nominal
    [matchWith s (Contract.ident s "ptr") [(ctorPattern s (some "$derive.std.ABIDecoder") "ABIDecoder" [binder s "rdr"], body)]]]

/-- A derived ABI implementation, as written syntax at its type's span, with the Rust compiler's
conditions in its order. -/
def impl (plan : AbiPlan) : ImplDecl :=
  let source := plan.generic.dataType.source
  let s := source.span
  let parameters := (source.value.parameters.map fun ps => ps.elements.head :: ps.elements.tail).getD []
  let nominal := Contract.namedType s source.value.name.value
    (parameters.map fun p => Contract.namedType s p.value)
  let named := parameters.map fun p => Contract.namedType s p.value
  let predicate := fun (subject : TypeExpr) (trait : String) (args : List TypeExpr) =>
    (⟨s, subject, ⟨s, trait⟩, match args with
      | [] => none | a :: as => some ⟨s, ⟨a, as⟩⟩⟩ : Predicate)
  let each := fun (traits : List String) =>
    named.flatMap fun p => traits.map fun trait => predicate p trait []
  let readerT := Contract.namedType s "$reader"
  let (trait, head, predicates, methods, binders) :
      String × TypeExpr × List Predicate × List ImplMethod × List Identifier :=
    match plan.family, plan.shape with
    | .methodFields, some shape =>
      ("$derive.dispatch.MethodFields", nominal, [predicate shape "$derive.dispatch.MethodFields" []], methodFieldsMethods s shape nominal,
        parameters)
    | .encode, _ =>
      ("$derive.std.ABIEncode", nominal,
        each (if plan.codec == AbiCodec.variant && plan.hasSignature then ["$derive.std.ABIAttribs", "$derive.std.ABIEncode", "$derive.dispatch.SigString"]
          else ["$derive.std.ABIAttribs", "$derive.std.ABIEncode"]),
        encodeMethods s plan nominal, parameters)
    | .decode, _ =>
      let extra := match plan.codec with
        | .variant => if plan.hasSignature then ["$derive.dispatch.SigString", "$derive.std.ABIAttribs"] else []
        | .tuple => ["$derive.std.ABIAttribs"] | .bare => []
      ("$derive.std.ABIDecode", Contract.namedType s "$derive.std.ABIDecoder" [nominal, readerT],
        predicate readerT "$derive.std.WordReader" [] :: named.flatMap fun p =>
          predicate (Contract.namedType s "$derive.std.ABIDecoder" [p, readerT]) "$derive.std.ABIDecode" [p] ::
            extra.map fun trait => predicate p trait [],
        decodeMethods s plan nominal, parameters ++ [⟨s, "$reader"⟩])
    | _, _ => ("$derive.std.ABIAttribs", nominal, each ["$derive.std.ABIAttribs"], attribsMethods s plan nominal, parameters)
  let headArguments : NonemptyDelimitedList TypeExpr :=
    if plan.family == AbiFamily.decode then ⟨s, ⟨head, [nominal]⟩⟩ else ⟨s, ⟨head, []⟩⟩
  ⟨s, {
    defaultMarker := none
    genericParameters := match binders with
      | [] => none
      | b :: bs => some ⟨s, ⟨b, bs⟩⟩
    traitName := ⟨s, trait⟩
    headArguments
    whereClause := match predicates with
      | [] => none
      | p :: ps => some ⟨s, ⟨p, ps⟩⟩
    bodySpan := s
    methods }⟩

end DerivedAbi

/-- Append the derived ABI implementations after the `Generic` ones (`withGenerics`): each type's
`ABIAttribs`, `ABIEncode` and `ABIDecode` implementations in type order, then every
`MethodFields` one.

A tuple field reached through an alias can hide a unit component that the written shape
cannot express. Such a plan still fails with `aliasedUnit`.

A written implementation is compared with the visible derived heads. The
generated declarations themselves are exempt from the termination and orphan checks
(`derivedDeclaration`). Two would fail those checks: `MethodFields<T>`'s assumption `MethodFields<shape>` is no smaller than its
head (SC0213), and `ABIDecode<ABIDecoder<T, reader>, T>` has std's trait and std's `ABIDecoder` at
its subject's head (SC0246). -/
def Module.withDerivedAbi (m : Module) (env : ProgramEnvironment) :
    Except DerivedAbi.Error Module := do
  let m := { m with declarations := m.declarations.filter fun d => match d.head with
    | .derivedAbi _ => false | _ => true }
  let some src ← DerivedAbi.source? env m.written | return m
  let mut attribs := #[]
  let mut fields := #[]
  for d in m.declarations do
    let .genericImpl generic := d.head | continue
    let plans ← match DerivedAbi.plans env src generic with
      | .ok plans => pure plans
      | .error (.imports errors) => throw (.imports errors)
      | .error _ => pure []
    for plan in plans do
      let row : Declaration := ⟨d.path.dropLast ++ ["impl#" ++ plan.family.name],
        ⟨⟨d.origin.key.anchor, some (.derivedAbi plan.family)⟩, d.origin.span⟩, .derivedAbi plan⟩
      if plan.family == .methodFields then fields := fields.push row else attribs := attribs.push row
  return { m with declarations := m.declarations ++ attribs.toList ++ fields.toList }

end Solcore.Frontend.Prepared
