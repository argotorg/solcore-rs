import Solcore.Frontend.Prepared.Contract.Syntax
import Solcore.Frontend.Prepared.Dispatch.ABI

/-!
# The ABI implementations derived beside `Generic`

Where a module sees `ABIDeriving`, `ABIAttribs`, `ABIDecode`, `WordReader` and `ABIDecoder` by
those names, the compiler derives ABI implementations for each type whose `Generic`
implementation it derives (`hir-ty`'s `push_derived_abi_clauses`), unless the type's
representation mentions the type:
- `MethodFields<T>` under `MethodFields<shape>`, where std's `MethodFields` is loaded;
- `ABIAttribs<T>` under `p: ABIAttribs` for each type parameter `p`;
- `ABIEncode<T>` for several constructors where std’s `ABIEncode` is loaded (the variant codec, each
  constructor tagged by its signature), or for one constructor framed as std's `ABITuple`;
- `ABIDecode<ABIDecoder<T, reader>, T>` under `reader: WordReader` and each parameter's decoder.

`Module.withDerivedAbi` puts their rows after the `Generic` ones: each type's `ABIAttribs`,
`ABIEncode` and `ABIDecode` in type order, then every `MethodFields` one, as the compiler orders
its document.
`DerivedAbi.impl` writes one as source syntax with the bodies the compiler writes (`specialize`'s
`sail/derived_storage.rs`, `sail/derived_abi_variants.rs`, `sail/derived_method_fields.rs`), to
be checked as an ordinary implementation. The syntax names std's declarations, so each name it
uses must denote std's declaration in the module (`Error.unnamed`). Where the syntax cannot say
what the compiler's body says, it says the same another way:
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
  /-- The syntax names `name`, which does not denote std's `expected` in the module. -/
  | unnamed (name expected : String) (span : SourceSpan)
  /-- `MethodFields`' shape rewrites a `()` inside a tuple type that a field reaches through an
  alias, whose parts the field does not spell. -/
  | aliasedUnit (span : SourceSpan)
  /-- `ABIDecode`'s implementation binds `reader` after the type's parameters, one of which has
  that name. -/
  | readerParameter (span : SourceSpan)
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

/-- What the module sees of the compiler's derivation: `none` when it does not derive. -/
structure Source where
  scope : Scope
  /-- Std’s `ABIEncode` is loaded: several constructors take the variant codec. -/
  encode : Bool

/-- The compiler's `visible_abi_clause_source`: the five declarations by name and kind. -/
def source? (env : ProgramEnvironment) (module : ProgramModule) : Except Error (Option Source) := do
  let imports ← (buildProgramImports env module.id).mapError .imports
  let scope : Scope := ⟨env, module.id, imports⟩
  let trait := fun name => (scope.unique? .trait name).any (·.kind == .trait)
  let data := (scope.unique? .type "ABIDecoder").any (·.kind == .enum)
  unless ["ABIDeriving", "ABIAttribs", "ABIDecode", "WordReader"].all trait && data do return none
  return some ⟨scope, scope.has "std" "ABIEncode" .trait⟩

/-- The plans of one type, in the families' order; empty when its representation mentions it. -/
def plans (env : ProgramEnvironment) (src : Source) (generic : Generic.Plan) :
    Except Error (List AbiPlan) := do
  let adt := generic.dataType
  if mentions adt.id generic.representation then return []
  let s := adt.source.span
  let count := adt.constructors.length
  let codec : AbiCodec :=
    if count == 1 && loaded env "std:std.ABITuple" then .tuple
    else if count ≥ 2 && src.encode then .variant else .bare
  let framed := codec != .variant && loaded env "std:std.ABITuple"
  let names : List (ProgramDeclarationNamespace × String × String) :=
    [(.trait, "ABIAttribs", "std:std.ABIAttribs"), (.type, "Proxy", "std:std.Proxy"),
     (.trait, "ABIDecode", "std:std.ABIDecode"), (.type, "ABIDecoder", "std:std.ABIDecoder"),
     (.trait, "WordReader", "std:std.WordReader"), (.trait, "Generic", "std:Generic.Generic")] ++
    (if framed then [(.type, "ABITuple", "std:std.ABITuple")] else []) ++
    match codec with
    | .variant =>
      [(.value, "and", "std:std.and"), (.value, "maxWord", "std:std.maxWord"),
       (.value, "keccakLit", "std:std.keccakLit"), (.value, "encodeVariant", "std:ABIGeneric.encodeVariant"),
       (.value, "abiSumReader", "std:ABIGeneric.abiSumReader"), (.value, "absurd", "std:std.absurd")]
    | _ => []
  for (space, name, expected) in names do src.scope.require s space name expected
  for name in ["word", "bool"] ++ (if count ≥ 2 then ["sum"] else []) do
    src.scope.requireBuiltin s name
  let parameters := (adt.source.value.parameters.map fun ps => ps.elements.head :: ps.elements.tail).getD []
  if parameters.any (·.value == "reader") then throw (.readerParameter s)
  let signature := src.scope.has "dispatch" "SigString" .trait
  let codecs : List AbiPlan := [⟨.attribs, generic, codec, framed, none, signature⟩] ++
    (if codec == .variant || (codec == .tuple && src.encode) then [⟨.encode, generic, codec, framed, none, signature⟩]
      else []) ++ [⟨.decode, generic, codec, framed, none, signature⟩]
  -- The compiler derives `MethodFields` where its program holds std's `dispatch` module. Every
  -- std module is loaded here, so the module seeing std's `MethodFields` stands for that.
  unless src.scope.denotes .trait "MethodFields" "std:dispatch.MethodFields" do
    return codecs
  let shape ← shape s adt
  src.scope.require s .type "string" "std:std.string"
  if (adt.constructors.length == 1 || adt.constructors.any (·.payloadTypes.any (· == Ty.unit)) ||
      adt.constructors.any fun c => c.payloadTypes.any unitInside) then
    src.scope.require s .type "TupleValue" "std:dispatch.TupleValue"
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
  | _, _ =>
    let wire := if plan.framed then Contract.namedType s "ABITuple" [sumType s reps] else sumType s reps
    [method "headSize" word [Contract.ret (ask "headSize" wire)],
     method "isStatic" bool [Contract.ret (ask "isStatic" wire)]]

/-- `MethodFields.methodFields` asks the shape's. -/
private def methodFieldsMethods (s : SourceSpan) (shape nominal : TypeExpr) : List ImplMethod :=
  [implMethod s "methodFields" [("p", Contract.namedType s "Proxy" [nominal])]
    (Contract.namedType s "string")
    [Contract.ret (Contract.method s "MethodFields" "methodFields" [proxy s shape])]]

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
  let ask := fun (t : TypeExpr) => Contract.method s "ABIAttribs" "isStatic" [proxy s t]
  match reps with
  | [] => ask ⟨s, .tuple []⟩
  | first :: rest => rest.foldl (fun acc r => Contract.call s "and" [acc, ask r]) (ask first)

/-- The variant codec's inner head: `32 +` the payloads' widest head. -/
private def variantInnerHead (s : SourceSpan) (reps : List TypeExpr) : Expr :=
  let ask := fun (t : TypeExpr) => Contract.method s "ABIAttribs" "headSize" [proxy s t]
  match reps with
  | [] => lit s 32
  | first :: rest =>
    add s (lit s 32) (rest.foldl (fun acc r => Contract.call s "maxWord" [acc, ask r]) (ask first))

/-- A constructor's tag: `keccakLit("C(" + SigString.sigStr(@rep) + ")")`. -/
private def tag (s : SourceSpan) (ctor : String) (rep : TypeExpr) : Expr :=
  Contract.call s "keccakLit"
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
        let encoded := Contract.call s "encodeVariant"
          ([tag s c.name rep, productExpr s (names.map (Contract.ident s)), variantIsStatic s reps,
            variantInnerHead s reps] ++ rest)
        (cases ++ [(ctorPattern s (some adt.source.value.name.value) c.name (names.map (binder s)),
            [Contract.ret encoded])],
          next + names.length)) ([], 0)
      [matchWith s (Contract.ident s "x") cases]
    | _ =>
      let framed := Contract.call s "ABITuple" [Contract.method s "Generic" "from" [Contract.ident s "x"]]
      [Contract.ret (Contract.method s "$derive.std.ABIEncode" "encodeInto" (framed :: rest))]
  [implMethod s "encodeInto" params word body]

/-- `ABIDecode.decode` at `ABIDecoder<T, reader>`. Its decoder's type is fixed by a typed `let`,
as std writes it, since an expression cannot spell `ABIDecoder<rep, reader>(rdr)`: the compiler's
body passes that constructor application directly. The decoded value's type is fixed by a second
one: with it open, std's `default impl<t, reader> ABIDecode<ABIDecoder<t, reader>, t>` would
decide the goal before `Generic.to` fixes it. One constructor or none decodes the wire
(`ABITuple<rep>` or `rep`) at the head offset; the variant codec reads the tag after
`abiSumReader` and decodes the matching payload at 32, injected into the representation's sums. -/
private def decodeMethods (s : SourceSpan) (plan : AbiPlan) (nominal : TypeExpr) :
    List ImplMethod :=
  let adt := plan.generic.dataType
  let word := Contract.namedType s "word"
  let readerT := Contract.namedType s "reader"
  let decoder := fun (t : TypeExpr) => Contract.namedType s "ABIDecoder" [t, readerT]
  let params := [("ptr", decoder nominal), ("currentHeadOffset", word)]
  let reps := adt.constructors.map fun c => tupleType s (fieldTypes c)
  let decodeAt : String → TypeExpr → TypeExpr → Expr → Expr → (Expr → Expr) → List Statement :=
    fun local_ t decoded rdr offset k =>
      [Contract.bind s local_ (some (decoder t)) (some (Contract.call s "ABIDecoder" [rdr])),
       Contract.bind s (local_ ++ "Value") (some decoded)
         (some (Contract.method s "ABIDecode" "decode" [Contract.ident s local_, offset])),
       Contract.ret (Contract.method s "Generic" "to" [k (Contract.ident s (local_ ++ "Value"))])]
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
        [Contract.ret (Contract.call s "absurd" [])]
      [Contract.bind s "sumRdr" none (some (Contract.call s "abiSumReader"
          [Contract.ident s "rdr", Contract.ident s "currentHeadOffset", variantIsStatic s reps])),
        Contract.bind s "tag" none (some (Contract.method s "WordReader" "read" [Contract.ident s "sumRdr"]))] ++
        dispatch
    | _ =>
      let rep := sumType s reps
      decodeAt "decoder" (if plan.framed then Contract.namedType s "ABITuple" [rep] else rep) rep
        (Contract.ident s "rdr") (Contract.ident s "currentHeadOffset") id
  [implMethod s "decode" params nominal
    [matchWith s (Contract.ident s "ptr") [(ctorPattern s none "ABIDecoder" [binder s "rdr"], body)]]]

/-- A derived ABI implementation, as written syntax at its type's span, with the compiler's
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
  let readerT := Contract.namedType s "reader"
  let (trait, head, predicates, methods, binders) :
      String × TypeExpr × List Predicate × List ImplMethod × List Identifier :=
    match plan.family, plan.shape with
    | .methodFields, some shape =>
      ("MethodFields", nominal, [predicate shape "MethodFields" []], methodFieldsMethods s shape nominal,
        parameters)
    | .encode, _ =>
      ("$derive.std.ABIEncode", nominal,
        each (if plan.codec == AbiCodec.variant && plan.hasSignature then ["ABIAttribs", "$derive.std.ABIEncode", "$derive.dispatch.SigString"]
          else ["ABIAttribs", "$derive.std.ABIEncode"]),
        encodeMethods s plan nominal, parameters)
    | .decode, _ =>
      let extra := match plan.codec with
        | .variant => if plan.hasSignature then ["$derive.dispatch.SigString", "ABIAttribs"] else []
        | .tuple => ["ABIAttribs"] | .bare => []
      ("ABIDecode", Contract.namedType s "ABIDecoder" [nominal, readerT],
        predicate readerT "WordReader" [] :: named.flatMap fun p =>
          predicate (Contract.namedType s "ABIDecoder" [p, readerT]) "ABIDecode" [p] ::
            extra.map fun trait => predicate p trait [],
        decodeMethods s plan nominal, parameters ++ [⟨s, "reader"⟩])
    | _, _ => ("ABIAttribs", nominal, each ["ABIAttribs"], attribsMethods s plan nominal, parameters)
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

A type whose plans this derivation cannot write gets none, as before it was taken on the source
checks' route: a std name the module does not spell as std's (`unnamed`), a `()` inside a tuple a
field reaches through an alias (`aliasedUnit`), or a parameter named `reader`. The compiler derives
them; a program that needs that evidence is refused where it is needed.

The compiler's derived implementations are solver clauses, not instances, and meet no instance
check; the signature checks leave derived declarations out likewise (`derivedDeclaration`). Two
would not pass them: `MethodFields<T>`'s assumption `MethodFields<shape>` is no smaller than its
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
