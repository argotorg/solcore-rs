import Solcore.Frontend.Prepared.Declaration
import Solcore.Abi.StaticWord
import Lean.Data.Json.Basic

/-! External method signatures at the full-source boundary. -/

set_option autoImplicit false

namespace Solcore.Frontend.Prepared.Dispatch

open TypeSystem

def qualifiedName (moduleId : Workspace.ModuleId) (path : List String) : String :=
  let lib := match moduleId.library with
    | .main => "main" | .standard => "std" | .external n => n.segment.text
  lib ++ ":" ++ ".".intercalate (moduleId.path.segments.map (·.text) ++ path)

inductive Position where
  | argument | result | constructorArgument
  deriving BEq, Repr

inductive Error where
  | unsupportedABI (position : Position) (span : Syntax.SourceSpan) (reason : String)
  | duplicateSignature (signature : String) (first second : Anchor)
  | selectorCollision (selector first second : String)
  | unresolved (reason : String)
  deriving Repr

/-- Only definition-side automatic Generic plans with visible derived ABI evidence
belong in this table. The representation can refer to its ADT's rigid parameters. -/
structure ABIContext where
  typeName : Resolved.DeclarationId → Option String
  derived : List Generic.Plan := []
  missing : Resolved.DeclarationId → Option String := fun _ => none

private inductive Shape where
  | scalar (name : String) | unit | product (left right : Shape)
  | nominal (id : Resolved.DeclarationId) (args : List Shape)
  | param (id : TypeParameterId) | unknown
  deriving BEq, Inhabited

private def shape : Ty → Shape
  | .constructor (.builtin .word) => .scalar "uint256"
  | .constructor (.builtin .bool) => .scalar "bool"
  | .constructor (.builtin .string) => .scalar "string"
  | .constructor (.builtin .unit) => .unit
  | .constructor (.declaration id) => .nominal id []
  | .application f a => match shape f with
    | .nominal id args => .nominal id (args ++ [shape a])
    | _ => .unknown
  | .product a b => .product (shape a) (shape b)
  | .parameter p => .param p
  | _ => .unknown

private def Shape.subst (binders : List (TypeParameterId × Shape)) : Shape → Shape
  | .param p => (binders.lookup p).getD (.param p)
  | .product a b => .product (a.subst binders) (b.subst binders)
  | .nominal id args => .nominal id (args.attach.map fun ⟨a, _⟩ => a.subst binders)
  | s => s
termination_by s => s
decreasing_by all_goals simp_wf; all_goals first | omega | (have := List.sizeOf_lt_of_mem ‹_›; omega)

private def Shape.isProduct : Shape → Bool
  | .product .. => true | _ => false

/-- A product's ABI fields: its right spine. A product in a head position is one
field; the last element continues the field list. -/
private def Shape.spine : Shape → List Shape
  | .product a b => a :: b.spine
  | s => [s]

/-- The fields of a single-constructor or tagged representation as written in
the data declaration, before its parameters are instantiated. -/
private inductive Fields where
  | native (s : Shape) | writtenUnit | product (left right : Fields) | sum (left right : Fields)

private def Fields.ofDeclared : Shape → Fields
  | .unit => .writtenUnit
  | .product a b => .product (Fields.ofDeclared a) (Fields.ofDeclared b)
  | s => .native s

private def Fields.ofPlan (plan : Generic.Plan) : Fields :=
  let arms := plan.dataType.constructors.map fun c =>
    if c.payloadTypes.isEmpty then Fields.native .unit
    else Fields.ofDeclared (shape (Ty.productMany c.payloadTypes))
  match arms.getLast? with
  | none => .native .unit
  | some last => arms.dropLast.foldr .sum last

/-- A JSON ABI type: a one-constructor data type is a tuple shown as a struct. -/
inductive ABIType where
  | named (name : String) | tuple | struct (name : String) | array (element : ABIType)
  deriving BEq, Repr

def ABIType.display : ABIType → String
  | .named n => n | .tuple | .struct _ => "tuple" | .array e => e.display ++ "[]"

def ABIType.internal : ABIType → String
  | .struct n => "struct " ++ n | .array e => e.internal ++ "[]" | t => t.display

def ABIType.hasComponents : ABIType → Bool
  | .tuple | .struct _ => true | .array e => e.hasComponents | .named _ => false

structure ABIParam where
  name : String
  type : ABIType
  components : List ABIParam
  deriving Repr

def ABIParam.toJson : ABIParam → Lean.Json
  | ⟨name, type, components⟩ =>
    let base := [("internalType", Lean.Json.str type.internal), ("name", .str name), ("type", .str type.display)]
    .mkObj (if type.hasComponents then
      base ++ [("components", .arr (components.attach.map fun ⟨c, _⟩ => c.toJson).toArray)] else base)
termination_by p => p
decreasing_by all_goals simp_wf; all_goals (have := List.sizeOf_lt_of_mem ‹_›; omega)

/-- Where a unit may stand: a by-value position and an array element accept `()`;
a member of a tuple inside an array element does not. -/
private inductive Context where
  | byValue | productMember | arrayElement

private def Context.member : Context → Context
  | .byValue => .byValue | _ => .productMember

private def Context.admitsUnit : Context → Bool
  | .productMember => false | _ => true

private structure Walk where
  ctx : ABIContext
  pos : Position
  span : Syntax.SourceSpan

private def Walk.bad (w : Walk) (why : String) : Error := .unsupportedABI w.pos w.span why

private def unitMember : String :=
  "() (an explicit unit component in this layout requires TupleValue<()>; a unit array element has zero size)"

private def scalarName? (qualified : String) : Option String := do
  let [moduleName, leaf] := qualified.splitOn "." | none
  if moduleName == "std:std" && ["address","bytes4","bytes32","uint256"].contains leaf then return leaf
  let fixed ← FixedInteger.ofName? leaf
  guard (moduleName == (if fixed.signed then "std:signed" else "std:unsigned") &&
    (fixed.signed || fixed.width != .w256))
  return leaf

private def unitsAdmitted (w : Walk) (ctx : Context) : Shape → Except Error Unit
  | .unit => unless ctx.admitsUnit do throw (w.bad unitMember)
  | .product a b => do unitsAdmitted w ctx a; unitsAdmitted w ctx b
  | _ => pure ()

/-- A unit inside a tuple must be admitted by the position, at every depth. -/
private def validateMembers (w : Walk) (ctx : Context) (elems : List Shape) : Except Error Unit :=
  elems.forM (unitsAdmitted w ctx)

/-- The fields `TupleValue<t>` publishes: none for `()`, the halves of a pair, else `t`. -/
private def tupleValueFields : Shape → List Shape
  | .unit => []
  | .product a b => [a, b]
  | s => [s]

/-- The canonical std containers and locations at the boundary. -/
private inductive Container where
  | array (element : Shape) (calldata : Bool)
  | named (name : String)
  | none

private def container (w : Walk) (n : String) (args : List Shape) : Except Error Container := do
  let name := fun (s : Shape) => match s with
    | .nominal id _ => w.ctx.typeName id | _ => Option.none
  match n, args with
  | "std:std.memory", [.scalar "string"] => return .named "string"
  | "std:std.memory", [.nominal inner []] =>
    if w.ctx.typeName inner == some "std:std.bytes" then return .named "bytes"
    throw (w.bad (n ++ " (only memory<string>, memory<bytes> and memory arrays `T[]` have canonical ABI evidence)"))
  | "std:std.memory", [s@(.nominal _ [elem])] =>
    if name s == some "std:std.DynArray" then return .array elem false
    throw (w.bad (n ++ " (only memory<string>, memory<bytes> and memory arrays `T[]` have canonical ABI evidence)"))
  | "std:std.calldata", [s@(.nominal _ [elem])] =>
    unless name s == some "std:std.array" do
      throw (w.bad (n ++ " (only calldata<array<t>> has canonical external ABI evidence)"))
    if w.pos == .result then throw (w.bad "calldata array result")
    return .array elem true
  | "std:std.memory", _ | "std:std.calldata", _ | "std:std.storage", _ | "std:std.mapping", _ =>
    throw (w.bad (n ++ " values are not supported by the canonical external ABI"))
  | _, _ => return .none

private def Shape.sourceName (ctx : ABIContext) : Shape → String
  | .scalar "uint256" => "word"
  | .scalar n => n
  | .unit => "()"
  | .product a b => "(" ++ a.sourceName ctx ++ ", " ++ b.sourceName ctx ++ ")"
  | .nominal id args =>
    let name := ((ctx.typeName id).getD "").splitOn "." |>.getLastD ""
    if args.isEmpty then name
    else name ++ "<" ++ ", ".intercalate (args.attach.map fun ⟨a, _⟩ => a.sourceName ctx) ++ ">"
  | .param _ | .unknown => "?"
termination_by s => s
decreasing_by all_goals simp_wf; all_goals first | omega | (have := List.sizeOf_lt_of_mem ‹_›; omega)

/-- The nesting a walk may reach: each step into a type or a data type's fields uses one. -/
def abiDepth : Nat := 256

private def tooDeep (w : Walk) : Error := w.bad s!"ABI type nested deeper than {abiDepth} levels"

private def ownedPlan (w : Walk) (stack : List Shape) (id : Resolved.DeclarationId) (args : List Shape) :
    Except Error Generic.Plan := do
  let n := (w.ctx.typeName id).getD "?"
  if n.startsWith "std:" then throw (w.bad (n ++ " has no canonical external ABI evidence"))
  let some plan := w.ctx.derived.find? (·.dataType.id == id)
    | throw (w.bad (n ++ " (" ++ (w.ctx.missing id).getD
        "user-defined ADTs without derived ABI evidence are not supported by the canonical external ABI" ++ ")"))
  unless args.length == plan.dataType.parameters.length do throw (w.bad n)
  if stack.contains (.nominal id args) then throw (w.bad (n ++ " (recursive ADTs have no finite external ABI signature)"))
  return plan

mutual

/-- The signature text of a by-value position (`signature_type_string`). -/
private def sigValue (w : Walk) (stack : List Shape) : Nat → Context → Shape → Except Error String
  | 0, _, _ => throw (tooDeep w)
  | fuel + 1, ctx, s => do
    if s matches .unit && ctx.admitsUnit then return "()"
    match s with
    | .scalar n => return n
    | .unit => throw (w.bad unitMember)
    | .product a b => sigTuple w stack fuel ctx [a, b]
    | .nominal id args => do
      let some n := w.ctx.typeName id | throw (w.bad "unknown ABI type identity")
      if n == "std:dispatch.TupleValue" then
        let [t] := args | throw (w.bad n)
        return ← sigTuple w stack fuel ctx (tupleValueFields t)
      if let some name := scalarName? n then
        unless args.isEmpty do throw (w.bad n)
        return name
      match ← container w n args with
      | .array e _ => return (← sigAbiType w stack fuel e) ++ "[]"
      | .named name => return name
      | .none => sigOwned w stack fuel id args
    | .param _ => throw (w.bad "open ABI type parameter")
    | .unknown => throw (w.bad "unsupported external ABI type")

/-- A tuple: its fields, the last continuing the list (`tuple_signature_string`). -/
private def sigTuple (w : Walk) (stack : List Shape) : Nat → Context → List Shape → Except Error String
  | 0, _, _ => throw (tooDeep w)
  | fuel + 1, ctx, elems => do
    let ctx := ctx.member
    validateMembers w ctx elems
    let fields := match elems.getLast? with
      | some last => elems.dropLast ++ last.spine
      | none => []
    let parts ← fields.mapM fun f => sigValue w stack fuel ctx f
    return "(" ++ ",".intercalate parts ++ ")"

/-- The spelling `MethodFields` gives a field (`generic_sig_string`). -/
private def sigGeneric (w : Walk) (stack : List Shape) : Nat → Shape → Except Error String
  | 0, _ => throw (tooDeep w)
  | fuel + 1, s => do
    match s with
    | .scalar n => return n
    | .unit => return ""
    | .product a b => return (← sigAbiType w stack fuel a) ++ "," ++ (← sigGeneric w stack fuel b)
    | .nominal id args => do
      let some n := w.ctx.typeName id | throw (w.bad "unknown ABI type identity")
      if n == "std:builtinsum.sum" then
        let [a, b] := args | throw (w.bad n)
        return "sum(" ++ (← sigGeneric w stack fuel a) ++ "," ++ (← sigGeneric w stack fuel b) ++ ")"
      if n == "std:dispatch.TupleValue" then
        let [t] := args | throw (w.bad n)
        return ← sigTuple w stack fuel .productMember (tupleValueFields t)
      if let some name := scalarName? n then
        unless args.isEmpty do throw (w.bad n)
        return name
      match ← container w n args with
      | .array e _ => return (← sigAbiType w stack fuel e) ++ "[]"
      | .named name => return name
      | .none => sigOwned w stack fuel id args
    | .param _ => throw (w.bad "open ABI type parameter")
    | .unknown => throw (w.bad "unsupported external ABI type")

/-- One ABI value: a product in parentheses (`abi_type_sig_string`, `ABITypeString`). -/
private def sigAbiType (w : Walk) (stack : List Shape) : Nat → Shape → Except Error String
  | 0, _ => throw (tooDeep w)
  | fuel + 1, s => do
    if s matches .unit then return "()"
    let text ← sigGeneric w stack fuel s
    if let .product a b := s then
      validateMembers w .productMember [a, b]
      return "(" ++ text ++ ")"
    return text

/-- A data type with derived ABI evidence: its declared fields, one tuple for a single
constructor (`compiler_owned_generic_sig_string`). -/
private def sigOwned (w : Walk) (stack : List Shape) : Nat → Resolved.DeclarationId → List Shape →
    Except Error String
  | 0, _, _ => throw (tooDeep w)
  | fuel + 1, id, args => do
    let plan ← ownedPlan w stack id args
    let stack := .nominal id args :: stack
    for a in args do discard (sigGeneric w stack fuel a)
    let fields ← sigFields w stack fuel (plan.dataType.parameters.zip args) (Fields.ofPlan plan)
    return if plan.dataType.constructors.length == 1 then "(" ++ fields ++ ")" else fields

/-- `method_shape_signature`: a product field in a head position is a nested tuple. -/
private def sigFields (w : Walk) (stack : List Shape) : Nat → List (TypeParameterId × Shape) → Fields →
    Except Error String
  | 0, _, _ => throw (tooDeep w)
  | fuel + 1, binders, f =>
    match f with
    | .native s => sigGeneric w stack fuel (s.subst binders)
    | .writtenUnit => return "()"
    | .product l r => do
      let head ← sigFields w stack fuel binders l
      let head := if l matches .product .. then "(" ++ head ++ ")" else head
      return head ++ "," ++ (← sigFields w stack fuel binders r)
    | .sum l r => return "sum(" ++ (← sigFields w stack fuel binders l) ++ "," ++
        (← sigFields w stack fuel binders r) ++ ")"

end

mutual

/-- The JSON ABI type of a position and its components (`abi_value_type_of`). -/
private def valueType (w : Walk) (stack : List Shape) : Nat → Context → Shape →
    Except Error (ABIType × List ABIParam)
  | 0, _, _ => throw (tooDeep w)
  | fuel + 1, ctx, s => do
    match s with
    | .unit => if ctx.admitsUnit then return (.tuple, []) else throw (w.bad unitMember)
    | .scalar n => return (.named n, [])
    | .product a b => tupleType w stack fuel ctx [a, b]
    | .nominal id args => do
      let some n := w.ctx.typeName id | throw (w.bad "unknown ABI type identity")
      if n == "std:dispatch.TupleValue" then
        let [t] := args | throw (w.bad n)
        return ← tupleType w stack fuel ctx (tupleValueFields t)
      if let some name := scalarName? n then
        unless args.isEmpty do throw (w.bad n)
        return (.named name, [])
      match ← container w n args with
      | .array e _ =>
        let (t, components) ← valueType w stack fuel .arrayElement e
        return (.array t, components)
      | .named name => return (.named name, [])
      | .none =>
        discard (sigOwned w stack abiDepth id args)
        let plan ← ownedPlan w stack id args
        let name := if args.isEmpty then (n.splitOn "." |>.getLastD n) else s.sourceName w.ctx
        if plan.dataType.constructors.length != 1 then return (.named name, [])
        let components ← fieldComponents w (.nominal id args :: stack) fuel
          (plan.dataType.parameters.zip args) (Fields.ofPlan plan)
        return (.struct name, components)
    | .param _ => throw (w.bad "open ABI type parameter")
    | .unknown => throw (w.bad "unsupported external ABI type")

private def tupleType (w : Walk) (stack : List Shape) : Nat → Context → List Shape →
    Except Error (ABIType × List ABIParam)
  | 0, _, _ => throw (tooDeep w)
  | fuel + 1, ctx, elems => do
    let ctx := ctx.member
    validateMembers w ctx elems
    let fields := match elems.getLast? with
      | some last => elems.dropLast ++ last.spine
      | none => []
    let components ← fields.mapM fun f => do
      let (t, cs) ← valueType w stack fuel ctx f
      return ({ name := "", type := t, components := cs } : ABIParam)
    return (.tuple, components)

/-- `method_shape_components`: the struct's components, a head product a nested tuple. -/
private def fieldComponents (w : Walk) (stack : List Shape) : Nat → List (TypeParameterId × Shape) →
    Fields → Except Error (List ABIParam)
  | 0, _, _ => throw (tooDeep w)
  | fuel + 1, binders, f =>
    match f with
    | .native s => do
      let s := s.subst binders
      if s matches .unit then return []
      let (t, cs) ← valueType w stack fuel .productMember s
      return [{ name := "", type := t, components := cs }]
    | .writtenUnit => return [{ name := "", type := .tuple, components := [] }]
    | .product l r => do
      let head ← fieldComponents w stack fuel binders l
      let head := if l matches .product .. then [{ name := "", type := .tuple, components := head }] else head
      return head ++ (← fieldComponents w stack fuel binders r)
    | .sum .. => throw (w.bad "a sum in a single-constructor ADT's fields")

end

structure ABIValue where
  type : Ty
  signature : String
  param : ABIParam
  parameterName : String := ""
  deriving Repr

/-- The JSON type name of the position. -/
def ABIValue.abiName (v : ABIValue) : String := v.param.type.display

def ABIValue.toJson (v : ABIValue) : Lean.Json :=
  { v.param with name := v.parameterName }.toJson

/-- The single conversion point for one written parameter or result: a tuple is an
ABI tuple whose head products are nested and whose last element continues the field
list; `TupleValue<t>` publishes `t`'s fields as one tuple; a data type with derived
ABI evidence is the tuple of its fields when it has one constructor. -/
def abiPosition (ctx : ABIContext) (pos : Position) (span : Syntax.SourceSpan) (ty : Ty) :
    Except Error ABIValue := do
  let w : Walk := ⟨ctx, pos, span⟩
  let s := shape ty
  let signature ← sigValue w [] abiDepth .byValue s
  let (t, components) ← valueType w [] abiDepth .byValue s
  return { type := ty, signature, param := { name := "", type := t, components } }

def methodSelector (signature : String) : String :=
  let bytes := (Abi.V1.selectorFromSignatureBytes signature.toUTF8).bytes.toArray.toList
  "0x" ++ String.ofList (bytes.flatMap fun b => [(b.toNat / 16).digitChar, (b.toNat % 16).digitChar])

end Solcore.Frontend.Prepared.Dispatch
