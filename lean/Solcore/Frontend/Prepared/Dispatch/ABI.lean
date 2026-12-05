import Solcore.Frontend.Prepared.Declaration
import Solcore.Abi.StaticWord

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
  | tupleABI (position : Position) (span : Syntax.SourceSpan)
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

private inductive Shape where
  | scalar (name : String) | unit | product (left right : Shape)
  | nominal (id : Resolved.DeclarationId) (args : List Shape)
  | param (id : TypeParameterId) | unknown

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

private def scalarName? (qualified : String) : Option String := do
  let [moduleName, leaf] := qualified.splitOn "." | none
  if moduleName == "std:std" && ["address","bytes4","bytes32","uint256"].contains leaf then return leaf
  let fixed ← FixedInteger.ofName? leaf
  guard (moduleName == (if fixed.signed then "std:signed" else "std:unsigned") &&
    (fixed.signed || fixed.width != .w256))
  return leaf

/-- Each positional boundary is retained until after rendering. Products inside a
compiler-derived representation are argument lists. Expanding such a representation
consumes one of the finitely many visible plans. -/
private def render (ctx : ABIContext) (pos : Position) (span : Syntax.SourceSpan)
    (binders : List (TypeParameterId × String)) (remaining : Nat) (representation : Bool)
    (t : Shape) : Except Error String := do
  let bad := fun msg => Error.unsupportedABI pos span msg
  match t with
  | .scalar s => return s
  | .unit =>
    if representation then return ""
    throw (.tupleABI pos span)
  | .product a b =>
    unless representation do throw (.tupleABI pos span)
    return (← render ctx pos span binders remaining true a) ++ "," ++
      (← render ctx pos span binders remaining true b)
  | .param p =>
    let some name := binders.lookup p | throw (bad "open ABI type parameter")
    return name
  | .nominal id args =>
    let some n := ctx.typeName id | throw (bad "unknown ABI type identity")
    if let some name := scalarName? n then
      unless args.isEmpty do throw (bad n)
      return name
    match n, _ha : args with
    | "std:std.memory", [.scalar "string"] => return "string"
    | "std:std.memory", [.nominal inner []] =>
      if ctx.typeName inner == some "std:std.bytes" then return "bytes"
      throw (bad n)
    | location, [.nominal container [elem]] =>
      if location == "std:std.memory" && ctx.typeName container == some "std:std.DynArray" ||
          location == "std:std.calldata" && ctx.typeName container == some "std:std.array" then
        if location == "std:std.calldata" && pos == .result then throw (bad "calldata array result")
        return (← render ctx pos span binders remaining false elem) ++ "[]"
    | "std:builtinsum.sum", [a,b] =>
      if representation then
        return "sum(" ++ (← render ctx pos span binders remaining true a) ++ "," ++
          (← render ctx pos span binders remaining true b) ++ ")"
    | _, _ => pure ()
    if n.startsWith "std:" then throw (bad (n ++ " has no canonical external ABI"))
    let some plan := ctx.derived.find? (·.dataType.id == id) | throw (bad n)
    unless args.length == plan.dataType.parameters.length do throw (bad n)
    let texts ← args.mapM (render ctx pos span binders remaining true)
    match remaining with
    | 0 => throw (bad ("recursive ABI representation of " ++ n))
    | depth + 1 => render ctx pos span (plan.dataType.parameters.zip texts) depth true (shape plan.representation)
  | .unknown => throw (bad "unsupported external ABI type")
termination_by (remaining, sizeOf t)
decreasing_by
  all_goals subst_vars; simp_wf
  all_goals first | apply Prod.Lex.left; omega | apply Prod.Lex.right
  all_goals try simp_all [wfParam]
  all_goals first | omega | (have := List.sizeOf_lt_of_mem (by assumption : _ ∈ args); omega)

private def Shape.sourceName (ctx : ABIContext) : Shape → String
  | .scalar "uint256" => "word"
  | .scalar n => n
  | .unit => "()"
  | .product a b => "(" ++ a.sourceName ctx ++ ", " ++ b.sourceName ctx ++ ")"
  | .nominal id args =>
    let name := ((ctx.typeName id).getD "").splitOn "." |>.getLastD ""
    if args.isEmpty then name else name ++ "<" ++ ", ".intercalate (args.map (Shape.sourceName ctx)) ++ ">"
  | .param _ | .unknown => "?"

/-- The JSON ABI displays a nominal derived type. Its selector expands the
representation, even when that type occurs as an array element. -/
private def displayName (ctx : ABIContext) (t : Shape) (signature : String) : String :=
  match t with
  | .nominal outer [.nominal inner [elem]] =>
    if ctx.typeName outer == some "std:std.calldata" && ctx.typeName inner == some "std:std.array" ||
        ctx.typeName outer == some "std:std.memory" && ctx.typeName inner == some "std:std.DynArray" then
      displayName ctx elem (signature.dropEnd 2).toString ++ "[]"
    else if ctx.derived.any (·.dataType.id == outer) then t.sourceName ctx else signature
  | .nominal id _ => if ctx.derived.any (·.dataType.id == id) then t.sourceName ctx else signature
  | _ => signature

structure ABIValue where
  type : Ty
  signature : String
  abiName : String
  parameterName : String := ""
  deriving Repr

/-- The single conversion point for one written parameter or result. The pinned
dispatch uses the source type unchanged. An explicit tuple needs the std adapter
before this position can be packed together with its neighbours. -/
def abiPosition (ctx : ABIContext) (pos : Position) (span : Syntax.SourceSpan) (ty : Ty) :
    Except Error ABIValue := do
  let t := shape ty
  let signature ← render ctx pos span [] ctx.derived.length false t
  return { type := ty, signature, abiName := displayName ctx t signature }

def methodSelector (signature : String) : String :=
  let bytes := (Abi.V1.selectorFromSignatureBytes signature.toUTF8).bytes.toArray.toList
  "0x" ++ String.ofList (bytes.flatMap fun b => [(b.toNat / 16).digitChar, (b.toNat % 16).digitChar])

end Solcore.Frontend.Prepared.Dispatch
