import Solcore.Frontend.Prepared.Dispatch.Surface

/-! The compiler's dispatch adapters: a public method whose argument or result is a tuple or
`()` is called through `C.$solcore$dispatch$adapter$m`, whose positions are `TupleValue<t>`. -/

set_option autoImplicit false

namespace Solcore.Frontend.Prepared.Dispatch

open Syntax TypeSystem

/-- Why a contract's adapters could not be formed. -/
inductive AdapterError where
  /-- The adapter's syntax names `TupleValue`, which the contract's scope must resolve to std's. -/
  | tupleValue (span : SourceSpan)
  /-- A unit inside a tuple position, or inside a written `TupleValue`: the compiler's adapter
  converts it field by field, which no adapter here writes yet. -/
  | nestedUnit (span : SourceSpan)
  deriving Repr

private def isTupleValue (env : ProgramEnvironment) (id : Resolved.DeclarationId) : Bool :=
  (env.declaration? id).any fun d =>
    qualifiedName id.moduleId [d.name.getD ""] == "std:dispatch.TupleValue"

private def tupleValueArgument (env : ProgramEnvironment) : Ty → Option Ty
  | .application (.constructor (.declaration id)) t => if isTupleValue env id then some t else none
  | _ => none

/-- Whether an argument travels as `TupleValue<t>`: it is `()` or a tuple. -/
def wrapsArgument (ty : Ty) : Bool :=
  ty == Ty.unit || match ty with | .product .. => true | _ => false

/-- Whether one of `count` written results travels as `TupleValue<t>`; a sole `()` does not. -/
def wrapsResult (count : Nat) (ty : Ty) : Bool :=
  !(count == 1 && ty == Ty.unit) && wrapsArgument ty

/-- A tuple, or a written `TupleValue<t>`, with a `()` inside, which the compiler's adapter
converts field by field. -/
private def unitInside (env : ProgramEnvironment) : Ty → Bool
  | .product a b => a == Ty.unit || b == Ty.unit || unitInside env a || unitInside env b
  | .application (.constructor (.declaration id)) t =>
    isTupleValue env id && t != Ty.unit && unitInside env t
  | _ => false

private def adapterRow (contract : String) (row : MethodRow) (params : List TypeExpr)
    (results : List TypeExpr) (arguments wrapped : List Bool) : Declaration :=
  let sig := row.signature
  let s := sig.span
  let name := "$solcore$dispatch$adapter$" ++ sig.name.value
  let wire := fun (w : Bool) (t : TypeExpr) =>
    if w then (⟨s, .named ⟨s, ⟨⟨⟨s, "TupleValue"⟩, []⟩⟩⟩ (some ⟨s, ⟨t, []⟩⟩)⟩ : TypeExpr) else t
  let ps : List FunctionParameter := ((params.zip arguments).zipIdx).map fun ((t, w), i) =>
    ⟨s, .typed none ⟨s, "$abi" ++ toString i⟩ (wire w t)⟩
  let returns := if wrapped.any id then some ⟨s, ⟨s, (results.zip wrapped).map fun (t, w) => wire w t⟩⟩
    else sig.returnsClause
  let head : FunctionSignature := ⟨s, ⟨s, name⟩, none, ⟨s, ps⟩, ⟨none, none⟩, returns, none⟩
  ⟨[contract, name], ⟨⟨row.member, some .dispatchAdapter⟩, s⟩,
    .function head (.adapter ⟨⟨row.member, none⟩, arguments, wrapped⟩)⟩

/-- The adapters of one contract's public methods, in method order. A position whose type does
not resolve gets no adapter: the member's own check reports the type. -/
def adapters (m : Module) (env : ProgramEnvironment) (contract : Key) (plan : RuntimePlan) :
    Except AdapterError (List Declaration) := do
  let some { head := .contract c _, .. } := m.find? contract | return []
  let data := m.declarations.filterMap (m.additionalType? contract)
  let dataIds := data.map (·.id)
  let env := {env with declarations := env.declarations.filter (!dataIds.contains ·.id) ++ data}
  let .ok b := Bindings.native m (fun _ => env) contract | return []
  let mut rows := #[]
  for row in plan.methods do
    let key : Key := ⟨row.member, none⟩
    let sig := row.signature
    let some params := sig.parameters.elements.mapM (fun p => match p.value with
      | .typed _ _ t => some t
      | .error => none) | continue
    let results := (sig.returnsClause.map (·.types.elements)).getD []
    let .ok argTypes := params.mapM (b.resolve key) | continue
    let .ok resultTypes := results.mapM (b.resolve key) | continue
    for (t, ty) in params.zip argTypes ++ results.zip resultTypes do
      if unitInside env ty then throw (.nestedUnit t.span)
    let arguments := argTypes.map wrapsArgument
    let wrapped := resultTypes.map (wrapsResult resultTypes.length)
    unless arguments.any id || wrapped.any id do continue
    let s := sig.span
    let probe : TypeExpr := ⟨s, .named ⟨s, ⟨⟨⟨s, "TupleValue"⟩, []⟩⟩⟩ (some ⟨s, ⟨⟨s, .tuple []⟩, []⟩⟩)⟩
    match b.resolve key probe with
    | .ok ty => unless tupleValueArgument env ty == some Ty.unit do throw (.tupleValue s)
    | .error _ => throw (.tupleValue s)
    rows := rows.push (adapterRow c.value.name.value row params results arguments wrapped)
  return rows.toList

/-- Put each contract's adapters before its generated runtime, as the compiler orders them.
Apply it once, after `prepareModule` and before `withGenerics`, wherever identities are taken
from the prepared module: an adapter row moves the rows after it. -/
def withAdapters (m : Module) (env : ProgramEnvironment) : Except AdapterError Module := do
  let m := { m with declarations := m.declarations.filter (·.origin.key.generated != some GeneratedKind.dispatchAdapter) }
  let mut out := #[]
  for d in m.declarations do
    if let .function _ (.runtime plan) := d.head then
      out := out ++ (← adapters m env ⟨⟨d.origin.key.anchor.item, none⟩, none⟩ plan).toArray
    out := out.push d
  return { m with declarations := out.toList }

end Solcore.Frontend.Prepared.Dispatch
