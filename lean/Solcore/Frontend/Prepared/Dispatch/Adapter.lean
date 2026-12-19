import Solcore.Frontend.Prepared.Dispatch.Surface

/-! The compiler's dispatch adapters: a public method whose argument or result is a tuple or
`()` is called through `C.$solcore$dispatch$adapter$m`, whose positions are `TupleValue<t>`. A
`()` inside such a position, or inside a written `TupleValue<t>`, travels as `TupleValue<()>` too:
the adapter converts it component by component (`UnitConversion`), as the compiler's
`unit_value_layout` does. -/

set_option autoImplicit false

namespace Solcore.Frontend.Prepared.Dispatch

open Syntax TypeSystem

/-- Why a contract's adapters could not be formed. -/
inductive AdapterError where
  /-- The adapter's syntax names `TupleValue`, which the contract's scope must resolve to std's. -/
  | tupleValue (span : SourceSpan)
  /-- A unit inside a position whose components cannot be spelled in the contract's scope: an
  alias with parameters, or one of another module, around a tuple with a `()` inside. -/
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

private def tupleValueType (s : SourceSpan) (t : TypeExpr) : TypeExpr :=
  ⟨s, .named ⟨s, ⟨⟨⟨s, "TupleValue"⟩, []⟩⟩⟩ (some ⟨s, ⟨t, []⟩⟩)⟩

/-- The alias `name` of `caller`'s scope: a local alias of the contract, an alias of the module,
then the one an import makes visible. -/
private def alias? (env : ProgramEnvironment) (m : Module) (caller : Key) (name : String) :
    Option TypeAliasDecl :=
  (m.declarations.findSome? fun d => match d.head with
    | .localAlias a => if d.origin.key.anchor.item == caller.anchor.item &&
        a.value.name.value == name then some a else none
    | _ => none).orElse fun _ =>
  (m.written.source.items.findSome? fun i => match i.value with
    | .typeAlias a => if a.value.name.value == name then some a else none
    | _ => none).orElse fun _ => do
  let imports ← (buildProgramImports env m.written.id).toOption
  let [d] := imports.typesNamed name | none
  let .typeAlias a := d.source.value | none
  return a

/-- `t` with each name of `params` replaced by its argument; `fuel` bounds the depth. -/
private def substitute (params : List (String × TypeExprValue)) : Nat → TypeExprValue → TypeExprValue
  | 0, t => t
  | fuel + 1, t => match t with
    | .named ⟨s, ⟨⟨n, []⟩⟩⟩ none => (params.lookup n.value).getD (.named ⟨s, ⟨⟨n, []⟩⟩⟩ none)
    | .named q (some args) =>
      .named q (some { args with elements := args.elements.map fun a => { a with value := substitute params fuel a.value } })
    | .tuple es => .tuple (es.map fun e => { e with value := substitute params fuel e.value })
    | .array e b => .array { e with value := substitute params fuel e.value } b
    | .proxy marker i => .proxy marker { i with value := substitute params fuel i.value }
    | other => other

/-- `t` with its aliases unfolded, their parameters replaced by the written arguments, until it is
written as a tuple or as `TupleValue<…>`. -/
private def unfold (env : ProgramEnvironment) (m : Module) (caller : Key) : Nat → TypeExpr → TypeExpr
  | 0, t => t
  | fuel + 1, t => match t.value with
    | .named ⟨_, ⟨⟨name, []⟩⟩⟩ args => match alias? env m caller name.value with
      | some a =>
        let params := (a.value.parameters.map (·.elements.map (·.value))).getD []
        let given := (args.map fun l => l.elements.head :: l.elements.tail).getD []
        if params.length != given.length then t else
        unfold env m caller fuel
          { a.value.value with value := substitute (params.zip (given.map (·.value))) 64 a.value.value.value }
      | none => t
    | _ => t

/-- The compiler's `unit_value_layout` inside a position: the wire type of `t`, written in the
contract and resolved to `ty`, and its conversion; `none` when nothing inside converts. -/
private def layout (env : ProgramEnvironment) (m : Module) (caller : Key) (s : SourceSpan)
    (resolve : TypeExpr → Option Ty) :
    Nat → TypeExpr → Ty → Except AdapterError (Option (TypeExpr × UnitConversion))
  | 0, t, _ => throw (.nestedUnit t.span)
  | fuel + 1, t, ty => do
    if ty == Ty.unit then return some (tupleValueType s t, .wrap .identity)
    match ty with
    | .product a b =>
      let u := unfold env m caller 16 t
      -- The unfolded alias is spelled in the contract: it must denote the same type there.
      unless resolve u == some ty do
        if unitInside ty then throw (.nestedUnit t.span) else return none
      let (ta, tb) ← match u.value with
        | .tuple [x, y] => pure (x, y)
        | .tuple (x :: y :: z :: rest) => pure (x, ⟨t.span, .tuple (y :: z :: rest)⟩)
        | _ => if unitInside ty then throw (.nestedUnit t.span) else return none
      let la ← layout env m caller s resolve fuel ta a
      let lb ← layout env m caller s resolve fuel tb b
      if la.isNone && lb.isNone then return none
      let (wa, ca) := la.getD (ta, .identity)
      let (wb, cb) := lb.getD (tb, .identity)
      return some (⟨s, .tuple [wa, wb]⟩, .product ca cb)
    | .application (.constructor (.declaration id)) inner =>
      unless isTupleValue env id && inner != Ty.unit do return none
      let u := unfold env m caller 16 t
      let some ti := match u.value with
          | .named _ (some ⟨_, ⟨x, []⟩⟩) => if resolve u == some ty then some x else none
          | _ => none
        | if unitInside ty then throw (.nestedUnit t.span) else return none
      let some (w, c) ← layout env m caller s resolve fuel ti inner | return none
      return some (tupleValueType s w, .rewrap c)
    | _ => return none
where
  unitInside : Ty → Bool
    | .product a b => a == Ty.unit || b == Ty.unit || unitInside a || unitInside b
    | .application (.constructor (.declaration id)) t =>
      isTupleValue env id && t != Ty.unit && unitInside t
    | _ => false

/-- A position's wire type and conversion: a `()` or a tuple travels as `TupleValue<t>` (a sole
`()` result does not, `top` false), its inside converted by `layout`; another type converts only
inside a written `TupleValue`. -/
private def position (env : ProgramEnvironment) (m : Module) (caller : Key) (s : SourceSpan)
    (resolve : TypeExpr → Option Ty) (top : Bool) (t : TypeExpr) (ty : Ty) :
    Except AdapterError (TypeExpr × UnitConversion) := do
  if ty == Ty.unit then
    return if top then (tupleValueType s t, .wrap .identity) else (t, .identity)
  let inside ← layout env m caller s resolve 64 t ty
  match ty with
  | .product .. =>
    let (w, c) := inside.getD (t, .identity)
    return (tupleValueType s w, .wrap c)
  | _ => return inside.getD (t, .identity)

private def adapterRow (contract : String) (row : MethodRow)
    (arguments : List (TypeExpr × UnitConversion)) (converted : List (TypeExpr × UnitConversion)) :
    Declaration :=
  let sig := row.signature
  let s := sig.span
  let name := "$solcore$dispatch$adapter$" ++ sig.name.value
  let ps : List FunctionParameter := arguments.zipIdx.map fun ((w, _), i) =>
    ⟨s, .typed none ⟨s, "$abi" ++ toString i⟩ w⟩
  let returns := if converted.any (!·.2.isIdentity) then some ⟨s, ⟨s, converted.map (·.1)⟩⟩
    else sig.returnsClause
  let head : FunctionSignature := ⟨s, ⟨s, name⟩, none, ⟨s, ps⟩, ⟨none, none⟩, returns, none⟩
  ⟨[contract, name], ⟨⟨row.member, some .dispatchAdapter⟩, s⟩,
    .function head (.adapter ⟨⟨row.member, none⟩, arguments.map (·.2), converted.map (·.2)⟩)⟩

/-- The adapters of one contract's public methods, in method order. A position whose type does
not resolve gets no adapter: the member's own check reports the type. -/
def adapters (m : Module) (env : ProgramEnvironment) (contract : Key) (plan : RuntimePlan) :
    Except AdapterError (List Declaration) := do
  let some { head := .contract c _, .. } := m.find? contract | return []
  let env := m.localTypeScope env contract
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
    let s := sig.span
    let resolve := fun t => (b.resolve key t).toOption
    let arguments ← (params.zip argTypes).mapM fun (t, ty) => position env m key s resolve true t ty
    let converted ← (results.zip resultTypes).mapM fun (t, ty) =>
      position env m key s resolve (resultTypes.length != 1) t ty
    unless arguments.any (!·.2.isIdentity) || converted.any (!·.2.isIdentity) do continue
    let probe : TypeExpr := ⟨s, .named ⟨s, ⟨⟨⟨s, "TupleValue"⟩, []⟩⟩⟩ (some ⟨s, ⟨⟨s, .tuple []⟩, []⟩⟩)⟩
    match b.resolve key probe with
    | .ok ty => unless tupleValueArgument env ty == some Ty.unit do throw (.tupleValue s)
    | .error _ => throw (.tupleValue s)
    rows := rows.push (adapterRow c.value.name.value row arguments converted)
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
