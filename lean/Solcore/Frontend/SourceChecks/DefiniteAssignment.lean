import Solcore.Frontend.SourceChecks.Assembly
import Solcore.Frontend.SourceChecks.Bindings

/-! Definite assignment on the generic, inferred body. Declarations are identified by their
written binders. Joins retain a possible empty cell from any reachable predecessor. -/
namespace Solcore.Frontend.SourceChecks.DefiniteAssignment
open Syntax SourceInference TypeSystem

def exempt (ctx : Context) (t : Ty) : Bool := Id.run do
  if t == .unit then return true
  let some (head, args) := Detail.nominalTypeParts? t | return false
  let some d := ctx.signatures.dataType? head | return false
  let [ctor] := d.constructors | return false
  return ctor.payloadTypes.isEmpty && args.length == d.parameters.length

private inductive Binding where
  | assigned
  | localDecl (decl : Identifier)
  | capture (decl : Identifier) (creation : SourceSpan)

private abbrev Scope := List (String × Binding)
private structure Flow where
  next : Option (List SourceSpan) := some []
  continued : Bool := false

private def Flow.join (a b : Flow) : Flow :=
  {next := match a.next, b.next with
    | none, n | n, none => n
    | some xs, some ys => some (xs ++ ys.filter (!xs.contains ·)),
   continued := a.continued || b.continued}

private abbrev Step := Scope → Flow → StateM (List Diagnostic) (Scope × Flow)

private def mention (scope : Scope) (flow : Flow) (name : Identifier) (write : Bool) :
    StateM (List Diagnostic) Flow := do
  let some (_, binding) := scope.find? (·.1 == name.value) | return flow
  let (decl, span) ← match binding with
    | .assigned => return flow
    | .capture n creation => pure (n, creation)
    | .localDecl n =>
      if write then return {flow with next := flow.next.map (·.erase n.span)}
      unless flow.next.any (·.contains n.span) do return flow
      pure (n, name.span)
  let diagnostic := ⟨"SC0250", span, s!"local '{decl.value}' may be read before it is assigned", some decl.span⟩
  modify fun ds => if ds.contains diagnostic then ds else diagnostic :: ds
  return flow

private def captureScope (scope : Scope) (state : Flow) (span : SourceSpan) : Scope :=
  scope.map fun (name, b) => (name, match b with
    | .localDecl n => if state.next.any (·.contains n.span) then .capture n span else .assigned
    | other => other)

private def bindNames (scope : Scope) (names : List Identifier) : Scope :=
  names.map (fun name => (name.value, .assigned)) ++ scope

private structure Facts where
  ctx : Context
  source : FunctionDecl
  inferred : SourceSpan → Option Ty

private def eval (facts : Facts) (assembly : List YulStmt → Step) (a : Action) : Step :=
  match a with
  | .seq xs => fun s f => xs.foldlM (fun (s, f) x => eval facts assembly x s f) (s, f)
  | .block b => fun s f => do let (_, f) ← eval facts assembly b s f; return (s, f)
  | .declare _ n ty initialized => fun s f => do
    if initialized || isComptimeLet facts.ctx facts.source n ty ||
        (facts.inferred n.span).any (exempt facts.ctx) then
      return ((n.value, .assigned) :: s, f)
    return ((n.value, .localDecl n) :: s, {f with next := f.next.map (n.span :: ·)})
  | .pattern ns => fun s f => pure (bindNames s (patternBinders facts.ctx ns), f)
  | .read n | .write n => fun s f => do
    let f ← mention s f n (match a with | .write _ => true | _ => false)
    return (s, f)
  | .place .. => fun s f => pure (s, f)
  | .exitPath => fun s f => pure (s, {f with next := none})
  | .continuePath => fun s f => pure (s, ⟨none, f.continued || f.next.isSome⟩)
  | .choice xs => fun s f => do
    let exits ← xs.mapM fun x => Prod.snd <$> eval facts assembly x s f
    return (s, exits.foldl Flow.join ⟨none, f.continued⟩)
  | .loop i c b p => fun s f => do
    let (inner, init) ← eval facts assembly i s f
    let (_, first) ← eval facts assembly c inner init
    let (_, body) ← eval facts assembly b inner {first with continued := false}
    let post := if body.next.isSome || body.continued then first.next else none
    let _ ← eval facts assembly p inner ⟨post, false⟩
    return (s, first)
  | .lambda span params b => fun s f => do
    let scope := bindNames (captureScope s f span) params
    let _ ← eval facts assembly b scope ⟨f.next.map (fun _ => []), false⟩
    return (s, f)
  | .assembly ss => assembly ss
termination_by sizeOf a
decreasing_by all_goals simp_wf <;> decreasing_tactic

/-- The callback supplies each bare local's final type by its declaration name span. -/
def checkWithTypes (ctx : Context) (source : FunctionDecl) (tree : Action)
    (typeOf : SourceSpan → Option Ty) : List Diagnostic :=
  if tree.any (fun x => match x with | .declare _ _ _ false => true | _ => false) then Id.run do
    let facts := ⟨ctx, source, typeOf⟩
    let yul ss := eval facts (fun _ s f => pure (s, f)) (Assembly.accesses ss)
    return ((eval facts yul tree [] {}).run []).2.reverse
  else []

def check (ctx : Context) (source : FunctionDecl) (tree : Action) (typed : TypedSource) : List Diagnostic :=
  let locals := SourceSemantics.CaptureBinders.declaredBinders typed
  checkWithTypes ctx source tree fun span =>
    (locals.find? (·.span == some span)).map (·.scheme.body)

end Solcore.Frontend.SourceChecks.DefiniteAssignment
