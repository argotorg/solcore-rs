import Solcore.Frontend.SourceChecks.Assembly
import Solcore.Frontend.SourceChecks.ComptimeStages

/-! `SC0257`: an assignment whose place is rooted, through field projections, at a binding of
`comptime` type, in source or in assembly, as upstream's `check_staged_assignment` refuses it,
as upstream's `check_assembly_assignments` refuses an assembly assignment: at its statement, once
for each such name it assigns.

After inference, as upstream reads it: a binding declared `comptime` or at `comptime<T>` (also
through an alias), one whose type is known only while compiling (`integer`, `string`), written or
inferred, and one that upstream's inference gives a type `comptime<T>` (`ComptimeStages`).

Before inference, for the bodies Lean's inference refuses: the written declarations, and an
unannotated `let` or a match's names whose initializer or single scrutinee is a name bound at a
`comptime` type, a call whose callee's result is one, or one of these in parentheses
(`stagedValue`). A body refused here is not inferred, so the bindings only inference finds are
not reported in it. -/
namespace Solcore.Frontend.SourceChecks.ComptimeAssignment
open Syntax SourceInference TypeSystem

/-- A binding of this type is of `comptime` type: `comptime<T>`, or a type known only while
compiling (the builtin `integer`, and std's `string` and `integer`). -/
def stagedType (environment : ProgramEnvironment) : Ty → Bool
  | .comptime _ => true
  | .constructor (.builtin .integer) | .constructor (.builtin .string) => true
  | .constructor (.declaration id) => id.moduleId.library == .standard &&
      ((environment.declaration? id).bind (·.name)).any fun name =>
        name == "string" || name == "integer"
  | _ => false

/-- Whether a binding is of `comptime` type, from its name, its written type and whether it is
written `comptime`. -/
abbrev Staged := Identifier → Option TypeExpr → Bool → Bool

/-- What the written declaration says: a `comptime` marker, a `let` annotated `comptime<T>`, or a
written type that resolves to a type of `comptime` type. -/
def written (ctx : Context) (source : FunctionDecl) : Staged := fun name type marked =>
  marked || source.value.comptimeLets.contains name.span ||
    (type.bind fun t => (resolveProgramTypeExpr ctx.environment ctx.scope t).toOption).any
      (stagedType ctx.environment)

/-- What inference says, by the binder declared at the name: a `comptime` input or local, a
type known only while compiling, or one of `stages`, the binders upstream's inference gives a
type `comptime<T>`. The written declaration also counts. -/
def inferred (ctx : Context) (source : FunctionDecl) (typed : TypedSource)
    (stages : List Resolved.LocalId) : Staged :=
  let binders := SourceSemantics.CaptureBinders.declaredBinders typed
  fun name type marked => written ctx source name type marked ||
    (binders.find? (·.span == some name.span)).any fun binder =>
      binder.comptime || binder.comptimeLocal || stagedType ctx.environment binder.scheme.body ||
        stages.contains binder.id

private abbrev Scope := List (String × Identifier × Bool)

private def bind (staged : Staged) (name : Identifier) (type : Option TypeExpr) (marked : Bool)
    (scope : Scope) : Scope :=
  (name.value, name, staged name type marked) :: scope

private def lambdaBinding (staged : Staged) (scope : Scope) (parameter : LambdaParameter) : Scope :=
  match parameter.value with
  | .inferred name => bind staged name none false scope
  | .typed marker name type => bind staged name (some type) marker.isSome scope
  | .error => scope

/-- The binding a place is rooted at, through field projections and parentheses. -/
private def root : ExprValue → Option Identifier
  | .identifier name => some name
  | .group inner => root inner.value
  | .field base _ _ => root base.value
  | _ => none
termination_by v => sizeOf v
decreasing_by all_goals (simp_wf; first | (cases inner; simp_wf; omega) | (cases base; simp_wf; omega))

private def assigned (scope : Scope) (name : Identifier) (span : SourceSpan) : List Diagnostic :=
  match scope.find? (·.1 == name.value) with
  | some (_, declaration, true) =>
    [⟨"SC0257", span, s!"cannot assign to comptime binding '{name.value}'", some declaration.span,
      []⟩]
  | _ => []

/-- Whether a callee's result is of `comptime` type: written `comptime`, or one type known only
while compiling. -/
private def resultStaged (ctx : Context) (signature : ProgramFunctionSignature) : Bool :=
  signature.returnComptime || match signature.returnTypes with
    | [type] => stagedType ctx.environment type
    | _ => false

/-- The builtins whose result is `integer`. -/
private def integerResult : BuiltinFunctionId → Bool
  | .integerAdd | .integerSub | .integerMul | .wordToInteger => true
  | _ => false

/-- Whether a call's result is of `comptime` type: the functions of the callee's name in the
module, or else in its imports, when the result of each is, or a builtin whose result is
`integer`. -/
private def callStaged (ctx : Context) (scope : Scope) (callee : Syntax.Expr) : Bool :=
  match callee.value with
  | .identifier name =>
    if scope.any (·.1 == name.value) then false else
    let own := ctx.signatures.functions.filter fun s =>
      s.name == name.value && decide (s.id.moduleId = ctx.scope.currentModule)
    let candidates := if !own.isEmpty then own else
      match ctx.visibility with
      | .ok visibility => (visibility.valuesNamed name.value).filterMap fun d =>
          ctx.signatures.functions.find? (·.id == d.id)
      | .error _ => []
    match candidates with
    | [] => (builtinFunctionNamed? name.value).any integerResult
    | _ => candidates.all (resultStaged ctx)
  | _ => false

/-- Whether a value is of `comptime` type: a name bound at one, a call whose callee's result is
one, or one of these in parentheses. -/
private def stagedValue (ctx : Context) (scope : Scope) : ExprValue → Bool
  | .identifier name => (scope.find? (·.1 == name.value)).any (·.2.2)
  | .group inner => stagedValue ctx scope inner.value
  | .call callee _ => callStaged ctx scope callee
  | _ => false
termination_by v => sizeOf v
decreasing_by cases inner; simp_wf; omega

/-- Each name a Yul assignment assigns, with the assignment's span. A Yul function's body names
no source local. -/
private def assignmentSpans : Nat → List YulStmt → List (SourceSpan × SourceSpan)
  | 0, _ => []
  | fuel + 1, ss => ss.flatMap fun s => match s.value with
    | .assign names _ => names.toList.map fun n => (n.span, s.span)
    | .block b | .ifThen _ b => assignmentSpans fuel b
    | .forLoop i _ p b => assignmentSpans fuel i ++ assignmentSpans fuel p ++ assignmentSpans fuel b
    | .switch _ cases d =>
      cases.toList.flatMap (fun c => match c.value with
        | .arm _ b => assignmentSpans fuel b) ++ (d.map (assignmentSpans fuel)).getD []
    | _ => []

private abbrev Visit := Scope → StateM (List Diagnostic) Scope

/-- `yul` holds inside an assembly block, whose writes of source locals are `write` actions
(`Assembly.accesses`), each refused at its statement's span in `spans`; a source assignment is a
`place` action. `value` says whether a value is of `comptime` type in a scope. -/
private def visit (ctx : Context) (staged : Staged) (value : Scope → Syntax.Expr → Bool) (yul : Bool)
    (spans : List (SourceSpan × SourceSpan))
    (assembly : List YulStmt → Scope → StateM (List Diagnostic) Unit) (a : Action) : Visit :=
  match a with
  | .seq xs => fun scope =>
    xs.foldlM (fun s x => visit ctx staged value yul spans assembly x s) scope
  | .block b => fun scope => do
    let _ ← visit ctx staged value yul spans assembly b scope
    return scope
  | .declare _ name type _ => fun scope => pure (bind staged name type false scope)
  | .pattern names => fun scope =>
    pure ((patternBinders ctx names).foldl (fun s n => bind staged n none false s) scope)
  | .initializes names v => fun scope =>
    -- The names the action before bound are at the scope's head, each at its own span; the value
    -- is read without them.
    let fresh := scope.takeWhile fun entry => names.any (·.span == entry.2.1.span)
    let outer := scope.drop fresh.length
    pure (if value outer v then fresh.map (fun (n, i, _) => (n, i, true)) ++ outer else scope)
  | .place span target _ => fun scope => do
    if let some name := root target.value then
      modify (· ++ assigned scope name span)
    return scope
  | .write name => fun scope => do
    if yul then
      let span := ((spans.find? (·.1 == name.span)).map (·.2)).getD name.span
      modify (· ++ assigned scope name span)
    return scope
  | .choice xs => fun scope => do
    for x in xs do let _ ← visit ctx staged value yul spans assembly x scope
    return scope
  | .loop i c b p => fun scope => do
    let inner ← visit ctx staged value yul spans assembly i scope
    let _ ← visit ctx staged value yul spans assembly c inner
    let _ ← visit ctx staged value yul spans assembly b inner
    let _ ← visit ctx staged value yul spans assembly p inner
    return scope
  | .lambda _ parameters b => fun scope => do
    let inner := parameters.foldl (lambdaBinding staged) scope
    let _ ← visit ctx staged value yul spans assembly b inner
    return scope
  | .assembly ss => fun scope => do assembly ss scope; return scope
  | _ => pure
termination_by sizeOf a
decreasing_by all_goals simp_wf <;> decreasing_tactic

/-- Every assignment of the body to a binding of `comptime` type; `typed` is the inferred body
after inference, `none` before it. -/
def check (ctx : Context) (source : FunctionDecl) (tree : Action) (typed : Option TypedSource) :
    List Diagnostic :=
  let staged := match typed with
    | some body => inferred ctx source body (ComptimeStages.staged ctx source tree body)
    | none => written ctx source
  -- After inference the stages hold what an initializer gives.
  let value := fun (scope : Scope) (e : Syntax.Expr) =>
    typed.isNone && stagedValue ctx scope e.value
  let parameters := source.value.signature.parameters.elements.foldl (fun scope p =>
    match p.value with
    | .typed marker name type => bind staged name (some type) marker.isSome scope
    | .error => scope) []
  let assembly := fun (ss : List YulStmt) (scope : Scope) => do
    -- A statement nested in another is shorter than it, so its depth is below the bytes'.
    let fuel := ss.foldl (fun n s => n + (s.span.endByte - s.span.startByte)) 1
    let _ ← visit ctx staged value true (assignmentSpans fuel ss) (fun _ _ => pure ())
      (Assembly.accesses ss) scope
  ((visit ctx staged value false [] assembly tree parameters).run []).2

end Solcore.Frontend.SourceChecks.ComptimeAssignment
