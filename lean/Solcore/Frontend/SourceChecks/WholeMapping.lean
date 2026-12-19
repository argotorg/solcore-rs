import Solcore.Frontend.SourceChecks.Bindings

/-! A member place of mapping type is not assigned: `r.entries = n` would replace a mapping as a
whole. A write through a storage reference selects std's `CanWrite`, which a mapping does not have,
so inference refuses a whole-mapping write through an index, `Assign`, `CanStore.store` or
`CanWrite.write` by its missing writer. A member of a value is written in place without a writer,
so its type is checked here. A local of mapping type can be rebound. A written `where` premise
does not supply a writer for a mapping outside std's module (`writesWholeMapping`).

`declaredWrites` lists the places a body writes with their declared types, before inference. -/
namespace Solcore.Frontend.SourceChecks.WholeMapping
open TypeSystem SourceInference Syntax

private def itemArgs (env : ProgramEnvironment) (item : SourceTypeItem) (type : Ty) : Option (List Ty) := do
  let (id, args) ← Detail.nominalTypeParts? type
  let d ← env.declaration? id
  guard (item.isDeclaration d)
  return args

private def mappingValue (env : ProgramEnvironment) (type : Ty) : Option Ty := do
  if let .mapping _ value := type then return value
  let [_, value] ← itemArgs env .mapping type | none
  return value

/-- Whether a predicate asks, outside `module`, to write a mapping as a whole: std's `Assign`
or `CanWrite` at a storage reference to a mapping, or std's `ArrayPush` at a storage array of
mappings. Inside std's module, which declares the three traits, a premise can supply one, as
std's own store of a mapping does. -/
def writesWholeMapping (env : ProgramEnvironment) (module : Workspace.ModuleId)
    (predicate : ProgramPredicate) : Bool := Id.run do
  let some std := standardModuleId? ["std"] | return false
  if module == std then return false
  let named := fun name =>
    (env.localTraitsNamed std name).any fun d => predicate.trait == .declaration d.id
  let some [referent] := itemArgs env .storage predicate.subject | return false
  let place := if named "ArrayPush" then
      match itemArgs env .array referent with
      | some [element] => some element
      | _ => none
    else if named "Assign" || named "CanWrite" then some referent
    else none
  return (place.bind (mappingValue env)).isSome

/-- A written place whose last projection is a member of mapping type. -/
def checkPlace (env : ProgramEnvironment) (span : SourceSpan) (place : PlaceResolution) :
    List Diagnostic :=
  match place.projections.getLast? with
  | some (.member ..) =>
    if (mappingValue env place.type).isSome then
      [⟨"SC0207", span, "a mapping cannot be assigned as a whole", none, []⟩]
    else []
  | _ => []

private abbrev Locals := List (String × Option Ty)

private def declaredPlace (env : ProgramEnvironment) (scope : Locals) : ExprValue → Option Ty
  | .identifier n => (scope.lookup n.value).join
  | .group e => declaredPlace env scope e.value
  | .index base _ _ => do
    let base ← declaredPlace env scope base.value
    let referent := match itemArgs env .storage base with | some [t] => t | _ => base
    mappingValue env referent
  | _ => none
termination_by v => sizeOf v
decreasing_by all_goals simp_wf; simp only [locatedSize] at *; omega

private abbrev Visit := Locals → StateM (List (SourceSpan × Option Ty)) Locals

/-- Root types come from the enclosing declaration's scope. Locals of unknown type still
shadow fields. -/
private def writes (indices : Bool) (ctx : Context) (typeAt : SourceSpan → Option Ty) (a : Action) : Visit :=
  match a with
  | .place _ lhs _ => fun s => do
    unless indices do modify ((lhs.span, declaredPlace ctx.environment s lhs.value) :: ·)
    return s
  | .indexBase base => fun s => do
    if indices then modify ((base.span, declaredPlace ctx.environment s base.value) :: ·)
    return s
  | .declare _ n ann _ => fun s => do
    let ty := (typeAt n.span).orElse fun _ =>
      ann.bind fun t => (resolveProgramTypeExpr ctx.environment ctx.scope t).toOption
    return (n.value, ty) :: s
  | .seq xs => fun s => xs.foldlM (fun scope x => writes indices ctx typeAt x scope) s
  | .pattern ns => fun s => pure ((patternBinders ctx ns).map (fun n => (n.value, typeAt n.span)) ++ s)
  | .choice xs => fun s => do
    for x in xs do let _ ← writes indices ctx typeAt x s
    return s
  | .block b => fun s => do let _ ← writes indices ctx typeAt b s; return s
  | .lambda _ ps b => fun s => do
    let names := ps.filterMap lambdaParameterName
    let _ ← writes indices ctx typeAt b (names.map (fun n => (n.value, typeAt n.span)) ++ s)
    return s
  | .loop i c b p => fun s => do
    let inner ← writes indices ctx typeAt i s
    let _ ← writes indices ctx typeAt c inner
    let _ ← writes indices ctx typeAt b inner
    let _ ← writes indices ctx typeAt p inner
    return s
  | _ => pure
termination_by sizeOf a
decreasing_by all_goals simp_wf <;> decreasing_tactic

/-- Each written place rooted at a binder, or a canonical mapping element of one, with its
declared type, or `none` where no declaration gives it; in source order. The caller supplies
resolved parameter and field types in lookup order. -/
def declaredWrites (ctx : Context) (tree : Action) (roots : List (String × Ty))
    (typeAt : SourceSpan → Option Ty := fun _ => none) : List (SourceSpan × Option Ty) :=
  ((writes false ctx typeAt tree (roots.map fun (n, t) => (n, some t))).run []).2.reverse

/-- Even a parameter with an unresolved type hides a same-named contract field. -/
def rootsFor (ctx : Context) (source : FunctionDecl) (fields : List (String × Ty)) : List (String × Ty) :=
  let params := source.value.signature.parameters.elements.filterMap fun p => match p.value with
    | .typed _ n t => some (n.value, ((resolveProgramTypeExpr ctx.environment ctx.scope t).toOption).getD .error)
    | .error => none
  params ++ fields

def indexDiagnostic (span : SourceSpan) : Diagnostic :=
  ⟨"SC0201", span, "type mismatch: expected indexable collection, found a non-std mapping", none, []⟩

/-- Check declared bases before field lowering or selection of a collection
trait. Inference checks the remaining bases at their resolved types. -/
def indices (ctx : Context) (source : FunctionDecl) (tree : Action)
    (fields : List (String × Ty)) : List Diagnostic :=
  if !tree.any (fun a => match a with | .indexBase _ => true | _ => false) then [] else
  let roots := (rootsFor ctx source fields).map fun (n, t) => (n, some t)
  let sites := ((writes true ctx (fun _ => none) tree roots).run []).2.reverse
  sites.filterMap fun (span, ty) =>
    if ty.any (Detail.nonStandardMapping ctx) then some (indexDiagnostic span) else none

def check (env : ProgramEnvironment) (tree : Action) (typed : TypedSource) : List Diagnostic := Id.run do
  let targets : List (SourceSpan × SourceSpan) := tree.collect (fun _ a => match a with
    | .place _ target value => [(value.span, target.span)]
    | _ => []) false
  let atValue (fallback : SourceSpan) (place : PlaceResolution) (rhs : ExpressionId) :=
    let target : Option SourceSpan := do
      let value ← typed.lookupExpression? rhs
      (targets.find? (fun p : SourceSpan × SourceSpan => p.1 == value.span)).map Prod.snd
    checkPlace env (target.getD fallback) place
  let header (span : SourceSpan) : ForItemForm → List Diagnostic
    | .assignValue a _ rhs => atValue span a.target rhs
    | .assignBitNot a => checkPlace env span a.target
    | _ => []
  return typed.nodes.flatMap fun node => match node with
    | .statement s => match s.form with
      | .assignValue a _ rhs => atValue s.span a.target rhs
      | .assignBitNot a => checkPlace env s.span a.target
      | .forLoop i _ p _ => (i ++ p).flatMap (header s.span)
      | _ => []
    | _ => []

end Solcore.Frontend.SourceChecks.WholeMapping
