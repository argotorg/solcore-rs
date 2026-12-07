import Solcore.Frontend.SourceChecks.Bindings

/-! The prohibition on storing a mapping value, isolated until std expresses it in its store instances. -/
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

/-- At place elaboration, pass the stored value type of a field or projected element.
A lexical binding of type storage<mapping(k => v)> can itself be rebound. -/
def checkPlace (env : ProgramEnvironment) (span : SourceSpan) (type : Ty) : List Diagnostic :=
  if (mappingValue env type).isSome then
    [⟨"SC0207", span, "a mapping cannot be assigned as a whole", none, []⟩]
  else []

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
shadow fields. Selected overloaded places are checked using their actual type at elaboration. -/
private def writes (ctx : Context) (typeAt : SourceSpan → Option Ty) (a : Action) : Visit :=
  match a with
  | .place lhs _ => fun s => do
    modify ((lhs.span, declaredPlace ctx.environment s lhs.value) :: ·)
    return s
  | .declare _ n ann _ => fun s => do
    let ty := (typeAt n.span).orElse fun _ =>
      ann.bind fun t => (resolveProgramTypeExpr ctx.environment ctx.scope t).toOption
    return (n.value, ty) :: s
  | .seq xs => fun s => xs.foldlM (fun scope x => writes ctx typeAt x scope) s
  | .pattern ns => fun s => pure ((patternBinders ctx ns).map (fun n => (n.value, typeAt n.span)) ++ s)
  | .choice xs => fun s => do
    for x in xs do let _ ← writes ctx typeAt x s
    return s
  | .block b => fun s => do let _ ← writes ctx typeAt b s; return s
  | .lambda _ ps b => fun s => do
    let _ ← writes ctx typeAt b (ps.map (fun n => (n.value, typeAt n.span)) ++ s)
    return s
  | .loop i c b p => fun s => do
    let inner ← writes ctx typeAt i s
    let _ ← writes ctx typeAt c inner
    let _ ← writes ctx typeAt b inner
    let _ ← writes ctx typeAt p inner
    return s
  | _ => pure
termination_by sizeOf a
decreasing_by all_goals simp_wf <;> decreasing_tactic

/-- Written assignments to known roots and canonical mapping elements. The caller supplies
resolved parameter and field types in lookup order. The ordinary typed check covers the
remaining places, including struct projections and user-defined indexing. -/
def declaredWrites (ctx : Context) (tree : Action) (roots : List (String × Ty))
    (typeAt : SourceSpan → Option Ty := fun _ => none) : List (SourceSpan × Option Ty) :=
  ((writes ctx typeAt tree (roots.map fun (n, t) => (n, some t))).run []).2.reverse

/-- Even a parameter with an unresolved type hides a same-named contract field. -/
def rootsFor (ctx : Context) (source : FunctionDecl) (fields : List (String × Ty)) : List (String × Ty) :=
  let params := source.value.signature.parameters.elements.filterMap fun p => match p.value with
    | .typed _ n t => some (n.value, ((resolveProgramTypeExpr ctx.environment ctx.scope t).toOption).getD .error)
    | .error => none
  params ++ fields

def checkDeclaredPlaces (ctx : Context) (tree : Action) (roots : List (String × Ty)) : List Diagnostic :=
  (declaredWrites ctx tree roots).flatMap fun (span, ty) =>
    ty.toList.flatMap (checkPlace ctx.environment span)

def check (env : ProgramEnvironment) (tree : Action) (typed : TypedSource) : List Diagnostic := Id.run do
  let targets : List (SourceSpan × SourceSpan) := tree.collect (fun _ a => match a with
    | .place target value => [(value.span, target.span)]
    | _ => []) false
  let atValue (fallback : SourceSpan) (place : PlaceResolution) (rhs : ExpressionId) :=
    let target : Option SourceSpan := do
      let value ← typed.lookupExpression? rhs
      (targets.find? (fun p : SourceSpan × SourceSpan => p.1 == value.span)).map Prod.snd
    checkPlace env (target.getD fallback) place.type
  let header (span : SourceSpan) : ForItemForm → List Diagnostic
    | .assignValue a _ rhs => atValue span a.target rhs
    | .assignBitNot a => checkPlace env span a.target.type
    | _ => []
  return typed.nodes.flatMap fun node => match node with
    | .statement s => match s.form with
      | .assignValue a _ rhs => atValue s.span a.target rhs
      | .assignBitNot a => checkPlace env s.span a.target.type
      | .forLoop i _ p _ => (i ++ p).flatMap (header s.span)
      | _ => []
    | _ => []

end Solcore.Frontend.SourceChecks.WholeMapping
