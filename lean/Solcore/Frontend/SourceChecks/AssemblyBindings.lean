import Solcore.Frontend.SourceChecks.Bindings
import Solcore.Frontend.SourceChecks.Assembly

/-! Check the shared variable/function namespace at the original declaration spans. -/

namespace Solcore.Frontend.SourceChecks.AssemblyBindings
open Syntax

private structure Scope where
  variables : List Identifier := []
  functions : List Identifier := []

private def conflict (name : Identifier) (other : List Identifier) : List Diagnostic :=
  match other.find? (·.value == name.value) with
  | none => []
  | some found =>
    let (first, later) := if name.span.startByte < found.span.startByte then (name, found) else (found, name)
    [⟨"SC0125", later.span, s!"variable and Yul function share the name '{name.value}'", first.span, []⟩]

private def heads (ss : List YulStmt) := ss.filterMap fun s => match s.value with
  | .functionDef n .. => some n
  | _ => none

private def lets (s : YulStmt) : List Identifier := match s.value with
  | .letDecl ns _ => ns.toList
  | _ => []

local macro "scope_decreasing" : tactic => `(tactic|
  all_goals
    simp_wf
    all_goals try (have := memberSize (by assumption))
    all_goals simp only [locatedSize, nonemptySize, Option.some.sizeOf_spec] at *
    all_goals omega)

mutual
  private def block (s : Scope) (ss : List YulStmt) : List Diagnostic := Id.run do
    let fs := heads ss
    let mut errors := fs.flatMap (conflict · s.variables)
    let mut inner := {s with functions := fs ++ s.functions}
    for item in ss.attach do
      errors := errors ++ stmt inner item.val.value
      inner := {inner with variables := lets item.val ++ inner.variables}
    return errors
  termination_by sizeOf ss
  decreasing_by
    have bound := memberSize item.property
    have parts := locatedSize item.val
    omega

  private def arm (s : Scope) (v : YulCaseValue) : List Diagnostic :=
    match v with | .arm _ ss => block s ss
  termination_by sizeOf v
  decreasing_by scope_decreasing

  private def stmt (s : Scope) (v : YulStmtValue) : List Diagnostic :=
    match v with
    | .block ss | .ifThen _ ss => block s ss
    | .letDecl ns _ => checkNameList "Yul let" ns.toList ++ ns.toList.flatMap (conflict · s.functions)
    | .assign ns _ => checkNameList "Yul assignment" ns.toList
    | .switch _ cs other =>
      arm s cs.head.value ++ cs.tail.flatMap (fun c => arm s c.value) ++
        (match other with | none => [] | some ss => block s ss)
    | .forLoop i _ p b =>
      let inner := Scope.mk (i.reverse.flatMap lets ++ s.variables) (heads i ++ s.functions)
      block s i ++ block inner p ++ block inner b
    | .functionDef _ ps rs ss =>
      let ns := ps.elements ++ (rs.map (·.value.names.toList)).getD []
      checkNameList "Yul function parameters and results" ns ++ ns.flatMap (conflict · s.functions) ++
        block {variables := ns, functions := s.functions} ss
    | _ => []
  termination_by sizeOf v
  decreasing_by scope_decreasing
end

private def collectLocations (ds : List Diagnostic) : List Diagnostic :=
  let same (a b : Diagnostic) := a.code == b.code && a.span == b.span
  (ds.eraseDupsBy same).map fun d =>
    let sites := ((ds.filter (same d)).filterMap (·.related)).eraseDups.mergeSort
      (fun a b => a.startByte ≤ b.startByte)
    {d with related := sites.head?, additionalRelated := sites.drop 1}

private abbrev Visit := List Identifier → StateM (List Diagnostic) (List Identifier)

private def source (ctx : SourceInference.Context) (a : Action) : Visit :=
  match a with
  | .declare _ n .. => fun scope => pure (n :: scope)
  | .pattern ns => fun scope => pure (patternBinders ctx ns ++ scope)
  | .seq xs => fun scope => xs.foldlM (fun s x => source ctx x s) scope
  | .block b => fun scope => do let _ ← source ctx b scope; return scope
  | .choice xs => fun scope => do
    for x in xs do let _ ← source ctx x scope
    return scope
  | .loop i c b p => fun scope => do
    let inner ← source ctx i scope
    let _ ← source ctx c inner
    let _ ← source ctx b inner
    let _ ← source ctx p inner
    return scope
  | .lambda _ written b => fun scope => do
    let ps := written.filterMap lambdaParameterName
    modify (· ++ checkNameList "parameter list" ps)
    let _ ← source ctx b (ps ++ scope)
    return scope
  | .assembly ss => fun scope => do
    let diagnostics := block {variables := scope} ss
    -- A hoisted function can meet several earlier variables at the same primary range.
    modify (· ++ collectLocations diagnostics)
    return scope
  | _ => pure
termination_by sizeOf a
decreasing_by all_goals simp_wf <;> decreasing_tactic

def check (ctx : SourceInference.Context) (params : DelimitedList FunctionParameter) (a : Action) :
    List Diagnostic :=
  checkParameterList params ++ ((source ctx a (parameterNames params)).run []).2

end Solcore.Frontend.SourceChecks.AssemblyBindings

namespace Solcore.Frontend.SourceChecks

def checkAssembly (tree : Action) : List Diagnostic :=
  tree.collect (fun inLoop a => match a with
    | .assembly body => Assembly.check body inLoop
    | _ => []) false

def checkAssemblyAndNames (ctx : SourceInference.Context) (source : Syntax.FunctionDecl)
    (tree : Action) : List Diagnostic :=
  AssemblyBindings.check ctx source.value.signature.parameters tree ++ checkAssembly tree

end Solcore.Frontend.SourceChecks
