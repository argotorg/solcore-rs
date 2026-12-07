import Solcore.Frontend.SourceChecks.Body

namespace Solcore.Frontend.SourceChecks
open Syntax SourceInference

/-- A repeated binder or target points back to the first spelling in this list. -/
def checkNameList (label : String) (names : List Identifier) : List Diagnostic := Id.run do
  let mut seen : List Identifier := []
  let mut errors := []
  for n in names do
    if let some first := seen.find? (·.value == n.value) then
      errors := ⟨"SC0124", n.span, s!"duplicate name '{n.value}' in {label}", first.span, []⟩ :: errors
    else seen := n :: seen
  return errors.reverse

def parameterNames (params : DelimitedList FunctionParameter) : List Identifier :=
  params.elements.filterMap fun p => match p.value with | .typed _ n _ => some n | .error => none

def checkParameterList (params : DelimitedList FunctionParameter) : List Diagnostic :=
  checkNameList "parameter list" (parameterNames params)

/-- This entry covers bodyless trait headers as well as executable declarations. -/
def checkDeclarationParameters (item : TopItem) : List Diagnostic :=
  let check (f : FunctionDecl) := checkParameterList f.value.signature.parameters
  match item.value with
  | .function f => check f
  | .trait t => t.value.methods.flatMap fun m => checkParameterList m.value.signature.parameters
  | .impl i => i.value.methods.flatMap fun m => check m.value.declaration
  | .contract c => c.value.members.flatMap fun m => match m.value with
    | .function f => check f
    | .constructor f => checkParameterList f.value.parameters
    | .fallback f => checkParameterList f.value.parameters
    | _ => []
  | _ => []

def patternBinders (ctx : Context) (names : List Identifier) : List Identifier :=
  names.filter fun n => n.value != "true" && n.value != "false" &&
    !Detail.constructorLeafVisible ctx n.value && !Detail.sameNameConstructorVisible ctx n.value

/-- Each arm gets a fresh namespace, even in a multi-scrutinee match. -/
def checkPatternBindings (ctx : Context) (tree : Action) : List Diagnostic :=
  tree.collect (fun _ a => match a with
    | .pattern names => Id.run do
      let mut seen : List Identifier := []
      let mut errors := []
      for n in names do
        if let some first := seen.find? (·.value == n.value) then
          if !(patternBinders ctx [n]).isEmpty then
            errors := ⟨"SC0123", n.span, s!"duplicate pattern binding '{n.value}'", first.span, []⟩ :: errors
        else seen := n :: seen
      return errors.reverse
    | _ => []) false

def isComptimeLet (ctx : Context) (source : FunctionDecl) (n : Identifier) (ty : Option TypeExpr) : Bool :=
  source.value.comptimeLets.contains n.span ||
    (ty.bind fun t => (resolveProgramTypeExpr ctx.environment ctx.scope t).toOption).any
      (fun t => match t with | .comptime _ => true | _ => false)

/-- Includes unreachable declarations and aliases for a comptime type. -/
def checkComptimeInitializers (ctx : Context) (source : FunctionDecl) (tree : Action) : List Diagnostic :=
  tree.collect (fun _ a => match a with
    | .declare span n ty false =>
      if isComptimeLet ctx source n ty then
        [⟨"SC0409", span, s!"comptime evaluation failed: comptime let '{n.value}' has no initializer", none, []⟩]
      else []
    | _ => []) false

end Solcore.Frontend.SourceChecks
