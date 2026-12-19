import Solcore.Frontend.Prepared.Contract.Syntax

/-! Types of the monomorphic reference bound by an indexed storage write. -/

set_option autoImplicit false

namespace Solcore.Frontend.Prepared.Contract
open Syntax TypeSystem

/-- Source annotations for the values under each subscript. Preserve written
qualification and type arguments when descending an ordinary field type. -/
private def writtenElement? (t : TypeExpr) : Option TypeExpr := match t.value with
  | .mapping _ _ _ value => some value
  | .named _ (some args) => args.elements.toList.getLast?
  | _ => none

/-- A type alias can hide the written subscript layers. Recover an accessible
spelling of the normalized element, checked against its declaration identity. -/
private def spelling (env : ProgramEnvironment) (scope : ProgramTypeScope) (imports : ProgramImports)
    (s : SourceSpan) : Ty → Option TypeExpr
  | .constructor (.declaration id) => do
    let d ← env.declaration? id
    if id.moduleId == scope.currentModule then return namedType s (← d.name)
    if let some row := imports.types.find? (·.declaration.id == id) then return namedType s row.localName
    let ns ← imports.namespaces.find? (·.target == id.moduleId)
    return ⟨s, .named ⟨s, ⟨⟨⟨s, ns.localName⟩, [⟨s, ← d.name⟩]⟩⟩⟩ none⟩
  | .constructor (.builtin b) => match b with
    | .unit => some ⟨s, .tuple []⟩
    | .bool => some (namedType s "bool")
    | .word => some (namedType s "word")
    | .integer => some (namedType s "integer")
    | .string => some (namedType s "string")
    | .fixed t => some (namedType s t.name)
    | _ => none
  | .parameter p => return namedType s (← scope.genericParameters[p.index]?)
  | .product a b => return ⟨s, .tuple [← spelling env scope imports s a, ← spelling env scope imports s b]⟩
  | .application f a => do
    let fn ← spelling env scope imports s f
    let arg ← spelling env scope imports s a
    let .named n args := fn.value | none
    let xs := match args with
      | some xs => {xs.elements with tail := xs.elements.tail ++ [arg]}
      | none => ⟨arg, []⟩
    return ⟨s, .named n (some ⟨s, xs⟩)⟩
  | _ => none

def referenceAnnotations (env : ProgramEnvironment) (scope : ProgramTypeScope)
    (imports : ProgramImports) (mapping array : Option Resolved.DeclarationId) :
    Ty → TypeExpr → List TypeExpr
  | .application (.application (.constructor (.declaration id)) _) v, t =>
    if mapping == some id then atElement v t else []
  | .application (.constructor (.declaration id)) v, t =>
    if array == some id then atElement v t else []
  | _, _ => []
where
  atElement (v : Ty) (t : TypeExpr) : List TypeExpr := Id.run do
    let written := (writtenElement? t).filter fun a => (resolveProgramTypeExpr env scope a).toOption == some v
    let some a := written <|> (spelling env scope imports t.span v).filter (fun a =>
      (resolveProgramTypeExpr env scope a).toOption == some v) | return []
    return namedType t.span "storage" [a] :: referenceAnnotations env scope imports mapping array v a

end Solcore.Frontend.Prepared.Contract
