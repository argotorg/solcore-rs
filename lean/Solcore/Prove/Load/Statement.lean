import Solcore.Prove.Load.Basic

/-! Statement annotations in a numbered SAIL body. -/

namespace Solcore.Prove.Load
open Frontend.SourceInference SourceSemantics TypeSystem

private def sequenceFacts : List StatementFacts → BodyFacts
  | [] => .empty
  | [s] => .singleton s
  | s :: t :: rest => .cons s (sequenceFacts (t :: rest))

/-- Compute the result of a statement from its enclosing return type and its children.
The branch tests use the typing rules' `sawReturn`, including in a sequence whose
ordinary control would already have stopped. -/
def statementFacts? (result : Ty) (expression : ExpressionId → Option Ty)
    (statement : StatementId → Option StatementFacts) (form : StatementForm) :
    Option StatementFacts := do
  let body := fun ids => sequenceFacts <$> List.mapM statement ids
  let branch := fun returns control =>
    (⟨if returns then result else .unit, returns, returns, control⟩ : StatementFacts)
  match form with
  | .returnStmt _ => return ⟨result, true, true, .returned⟩
  | .expression id false =>
    let type ← expression id
    return ⟨type, true, false, .ordinary type⟩
  | .ifThen _ yes no =>
    let yes ← body yes
    let no ← (no.mapM body)
    let other := no.getD .empty
    return branch (yes.sawReturn && other.sawReturn) (yes.control.branches other.control)
  | .block children =>
    let inner ← body children
    return ⟨inner.type, inner.sawReturn, inner.sawReturn, inner.control.eraseValue⟩
  | .matchWith m =>
    let cases ← m.cases.mapM fun c => body c.body
    let fallback ← m.defaultBody.mapM body
    -- With no arms there is no transfer to merge. The annotation still has a
    -- specified value, independently of the typing rule’s exhaustiveness premise.
    let control := (mergeBodyControls cases fallback).getD {fallthrough := none}
    return branch (allBodiesSawReturn cases && fallback.all (·.sawReturn)) control.eraseValue
  | .forLoop _ _ _ children | .whileLoop _ children =>
    return ⟨.unit, false, false, .loop (← body children).control⟩
  | .breakStmt => return ⟨.unit, false, false, .breaking⟩
  | .continueStmt => return ⟨.unit, false, false, .continuing⟩
  | .letDecl .. | .expression _ true | .assignValue .. | .assignBitNot _ | .assembly .. =>
    return ⟨.unit, false, false, .ordinary .unit⟩

end Solcore.Prove.Load
