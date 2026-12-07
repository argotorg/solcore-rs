import Solcore.Prove.Determinism.Test.ReplayAssembly
import Solcore.Prove.Determinism.Test.ReplayControl

namespace Solcore.Prove.Determinism.Test.Replay
open Frontend Frontend.SourceInference SourceSemantics SourceSemantics.Dynamic Eval
open Prefix

/-- Only an assembly block needs a separate Yul fuel witness. -/
def statementAt (rows : List HashRow) (n : Nat) (fr : Frame) (x : ExpressionId → EvalM Value)
    (blocks : Frame → List StatementId → EvalM Eval.StatementResult) (items : List ForItemForm → EvalM ItemResult)
    (loops : Frame → ExpressionId → List ForItemForm → List StatementId → EvalM Eval.StatementResult)
    (form : StatementForm) : EvalM Eval.StatementResult :=
  match form with
  | .assembly ls b => do
    assembly rows n fr.environment ls b
    pure (fr.context, .fallthrough fr.environment)
  | f => statementFormStep fr x blocks items loops f

theorem statement_sim (pad : List Cell) (rows n fr x y a b i j loops loops' form)
    (expr : ∀ e, Sim pad id (x e) (y e))
    (blocks : ∀ f is, Sim pad (stmt pad.length) (a f is) (b (frame pad.length f) is))
    (items : ∀ is, Sim pad (item pad.length) (i is) (j is))
    (again : ∀ f e ps bs, Sim pad (stmt pad.length) (loops f e ps bs) (loops' (frame pad.length f) e ps bs)) :
    Sim pad (stmt pad.length) (statementAt rows n fr x a i loops form)
      (statementFormStep (frame pad.length fr) y b j loops' form) := by
  cases form with
  | letDecl binder initial =>
    cases initial with
    | none => exact bind (require_ pad _ _) fun _ => bind (allocate_ pad _ _) fun _ => pure_ pad _ _
    | some e =>
      exact bind (require_ pad _ _) fun _ => bind (expr e) fun _ => bind (allocate_ pad _ _) fun _ => pure_ pad _ _
  | expression e _ => exact bind (expr e) fun _ => pure_ pad _ _
  | returnStmt e => cases e <;> first | exact pure_ pad _ _ | exact bind (expr _) fun _ => pure_ pad _ _
  | assignValue assignment op rhs =>
    exact bind (test_ pad _ _) fun _ => bind (resolve pad fr _) fun _ => bind (expr rhs) fun _ =>
      bind (writeLocal_ pad _ _ _) fun _ => pure_ pad _ _
  | ifThen cond yes no =>
    apply bind (expr cond); intro v
    cases v <;> try exact refuse_ pad _ _
    rename_i choice
    cases choice <;> cases no <;> first | exact pure_ pad _ _ | exact bind (blocks fr _) fun v => leavePure pad fr v
  | block ids => exact bind (blocks fr ids) fun v => leavePure pad fr v
  | matchWith arms =>
    apply bind (require_ pad _ _); intro node
    apply bind (expr arms.scrutinee); intro v
    apply bind (allocate_ pad _ _); intro _
    dsimp only [id, frame]
    cases eq : selectCase? fr.context v arms.cases arms.defaultBody with
    | none => exact refuse_ pad _ _
    | some choice =>
      cases choice with
      | noBranch => exact pure_ pad _ _
      | default ids => exact bind (blocks fr ids) fun r => leavePure pad fr r
      | arm ids bindings =>
        apply bind (require_ pad _ _); intro ctx
        apply bind (binders pad fr.environment _ _); intro e
        exact bind (blocks ⟨fr.program,ctx,fr.evidence,fr.source,e⟩ ids) fun r => leavePure pad fr r
  | forLoop init cond post body =>
    apply bind (items init); intro target
    exact bind (again ⟨fr.program,target.1,fr.evidence,fr.source,target.2⟩ cond post body) fun r => leavePure pad fr r
  | whileLoop cond body => exact bind (again fr cond [] body) fun r => leavePure pad fr r
  | breakStmt | continueStmt => exact pure_ pad _ _
  | assignBitNot => exact refuse_ pad _ _
  | assembly ls b => exact bind (assembly_sim pad rows n fr.environment ls b) fun _ => pure_ pad _ _

end Solcore.Prove.Determinism.Test.Replay
