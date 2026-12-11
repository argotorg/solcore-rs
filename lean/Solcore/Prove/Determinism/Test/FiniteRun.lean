import Solcore.Prove.Determinism.Test.ReplayExpressions
import Solcore.Prove.Determinism.Test.ReplayStatements

/-! Concrete terminal witnesses. A callee starts with a fresh list of private cells.
The caller regains them in their original order. The prefix invariant proves that
each completed replay has the outcome of the unbounded evaluator. -/
namespace Solcore.Prove.Determinism.Test.FiniteRun
open Frontend Frontend.SourceInference SourceSemantics SourceSemantics.Dynamic Eval
open Prefix

private structure Calls where
  expression : Frame → ExpressionId → EvalM Value
  form : Frame → List RequirementId → ExpressionForm → EvalM Value
  arguments : Frame → List ExpressionId → EvalM (List Value)
  statement : Frame → StatementId → EvalM Eval.StatementResult
  block : Frame → List StatementId → EvalM Eval.StatementResult
  functionBlock : Frame → List StatementId → EvalM Eval.StatementResult
  loop : Frame → ExpressionId → List ForItemForm → List StatementId → EvalM Eval.StatementResult
  invoke : Program → BodyInstance → EvidenceEnvironment → List Value → EvalM Value

/-- A computation without an outcome. -/
private def stuck {α : Type} : EvalM α := fun _ => none

private theorem stuck_ {α β : Type} (pad : List Cell) (f : α → β) (b : EvalM β) : Sim pad f stuck b := by
  intro h r k run; cases run

/-- The replay leaves lambdas and closures out: a closure holds locations, which the caller's
prefix shifts. -/
private def replayForm (fr : Frame) (x : ExpressionId → EvalM Value)
    (xs : List ExpressionId → EvalM (List Value))
    (iv : BodyInstance → EvidenceEnvironment → List Value → EvalM Value)
    (own : List RequirementId) : ExpressionForm → EvalM Value
  | .lambda .. => stuck
  | form => formStep fr x xs iv (fun _ _ => stuck) own form

private theorem replayForm_eq {fr x xs iv own} {form : ExpressionForm}
    (notLambda : ∀ ps r b, form ≠ .lambda ps r b) :
    replayForm fr x xs iv own form = formStep fr x xs iv (fun _ _ => stuck) own form := by
  cases form <;> first | rfl | exact absurd rfl (notLambda _ _ _)

private def step (rows : List Replay.HashRow) (n : Nat) (c : Calls) : Calls :=
  { expression := fun fr => expressionStep fr (c.form fr)
    form := fun fr => replayForm fr (c.expression fr) (c.arguments fr) (c.invoke fr.program)
    arguments := fun fr => expressionsStep (c.expression fr) (c.arguments fr)
    statement := fun fr i => do
      let node ← require (fr.source.lookupStatement? i) (.failed "statement occurrence")
      Replay.statementAt rows n fr (c.expression fr) c.block (forItemsStep c.expression fr) c.loop node.form
    block := fun fr => statementsStep fr (c.statement fr) c.block
    functionBlock := fun fr => functionStatementsStep fr (c.expression fr) (c.statement fr) c.functionBlock
    loop := fun fr e ps bs => loopStep fr (c.expression fr) (c.block fr) (forItemsStep c.expression fr)
      (c.loop fr e ps bs) e ps bs
    invoke := fun p b d vs h =>
      ((bodyStep c.functionBlock p b d vs).outcome ⟨[], h.evm⟩).map fun (r, k) =>
        (r, {k with cells := h.cells ++ k.cells}) }

private def layers (rows : List Replay.HashRow) (yulFuel : Nat) : Nat → Calls
  | 0 => ⟨fun _ _ _ => none, fun _ _ _ _ => none, fun _ _ _ => none, fun _ _ _ => none,
            fun _ _ _ => none, fun _ _ _ => none, fun _ _ _ _ _ => none, fun _ _ _ _ _ => none⟩
  | n + 1 => step rows yulFuel (layers rows yulFuel n)

private structure Sound (c : Calls) : Prop where
  expression : ∀ pad fr e, Sim pad id (c.expression fr e) (evalExpression (frame pad.length fr) e)
  form : ∀ pad fr rs form, Sim pad id (c.form fr rs form) (evalForm (frame pad.length fr) rs form)
  arguments : ∀ pad fr es, Sim pad id (c.arguments fr es) (evalExpressions (frame pad.length fr) es)
  statement : ∀ pad fr i, Sim pad (stmt pad.length) (c.statement fr i) (evalStatement (frame pad.length fr) i)
  block : ∀ pad fr bs, Sim pad (stmt pad.length) (c.block fr bs) (evalStatements (frame pad.length fr) bs)
  functionBlock : ∀ pad fr bs, Sim pad (stmt pad.length) (c.functionBlock fr bs) (evalFunctionStatements (frame pad.length fr) bs)
  loop : ∀ pad fr e ps bs, Sim pad (stmt pad.length) (c.loop fr e ps bs) (evalLoop (frame pad.length fr) e ps bs)
  invoke : ∀ pad p b d vs, Sim pad id (c.invoke p b d vs) (invokeBody p b d vs)

private theorem sound (rows y depth) : Sound (layers rows y depth) := by
  induction depth with
  | zero =>
    constructor <;> unfold Sim <;> intros <;> contradiction
  | succ n ih =>
    constructor
    · intro pad fr e; rw [evalExpression.eq_1]
      exact Prefix.expression pad fr _ _ e (ih.form pad fr)
    · intro pad fr rs f; rw [evalForm.eq_1]
      by_cases isLambda : ∃ ps r b, f = .lambda ps r b
      · obtain ⟨_, _, _, rfl⟩ := isLambda
        exact stuck_ pad id _
      · have notLambda : ∀ ps r b, f ≠ .lambda ps r b := fun ps r b e => isLambda ⟨ps, r, b, e⟩
        dsimp only [layers, step]
        rw [replayForm_eq notLambda]
        exact form_ pad fr _ _ _ _ _ _ _ _ rs f (ih.expression pad fr) (ih.arguments pad fr)
          (ih.invoke pad fr.program) (fun _ _ => stuck_ pad id _) notLambda
    · intro pad fr es; rw [evalExpressions.eq_1]
      exact Prefix.arguments pad _ _ _ _ es (ih.expression pad fr) (ih.arguments pad fr)
    · intro pad fr i; rw [evalStatement.eq_1]
      apply bind (require_ pad _ _); intro node
      exact Replay.statement_sim pad rows y fr _ _ _ _ _ _ _ _ node.form (ih.expression pad fr)
        (ih.block pad) (fun is => forItems pad fr _ _ is (ih.expression pad)) (ih.loop pad)
    · intro pad fr bs; rw [evalStatements.eq_1]
      exact Prefix.block pad fr _ _ _ _ bs (ih.statement pad fr) (ih.block pad)
    · intro pad fr bs; rw [evalFunctionStatements.eq_1]
      exact fnBlock pad fr _ _ _ _ _ _ bs (ih.expression pad fr) (ih.statement pad fr) (ih.functionBlock pad)
    · intro pad fr e ps bs; rw [evalLoop.eq_1]
      exact Prefix.loop pad fr _ _ _ _ _ _ _ _ e ps bs (ih.expression pad fr) (ih.block pad fr)
        (fun is => forItems pad fr _ _ is (ih.expression pad)) (ih.loop pad fr e ps bs)
    · intro pad p b d vs h r k done
      change Option.map _ ((bodyStep (layers rows y n).functionBlock p b d vs).outcome ⟨[],h.evm⟩) = some (r,k) at done
      obtain ⟨⟨r', after⟩, call, eq⟩ := Option.map_eq_some_iff.mp done
      cases eq
      have run := body_ (pad ++ h.cells) _ _ p b d vs (ih.functionBlock _) ⟨[],h.evm⟩ call
      rw [invokeBody.eq_1]
      simpa [heap, List.append_assoc] using run

def replay (rows : List Replay.HashRow) (fuel yulFuel : Nat) :
    Program → BodyInstance → EvidenceEnvironment → List Value → EvalM Value :=
  (layers rows yulFuel fuel).invoke

theorem faults {p b d vs h r k} {rows : List Replay.HashRow} {fuel yulFuel : Nat}
    (done : (replay rows fuel yulFuel p b d vs).Faults h r k) : (invokeBody p b d vs).Faults h r k := by
  have run := (sound rows yulFuel fuel).invoke [] p b d vs h (EvalM.faults_iff_outcome.mp done)
  simpa [heap, EvalM.faults_iff_outcome] using run

end Solcore.Prove.Determinism.Test.FiniteRun
