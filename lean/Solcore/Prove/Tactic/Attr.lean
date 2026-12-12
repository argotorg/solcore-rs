import Lean.Meta.Tactic.Simp.RegisterCommand

/-! The two simp sets the evaluator tactics run with (`solcore_run`, `solcore_step`,
`solcore_opcode`):

- `solcore_eval`: the evaluator's own equations, how a form, a statement, a primitive or an
  `EvalM` action steps (`Equations`, `Cells`, and the prepared bodies' facts);
- `solcore_law`: laws of prepared bodies (`CallOutcome` theorems), so a run steps over a call to a
  body with a law instead of opening it. -/

register_simp_attr solcore_eval
register_simp_attr solcore_law
