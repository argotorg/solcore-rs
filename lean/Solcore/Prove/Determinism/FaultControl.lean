import Solcore.Prove.Determinism.FaultStatements

namespace Solcore.Prove.Determinism.FaultControl
open Frontend Frontend.SourceInference SourceSemantics SourceSemantics.Dynamic

variable {p : Program} {c : SourceSemantics.Context} {d : EvidenceEnvironment} {s : TypedSource} {env : Environment}
local instance : FormAdmission := .withFaults
local notation "One" h:arg e:arg v:arg k:arg => Compared (ExpressionEvaluates p c d s env h e) (ExpressionFaults p c d s env h e) v k
local notation "Stmt" h:arg i:arg => ComparedControl (StatementExecutes p c d s env h i) (NoFault (StatementFaults p c d s env h i))
local notation "Stmts" h:arg ids:arg => ComparedControl (StatementsExecute p c d s env h ids) (NoFaultFrom (StatementsFault p c d s env h ids))
local notation "BadWhile" => WhileFaults p c d s env
local notation "BadFor" => ForLoopFaults p c d s env

theorem sequence (head : (Stmt h i) inner (.fallthrough next) mid)
    (tail : NoFaultFrom (StatementsFault p inner d s next mid ids)) : NoFaultFrom (StatementsFault p c d s env h (i :: ids)) := by
  intro _ _ _ bad; cases bad with
  | head fault => exact head.safe fault
  | tail a fault => obtain ⟨rfl, eq, rfl⟩ := head.agrees a; cases eq; exact tail fault

theorem terminal (head : (Stmt h i) final out k) (stop : TerminalControl out) : NoFaultFrom (StatementsFault p c d s env h (i :: ids)) := by
  intro _ _ _ bad; cases bad with
  | head fault => exact head.safe fault
  | tail a _ => exact stop.ne_fallthrough _ (head.agrees a).2.1

theorem implicitReturn (loc : FaultStatements.Site s i (.expression e false)) (child : NoFault (ExpressionFaults p c d s env h e)) :
    NoFaultFrom (FunctionStatementsFault p c d s env h [i]) := by
  intro _ _ _ bad; cases bad with
  | singleton fault => exact FaultStatements.expression loc child fault
  | tailExpression mem eq fault => cases (loc.form mem).symm.trans eq; exact child fault

theorem singleton (src : sourceOK s) (mem : ContainsStatement s i n) (guard : ∀ e, n.form ≠ .expression e false)
    (child : NoFault (StatementFaults p c d s env h i)) : NoFaultFrom (FunctionStatementsFault p c d s env h [i]) := by
  intro _ _ _ bad; cases bad with
  | singleton fault => exact child fault
  | tailExpression other eq _ => cases statement_eq src mem other; exact guard _ eq

theorem functionSequence (head : (Stmt h i) inner (.fallthrough next) mid)
    (tail : NoFaultFrom (FunctionStatementsFault p inner d s next mid (j :: ids))) :
    NoFaultFrom (FunctionStatementsFault p c d s env h (i :: j :: ids)) := by
  intro _ _ _ bad; cases bad with
  | head fault => exact head.safe fault
  | tail a fault => obtain ⟨rfl, eq, rfl⟩ := head.agrees a; cases eq; exact tail fault

theorem functionTerminal (head : (Stmt h i) final out k) (stop : TerminalControl out) :
    NoFaultFrom (FunctionStatementsFault p c d s env h (i :: j :: ids)) := by
  intro _ _ _ bad; cases bad with
  | head fault => exact head.safe fault
  | tail a _ => exact stop.ne_fallthrough _ (head.agrees a).2.1

local macro "loopTest " bad:ident " using " test:ident : tactic =>
  `(tactic| (cases $bad:ident <;> expose_names
             case condition => exact Compared.safe $test:ident (by assumption)
             case conditionType =>
               cases (Compared.agrees $test:ident $(Lean.mkIdent `evaluate)).1
               exact $(Lean.mkIdent `not_boolean) trivial
             all_goals obtain ⟨eqv, eqh⟩ := Compared.agrees $test:ident $(Lean.mkIdent `condition_evaluates)
                       cases eqh; cases eqv))

local macro "loopBody " body:ident : tactic =>
  `(tactic| (case body => exact ComparedControl.safe $body:ident (by assumption)
             all_goals obtain ⟨_, eqv, eqh⟩ := ComparedControl.agrees $body:ident $(Lean.mkIdent `body_executes)
                       cases eqh; cases eqv))

theorem whileDone (test : One h e (.bool false) k) : NoFault (BadWhile h e ids) := by
  intro _ _ bad; loopTest bad using test

theorem forDone (test : One h e (.bool false) k) : NoFault (BadFor h e post ids) := by
  intro _ _ bad; loopTest bad using test

theorem whileNext (test : One h e (.bool true) mid) (body : (Stmts mid ids) inner ctrl k)
    (next : NoFault (BadWhile k e ids)) : NoFault (BadWhile h e ids) := by
  intro _ _ bad; loopTest bad using test; loopBody body
  all_goals exact next fault

theorem whileExit (test : One h e (.bool true) mid) (body : (Stmts mid ids) inner ctrl k)
    (leave : ControlCases.Leaves env ctrl out) : NoFault (BadWhile h e ids) := by
  intro _ _ bad; loopTest bad using test; loopBody body
  all_goals cases leave

theorem forNext (test : One h e (.bool true) mid) (body : (Stmts mid ids) inner ctrl k)
    (step : ComparedControl (ForItemsExecute p c d s env k post) (NoFaultFrom (ForItemsFault p c d s env k post)) pc pe ph)
    (next : NoFault (BadFor ph e post ids)) : NoFault (BadFor h e post ids) := by
  intro _ _ bad; loopTest bad using test; loopBody body
  case postFallthrough | postContinue => exact step.safe fault
  all_goals cases (step.agrees post_executes).2.2; exact next fault

theorem forExit (test : One h e (.bool true) mid) (body : (Stmts mid ids) inner ctrl k)
    (leave : ControlCases.Leaves env ctrl out) : NoFault (BadFor h e post ids) := by
  intro _ _ bad; loopTest bad using test; loopBody body
  all_goals cases leave

end Solcore.Prove.Determinism.FaultControl
