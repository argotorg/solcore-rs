import Solcore.Prove.Determinism.Terminal.StatementForms

namespace Solcore.Prove.Determinism.Terminal
open Frontend Frontend.SourceInference SourceSemantics SourceSemantics.Dynamic Eval
private local instance sequencingPolicy : FormAdmission := .withFaults
variable {fr : Frame}
variable {expr : Frame → ExpressionId → EvalM Value}
    {stmt : Frame → StatementId → EvalM Eval.StatementResult}
    {stmts funs : Frame → List StatementId → EvalM Eval.StatementResult}
    {loop : Frame → ExpressionId → List ForItemForm → List StatementId → EvalM Eval.StatementResult}

theorem statementStep_exact (xs : ExpressionSound expr) (xi : ∀ f e, ExprExact f e (expr f e))
    (si : ∀ f ids, StmtsExact f ids (stmts f ids)) (li : ∀ f e ps bs, LoopExact f e ps bs (loop f e ps bs)) :
    StmtExact fr i (statementStep fr (expr fr) stmts (forItemsStep expr fr) loop i) := by
  intro h r k fault a _ _ bad
  simp only [statementStep, EvalM.faults_bind, EvalM.faults_require, EvalM.returns_require, false_or] at fault
  obtain ⟨_, _, ⟨found, rfl⟩, fault⟩ := fault
  exact statementFormStep_exact xs xi si li (lookupStatement?_sound found) rfl fault a bad

private theorem afterFallthrough (a : Ready fr h) (run : Stmt fr h i ctx (.fallthrough next) mid) :
    Ready ⟨fr.program, ctx, fr.evidence, fr.source, next⟩ mid :=
  let good := statement_preserves a.catalog.bodies run a.covered.source a.heap
  ⟨a.catalog, a.covered.extend good.fields, good.heap⟩

-- The two sequencing judgments use the same left-to-right fallthrough rule.
local macro "sequenceFault " xs:ident xi:ident tail:ident fault:ident a:ident bad:ident : tactic =>
  `(tactic| (
    rcases $fault:ident with f | ⟨result, mid, ran, f⟩
    · cases $bad:ident with
      | head other => exact $xi:ident _ _ f $a:ident other
      | tail success _ => exact ((Ready.statement $a:ident success).safe (($xs:ident ..).2 _ _ _ f)).elim
    · split at f
      · next next eq =>
        have head := ($xs:ident ..).1 _ _ _ ran
        change Stmt _ _ _ _ result.2 _ at head
        rw [eq] at head
        have seen := Ready.statement $a:ident head
        cases $bad:ident with
        | head other => exact (seen.safe other).elim
        | tail other later =>
          obtain ⟨cc, same, hh⟩ := seen.agrees other
          cases cc; cases same; cases hh
          exact $tail:ident _ _ f (afterFallthrough $a:ident head) later
      · exact (EvalM.faults_pure.mp f).elim))

theorem statementsStep_exact (ss : StatementSound stmt) (si : ∀ f i, StmtExact f i (stmt f i))
    (tail : ∀ f is, StmtsExact f is (stmts f is)) :
    StmtsExact fr ids (statementsStep fr (stmt fr) stmts ids) := by
  intro h r k fault a _ _ _ bad
  cases ids with
  | nil => exact (EvalM.faults_pure.mp fault).elim
  | cons i is => simp only [statementsStep, EvalM.faults_bind] at fault; sequenceFault ss si tail fault a bad

theorem functionStatementsStep_exact (ss : StatementSound stmt) (xi : ∀ f e, ExprExact f e (expr f e))
    (si : ∀ f i, StmtExact f i (stmt f i)) (tail : ∀ f is, FnExact f is (funs f is)) :
    FnExact fr ids (functionStatementsStep fr (expr fr) (stmt fr) funs ids) := by
  intro h r k fault a _ _ _ bad
  cases ids with
  | nil => exact (EvalM.faults_pure.mp fault).elim
  | cons i is =>
    cases is with
    | nil =>
      simp only [functionStatementsStep, EvalM.faults_bind, EvalM.faults_require, EvalM.returns_require, false_or] at fault
      obtain ⟨_, _, ⟨found, rfl⟩, failed⟩ := fault
      have mem := lookupStatement?_sound found
      split at failed
      · next e eq =>
        simp only [EvalM.faults_bind, EvalM.faults_pure, and_false, exists_false, or_false] at failed
        have loc := FaultStatements.site a.covered.source mem eq
        cases bad with
        | singleton other => exact stmtExpression loc (xi _ _ failed a) other
        | tailExpression contains shape other => cases (loc.form contains).symm.trans shape; exact xi _ _ failed a other
      · next guard =>
        cases bad with
        | singleton other => exact si _ _ failed a other
        | tailExpression contains shape _ => cases statement_eq a.covered.source mem contains; exact (guard _ shape).elim
    | cons j js => simp only [functionStatementsStep, EvalM.faults_bind] at fault; sequenceFault ss si tail fault a bad

theorem bodyStep_exact (fs : FunctionStatementsSound funs) (ih : ∀ f ids, FnExact f ids (funs f ids)) :
    BodyExact p b d args (bodyStep funs p b d args) := by
  intro h r k fault cat frame argsOK hp _ _ bad
  simp only [bodyStep, EvalM.faults_bind, EvalM.faults_test, EvalM.faults_require,
    EvalM.returns_test, EvalM.returns_require, allocateBinders_faults, false_or] at fault
  obtain ⟨_, _, ⟨covers, rfl⟩, ids, _, ⟨roots, rfl⟩, ctx, _, ⟨ext, rfl⟩, env, mid, alloc, failed⟩ := fault
  rcases failed with f | ⟨_, _, _, f⟩
  · have be := extendBinders?_mono ext
    have ba := allocateBinders_sound alloc
    have atBody : Ready ⟨p,ctx,d,b.source,env⟩ mid :=
      ⟨cat, ⟨frame.bindInputs be, (Dynamic.MonoBindersExtend.runtimeContextFields be).covers (evidenceCovers_sound covers)⟩,
        bind_heap ba hp argsOK⟩
    cases bad with
    | arity wrong => exact (wrong ba.length_eq).elim
    | statements rs be' ba' other | controlEscape rs be' ba' other _ =>
      all_goals
        cases roots_eq (statementRoots?_sound roots) rs
        cases Dynamic.MonoBindersExtend.functional be be'
        obtain ⟨rfl, rfl⟩ := ba.functional ba'
      first | exact ih _ _ f atBody other
            | obtain ⟨_, stopped⟩ := (fs ..).2 _ _ _ f
              exact ((functionStatements_determines cat other atBody.covered atBody.heap).safe stopped).elim
  · split at f <;> simp only [EvalM.faults_bind, EvalM.faults_test, EvalM.faults_pure,
      EvalM.faults_refuse, false_or, and_false, exists_false] at f

theorem closureStep_exact (fs : FunctionStatementsSound funs) (ih : ∀ f ids, FnExact f ids (funs f ids)) :
    ClosureExact p fn args (closureStep funs p fn args) := by
  intro h r k fault cat fnOK argsOK hp _ _ _ _ _ bad
  unfold closureStep at fault
  split at fault
  · simp only [EvalM.faults_bind, EvalM.faults_test, EvalM.faults_require, EvalM.returns_test,
      EvalM.returns_require, copyEnvironment_faults, allocateBinders_faults, false_or] at fault
    obtain ⟨_, _, ⟨ok, rfl⟩, ctx, _, ⟨ext, rfl⟩, entry, copied, copy, env, mid, alloc, failed⟩ := fault
    rcases failed with f | ⟨_, _, _, f⟩
    · have frame := closureFrameOK_sound ok
      have be := extendBinders?_mono ext
      have cp := copyEnvironment_sound copy
      have ba := allocateBinders_sound alloc
      have atBody : Ready ⟨p,ctx,fn.evidence,fn.source,env⟩ mid :=
        ⟨cat, ⟨(closure_frame fnOK frame).bindInputs be,
          (Dynamic.MonoBindersExtend.runtimeContextFields be).covers frame.evidence_covers⟩,
          bind_heap ba (copy_heap cp hp) argsOK⟩
      cases bad with
      | notCallable no => exact (no trivial).elim
      | closureArity wrong => exact (wrong ba.length_eq).elim
      | closureBody _ _ be' cp' ba' other | closureControlEscape _ _ be' cp' ba' other _ =>
        all_goals
          cases Dynamic.MonoBindersExtend.functional be be'
          obtain ⟨rfl, rfl⟩ := cp.functional cp'
          obtain ⟨rfl, rfl⟩ := ba.functional ba'
        first | exact ih _ _ f atBody other
              | obtain ⟨_, stopped⟩ := (fs ..).2 _ _ _ f
                exact ((functionStatements_determines cat other atBody.covered atBody.heap).safe stopped).elim
    · split at f <;> simp only [EvalM.faults_bind, EvalM.faults_test, EvalM.faults_pure,
        EvalM.faults_refuse, false_or, and_false, exists_false] at f
  · next wrong =>
    obtain ⟨rfl, rfl⟩ := EvalM.faults_fault.mp fault
    cases bad with
    | notCallable no => exact (no trivial).elim
    | closureArity _ => exact ⟨rfl, rfl⟩
    | closureBody _ _ _ _ ba' _ | closureControlEscape _ _ _ _ ba' _ _ =>
      all_goals exact (wrong ba'.length_eq).elim

end Solcore.Prove.Determinism.Terminal
