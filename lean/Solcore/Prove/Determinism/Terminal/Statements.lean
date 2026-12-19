import Solcore.Prove.Determinism.Terminal.Comparison

namespace Solcore.Prove.Determinism.Terminal
open Frontend Frontend.SourceInference SourceSemantics SourceSemantics.Dynamic Eval
private local instance statementsPolicy : FormAdmission := .withFaults
variable {fr : Frame}

theorem assignmentRhs (a : Ready fr h)
    (target : SourcePlaceResolves fr.program fr.context fr.evidence fr.source fr.environment h place value mid)
    (expr : Failed (Expr fr mid e) (ExprBad fr mid e) r k) :
    Agrees (SourcePlaceAssignmentFaults fr.program fr.context fr.evidence fr.source fr.environment h place op e) r k := by
  have seen := place_determines a.catalog target a.covered a.heap
  intro _ _ bad; cases bad <;> expose_names
  case target => exact (seen.safe fault).elim
  all_goals cases (seen.agrees resolve).2
  case rhs => exact expr.agrees fault
  all_goals exact (expr.excludes evaluate).elim

theorem itemStep_exact (xs : ExpressionSound expr) (ih : ∀ f e, ExprExact f e (expr f e)) :
    ItemExact fr item (forItemStep fr (expr fr) item) := by
  intro h r k fault a checked _ _ bad
  clear checked
  cases item
  case letDecl binder init =>
    cases init <;> simp only [forItemStep, EvalM.faults_bind, EvalM.faults_require,
      EvalM.returns_require, allocate_faults, EvalM.faults_pure, false_or, and_false,
      exists_false, or_false] at fault
    obtain ⟨_, _, ⟨ext, rfl⟩, f⟩ := fault
    cases bad with
    | polymorphicLet poly _ => exact (poly (extendBinder?_sound ext).1).elim
    | letInitializer _ other => exact ih _ _ f a other
  case expression =>
    simp only [forItemStep, EvalM.faults_bind, EvalM.faults_pure, and_false, exists_false, or_false] at fault
    cases bad with | expression other => exact ih _ _ fault a other
  case assignValue =>
    simp only [forItemStep, EvalM.faults_bind, EvalM.faults_test, EvalM.returns_test,
      resolveLocal_faults, writeLocal_faults, EvalM.faults_pure, false_or, and_false,
      exists_false, or_false] at fault
    obtain ⟨_, _, ⟨_, rfl⟩, _, _, found, f⟩ := fault
    obtain ⟨rfl, _, place⟩ := resolveLocal_sound found
    cases bad with | assignValue other => exact assignmentRhs a place (a.failedExpression ((xs ..).2 _ _ _ f) (ih _ _ f a)) other
  case assignBitNot => exact (EvalM.faults_refuse.mp fault).elim

theorem itemsStep_exact (xs : ExpressionSound expr) (ih : ∀ f e, ExprExact f e (expr f e)) (items : List ForItemForm) :
    ∀ fr, ItemsExact fr items (forItemsStep expr fr items) := by
  induction items with
  | nil => intro fr _ _ _ bad; exact (EvalM.faults_pure.mp bad).elim
  | cons item items tail =>
    intro fr h r k fault a checked _ _ _ bad
    obtain ⟨ok, rest⟩ := Bool.and_eq_true_iff.mp checked
    simp only [forItemsStep, EvalM.faults_bind] at fault
    rcases fault with first | ⟨⟨ctx, next⟩, mid, first, f⟩
    · cases bad with
      | head other => exact itemStep_exact xs ih first a ok other
      | tail run _ => exact ((forItem_determines a.catalog run a.covered a.heap).safe
          ((forItemStep_sound (xs fr) item).2 _ _ _ first)).elim
    · have run := (forItemStep_sound (xs fr) item).1 _ _ _ first
      have seen := forItem_determines a.catalog run a.covered a.heap
      have kept := forItem_preserves a.catalog.bodies run a.covered.source a.heap ok
      cases bad with
      | head other => exact (seen.safe other).elim
      | tail other later =>
        obtain ⟨rfl, rfl, rfl⟩ := seen.agrees other
        exact tail _ f ⟨a.catalog, a.covered.extend kept.1, kept.2⟩ rest later

/-- A source while loop runs the same rounds as a for loop with an empty post. -/
theorem while_to_for (run : WhileFaults p c d s env h e body r k) :
    ForLoopFaults p c d s env h e [] body r k :=
  match run with
  | .condition f => .condition f
  | .conditionType v no ty => .conditionType v no ty
  | .body v f => .body v f
  | .nextFallthrough v block next => .nextFallthrough v block .nil (while_to_for next)
  | .nextContinue v block next => .nextContinue v block .nil (while_to_for next)
termination_by structural run

-- After each successful prefix, keep exactly the heap used by the next comparison.
theorem loopStep_exact (xs : ExpressionSound expr) (ss : StatementsSound stmts)
    (xi : ∀ f e, ExprExact f e (expr f e)) (si : ∀ f ids, StmtsExact f ids (stmts f ids))
    (rec : LoopExact fr e post body again) : LoopExact fr e post body
      (loopStep fr (expr fr) (stmts fr) (forItemsStep expr fr) again e post body) := by
  intro h r k fault a ok _ _ bad
  simp only [loopStep, EvalM.faults_bind] at fault
  rcases fault with test | ⟨v, mid, test, rest⟩
  · have failed := a.failedExpression ((xs ..).2 _ _ _ test) (xi _ _ test a)
    cases bad <;> first | exact failed.agrees (by assumption) | exact (failed.excludes (by assumption)).elim
  · have ev := (xs ..).1 _ _ _ test
    split at rest
    · exact (EvalM.faults_pure.mp rest).elim
    · have live := a.expression ev
      have am := a.afterExpression ev
      simp only [EvalM.faults_bind] at rest
      rcases rest with failed | ⟨result, bh, first, rest⟩
      · obtain ⟨_, f⟩ := (ss ..).2 _ _ _ failed
        cases bad <;> expose_names
        case condition => exact (live.safe fault).elim
        case conditionType => cases (live.agrees evaluate).1; exact (not_boolean trivial).elim
        all_goals cases (live.agrees condition_evaluates).2
        all_goals first | exact si _ _ failed am fault | exact ((statements_determines a.catalog body_executes am.covered am.heap).safe f).elim
      · have block := (ss ..).1 _ _ _ first
        have seen := statements_determines a.catalog block am.covered am.heap
        have ab : Ready fr bh := { a with heap := (statements_preserve a.catalog.bodies block am.covered.source am.heap).heap }
        split at rest <;> try (simp only [EvalM.faults_pure, EvalM.faults_refuse] at rest; done)
        all_goals
          simp only [EvalM.faults_bind] at rest
          cases bad <;> expose_names
          case condition => exact (live.safe fault).elim
          case conditionType => cases (live.agrees evaluate).1; exact (not_boolean trivial).elim
          all_goals cases (live.agrees condition_evaluates).2
          all_goals try exact (seen.safe fault).elim
          all_goals
            obtain ⟨_, eq, heq⟩ := seen.agrees body_executes
            cases heq
            rw [show result.2 = _ from by assumption] at eq
            cases eq
            rcases rest with f | ⟨_, ph, run, f⟩
            · first
              | exact itemsStep_exact xs xi post fr f ab ok fault
              | obtain ⟨_, pf⟩ := (forItemsStep_sound xs post fr).2 _ _ _ f
                exact ((forItems_determines a.catalog post_executes ab.covered ab.heap ok).safe pf).elim
            · first
              | have pf := (forItemsStep_sound xs post fr).1 _ _ _ run
                exact ((forItems_determines a.catalog pf ab.covered ab.heap ok).safe fault).elim
              | have pf := (forItemsStep_sound xs post fr).1 _ _ _ run
                cases ((forItems_determines a.catalog pf ab.covered ab.heap ok).agrees post_executes).2.2
                exact rec f { a with heap := (forItems_preserve a.catalog.bodies pf a.covered.source ab.heap ok).2 } ok fault
    · exact (EvalM.faults_refuse.mp rest).elim

end Solcore.Prove.Determinism.Terminal
