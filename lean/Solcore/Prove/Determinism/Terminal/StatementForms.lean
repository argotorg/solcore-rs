import Solcore.Prove.Determinism.Terminal.Statements

namespace Solcore.Prove.Determinism.Terminal
open Frontend Frontend.SourceInference SourceSemantics SourceSemantics.Dynamic Eval
open FaultStatements (Site)
private local instance statementFormsPolicy : FormAdmission := .withFaults
variable {p : Program} {c : SourceSemantics.Context} {d : EvidenceEnvironment} {s : TypedSource} {env : Environment}
local notation "Bad" => StatementFaults p c d s env
local notation "Block" => StatementsFault p c d s env
local notation "Expr" h:arg e:arg v:arg k:arg => Compared (ExpressionEvaluates p c d s env h e) (ExpressionFaults p c d s env h e) v k

local macro "atSite " bad:ident " using " loc:ident : tactic =>
  `(tactic| (cases $bad:ident <;> expose_names <;> first
    | exact (Site.present $loc:ident (by assumption)).elim
    | cases (Site.form $loc:ident (by assumption)).symm.trans (by assumption)))

local macro "matchFault " bad:ident " using " loc:ident scr:ident sel:ident : tactic =>
  `(tactic| (atSite $bad:ident using $loc:ident
             case matchScrutinee => exact (Compared.safe $scr:ident (by assumption)).elim
             all_goals obtain ⟨eqv, eqh⟩ := Compared.agrees $scr:ident $(Lean.mkIdent `scrutinee_evaluates); cases eqv; cases eqh
             case matchPattern => exact (MatchCasesSelect.excludes_patternFault $sel:ident (by assumption)).elim
             all_goals cases MatchCasesSelect.functional $sel:ident $(Lean.mkIdent `select)))

theorem matchArm (src : sourceOK s) (at' : Site s i (.matchWith res)) (mem : ContainsExpression s res.scrutinee n)
    (scr : Expr h res.scrutinee v mid) (hidden : Heap.Allocates mid n.type (some v) loc hh)
    (sel : MatchCasesSelect c v res.cases res.defaultBody (.arm ids bs))
    (ext : BindersExtend s.owner c (bs.map Prod.fst) inner)
    (alloc : BindersAllocate env hh (bs.map Prod.fst) (bs.map Prod.snd) boundEnv bound)
    (child : Across (StatementsFault p inner d s boundEnv bound ids) r k) : Agrees (Bad h i) r k := by
  intro _ _ bad; matchFault bad using at' scr sel
  cases expression_eq src mem scrutinee_contains
  obtain ⟨_, rfl⟩ := hidden.functional allocate_hidden
  subst_vars
  cases Dynamic.BindersExtend.functional ext binders_extend
  obtain ⟨rfl, rfl⟩ := alloc.functional allocate_bindings
  exact child fault

theorem matchDefault (src : sourceOK s) (at' : Site s i (.matchWith res)) (mem : ContainsExpression s res.scrutinee n)
    (scr : Expr h res.scrutinee v mid) (hidden : Heap.Allocates mid n.type (some v) loc hh)
    (sel : MatchCasesSelect c v res.cases res.defaultBody (.default ids))
    (child : Across (Block hh ids) r k) : Agrees (Bad h i) r k := by
  intro _ _ bad; matchFault bad using at' scr sel
  cases expression_eq src mem scrutinee_contains
  obtain ⟨_, rfl⟩ := hidden.functional allocate_hidden
  exact child fault

theorem ifBranch (b : Bool) (loc : Site s i (.ifThen e yes no)) (test : Expr h e (.bool b) mid)
    (child : ∀ ids, (if b then some yes else no) = some ids → Across (Block mid ids) r k) :
    Agrees (Bad h i) r k := by
  intro _ _ bad; atSite bad using loc
  case ifCondition => exact (test.safe fault).elim
  case ifConditionType => cases (test.agrees evaluate).1; exact (not_boolean trivial).elim
  all_goals obtain ⟨eq, rfl⟩ := test.agrees evaluate; cases eq; exact child _ rfl fault

theorem stmtExpression (loc : Site s i (.expression e semi))
    (eq : Agrees (ExpressionFaults p c d s env h e) r k) : Agrees (Bad h i) r k := by
  intro _ _ bad; atSite bad using loc; exact eq fault

private theorem forChecks {cond : ExpressionId} (a : sourceOK s) (mem : ContainsStatement s i n)
    (eq : n.form = .forLoop init cond post body) : init.all itemOK ∧ post.all itemOK := by
  have ck := statementBinders_of_contains a mem
  rw [eq] at ck
  exact Bool.and_eq_true_iff.mp ck

local macro "unpackStmt " f:ident : tactic =>
  `(tactic| simp only [statementFormStep, EvalM.faults_bind, EvalM.faults_test, EvalM.faults_require,
    EvalM.returns_test, EvalM.returns_require, EvalM.faults_pure, EvalM.faults_refuse,
    allocate_faults, allocateBinders_faults, resolveLocal_faults, writeLocal_faults,
    false_or, and_false, exists_false, or_false] at $f:ident)

theorem statementFormStep_exact {fr : Frame} (xs : ExpressionSound expr)
    (xi : ∀ f e, ExprExact f e (expr f e))
    (si : ∀ f ids, StmtsExact f ids (stmts f ids))
    (li : ∀ f e ps bs, LoopExact f e ps bs (loop f e ps bs))
    (mem : ContainsStatement fr.source i n) (shape : n.form = form) :
    StmtExact fr i (statementFormStep fr (expr fr) stmts (forItemsStep expr fr) loop form) := by
  intro h r k fault a _ _ bad
  have loc := FaultStatements.site a.covered.source mem shape
  have xfail {e} (f : (expr fr e).Faults h r k) :=
    a.failedExpression ((xs ..).2 _ _ _ f) (xi _ _ f a)
  cases form <;> try (unpackStmt fault; done)
  case letDecl binder init =>
    cases init <;> unpackStmt fault
    obtain ⟨_, _, ⟨ext, rfl⟩, f⟩ := fault
    atSite bad using loc
    all_goals first | exact (polymorphic (extendBinder?_sound ext).1).elim | exact xi _ _ f a (by assumption)
  case returnStmt val =>
    cases val <;> unpackStmt fault
    atSite bad using loc; exact xi _ _ fault a (by assumption)
  case expression =>
    unpackStmt fault; exact stmtExpression loc (xi _ _ fault a) bad
  case assignValue =>
    unpackStmt fault; obtain ⟨_, _, ⟨_, rfl⟩, _, _, found, f⟩ := fault
    obtain ⟨rfl, _, place⟩ := resolveLocal_sound found
    atSite bad using loc; exact assignmentRhs a place (xfail f) (by assumption)
  case ifThen =>
    unpackStmt fault; rcases fault with f | ⟨_, _, run, rest⟩
    · have dead := xfail f
      atSite bad using loc
      all_goals first | exact dead.agrees (by assumption) | exact (dead.excludes (by assumption)).elim
    · have test := (xs ..).1 _ _ _ run
      split at rest <;> unpackStmt rest
      · exact ifBranch true loc (a.expression test) (fun ids eq => by
          cases eq; exact fun other => si _ _ rest (a.afterExpression test) other) bad
      · exact ifBranch false loc (a.expression test) (fun ids eq => by
          cases eq; exact fun other => si _ _ rest (a.afterExpression test) other) bad
  case block => unpackStmt fault; atSite bad using loc; exact si _ _ fault a (by assumption)
  case matchWith =>
    unpackStmt fault; obtain ⟨_, _, ⟨found, rfl⟩, failed⟩ := fault
    rcases failed with f | ⟨v, mid, run, _, hh, alloc, rest⟩
    · have dead := xfail f
      atSite bad using loc
      all_goals first | exact dead.agrees (by assumption) | exact (dead.excludes (by assumption)).elim
    · have ev := (xs ..).1 _ _ _ run
      have good := expression_preserves a.catalog.bodies ev a.covered.source a.heap
      have hidden := allocate_sound alloc
      have hp := alloc_heap hidden good.2 good.1
      split at rest
      · next body bs select =>
        unpackStmt rest; obtain ⟨_, _, ⟨extends_, rfl⟩, _, _, bound, rest⟩ := rest
        have sel := selectCase?_sound select
        have be := extendBinders?_sound extends_
        have ba := allocateBinders_sound bound
        exact matchArm a.covered.source loc (lookupExpression?_sound found) (a.expression ev) hidden sel be ba
          (fun other => si _ _ rest ⟨a.catalog, a.covered.extend (Dynamic.BindersExtend.runtimeContextFields be),
            bind_heap ba hp (selected_values sel good.1 rfl)⟩ other) bad
      · next body select =>
        unpackStmt rest
        exact matchDefault a.covered.source loc (lookupExpression?_sound found) (a.expression ev) hidden
          (selectCase?_sound select) (fun other => si _ _ rest { a with heap := hp } other) bad
      · exact (EvalM.faults_pure.mp rest).elim
      · exact (EvalM.faults_refuse.mp rest).elim
  case forLoop init cond post body =>
    have ck := forChecks a.covered.source mem shape
    unpackStmt fault
    rcases fault with f | ⟨result, mid, run, f⟩
    · obtain ⟨_, first⟩ := (forItemsStep_sound xs init fr).2 _ _ _ f
      atSite bad using loc
      case forInitializer.refl => exact itemsStep_exact xs xi _ _ f a ck.1 (by assumption)
      case forIteration.refl => exact ((forItems_determines a.catalog initializer_executes a.covered a.heap ck.1).safe first).elim
    · have first := (forItemsStep_sound xs init fr).1 _ _ _ run
      have seen := forItems_determines a.catalog first a.covered a.heap ck.1
      have good := forItems_preserve a.catalog.bodies first a.covered.source a.heap ck.1
      atSite bad using loc
      case forInitializer.refl => exact (seen.safe fault).elim
      case forIteration.refl =>
        obtain ⟨cc, ee, hh⟩ := seen.agrees initializer_executes
        cases cc; cases ee; cases hh
        exact li _ _ _ _ f ⟨a.catalog, a.covered.extend good.1, good.2⟩ ck.2 fault
  case whileLoop => unpackStmt fault; atSite bad using loc; exact li _ _ _ _ fault a rfl (while_to_for (by assumption))
  case assembly =>
    unpackStmt fault; obtain ⟨_, rfl, halt⟩ := evalAssembly_halts fault
    atSite bad using loc
    obtain ⟨rfl, rfl⟩ := halt.functional halts
    exact ⟨rfl, rfl⟩

end Solcore.Prove.Determinism.Terminal
