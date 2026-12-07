import Solcore.Prove.Determinism.ExpressionCases

/-! Statement inversion uses the occurrence's known form before it compares any child. -/
namespace Solcore.Prove.Determinism.StatementCases

open Frontend Frontend.SourceInference SourceSemantics SourceSemantics.Dynamic

variable {p : Program} {c : SourceSemantics.Context} {d : EvidenceEnvironment} {s : TypedSource} {env : Environment}
local notation "Stmt" => StatementExecutes p c d s env
local notation "Stmts" => StatementsExecute p c d s env
local notation "Expr" => ExpressionEvaluates p c d s env

def AtForm (s : TypedSource) (i : StatementId) (f : StatementForm) : Prop :=
  ∀ {n}, ContainsStatement s i n → n.form = f

theorem atForm (src : sourceOK s) (mem : ContainsStatement s i n) (eq : n.form = f) : AtForm s i f :=
  fun other => (congrArg StatementNode.form (statement_eq src other mem)).trans eq

-- Identify the competing occurrence and form by type, including for a new statement constructor.
local macro "invertStmt " other:ident " using " shape:ident : tactic =>
  `(tactic| (cases $other:ident <;> expose_names <;>
    cases ($shape:ident (by assumption)).symm.trans (by assumption)))

theorem uninitialized (shape : AtForm s i (.letDecl b none)) (ext : BinderExtends s.owner c b c')
    (alloc : Heap.Allocates h b.scheme.body none loc k) :
    AgreesFrom (Stmt h i) c' (.fallthrough ((b.id, loc) :: env)) k := by
  intro _ _ _ other
  invertStmt other using shape
  obtain ⟨rfl, rfl⟩ := alloc.functional allocate
  exact ⟨Dynamic.BinderExtends.functional ext extension, rfl, rfl⟩

theorem initialized (shape : AtForm s i (.letDecl b (some init))) (mono : b.scheme.quantified = [])
    (ih : Agrees (Expr h init) v mid) (ext : BinderExtends s.owner c b c')
    (alloc : Heap.Allocates mid b.scheme.body (some v) loc k) :
    AgreesFrom (Stmt h i) c' (.fallthrough ((b.id, loc) :: env)) k := by
  intro _ _ _ other
  invertStmt other using shape
  case letInitialized =>
    obtain ⟨rfl, rfl⟩ := ih evaluate
    obtain ⟨rfl, rfl⟩ := alloc.functional allocate
    exact ⟨Dynamic.BinderExtends.functional ext extension, rfl, rfl⟩
  case letInitializedGeneralized => exact (polymorphic mono).elim

theorem generalized (src : sourceOK s) (shape : AtForm s i (.letDecl b (some init))) (poly : b.scheme.quantified ≠ [])
    (snap : EnvironmentCopies s env h captured mid) (cap : GeneralizedClosureCaptures c s captured b init f)
    (ext : BinderExtends s.owner c b c') (alloc : Heap.AllocatesGeneralized mid f loc k) :
    AgreesFrom (Stmt h i) c' (.fallthrough ((b.id, loc) :: env)) k := by
  intro _ _ _ other
  invertStmt other using shape
  case letInitialized => exact (poly monomorphic).elim
  case letInitializedGeneralized =>
    obtain ⟨rfl, rfl⟩ := snap.functional snapshot
    cases captured_eq src cap captures
    obtain ⟨rfl, rfl⟩ := alloc.functional allocate
    exact ⟨Dynamic.BinderExtends.functional ext extension, rfl, rfl⟩

theorem returnUnit (shape : AtForm s i (.returnStmt none)) : AgreesFrom (Stmt h i) c (.returned .unit) h := by
  intro _ _ _ other; invertStmt other using shape; exact ⟨rfl, rfl, rfl⟩

theorem returnValue (shape : AtForm s i (.returnStmt (some e))) (ih : Agrees (Expr h e) v k) :
    AgreesFrom (Stmt h i) c (.returned v) k := by
  intro _ _ _ other; invertStmt other using shape
  obtain ⟨rfl, rfl⟩ := ih evaluate
  exact ⟨rfl, rfl, rfl⟩

theorem expression (shape : AtForm s i (.expression e semi)) (ih : Agrees (Expr h e) v k) :
    AgreesFrom (Stmt h i) c (.fallthrough env) k := by
  intro _ _ _ other; invertStmt other using shape; exact ⟨rfl, rfl, (ih evaluate).2⟩

theorem assign (shape : AtForm s i (.assignValue a op rhs))
    (ih : Agrees (SourcePlaceAssignment p c d s (CompoundAssignmentApplies a.target.type op) env h a.target rhs) v k) :
    AgreesFrom (Stmt h i) c (.fallthrough env) k := by
  intro _ _ _ other; invertStmt other using shape; exact ⟨rfl, rfl, (ih assignment_executes).2⟩

theorem bitNot (shape : AtForm s i (.assignBitNot a))
    (ih : Agrees (SourcePlaceSnapshotUpdate p c d s (BitNotAssignmentApplies a.target.type) env h a.target) v k) :
    AgreesFrom (Stmt h i) c (.fallthrough env) k := by
  intro _ _ _ other; invertStmt other using shape; exact ⟨rfl, rfl, (ih assignment_executes).2⟩

theorem ifTrue (shape : AtForm s i (.ifThen test yes no)) (testIH : Agrees (Expr h test) (.bool true) mid)
    (ih : AgreesFrom (Stmts mid yes) c' out k) : AgreesFrom (Stmt h i) c (restoreControl env out) k := by
  intro _ _ _ other; invertStmt other using shape
  all_goals obtain ⟨eq, rfl⟩ := testIH condition_evaluates; cases eq
  obtain ⟨_, rfl, rfl⟩ := ih body_executes
  exact ⟨rfl, rfl, rfl⟩

theorem ifFalse (shape : AtForm s i (.ifThen test yes (some no))) (testIH : Agrees (Expr h test) (.bool false) mid)
    (ih : AgreesFrom (Stmts mid no) c' out k) : AgreesFrom (Stmt h i) c (restoreControl env out) k := by
  intro _ _ _ other; invertStmt other using shape
  all_goals obtain ⟨eq, rfl⟩ := testIH condition_evaluates; cases eq
  obtain ⟨_, rfl, rfl⟩ := ih body_executes
  exact ⟨rfl, rfl, rfl⟩

theorem ifNoElse (shape : AtForm s i (.ifThen test yes none)) (ih : Agrees (Expr h test) (.bool false) k) :
    AgreesFrom (Stmt h i) c (.fallthrough env) k := by
  intro _ _ _ other; invertStmt other using shape
  all_goals obtain ⟨eq, rfl⟩ := ih condition_evaluates; cases eq
  exact ⟨rfl, rfl, rfl⟩

theorem block (shape : AtForm s i (.block ids)) (ih : AgreesFrom (Stmts h ids) c' out k) :
    AgreesFrom (Stmt h i) c (restoreControl env out) k := by
  intro _ _ _ other; invertStmt other using shape
  obtain ⟨_, rfl, rfl⟩ := ih body_executes
  exact ⟨rfl, rfl, rfl⟩

theorem breakStmt (shape : AtForm s i .breakStmt) : AgreesFrom (Stmt h i) c (.breaking env) h := by
  intro _ _ _ other; invertStmt other using shape; exact ⟨rfl, rfl, rfl⟩

theorem continueStmt (shape : AtForm s i .continueStmt) : AgreesFrom (Stmt h i) c (.continuing env) h := by
  intro _ _ _ other; invertStmt other using shape; exact ⟨rfl, rfl, rfl⟩

theorem assembly (shape : AtForm s i (.assembly locals body)) (run : AssemblyExecutes env h locals body k) :
    AgreesFrom (Stmt h i) c (.fallthrough env) k := by
  intro _ _ _ other
  invertStmt other using shape
  exact ⟨rfl, rfl, run.functional executes⟩

-- Compare the evaluated scrutinee and its selected arm before allocating bindings.
local macro "alignMatch " scr:ident " and " sel:ident : tactic =>
  `(tactic| (obtain ⟨valuesEq, heapsEq⟩ := $scr:ident $(Lean.mkIdent `scrutinee_evaluates)
             cases valuesEq; cases heapsEq
             cases MatchCasesSelect.functional $sel:ident $(Lean.mkIdent `select)))

theorem matchArm (src : sourceOK s) (shape : AtForm s i (.matchWith res)) (mem : ContainsExpression s res.scrutinee n)
    (scr : Agrees (Expr h res.scrutinee) v mid) (hidden : Heap.Allocates mid n.type (some v) loc hh)
    (sel : MatchCasesSelect c v res.cases res.defaultBody (.arm ids bs))
    (ext : BindersExtend s.owner c (bs.map Prod.fst) inner)
    (alloc : BindersAllocate env hh (bs.map Prod.fst) (bs.map Prod.snd) boundEnv bound)
    (ih : AgreesFrom (StatementsExecute p inner d s boundEnv bound ids) c' out k) :
    AgreesFrom (Stmt h i) c (restoreControl env out) k := by
  intro _ _ _ other; invertStmt other using shape
  all_goals alignMatch scr and sel
  cases expression_eq src mem scrutinee_contains
  obtain ⟨_, rfl⟩ := hidden.functional allocate_hidden
  subst_vars
  cases Dynamic.BindersExtend.functional ext binders_extend
  obtain ⟨rfl, rfl⟩ := alloc.functional allocate_bindings
  obtain ⟨_, rfl, rfl⟩ := ih execute
  exact ⟨rfl, rfl, rfl⟩

theorem matchDefault (src : sourceOK s) (shape : AtForm s i (.matchWith res)) (mem : ContainsExpression s res.scrutinee n)
    (scr : Agrees (Expr h res.scrutinee) v mid) (hidden : Heap.Allocates mid n.type (some v) loc hh)
    (sel : MatchCasesSelect c v res.cases res.defaultBody (.default ids)) (ih : AgreesFrom (Stmts hh ids) c' out k) :
    AgreesFrom (Stmt h i) c (restoreControl env out) k := by
  intro _ _ _ other; invertStmt other using shape
  all_goals alignMatch scr and sel
  cases expression_eq src mem scrutinee_contains
  obtain ⟨_, rfl⟩ := hidden.functional allocate_hidden
  obtain ⟨_, rfl, rfl⟩ := ih execute
  exact ⟨rfl, rfl, rfl⟩

theorem matchNone (src : sourceOK s) (shape : AtForm s i (.matchWith res)) (mem : ContainsExpression s res.scrutinee n)
    (scr : Agrees (Expr h res.scrutinee) v mid) (hidden : Heap.Allocates mid n.type (some v) loc k)
    (sel : MatchCasesSelect c v res.cases res.defaultBody .noBranch) : AgreesFrom (Stmt h i) c (.fallthrough env) k := by
  intro _ _ _ other; invertStmt other using shape
  all_goals alignMatch scr and sel
  cases expression_eq src mem scrutinee_contains
  exact ⟨rfl, rfl, (hidden.functional allocate_hidden).2⟩

theorem forStmt (shape : AtForm s i (.forLoop init test post ids))
    (start : AgreesFrom (ForItemsExecute p c d s env h init) inner next mid)
    (loop : AgreesFrom (ForLoopExecutes p inner d s next mid test post ids) c' out k) :
    AgreesFrom (Stmt h i) c (restoreControl env out) k := by
  intro _ _ _ other; invertStmt other using shape
  obtain ⟨rfl, rfl, rfl⟩ := start initializer_executes
  obtain ⟨_, rfl, rfl⟩ := loop iterate
  exact ⟨rfl, rfl, rfl⟩

theorem whileStmt (shape : AtForm s i (.whileLoop test ids)) (loop : AgreesFrom (WhileExecutes p c d s env h test ids) c' out k) :
    AgreesFrom (Stmt h i) c (restoreControl env out) k := by
  intro _ _ _ other; invertStmt other using shape
  obtain ⟨_, rfl, rfl⟩ := loop iterate
  exact ⟨rfl, rfl, rfl⟩

end Solcore.Prove.Determinism.StatementCases
