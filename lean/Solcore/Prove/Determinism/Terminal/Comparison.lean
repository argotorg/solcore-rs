import Solcore.Prove.Determinism.Evaluator

/-! Local comparisons along a reported evaluator fault. -/
namespace Solcore.Prove.Determinism.Terminal
open Frontend Frontend.SourceInference SourceSemantics SourceSemantics.Dynamic Eval
private local instance comparisonPolicy : FormAdmission := .withFaults

structure Ready (fr : Frame) (h : Heap) : Prop where
  catalog : FaultCatalog fr.program
  covered : CoveredFrame fr.program fr.context fr.evidence fr.source
  heap : heapOK h

abbrev Expr (fr : Frame) := ExpressionEvaluates fr.program fr.context fr.evidence fr.source fr.environment
abbrev ExprBad (fr : Frame) := ExpressionFaults fr.program fr.context fr.evidence fr.source fr.environment
abbrev FormBad (fr : Frame) := ExpressionFormFaults fr.program fr.context fr.evidence fr.source fr.environment
abbrev Args (fr : Frame) := ExpressionsEvaluate fr.program fr.context fr.evidence fr.source fr.environment
abbrev ArgsBad (fr : Frame) := ExpressionsFault fr.program fr.context fr.evidence fr.source fr.environment
abbrev Stmt (fr : Frame) := StatementExecutes fr.program fr.context fr.evidence fr.source fr.environment
abbrev StmtBad (fr : Frame) := StatementFaults fr.program fr.context fr.evidence fr.source fr.environment
abbrev Stmts (fr : Frame) := StatementsExecute fr.program fr.context fr.evidence fr.source fr.environment
abbrev StmtsBad (fr : Frame) := StatementsFault fr.program fr.context fr.evidence fr.source fr.environment
abbrev FnBad (fr : Frame) := FunctionStatementsFault fr.program fr.context fr.evidence fr.source fr.environment
abbrev ItemsBad (fr : Frame) := ForItemsFault fr.program fr.context fr.evidence fr.source fr.environment
abbrev ForBad (fr : Frame) := ForLoopFaults fr.program fr.context fr.evidence fr.source fr.environment

/-- A reported fault rules out every success and fixes the reason and heap of every fault. -/
structure Failed (success : α → Heap → Prop) (failure : SemanticFault → Heap → Prop)
    (reason : SemanticFault) (after : Heap) : Prop where
  excludes {v k} : success v k → False
  agrees : Agrees failure reason after

abbrev Across (bad : SourceSemantics.Context → SemanticFault → Heap → Prop) (r : SemanticFault) (h : Heap) :=
  ∀ {final}, Agrees (bad final) r h

theorem Ready.expression (a : Ready fr h) (run : Expr fr h i v k) :
    Compared (Expr fr h i) (ExprBad fr h i) v k :=
  expression_determines a.catalog run a.covered a.heap

theorem Ready.afterExpression (a : Ready fr h) (run : Expr fr h i v k) : Ready fr k :=
  { a with heap := (expression_preserves a.catalog.bodies run a.covered.source a.heap).2 }

theorem Ready.arguments (a : Ready fr h) (run : Args fr h ids vs k) :
    Compared (Args fr h ids) (ArgsBad fr h ids) vs k :=
  expressions_determines a.catalog run a.covered a.heap

theorem Ready.afterArguments (a : Ready fr h) (run : Args fr h ids vs k) : valuesOK vs ∧ heapOK k :=
  expressions_preserve a.catalog.bodies run a.covered.source a.heap

theorem Ready.failedExpression {id : ExpressionId} (a : Ready fr h) (bad : ExprBad fr h id r k)
    (eq : Agrees (ExprBad fr h id) r k) : Failed (Expr fr h id) (ExprBad fr h id) r k :=
  ⟨fun run => (a.expression run).safe bad, eq⟩

theorem Ready.failedArguments (a : Ready fr h) (bad : ArgsBad fr h ids r k)
    (eq : Agrees (ArgsBad fr h ids) r k) : Failed (Args fr h ids) (ArgsBad fr h ids) r k :=
  ⟨fun run => (a.arguments run).safe bad, eq⟩

theorem Ready.statement (a : Ready fr h) (run : Stmt fr h i ctx out k) :
    ComparedControl (Stmt fr h i) (NoFault (StmtBad fr h i)) ctx out k :=
  statement_determines a.catalog run a.covered a.heap

-- The approximation used by fixed-point induction also supplies ordinary soundness.
abbrev ExprExact fr id (action : EvalM Value) := ∀ {h r k}, action.Faults h r k → Ready fr h →
  Agrees (ExprBad fr h id) r k
abbrev FormExact fr own form (action : EvalM Value) := ∀ {h r k}, action.Faults h r k → Ready fr h →
  ∀ {ids path}, OrdinaryRequirementLayout ids path own → faultFormOK form ids path → Agrees (FormBad fr h form ids path) r k
abbrev ArgsExact fr ids (action : EvalM (List Value)) := ∀ {h r k}, action.Faults h r k → Ready fr h →
  Agrees (ArgsBad fr h ids) r k
abbrev StmtExact fr id (action : EvalM Eval.StatementResult) := ∀ {h r k}, action.Faults h r k → Ready fr h →
  Agrees (StmtBad fr h id) r k
abbrev StmtsExact fr ids (action : EvalM Eval.StatementResult) := ∀ {h r k}, action.Faults h r k → Ready fr h →
  Across (StmtsBad fr h ids) r k
abbrev FnExact fr ids (action : EvalM Eval.StatementResult) := ∀ {h r k}, action.Faults h r k → Ready fr h →
  Across (FnBad fr h ids) r k
abbrev BodyExact p (b : BodyInstance) d args (action : EvalM Value) := ∀ {h r k}, action.Faults h r k →
  FaultCatalog p → FrameAdmitted p b.context b.source → valuesOK args → heapOK h → Agrees (BodyFaults p b d h args) r k
abbrev ClosureExact p (fn : Closure) args (action : EvalM Value) := ∀ {h r k}, action.Faults h r k →
  FaultCatalog p → valueOK (.closure fn) → valuesOK args → heapOK h →
  ∀ {c d inv}, Agrees (CallableFaults p c d inv h (.closure fn) args) r k
abbrev ItemExact fr item (action : EvalM ItemResult) := ∀ {h r k}, action.Faults h r k → Ready fr h →
  itemOK item → Agrees (ForItemFaults fr.program fr.context fr.evidence fr.source fr.environment h item) r k
abbrev ItemsExact fr items (action : EvalM ItemResult) := ∀ {h r k}, action.Faults h r k → Ready fr h →
  items.all itemOK → Across (ItemsBad fr h items) r k
abbrev LoopExact fr cond post body (action : EvalM Eval.StatementResult) := ∀ {h r k}, action.Faults h r k → Ready fr h →
  post.all itemOK → Agrees (ForBad fr h cond post body) r k

end Solcore.Prove.Determinism.Terminal
