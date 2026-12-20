import Solcore.Prove.Determinism.StatementCases

/-! Source sequencing and loop control after comparing a successful prefix. -/
namespace Solcore.Prove.Determinism.ControlCases

open Frontend Frontend.SourceInference SourceSemantics SourceSemantics.Dynamic
variable {p : Program} {c : SourceSemantics.Context} {d : EvidenceEnvironment} {s : TypedSource} {env : Environment}
local notation "Stmt" => StatementExecutes p c d s env
local notation "Stmts" => StatementsExecute p c d s env
local notation "Fn" => FunctionStatementsExecute p c d s env
local notation "Expr" => ExpressionEvaluates p c d s env
local notation "While" => WhileExecutes p c d s env
local notation "For" => ForLoopExecutes p c d s env

theorem sequence (head : AgreesFrom (Stmt h i) inner (.fallthrough next) mid)
    (tail : AgreesFrom (StatementsExecute p inner d s next mid ids) c' out k) :
    AgreesFrom (Stmts h (i :: ids)) c' out k := by
  intro _ _ _ other
  cases other with
  | cons a b =>
    obtain ⟨rfl, eq, rfl⟩ := head a; cases eq; exact tail b
  | terminal a stop => exact (stop.ne_fallthrough _ (head a).2.1.symm).elim

theorem terminal (head : AgreesFrom (Stmt h i) c' out k) (stop : TerminalControl out) :
    AgreesFrom (Stmts h (i :: ids)) c' out k := by
  intro _ _ _ other
  cases other with
  | cons a _ => exact (stop.ne_fallthrough _ (head a).2.1).elim
  | terminal a _ => exact head a

theorem implicitReturn (shape : StatementCases.AtForm s i (.expression e false)) (ih : Agrees (Expr h e) v k) :
    AgreesFrom (Fn h [i]) c (.returned v) k := by
  intro _ _ _ other
  cases other with
  | tailExpression mem form eval =>
    cases (shape mem).symm.trans form
    obtain ⟨rfl, rfl⟩ := ih eval; exact ⟨rfl, rfl, rfl⟩
  | singleton mem no _ => exact (no _ (shape mem)).elim

theorem singleton (src : sourceOK s) (mem : ContainsStatement s i n) (no : ∀ e, n.form ≠ .expression e false)
    (ih : AgreesFrom (Stmt h i) c' out k) : AgreesFrom (Fn h [i]) c' out k := by
  intro _ _ _ other
  cases other with
  | tailExpression mem' form _ => cases statement_eq src mem mem'; exact (no _ form).elim
  | singleton _ _ exec => exact ih exec

theorem functionSequence (head : AgreesFrom (Stmt h i) inner (.fallthrough next) mid)
    (tail : AgreesFrom (FunctionStatementsExecute p inner d s next mid (j :: ids)) c' out k) :
    AgreesFrom (Fn h (i :: j :: ids)) c' out k := by
  intro _ _ _ other
  cases other with
  | cons a b => obtain ⟨rfl, eq, rfl⟩ := head a; cases eq; exact tail b
  | terminal a stop => exact (stop.ne_fallthrough _ (head a).2.1.symm).elim

theorem functionTerminal (head : AgreesFrom (Stmt h i) c' out k) (stop : TerminalControl out) :
    AgreesFrom (Fn h (i :: j :: ids)) c' out k := by
  intro _ _ _ other
  cases other with
  | cons a _ => exact (stop.ne_fallthrough _ (head a).2.1).elim
  | terminal a _ => exact head a

inductive Repeats : ControlOutcome → Prop where
  | fall {locals : Environment} : Repeats (.fallthrough locals)
  | next {locals : Environment} : Repeats (.continuing locals)

inductive Leaves (env : Environment) : ControlOutcome → ControlOutcome → Prop where
  | breaks : Leaves env (.breaking inner) (.fallthrough env)
  | returns : Leaves env (.returned v) (.returned v)

local macro "compareTest " other:ident " with " ih:ident : tactic =>
  `(tactic| (cases $other:ident <;> expose_names <;>
    (obtain ⟨valuesEq, heapsEq⟩ := $ih:ident $(Lean.mkIdent `condition_evaluates); cases heapsEq; cases valuesEq)))

theorem whileDone (testIH : Agrees (Expr h test) (.bool false) k) :
    AgreesFrom (While h test ids) c (.fallthrough env) k := by
  intro _ _ _ other; compareTest other with testIH; exact ⟨rfl, rfl, rfl⟩

theorem forDone (testIH : Agrees (Expr h test) (.bool false) k) :
    AgreesFrom (For h test post ids) c (.fallthrough env) k := by
  intro _ _ _ other; compareTest other with testIH; exact ⟨rfl, rfl, rfl⟩

theorem whileNext (testIH : Agrees (Expr h test) (.bool true) mid) (bodyIH : AgreesFrom (Stmts mid ids) inner ctrl nextHeap)
    (again : Repeats ctrl) (nextIH : AgreesFrom (While nextHeap test ids) c out k) :
    AgreesFrom (While h test ids) c out k := by
  intro _ _ _ other; compareTest other with testIH
  all_goals obtain ⟨_, eq, rfl⟩ := bodyIH body_executes; cases eq
  case nextFallthrough | nextContinue => exact nextIH next
  case breaks | returns => cases again

theorem forNext (testIH : Agrees (Expr h test) (.bool true) mid) (bodyIH : AgreesFrom (Stmts mid ids) inner ctrl bodyHeap)
    (again : Repeats ctrl) (postIH : AgreesFrom (ForItemsExecute p c d s env bodyHeap post) cPost ePost nextHeap)
    (nextIH : AgreesFrom (For nextHeap test post ids) c out k) : AgreesFrom (For h test post ids) c out k := by
  intro _ _ _ other; compareTest other with testIH
  all_goals obtain ⟨_, eq, rfl⟩ := bodyIH body_executes; cases eq
  case nextFallthrough | nextContinue => obtain ⟨_, _, rfl⟩ := postIH post_executes; exact nextIH next
  case breaks | returns => cases again

theorem whileExit (testIH : Agrees (Expr h test) (.bool true) mid) (bodyIH : AgreesFrom (Stmts mid ids) inner ctrl k)
    (leave : Leaves env ctrl out) : AgreesFrom (While h test ids) c out k := by
  intro _ _ _ other; compareTest other with testIH
  all_goals obtain ⟨_, eq, rfl⟩ := bodyIH body_executes; cases eq; cases leave <;> exact ⟨rfl, rfl, rfl⟩

theorem forExit (testIH : Agrees (Expr h test) (.bool true) mid) (bodyIH : AgreesFrom (Stmts mid ids) inner ctrl k)
    (leave : Leaves env ctrl out) : AgreesFrom (For h test post ids) c out k := by
  intro _ _ _ other; compareTest other with testIH
  all_goals obtain ⟨_, eq, rfl⟩ := bodyIH body_executes; cases eq; cases leave <;> exact ⟨rfl, rfl, rfl⟩

end Solcore.Prove.Determinism.ControlCases
