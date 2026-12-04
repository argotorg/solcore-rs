import Solcore.SourceSemantics.Dynamic.Value
import Solcore.SourceSemantics.Dynamic.Heap

/-!
# The evaluator's monad

`EvalM` threads the heap, stops with a `Stop`, and is `none` on a run that does not end. Main
declarations: `Stop`, `Refusal`, `EvalM`, `EvalM.Returns`, `refuse`, `require`, `test`, and the
admissibility of "every run that ends satisfies P" (`admissible_returns`), which the soundness
proofs of the recursive evaluator use. [DESIGN](DESIGN.md) says why the monad has this shape.
-/

set_option autoImplicit false

namespace Solcore.Prove.Eval

open Solcore.SourceSemantics
open Solcore.SourceSemantics.Dynamic

/-- Why the evaluator stops without a claim. -/
inductive Refusal where
  /-- A form or a rule that the evaluator does not cover yet. -/
  | notCovered (what : String)
  /-- A premise's test failed, so no rule's premises are established. -/
  | failed (test : String)
  deriving Repr

/-- How a run stops without a value. Later packages add ways to stop, so no proof may assume
that these are the only two. -/
inductive Stop where
  /-- A fault of the semantics: the fault judgment holds. -/
  | fault (reason : SemanticFault)
  /-- No claim is made about the run. -/
  | refused (why : Refusal)
  deriving Repr

/-- The evaluator's monad: `Heap → Option (Except Stop α × Heap)`. `none` is a run that does not
end. A stop keeps its heap, as the fault judgments do. -/
abbrev EvalM := ExceptT Stop (StateT Heap Option)

/-- Stop without a claim. -/
def refuse {α : Type} (why : Refusal) : EvalM α :=
  throw (.refused why)

/-- The value of an option, or a refusal. -/
def require {α : Type} (value : Option α) (why : Refusal) : EvalM α :=
  match value with
  | some value => pure value
  | none => refuse why

/-- Go on when a premise's test holds, and refuse otherwise. -/
def test (condition : Bool) (why : Refusal) : EvalM Unit :=
  if condition then pure () else refuse why

theorem require_some {α : Type} (value : α) (why : Refusal) :
    require (some value) why = pure value := rfl

theorem require_none {α : Type} (why : Refusal) :
    require (none : Option α) why = refuse why := rfl

theorem test_true (why : Refusal) : test true why = pure () := rfl

theorem test_false (why : Refusal) : test false why = refuse why := rfl

namespace EvalM

/-- The run of `action` from `before` ends with `value` in `after`. -/
def Returns {α : Type} (action : EvalM α) (before : Heap) (value : α) (after : Heap) : Prop :=
  action.run.run before = some (.ok value, after)

theorem returns_pure {α : Type} {result value : α} {before after : Heap} :
    (pure result : EvalM α).Returns before value after ↔ value = result ∧ after = before := by
  simp only [Returns, ExceptT.run_pure, StateT.run_pure, Option.pure_def, Option.some.injEq,
    Prod.mk.injEq, Except.ok.injEq]
  constructor
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩

theorem returns_bind {α β : Type} {action : EvalM α} {next : α → EvalM β}
    {before after : Heap} {value : β} :
    (action >>= next).Returns before value after ↔
      ∃ intermediate middle, action.Returns before intermediate middle ∧
        (next intermediate).Returns middle value after := by
  simp only [Returns, ExceptT.run_bind, StateT.run_bind, Option.bind_eq_bind]
  cases first : action.run.run before with
  | none => simp
  | some outcome =>
      obtain ⟨result, middle⟩ := outcome
      cases result with
      | error stop => simp
      | ok intermediate =>
          simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq, Except.ok.injEq]
          constructor
          · intro next
            exact ⟨intermediate, middle, ⟨rfl, rfl⟩, next⟩
          · rintro ⟨_, _, ⟨rfl, rfl⟩, next⟩
            exact next

theorem returns_throw {α : Type} {stop : Stop} {before after : Heap} {value : α} :
    ¬ (throw stop : EvalM α).Returns before value after := by
  simp [Returns, ExceptT.run_throw]

theorem returns_refuse {α : Type} {why : Refusal} {before after : Heap} {value : α} :
    ¬ (refuse why : EvalM α).Returns before value after :=
  returns_throw

theorem returns_require {α : Type} {option : Option α} {why : Refusal}
    {before after : Heap} {value : α} :
    (require option why).Returns before value after ↔ option = some value ∧ after = before := by
  cases option with
  | none => simp [require, returns_refuse]
  | some found =>
      simp only [require, returns_pure, Option.some.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩
        exact ⟨rfl, rfl⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨rfl, rfl⟩

theorem returns_test {condition : Bool} {why : Refusal} {before after : Heap} {value : Unit} :
    (test condition why).Returns before value after ↔ condition = true ∧ after = before := by
  cases condition <;> simp [test, returns_refuse, returns_pure]

theorem returns_get {before after value : Heap} :
    (get : EvalM Heap).Returns before value after ↔ value = before ∧ after = before := by
  simp only [Returns]
  show (some (Except.ok before, before) : Option (Except Stop Heap × Heap)) =
    some (Except.ok value, after) ↔ _
  simp only [Option.some.injEq, Prod.mk.injEq, Except.ok.injEq]
  constructor
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩

theorem returns_set {heap before after : Heap} {value : PUnit} :
    (set heap : EvalM PUnit).Returns before value after ↔ after = heap := by
  simp only [Returns]
  show (some (Except.ok PUnit.unit, heap) : Option (Except Stop PUnit × Heap)) =
    some (Except.ok value, after) ↔ _
  simp only [Option.some.injEq, Prod.mk.injEq, true_and]
  exact eq_comm

/-! ### The outcome of a run, computed

`simp` with these equations runs an action forward from a heap, which may be a variable: each
step's outcome is the next step's heap. A proof about a program uses them with
`returns_iff_outcome`; the `returns_*` lemmas above take a run apart instead, which is what
the soundness proofs need. -/

/-- What a run of `action` from `heap` gives: `none` if it does not end. -/
def outcome {α : Type} (action : EvalM α) (heap : Heap) : Option (Except Stop α × Heap) :=
  action.run.run heap

theorem returns_iff_outcome {α : Type} {action : EvalM α} {before after : Heap} {value : α} :
    action.Returns before value after ↔ action.outcome before = some (.ok value, after) :=
  Iff.rfl

theorem outcome_pure {α : Type} (value : α) (heap : Heap) :
    (pure value : EvalM α).outcome heap = some (.ok value, heap) := rfl

theorem outcome_bind {α β : Type} (action : EvalM α) (next : α → EvalM β) (heap : Heap) :
    (action >>= next).outcome heap =
      match action.outcome heap with
      | some (.ok value, middle) => (next value).outcome middle
      | some (.error stop, middle) => some (.error stop, middle)
      | none => none := by
  simp only [outcome, ExceptT.run_bind, StateT.run_bind, Option.bind_eq_bind]
  cases action.run.run heap with
  | none => rfl
  | some result =>
      obtain ⟨result, middle⟩ := result
      cases result <;> rfl

theorem outcome_map {α β : Type} (function : α → β) (action : EvalM α) (heap : Heap) :
    (function <$> action).outcome heap =
      match action.outcome heap with
      | some (.ok value, middle) => some (.ok (function value), middle)
      | some (.error stop, middle) => some (.error stop, middle)
      | none => none := by
  rw [← bind_pure_comp, outcome_bind]
  rfl

theorem outcome_refuse {α : Type} (why : Refusal) (heap : Heap) :
    (refuse why : EvalM α).outcome heap = some (.error (.refused why), heap) := rfl

theorem outcome_get (heap : Heap) :
    (get : EvalM Heap).outcome heap = some (.ok heap, heap) := rfl

theorem outcome_set (written heap : Heap) :
    (set written : EvalM PUnit).outcome heap = some (.ok PUnit.unit, written) := rfl

end EvalM

open Lean.Order in
/-- "This run, if it ends with this value, satisfies `property`" is admissible: it holds of a
chain's least upper bound when it holds of every element. -/
theorem admissible_returns_at {β : Type} (property : Prop) (before : Heap) (value : β)
    (after : Heap) :
    admissible (fun (action : EvalM β) => action.Returns before value after → property) :=
  admissible_apply (β := fun _ => Option (Except Stop β × Heap))
    (fun _ (outcome : Option (Except Stop β × Heap)) =>
      outcome = some (Except.ok value, after) → property) before
    (Option.admissible_eq_some _ (Except.ok value, after))

open Lean.Order in
/-- "Every run of the function that ends satisfies `property`" is admissible, which is what
`fixpoint_induct` asks of a soundness statement. -/
theorem admissible_returns {α β : Type} (property : α → Heap → β → Heap → Prop) :
    admissible (fun (function : α → EvalM β) =>
      ∀ argument before value after,
        (function argument).Returns before value after →
          property argument before value after) := by
  apply admissible_pi
  intro argument
  apply admissible_pi
  intro before
  apply admissible_pi
  intro value
  apply admissible_pi
  intro after
  exact admissible_apply
    (fun _ (action : EvalM β) => action.Returns before value after →
      property argument before value after) argument
    (admissible_returns_at _ before value after)

open Lean.Order in
/-- `admissible_returns` for a function of two arguments. -/
theorem admissible_returns₂ {α β γ : Type} (property : α → β → Heap → γ → Heap → Prop) :
    admissible (fun (function : α → β → EvalM γ) =>
      ∀ first second before value after,
        (function first second).Returns before value after →
          property first second before value after) := by
  apply admissible_pi
  intro first
  exact admissible_apply
    (fun _ (applied : β → EvalM γ) =>
      ∀ second before value after,
        (applied second).Returns before value after →
          property first second before value after) first
    (admissible_returns (property first))

end Solcore.Prove.Eval
