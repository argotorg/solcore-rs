import Solcore.SourceSemantics.Dynamic.Value
import Solcore.SourceSemantics.Dynamic.Heap

/-!
# The evaluator's monad

`EvalM` threads the heap, stops with a `Stop`, and is `none` on a run that does not end. Main
declarations: `Stop`, `Refusal`, `EvalM`, `EvalM.Returns`, `EvalM.Faults`, `refuse`, `fault`,
`require`, `test`, and the admissibility of "a run with this outcome satisfies P"
(`admissible_outcome₁` to `admissible_outcome₄`), which the soundness proofs of the recursive
evaluator use. [DESIGN](DESIGN.md) says why the monad has this shape.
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

/-- Stop with a fault of the semantics. -/
def fault {α : Type} (reason : SemanticFault) : EvalM α :=
  throw (.fault reason)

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

/-- The run of `action` from `before` stops with the fault `reason` in `after`. -/
def Faults {α : Type} (action : EvalM α) (before : Heap) (reason : SemanticFault)
    (after : Heap) : Prop :=
  action.run.run before = some (.error (.fault reason), after)

theorem faults_pure {α : Type} {result : α} {before after : Heap} {reason : SemanticFault} :
    (pure result : EvalM α).Faults before reason after ↔ False := by
  simp [Faults, ExceptT.run_pure, StateT.run_pure]

theorem faults_bind {α β : Type} {action : EvalM α} {next : α → EvalM β}
    {before after : Heap} {reason : SemanticFault} :
    (action >>= next).Faults before reason after ↔
      action.Faults before reason after ∨
        ∃ intermediate middle, action.Returns before intermediate middle ∧
          (next intermediate).Faults middle reason after := by
  simp only [Faults, Returns, ExceptT.run_bind, StateT.run_bind, Option.bind_eq_bind]
  cases first : action.run.run before with
  | none => simp
  | some outcome =>
      obtain ⟨result, middle⟩ := outcome
      cases result with
      | error stop =>
          simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq, reduceCtorEq, false_and,
            exists_false, or_false]
          show (some (Except.error stop, middle) : Option (Except Stop β × Heap)) =
            some (Except.error (.fault reason), after) ↔ _
          rw [Option.some.injEq, Prod.mk.injEq]
          constructor
          · rintro ⟨stopEq, rfl⟩
            cases stopEq
            exact ⟨rfl, rfl⟩
          · rintro ⟨stopEq, rfl⟩
            cases stopEq
            exact ⟨rfl, rfl⟩
      | ok intermediate =>
          simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq, reduceCtorEq, false_and,
            Except.ok.injEq, false_or]
          constructor
          · intro next
            exact ⟨intermediate, middle, ⟨rfl, rfl⟩, next⟩
          · rintro ⟨_, _, ⟨rfl, rfl⟩, next⟩
            exact next

theorem faults_throw {α : Type} {stop : Stop} {before after : Heap} {reason : SemanticFault} :
    (throw stop : EvalM α).Faults before reason after ↔ stop = .fault reason ∧ after = before := by
  simp only [Faults, ExceptT.run_throw]
  show (some (Except.error stop, before) : Option (Except Stop α × Heap)) =
    some (Except.error (.fault reason), after) ↔ _
  simp only [Option.some.injEq, Prod.mk.injEq, Except.error.injEq]
  constructor
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩

theorem faults_fault {α : Type} {raised reason : SemanticFault} {before after : Heap} :
    (fault raised : EvalM α).Faults before reason after ↔ reason = raised ∧ after = before := by
  simp only [fault, faults_throw, Stop.fault.injEq]
  constructor
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩

theorem returns_fault {α : Type} {raised : SemanticFault} {before after : Heap} {value : α} :
    (fault raised : EvalM α).Returns before value after ↔ False :=
  iff_false_intro returns_throw

theorem faults_refuse {α : Type} {why : Refusal} {before after : Heap}
    {reason : SemanticFault} : (refuse why : EvalM α).Faults before reason after ↔ False := by
  simp [refuse, faults_throw]

theorem faults_require {α : Type} {option : Option α} {why : Refusal} {before after : Heap}
    {reason : SemanticFault} : (require option why).Faults before reason after ↔ False := by
  cases option <;> simp [require, faults_refuse, faults_pure]

theorem faults_test {condition : Bool} {why : Refusal} {before after : Heap}
    {reason : SemanticFault} : (test condition why).Faults before reason after ↔ False := by
  cases condition <;> simp [test, faults_refuse, faults_pure]

theorem faults_get {before after : Heap} {reason : SemanticFault} :
    (get : EvalM Heap).Faults before reason after ↔ False := by
  simp only [Faults]
  show (some (Except.ok before, before) : Option (Except Stop Heap × Heap)) =
    some (Except.error (.fault reason), after) ↔ _
  simp

theorem faults_set {heap before after : Heap} {reason : SemanticFault} :
    (set heap : EvalM PUnit).Faults before reason after ↔ False := by
  simp only [Faults]
  show (some (Except.ok PUnit.unit, heap) : Option (Except Stop PUnit × Heap)) =
    some (Except.error (.fault reason), after) ↔ _
  simp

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

theorem faults_iff_outcome {α : Type} {action : EvalM α} {before after : Heap}
    {reason : SemanticFault} :
    action.Faults before reason after ↔
      action.outcome before = some (.error (.fault reason), after) :=
  Iff.rfl

theorem outcome_pure {α : Type} (value : α) (heap : Heap) :
    (pure value : EvalM α).outcome heap = some (.ok value, heap) := rfl

theorem outcome_bind {α β : Type} (action : EvalM α) (next : α → EvalM β) (heap : Heap) :
    (action >>= next).outcome heap =
      match (motive := _ → Option (Except Stop β × Heap)) action.outcome heap with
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
      match (motive := _ → Option (Except Stop β × Heap)) action.outcome heap with
      | some (.ok value, middle) => some (.ok (function value), middle)
      | some (.error stop, middle) => some (.error stop, middle)
      | none => none := by
  rw [← bind_pure_comp, outcome_bind]
  rfl

theorem outcome_refuse {α : Type} (why : Refusal) (heap : Heap) :
    (refuse why : EvalM α).outcome heap = some (.error (.refused why), heap) := rfl

theorem outcome_fault {α : Type} (reason : SemanticFault) (heap : Heap) :
    (fault reason : EvalM α).outcome heap = some (.error (.fault reason), heap) := rfl

theorem outcome_get (heap : Heap) :
    (get : EvalM Heap).outcome heap = some (.ok heap, heap) := rfl

theorem outcome_set (written heap : Heap) :
    (set written : EvalM PUnit).outcome heap = some (.ok PUnit.unit, written) := rfl

end EvalM

/-! ### Soundness statements and their admissibility

`fixpoint_induct` asks that a soundness statement holds of a chain's least upper bound when it
holds of every element. `Sound` is the form of the evaluator's soundness statements, and it is
admissible at the arguments of a function of two to four arguments. -/

namespace EvalM

/-- A run that returns satisfies `success`, and a run that faults satisfies `failure`. -/
def Sound {α : Type} (action : EvalM α) (success : Heap → α → Heap → Prop)
    (failure : Heap → SemanticFault → Heap → Prop) : Prop :=
  (∀ before value after, action.Returns before value after → success before value after) ∧
    ∀ before reason after, action.Faults before reason after → failure before reason after

end EvalM

open Lean.Order in
theorem admissible_outcome_at {β : Type} (property : Prop) (before : Heap)
    (result : Except Stop β) (after : Heap) :
    admissible (fun (action : EvalM β) =>
      action.outcome before = some (result, after) → property) :=
  admissible_apply (β := fun _ => Option (Except Stop β × Heap))
    (fun _ (outcome : Option (Except Stop β × Heap)) =>
      outcome = some (result, after) → property) before
    (Option.admissible_eq_some _ (result, after))

open Lean.Order in
theorem admissible_sound {α : Type} (success : Heap → α → Heap → Prop)
    (failure : Heap → SemanticFault → Heap → Prop) :
    admissible (fun (action : EvalM α) => action.Sound success failure) :=
  admissible_and _ _
    (admissible_pi _ fun before => admissible_pi _ fun value => admissible_pi _ fun after =>
      admissible_outcome_at (success before value after) before (.ok value) after)
    (admissible_pi _ fun before => admissible_pi _ fun reason => admissible_pi _ fun after =>
      admissible_outcome_at (failure before reason after) before (.error (.fault reason)) after)

open Lean.Order in
theorem admissible_sound₂ {α β γ : Type} (success : α → β → Heap → γ → Heap → Prop)
    (failure : α → β → Heap → SemanticFault → Heap → Prop) :
    admissible (fun (function : α → β → EvalM γ) =>
      ∀ first second, (function first second).Sound (success first second)
        (failure first second)) :=
  admissible_pi _ fun first => admissible_pi _ fun second =>
    admissible_apply
      (fun _ (applied : β → EvalM γ) =>
        (applied second).Sound (success first second) (failure first second))
      first
      (admissible_apply
        (fun _ (action : EvalM γ) => action.Sound (success first second) (failure first second))
        second (admissible_sound _ _))

open Lean.Order in
theorem admissible_sound₃ {α β γ δ : Type} (success : α → β → γ → Heap → δ → Heap → Prop)
    (failure : α → β → γ → Heap → SemanticFault → Heap → Prop) :
    admissible (fun (function : α → β → γ → EvalM δ) =>
      ∀ first second third, (function first second third).Sound (success first second third)
        (failure first second third)) :=
  admissible_pi _ fun first =>
    admissible_apply
      (fun _ (applied : β → γ → EvalM δ) =>
        ∀ second third, (applied second third).Sound (success first second third)
          (failure first second third))
      first (admissible_sound₂ (success first) (failure first))

open Lean.Order in
theorem admissible_sound₄ {α β γ δ ε : Type}
    (success : α → β → γ → δ → Heap → ε → Heap → Prop)
    (failure : α → β → γ → δ → Heap → SemanticFault → Heap → Prop) :
    admissible (fun (function : α → β → γ → δ → EvalM ε) =>
      ∀ first second third fourth, (function first second third fourth).Sound
        (success first second third fourth) (failure first second third fourth)) :=
  admissible_pi _ fun first =>
    admissible_apply
      (fun _ (applied : β → γ → δ → EvalM ε) =>
        ∀ second third fourth, (applied second third fourth).Sound
          (success first second third fourth) (failure first second third fourth))
      first (admissible_sound₃ (success first) (failure first))

end Solcore.Prove.Eval
