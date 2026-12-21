import StdProofs.ABI.Guards
import Solcore.Prove.Tactic.Callback

/-! A nonpayable method's two calls, the callvalue check and then the method (`afterNonpayable`):
`afterNonpayable_zero` passes the method's witness on when no value is sent, and
`afterNonpayable_revert` reverts with `nonpayableSelector` otherwise. `selectorReverts` turns a
selector-error law of a direct call into `Reverts` at the resolved body. -/

namespace Solcore.Prove.StdLaws
open Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word)

-- The two sequential calls made by the nonpayable ExecMethod arm.
solcore_data afterNonpayable : Program → Value → EvalM Value → EvalM Value := fun p proxy action => do
  let _ ← invokeBody p (Nonpayable.body p) [] [proxy]
  action

/-- A successful check preserves calldata, state and the continuation's postcondition. -/
theorem afterNonpayable_zero {p s action post} (ext : Sol.Std.program.Extends p) (proxy : Value)
    (zero : Evm.callvalue s = Word.zero) (next : CallWitness action s post) :
    CallWitness (afterNonpayable p proxy action) s post := by
  intro cells
  let check := invokeBody p (Nonpayable.body p) [] [proxy]
  have pass := nonpayable_zero ext proxy ⟨cells,s⟩ zero
  obtain ⟨r,k,eqn,done⟩ := next (cells ++ freshCells check ⟨cells,s⟩)
  exact ⟨r,k,by simpa only [afterNonpayable, EvalM.outcome_bind, pass] using eqn,done⟩

/-- Nonzero call value stops before the selected codec or global can run. -/
theorem afterNonpayable_revert {p s} (ext : Sol.Std.program.Extends p) (proxy : Value) (action : EvalM Value)
    (paid : Evm.callvalue s ≠ Word.zero) : CallWitness (afterNonpayable p proxy action) s
      (fun r k => r = selectorFault nonpayableSelector ∧ k.evm = selectorState nonpayableSelector s) := by
  intro cells
  have stop := nonpayable_revert ext proxy ⟨cells,s⟩ paid
  refine ⟨selectorFault nonpayableSelector,
    ⟨cells ++ freshCells (invokeBody p (Nonpayable.body p) [] [proxy]) ⟨cells,s⟩, selectorState nonpayableSelector s⟩, ?_, rfl, rfl⟩
  simp only [afterNonpayable, EvalM.outcome_bind, stop]

/-- A checked selector-error law for a direct call also witnesses Reverts at its resolved body. -/
theorem selectorReverts {p inst d args body s} (resolve : functionInstance? p inst = some body) (selector : Word)
    (law : ∀ cells, CallOutcome (applyFunction p inst d args) ⟨cells,s⟩ (selectorFault selector) (selectorState selector s)) :
    Reverts p body d args s (selectorBytes selector) := by
  apply reverts_of_outcome (reason := .halted (.revert (selectorBytes selector))) rfl
  rintro ⟨cells,_⟩ rfl
  rw [← applyFunction_of_instance resolve]
  exact ⟨_,law cells⟩

end Solcore.Prove.StdLaws

