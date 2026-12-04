import Solcore.Prove.Tactic.ERC20.Panic

namespace Solcore.Prove.Tactic.ERC20
open SourceSemantics Dynamic Eval
open Core (Word)

/-- The unsigned wrapped sum is at least its first addend exactly when addition fits. -/
abbrev AddFits (a b : Word) : Prop := a ≤ a.add b
abbrev SubFits (a b : Word) : Prop := b ≤ a

theorem addFits_iff (a b : Word) : AddFits a b ↔ a.val + b.val < Core.wordModulus := by
  change a.val ≤ (a.val + b.val) % Core.wordModulus ↔ _
  by_cases fits : a.val + b.val < Core.wordModulus
  · simp [Nat.mod_eq_of_lt fits, fits]
  · have ha := a.isLt
    have hb := b.isLt
    rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt fits), Nat.mod_eq_of_lt (by omega)]
    omega

def arithmeticCode := Word.ofNatModulo 17
def checkedResult (fits : Bool) (v : Value) : Except Stop Value :=
  if fits then .ok v else .error (.fault (.halted (.revert (panicBytes arithmeticCode))))
def checkedState (fits : Bool) (s : Evm.State) : Evm.State :=
  if fits then s else panicState arithmeticCode s

@[solcore_eval] theorem atMostMax (x : Word) : x ≤ Word.maximum := by
  have hx := x.isLt
  change x.val ≤ Core.wordModulus - 1
  omega

@[solcore_eval] theorem not_zero : Word.zero.bitNot = Word.maximum := rfl

variable {p : SourceSemantics.Program} (ext : Sol.Std.program.Extends p)
include ext

@[solcore_law] theorem uintAbs_law (x : Word) (h : Heap) :
    CallOutcome (invokeBody p (UintAbs.body p) [] [.word x]) h (.ok (uintValue x)) h.evm := by
  solcore_run UintAbs [wrapped]

@[solcore_law] theorem uintMax_law (h : Heap) :
    CallOutcome (invokeBody p (UintMax.body p) [] []) h (.ok (uintValue Word.maximum)) h.evm := by
  solcore_run UintMax [wrapped]
  exact ⟨rfl, [], by simp⟩

@[solcore_law] theorem numMax_law (h : Heap) :
    CallOutcome (invokeBody p (NumMax.body p) NumMax.evidence []) h (.ok (uintValue Word.maximum)) h.evm := by
  solcore_run NumMax

variable (ops : WordOps p) (mem : MStoreLaw p) (rev : RevertLaw p)
include ops mem rev

@[solcore_law] theorem checkedAdd_law (add : AddLaw p) (a b m : Word) (h : Heap) :
    let fits := decide (AddFits a b ∧ a.add b ≤ m)
    CallOutcome (applyFunction p CheckedAdd.instantiation [] [.word a, .word b, .word m]) h
      (checkedResult fits (.word (a.add b))) (checkedState fits h.evm) := by
  dsimp only
  have branch : ((decide (a.add b < a)) || (decide (m < a.add b))) =
      !(decide (AddFits a b ∧ a.add b ≤ m)) := by
    simp [AddFits, Bool.not_and, ← decide_not, Fin.not_le]
  by_cases ok : AddFits a b ∧ a.add b ≤ m <;>
    solcore_run CheckedAdd [branch, ok, checkedResult, checkedState, arithmeticCode]

@[solcore_law] theorem checkedSub_law (a b : Word) (h : Heap) :
    CallOutcome (applyFunction p CheckedSub.instantiation [] [.word a, .word b]) h
      (checkedResult (decide (SubFits a b)) (.word (a.sub b))) (checkedState (decide (SubFits a b)) h.evm) := by
  by_cases low : a < b <;>
    solcore_run CheckedSub [low, SubFits, checkedResult, checkedState, arithmeticCode,
      show (b ≤ a) ↔ ¬ (a < b) from Iff.symm Fin.not_lt]

@[solcore_law] theorem uintAdd_law (add : AddLaw p) (a b : Word) (h : Heap) :
    CallOutcome (invokeBody p (UintAdd.body p) [] [uintValue a, uintValue b]) h
      (checkedResult (decide (AddFits a b)) (uintValue (a.add b))) (checkedState (decide (AddFits a b)) h.evm) := by
  by_cases ok : AddFits a b <;>
    solcore_run UintAdd [checkedResult, checkedState, ok]

@[solcore_law] theorem numAdd_law (add : AddLaw p) (a b : Word) (h : Heap) :
    CallOutcome (invokeBody p (NumAdd.body p) NumAdd.evidence [uintValue a, uintValue b]) h
      (checkedResult (decide (AddFits a b)) (uintValue (a.add b))) (checkedState (decide (AddFits a b)) h.evm) := by
  by_cases ok : AddFits a b <;> solcore_run NumAdd [checkedResult, checkedState, ok]

@[solcore_law] theorem uintSub_law (a b : Word) (h : Heap) :
    CallOutcome (invokeBody p (UintSub.body p) [] [uintValue a, uintValue b]) h
      (checkedResult (decide (SubFits a b)) (uintValue (a.sub b))) (checkedState (decide (SubFits a b)) h.evm) := by
  by_cases ok : SubFits a b <;> solcore_run UintSub [checkedResult, checkedState, ok]

end Solcore.Prove.Tactic.ERC20
