import StdProofs.Comparison

/-! Repeated storage writes at consecutive word offsets. -/
namespace Solcore.Prove.StdLaws
open Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word)
open Tactic (discharge evidenceDictionary)

set_option quotPrecheck false
local notation "wordEq" => discharge Sol.Std.std.«impl#Eq<word>».signature [] []
local notation "wordOrd" => discharge Sol.Std.std.«impl#Ord<word>».signature [] [wordEq]
solcore_prepare Sol.Std.std.lt.definition as WordLt at [.word] with evidenceDictionary [wordOrd, wordEq]
solcore_prepare Sol.Std.std.clearStorageSlots.definition as Clear
variable {p : Program} (ext : Sol.Std.program.Extends p)
include ext

@[solcore_law] theorem wordLt_law (a b : Word) (h : Heap) :
    CallOutcome (applyFunction p WordLt.instantiation WordLt.evidence [.word a, .word b]) h
      (.ok (.bool (decide (a < b)))) h.evm := by solcore_run WordLt

/-- Zero the next `n` slots, beginning at `start + i` modulo the word width. -/
def clearFrom (start : Word) : Nat → Word → Evm.State → Evm.State
  | 0, _, s => s
  | n + 1, i, s => clearFrom start n (i.add (Word.ofNatModulo 1)) (Evm.sstore (start.add i) Word.zero s)

private abbrev cell (x : Word) : Cell := ⟨.word, some (.word x), none⟩
local notation "localId" => Resolved.LocalId.mk Sol.Std.std.clearStorageSlots.id
local notation "expression" => fun i : Nat => (⟨⟨Sol.Std.std.clearStorageSlots.id, i⟩⟩ : ExpressionId)

solcore_data clearEnv : Nat → Environment := fun n =>
  [(localId 2, ⟨n + 2⟩), (localId 1, ⟨n + 1⟩), (localId 0, ⟨n⟩)]

solcore_data clearLoop : Program → Nat → EvalM StatementResult := fun p n =>
  evalLoop ⟨p, Clear.context2 p, Clear.evidence, Clear.source, clearEnv n⟩ (expression 3)
    [.assignValue ⟨⟨localId 2, [], .word⟩, []⟩ .equal (expression 7)]
    [⟨⟨Sol.Std.std.clearStorageSlots.id, 10⟩⟩]

/-- The loop keeps its three live variables in front of every private callee suffix. -/
private theorem loop_run (below : List Cell) (start count : Word) :
    ∀ (n : Nat) (i : Word), i.val + n = count.val → ∀ tail s,
      ∃ suffix, (clearLoop p below.length).outcome
        ⟨below ++ (cell start :: cell count :: cell i :: tail), s⟩ =
          some (.ok (Clear.context2 p, .fallthrough (clearEnv below.length)),
            ⟨below ++ suffix, clearFrom start n i s⟩) := by
  intro n
  induction n with
  | zero =>
    intro i bound tail s
    have done_ : ¬ i < count := by change ¬ i.val < count.val; omega
    unfold clearLoop
    rw [evalLoop_round]
    solcore_step Clear at p [clearEnv, clearFrom, done_, cell]
  | succ n ih =>
    intro i bound tail s
    have less : i < count := by change i.val < count.val; omega
    have next : (i.add (Word.ofNatModulo 1)).val + n = count.val := by
      have room : i.val + 1 < Core.wordModulus := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt less) count.isLt
      simp only [Word.add, Word.ofNatModulo, Fin.val_add]
      rw [Nat.mod_eq_of_lt (a := 1) (by decide), Nat.mod_eq_of_lt room]
      omega
    unfold clearLoop
    rw [evalLoop_round]
    solcore_step Clear at p [clearEnv, clearFrom, less, cell, Tactic.write_append, List.set]
    apply ih _ next

@[solcore_law] theorem clearSlots_law (start count : Word) (h : Heap) :
    CallOutcome (applyFunction p Clear.instantiation [] [.word start, .word count]) h (.ok .unit)
      (clearFrom start count.val Word.zero h.evm) := by
  obtain ⟨suffix, run⟩ := loop_run ext h.cells start count count.val Word.zero (by change 0 + count.val = _; omega) [] h.evm
  simp only [clearLoop, clearEnv, cell, TypeSystem.Ty.word] at run
  solcore_run Clear [run]
end Solcore.Prove.StdLaws
