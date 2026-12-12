import StdProofs.Comparison
import Solcore.Prove.Tactic.Loop

/-! `clearStorageSlots`: repeated storage writes at consecutive word offsets.

Its `for` loop is named by `solcore_loop` and has a law of its own (`clearLoop_law`), proved by
`evalLoop_induction`: from any cells holding `start`, `count` and `i = 0` at the frame's indices,
the loop zeroes `count` slots from `start` and leaves `i = count`. The function's law runs the
body up to the loop, rewrites the loop by its law and runs on to the end. -/
namespace Solcore.Prove.StdLaws
open Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word)
open Tactic (discharge evidenceDictionary bound_of_at getElem_of_at set_at read_set write_set)

set_option quotPrecheck false
local notation "wordEq" => discharge Sol.Std.std.«impl#Eq<word>».signature [] []
local notation "wordOrd" => discharge Sol.Std.std.«impl#Ord<word>».signature [] [wordEq]
solcore_prepare Sol.Std.std.lt.definition as WordLt at [.word] with evidenceDictionary [wordOrd, wordEq]
solcore_prepare Sol.Std.std.clearStorageSlots.definition as Clear
solcore_loop Clear as ClearLoop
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

/-- From cells holding `start`, `count` and `i = 0` at the frame's indices, the loop zeroes
`count` slots from `start` and leaves `i = count`. -/
theorem clearLoop_law (cells : List Cell) (s : Evm.State) (l₀ l₁ l₂ : Nat) (start count : Word)
    (atStart : cells[l₀]? = some (cell start)) (atCount : cells[l₁]? = some (cell count))
    (atI : cells[l₂]? = some (cell Word.zero)) (ne₀ : l₂ ≠ l₀) (ne₁ : l₂ ≠ l₁) :
    LoopOutcome (ClearLoop.run p (ClearLoop.env l₀ l₁ l₂)) ⟨cells, s⟩ (cells.set l₂ (cell count))
      (.ok (ClearLoop.context p, .fallthrough (ClearLoop.env l₀ l₁ l₂)))
      (clearFrom start count.val Word.zero s) := by
  have b₀ := bound_of_at atStart
  have b₁ := bound_of_at atCount
  have b₂ := bound_of_at atI
  have g₀ := getElem_of_at atStart
  have g₁ := getElem_of_at atCount
  apply loopOutcome_of_append (by simp)
  -- `k` rounds are left at `i`; the slots those rounds clear lead to the final state.
  refine evalLoop_induction (cells.set l₂ (cell count)) (clearFrom start count.val Word.zero s)
    (fun k h => ∃ i tail s', i.val + k = count.val ∧ h = ⟨cells.set l₂ (cell i) ++ tail, s'⟩ ∧
      clearFrom start k i s' = clearFrom start count.val Word.zero s)
    ?round ?exit count.val _
    ⟨Word.zero, [], s, by change 0 + count.val = _; omega, by rw [List.append_nil, set_at atI], rfl⟩
  case round =>
    rintro k _ ⟨i, tail, s', bound, rfl, target⟩ again
    have less : i < count := by change i.val < count.val; omega
    have next : (i.add (Word.ofNatModulo 1)).val + k = count.val := by
      have room : i.val + 1 < Core.wordModulus := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt less) count.isLt
      simp only [Word.add, Word.ofNatModulo, Fin.val_add]
      rw [Nat.mod_eq_of_lt (a := 1) (by decide), Nat.mod_eq_of_lt room]
      omega
    refine ⟨_, ?_, _, ?_, _, next, rfl, target⟩
    solcore_step Clear in p [less, cell, read_set, write_set, List.getElem?_set_ne,
      List.getElem?_set_self, List.set_set, atStart, atCount, g₀, g₁]
  case exit =>
    rintro _ ⟨i, tail, s', bound, rfl, target⟩ again
    have done_ : ¬ i < count := by change ¬ i.val < count.val; omega
    obtain rfl : i = count := Fin.ext (by omega)
    rw [← target]
    solcore_step Clear in p [clearFrom, done_, cell, read_set, List.getElem?_set_ne,
      List.getElem?_set_self, atStart, atCount, g₀, g₁]

@[solcore_law] theorem clearSlots_law (start count : Word) (h : Heap) :
    CallOutcome (applyFunction p Clear.instantiation [] [.word start, .word count]) h (.ok .unit)
      (clearFrom start count.val Word.zero h.evm) := by
  solcore_run Clear
  rw [clearLoop_law ext _ _ _ _ _ start count]
  · solcore_step Clear in p [List.set]
  solcore_frame_facts
end Solcore.Prove.StdLaws
