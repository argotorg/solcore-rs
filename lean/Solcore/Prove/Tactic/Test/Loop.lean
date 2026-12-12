import Solcore.Prove.Tactic.Test.Fixture
import Solcore.Prove.Tactic.Loop

/-! The fixture's `clear` (a `while` loop over `i`) proved again through `solcore_loop`: the loop's
law from any cells that hold `start`, `count` and `i = 0` at the frame's indices, by
`evalLoop_induction`; then the function's law, by `solcore_run` up to the loop, the loop's law,
and `solcore_step` to the end. -/
namespace Solcore.Prove.Tactic.Test.Loop
open Fixture Frontend SourceInference SourceSemantics Dynamic Eval Tactic
open Core (Word)

solcore_loop Clear as ClearLoop

-- The command reads the loop's frame from the document: `start`, `count` and `i`, in that order.
example (a b c : Nat) : ClearLoop.env a b c =
    [(⟨Sol.TestStd.std.clear.id, 2⟩, ⟨c⟩), (⟨Sol.TestStd.std.clear.id, 1⟩, ⟨b⟩),
      (⟨Sol.TestStd.std.clear.id, 0⟩, ⟨a⟩)] := rfl
example (p : Program) : ClearLoop.context p = Clear.context2 p := rfl

/-- Zero the next `n` slots, beginning at `start + i` modulo the word width. -/
def clearFrom (start : Word) : Nat → Word → Evm.State → Evm.State
  | 0, _, s => s
  | n + 1, i, s => clearFrom start n (i.add (Word.ofNatModulo 1)) (Evm.sstore (start.add i) Word.zero s)

private abbrev cell (x : Word) : Cell := ⟨.word, some (.word x), none⟩

variable {p : Program} (ext : Sol.TestStd.program.Extends p)
include ext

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
    have one : Word.ofNatModulo 1 ≠ Word.zero := by decide
    have next : (i.add (Word.ofNatModulo 1)).val + k = count.val := by
      have room : i.val + 1 < Core.wordModulus := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt less) count.isLt
      simp only [Word.add, Word.ofNatModulo, Fin.val_add]
      rw [Nat.mod_eq_of_lt (a := 1) (by decide), Nat.mod_eq_of_lt room]
      omega
    refine ⟨_, ?_, _, ?_, _, next, rfl, target⟩
    solcore_step Clear at p [less, cell, one, read_set, write_set, List.getElem?_set_ne,
      List.getElem?_set_self, List.set_set, atStart, atCount, g₀, g₁]
  case exit =>
    rintro _ ⟨i, tail, s', bound, rfl, target⟩ again
    have done_ : ¬ i < count := by change ¬ i.val < count.val; omega
    obtain rfl : i = count := Fin.ext (by omega)
    rw [← target]
    solcore_step Clear at p [clearFrom, done_, cell, read_set, List.getElem?_set_ne,
      List.getElem?_set_self, atStart, atCount, g₀, g₁]

/-- `clear`'s law, through the loop's law. -/
theorem clear_by_loop (start count : Word) (h : Heap) :
    CallOutcome (applyFunction p Clear.instantiation [] [.word start, .word count]) h (.ok .unit)
      (clearFrom start count.val Word.zero h.evm) := by
  solcore_run Clear
  rw [clearLoop_law ext _ _ _ _ _ start count]
  · solcore_step Clear at p [List.set]
  solcore_frame_facts

/-! The same loop with its counter as a `written` list, the form for a loop that writes several
locals: the run reads and writes the frame through `read_written` and `write_written`. -/

/-- `clearLoop_law` with `written cells [(l₂, cell count)]` for `cells.set l₂ (cell count)`. -/
theorem clearLoop_written (cells : List Cell) (s : Evm.State) (l₀ l₁ l₂ : Nat) (start count : Word)
    (atStart : cells[l₀]? = some (cell start)) (atCount : cells[l₁]? = some (cell count))
    (atI : cells[l₂]? = some (cell Word.zero)) (ne₀ : l₂ ≠ l₀) (ne₁ : l₂ ≠ l₁) :
    LoopOutcome (ClearLoop.run p (ClearLoop.env l₀ l₁ l₂)) ⟨cells, s⟩
      (written cells [(l₂, cell count)])
      (.ok (ClearLoop.context p, .fallthrough (ClearLoop.env l₀ l₁ l₂)))
      (clearFrom start count.val Word.zero s) := by
  have b₀ := bound_of_at atStart
  have b₁ := bound_of_at atCount
  have b₂ := bound_of_at atI
  have g₀ := getElem_of_at atStart
  have g₁ := getElem_of_at atCount
  apply loopOutcome_of_append (by simp)
  refine evalLoop_induction (written cells [(l₂, cell count)]) (clearFrom start count.val Word.zero s)
    (fun k h => ∃ i tail s', i.val + k = count.val ∧ h = ⟨written cells [(l₂, cell i)] ++ tail, s'⟩ ∧
      clearFrom start k i s' = clearFrom start count.val Word.zero s)
    ?round ?exit count.val _
    ⟨Word.zero, [], s, by change 0 + count.val = _; omega,
      by rw [List.append_nil, written, written, set_at atI], rfl⟩
  case round =>
    rintro k _ ⟨i, tail, s', bound, rfl, target⟩ again
    have less : i < count := by change i.val < count.val; omega
    have one : Word.ofNatModulo 1 ≠ Word.zero := by decide
    have next : (i.add (Word.ofNatModulo 1)).val + k = count.val := by
      have room : i.val + 1 < Core.wordModulus := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt less) count.isLt
      simp only [Word.add, Word.ofNatModulo, Fin.val_add]
      rw [Nat.mod_eq_of_lt (a := 1) (by decide), Nat.mod_eq_of_lt room]
      omega
    refine ⟨_, ?_, _, ?_, _, next, rfl, target⟩
    solcore_step Clear at p [less, cell, one, read_written, write_written, getElem?_written_cons,
      ne₀, ne₁, atStart, atCount, g₀, g₁]
  case exit =>
    rintro _ ⟨i, tail, s', bound, rfl, target⟩ again
    have done_ : ¬ i < count := by change ¬ i.val < count.val; omega
    obtain rfl : i = count := Fin.ext (by omega)
    rw [← target]
    solcore_step Clear at p [clearFrom, done_, cell, read_written, getElem?_written_cons,
      ne₀, ne₁, atStart, atCount, g₀, g₁]

theorem clear_by_written (start count : Word) (h : Heap) :
    CallOutcome (applyFunction p Clear.instantiation [] [.word start, .word count]) h (.ok .unit)
      (clearFrom start count.val Word.zero h.evm) := by
  solcore_run Clear
  rw [clearLoop_written ext _ _ _ _ _ start count]
  · solcore_step Clear at p [List.set, written]
  solcore_frame_facts

omit ext in
/-- Two written locals at `a` and `b`: a read of a third local, and a write of each, keep the
list's order. -/
example (cells tail : List Cell) (s : Evm.State) (a b c : Nat) (x y z : Cell) (v : Option Value)
    (ba : a < cells.length) (bb : b < cells.length) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (bc : c < cells.length) (atC : cells[c]? = some z) :
    readCell? ⟨written cells [(a, x), (b, y)] ++ tail, s⟩ ⟨c⟩ = some z ∧
    writeValue? ⟨written cells [(a, x), (b, y)] ++ tail, s⟩ ⟨a⟩ v =
      some ⟨written cells [(a, {x with value := v}), (b, y)] ++ tail, s⟩ ∧
    writeValue? ⟨written cells [(a, x), (b, y)] ++ tail, s⟩ ⟨b⟩ v =
      some ⟨written cells [(a, x), (b, {y with value := v})] ++ tail, s⟩ := by
  simp [read_written, write_written, getElem_written_cons, ba, bb, bc, hab, hac, hbc, getElem_of_at atC]

omit ext in
/-- After callees ran, a loop's read premise is at a heap of `freshCells` terms, each holding the
heap before it: `solcore_generalize_fresh` makes them variables, so `solcore_frame_facts` reads
through their lengths without entering them. -/
example (c₁ c₂ : EvalM Unit) (h : Heap) (s : Evm.State) (x y : Cell) :
    (h.cells ++ y :: (freshCells c₁ h ++ (freshCells c₂ ⟨h.cells ++ y :: freshCells c₁ h, s⟩ ++ [x])))[
      h.cells.length + ((freshCells c₁ h).length +
        (freshCells c₂ ⟨h.cells ++ y :: freshCells c₁ h, s⟩).length + 1)]? = some x := by
  solcore_generalize_fresh
  solcore_frame_facts

omit ext in
example (h : Heap) (x : Cell) : (h.cells ++ [x])[h.cells.length]? = some x := by
  fail_if_success solcore_generalize_fresh
  solcore_frame_facts

#solcore_check_axioms evalLoop_induction clearLoop_law clear_by_loop clearLoop_written
  clear_by_written

end Solcore.Prove.Tactic.Test.Loop
