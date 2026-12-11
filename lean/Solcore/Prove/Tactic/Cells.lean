import Solcore.Prove.Tactic.Outcome

namespace Solcore.Prove
open SourceSemantics.Dynamic Eval

/-- The callee's private cell suffix. Its contents and length can vary with the run. -/
def freshCells {α : Type} (call : EvalM α) (h : Heap) : List Cell :=
  match call.outcome h with
  | some (_, after) => after.cells.drop h.cells.length
  | none => []

/-- A reusable law keeps the caller's cells and describes the result and the EVM state. -/
abbrev CallOutcome {α : Type} (call : EvalM α) (h : Heap) (result : Except Stop α)
    (state : Solcore.Evm.State) : Prop :=
  call.outcome h = some (result, ⟨h.cells ++ freshCells call h, state⟩)

theorem callOutcome_of_append {α : Type} {call : EvalM α} {h result state}
    (run : ∃ fresh, call.outcome h = some (result, ⟨h.cells ++ fresh, state⟩)) :
    CallOutcome call h result state := by
  obtain ⟨fresh, ran⟩ := run
  simp only [CallOutcome, freshCells, ran, List.drop_left]

/-- Reading a local allocated after an arbitrary callee suffix cancels that suffix. -/
@[solcore_eval] theorem get_after_cells (before after : List Cell) (i : Nat) :
    (before ++ after)[before.length + i]? = after[i]? := by
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

@[solcore_eval] theorem get_after_cells_zero (before after : List Cell) :
    (before ++ after)[before.length]? = after[0]? := get_after_cells before after 0

/-- Writing a local allocated after an arbitrary callee suffix keeps that suffix. -/
@[solcore_eval] theorem set_after_cells (before after : List Cell) (i : Nat) (cell : Cell) :
    (before ++ after).set (before.length + i) cell = before ++ after.set i cell := by
  rw [List.set_append_right _ _ (by omega), Nat.add_sub_cancel_left]

@[solcore_eval] theorem set_after_cells_zero (before after : List Cell) (cell : Cell) :
    (before ++ after).set before.length cell = before ++ after.set 0 cell :=
  set_after_cells before after 0 cell

end Solcore.Prove
