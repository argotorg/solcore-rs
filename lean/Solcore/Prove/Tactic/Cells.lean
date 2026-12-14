import Solcore.Prove.Tactic.Outcome

/-! A call's cells: the caller's cells stay a prefix, and the callee's are a suffix appended after
them (`freshCells`). `CallOutcome` is a law's shape: the result and EVM state, with the caller's
cells kept. The rest lets a run read and write the caller's locals past a callee's suffix of any
length, at two levels: the list (`get_after_cells`, `set_after_cells`) and the heap (`read_append`,
`write_append`, over the evaluator's `readCell?_fresh` and `writeValue?_fresh`). All are
`solcore_eval`. -/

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

/-- A run that allocates no cell ends at the caller's own cells: the suffix of
`callOutcome_of_append` is empty. A body with no parameter and no callee ends so. -/
@[solcore_eval] theorem self_eq_append_cells (h : Heap) (fresh : List Cell)
    (s : Solcore.Evm.State) :
    (h = ({ cells := h.cells ++ fresh, evm := s } : Heap)) ↔ fresh = [] ∧ h.evm = s := by
  cases h
  simp [eq_comm]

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

/-- A callee can change the EVM state while the caller keeps reading its own locals. -/
@[solcore_eval] theorem read_append (cells fresh : List Cell) (s : Evm.State) (i : Nat) :
    readCell? ⟨cells ++ fresh, s⟩ ⟨cells.length + i⟩ = fresh[i]? := by
  exact readCell?_fresh ⟨cells, s⟩ fresh i

@[solcore_eval] theorem read_append_zero (cells fresh : List Cell) (s : Evm.State) :
    readCell? ⟨cells ++ fresh, s⟩ ⟨cells.length⟩ = fresh[0]? := read_append cells fresh s 0

namespace Tactic

/-- A caller writes its own local past a callee's suffix; the suffix is kept. -/
@[solcore_eval] theorem write_append (cells fresh : List Cell) (s : Evm.State) (i : Nat) (v : Option Value) :
    writeValue? ⟨cells ++ fresh, s⟩ ⟨cells.length + i⟩ v =
      fresh[i]?.map (fun prev => ⟨cells ++ fresh.set i {prev with value := v}, s⟩) :=
  writeValue?_fresh ⟨cells, s⟩ fresh i v

@[solcore_eval] theorem write_append_zero (cells fresh : List Cell) (s : Evm.State) (v : Option Value) :
    writeValue? ⟨cells ++ fresh, s⟩ ⟨cells.length⟩ v =
      fresh[0]?.map (fun prev => ⟨cells ++ fresh.set 0 {prev with value := v}, s⟩) :=
  write_append cells fresh s 0 v

end Tactic

end Solcore.Prove
