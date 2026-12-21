import Solcore.Prove.Tactic.Opcode
import Solcore.Prove.Tactic.Loop.Attr

/-!
# Loops: the laws

A loop is its round followed by the loop (`evalLoop_eq_loopRound`), and `evalLoop_induction`
proves what it ends with from an invariant over the rounds left. A loop's law is a `LoopOutcome`:
the frame's cells written in place, followed by the cells its callees appended. Inside a round
the heap is the loop's cells written in place followed by such cells: `read_set`, `write_set`
(one written local) and `read_written`, `write_written` (several, as `written`) read and write the
frame there; `read_prefix`, `write_prefix` below any append. The `solcore_loop_round` simp set
holds the lemmas a round's run needs.
-/
namespace Solcore.Prove
open Frontend SourceInference SourceSemantics Dynamic Eval

/-- One round of a loop at `frame`, with `again` in place of the rounds after it: the condition,
then the body and the post items, as `evalLoop_round` unfolds the loop once. -/
@[solcore_eval] def loopRound (frame : Frame) (condition : ExpressionId)
    (post : List ForItemForm) (body : List StatementId) (again : EvalM StatementResult) :
    EvalM StatementResult := do
  let chosen ← evalExpression frame condition
  match chosen with
  | .bool false => pure (frame.context, .fallthrough frame.environment)
  | .bool true => do
      let result ← evalStatements frame body
      match result.2 with
      | .fallthrough _ => do
          let _ ← evalForItems frame post
          again
      | .continuing _ => do
          let _ ← evalForItems frame post
          again
      | .breaking _ => pure (frame.context, .fallthrough frame.environment)
      | .returned value => pure (frame.context, .returned value)
      | .fault _ => refuse (.failed "outcome of a body")
  | _ => refuse (.failed "condition")

/-- A loop is its round followed by the loop. -/
theorem evalLoop_eq_loopRound (frame : Frame) (condition : ExpressionId)
    (post : List ForItemForm) (body : List StatementId) :
    evalLoop frame condition post body =
      loopRound frame condition post body (evalLoop frame condition post body) := by
  conv => lhs; rw [evalLoop_round]
  rfl

/-- A loop that runs `n` more rounds from a heap where `Inv n` holds falls through at its frame
with the cells `written` followed by some suffix, and the EVM state `final`.

* `round`: from a heap where `Inv (k + 1)` holds, one round goes on, whatever follows it, at a
  heap `next` where `Inv k` holds (the condition was true, the body fell through or continued,
  the post items ran).
* `exit`: from a heap where `Inv 0` holds, the round ends the loop with the cells `written`
  followed by some suffix and the state `final` (the condition was false).

The frame is the same in every round, so the loop's environment is its own throughout; a round
changes only the heap. -/
theorem evalLoop_induction {frame : Frame} {condition : ExpressionId} {post : List ForItemForm}
    {body : List StatementId} (written : List Cell) (final : Evm.State) (Inv : Nat → Heap → Prop)
    (round : ∀ k h, Inv (k + 1) h → ∀ again, ∃ next,
      (loopRound frame condition post body again).outcome h = again.outcome next ∧ Inv k next)
    (exit : ∀ h, Inv 0 h → ∀ again, ∃ suffix,
      (loopRound frame condition post body again).outcome h =
        some (.ok (frame.context, .fallthrough frame.environment), ⟨written ++ suffix, final⟩)) :
    ∀ n h, Inv n h → ∃ suffix, (evalLoop frame condition post body).outcome h =
      some (.ok (frame.context, .fallthrough frame.environment), ⟨written ++ suffix, final⟩) := by
  intro n
  induction n with
  | zero =>
    intro h start
    rw [evalLoop_eq_loopRound]
    exact exit h start _
  | succ k more =>
    intro h start
    obtain ⟨next, step, rest⟩ := round k h start (evalLoop frame condition post body)
    rw [evalLoop_eq_loopRound, step]
    exact more next rest

/-- A loop's outcome as a fact for `solcore_run`: from `h` it ends with `result` and the state
`state`, with the heap's cells as `written` (the loop writes its frame's cells in place, so there
are as many) followed by the cells its callees appended, `freshCells loop h`. With `written` a
`List.set` of `h.cells`, the run after the loop reads the frame's other cells as before. -/
abbrev LoopOutcome (loop : EvalM StatementResult) (h : Heap) (written : List Cell)
    (result : Except Stop StatementResult) (state : Evm.State) : Prop :=
  loop.outcome h = some (result, ⟨written ++ freshCells loop h, state⟩)

theorem loopOutcome_of_append {loop : EvalM StatementResult} {h : Heap} {written : List Cell}
    {result : Except Stop StatementResult} {state : Evm.State}
    (same : written.length = h.cells.length)
    (run : ∃ fresh, loop.outcome h = some (result, ⟨written ++ fresh, state⟩)) :
    LoopOutcome loop h written result state := by
  obtain ⟨fresh, ran⟩ := run
  simp only [LoopOutcome, freshCells, ran, ← same, List.drop_left]

namespace Tactic

/-- A local below `cells` reads the same after other cells are appended. -/
theorem read_prefix (cells fresh : List Cell) (s : Evm.State) (i : Nat) (below : i < cells.length) :
    readCell? ⟨cells ++ fresh, s⟩ ⟨i⟩ = cells[i]? :=
  List.getElem?_append_left below

theorem write_prefix (cells fresh : List Cell) (s : Evm.State) (i : Nat) (v : Option Value)
    (below : i < cells.length) :
    writeValue? ⟨cells ++ fresh, s⟩ ⟨i⟩ v =
      cells[i]?.map (fun prev => ⟨cells.set i {prev with value := v} ++ fresh, s⟩) := by
  simp only [writeValue?, List.getElem?_append_left below]
  cases cells[i]? <;> simp [List.set_append_left _ _ below]

/-- Inside a round the heap is the loop's cells, written in place, followed by the cells callees
appended: a frame's local reads from the written cells. -/
theorem read_set (cells tail : List Cell) (s : Evm.State) (i j : Nat) (c : Cell)
    (bound : i < cells.length) :
    readCell? ⟨cells.set j c ++ tail, s⟩ ⟨i⟩ = (cells.set j c)[i]? :=
  read_prefix _ _ _ _ (by simpa using bound)

theorem write_set (cells tail : List Cell) (s : Evm.State) (i j : Nat) (c : Cell)
    (v : Option Value) (bound : i < cells.length) :
    writeValue? ⟨cells.set j c ++ tail, s⟩ ⟨i⟩ v =
      (cells.set j c)[i]?.map (fun prev => ⟨(cells.set j c).set i {prev with value := v} ++ tail, s⟩) :=
  write_prefix _ _ _ _ _ (by simpa using bound)

/-! ### A loop that writes several locals

`written cells [(l₁, c₁), …, (lₙ, cₙ)]` is `cells` with cell `cᵢ` at each index `lᵢ` (indices
that differ). A round reads and writes its frame through `read_written` and `write_written`; a
write at `lᵢ` replaces `cᵢ` in place (`set_written`, `updateAt`), so the list keeps its order and
the next heap matches the invariant's. The `if`s that `updateAt` and `getElem?_written_cons`
leave close by the law's premises that the indices differ, passed as facts. -/

/-- `cells` with cell `c` at index `l` for each `(l, c)` of `writes`. -/
def written (cells : List Cell) : List (Nat × Cell) → List Cell
  | [] => cells
  | (l, c) :: rest => (written cells rest).set l c

/-- `writes` with the cell at index `l` replaced by `c`, in place; at the end if `l` is new. -/
def updateAt (l : Nat) (c : Cell) : List (Nat × Cell) → List (Nat × Cell)
  | [] => [(l, c)]
  | (l', c') :: rest => if l' = l then (l', c) :: rest else (l', c') :: updateAt l c rest

@[simp] theorem written_nil (cells : List Cell) : written cells [] = cells := rfl

@[simp] theorem length_written (cells : List Cell) (writes : List (Nat × Cell)) :
    (written cells writes).length = cells.length := by
  induction writes with
  | nil => rfl
  | cons w rest more => simp [written, more]

@[simp] theorem updateAt_nil (l : Nat) (c : Cell) : updateAt l c [] = [(l, c)] := rfl

@[simp] theorem updateAt_cons (l l' : Nat) (c c' : Cell) (rest : List (Nat × Cell)) :
    updateAt l c ((l', c') :: rest) = if l' = l then (l', c) :: rest else (l', c') :: updateAt l c rest :=
  rfl

theorem getElem?_written_cons (cells : List Cell) (l i : Nat) (c : Cell)
    (rest : List (Nat × Cell)) (bound : l < cells.length) :
    (written cells ((l, c) :: rest))[i]? = if l = i then some c else (written cells rest)[i]? := by
  simp only [written, List.getElem?_set, length_written, bound, ite_true]

/-- `getElem?_written_cons` in the form `simp` reaches when it knows the index's bound. -/
theorem getElem_written_cons (cells : List Cell) (l i : Nat) (c : Cell)
    (rest : List (Nat × Cell)) (inside : i < (written cells ((l, c) :: rest)).length) :
    (written cells ((l, c) :: rest))[i] =
      if l = i then c else (written cells rest)[i]'(by simpa using inside) := by
  simp only [written, List.getElem_set]

theorem set_written (cells : List Cell) (writes : List (Nat × Cell)) (l : Nat) (c : Cell) :
    (written cells writes).set l c = written cells (updateAt l c writes) := by
  induction writes with
  | nil => rfl
  | cons w rest more =>
    obtain ⟨l', c'⟩ := w
    by_cases same : l' = l
    · subst same; simp [written, updateAt]
    · simp only [written, updateAt, same, ite_false]
      rw [List.set_comm _ _ same, more]

/-- A frame's local inside a round, whose heap is the written cells followed by callee cells. -/
theorem read_written (cells tail : List Cell) (writes : List (Nat × Cell)) (s : Evm.State)
    (i : Nat) (bound : i < cells.length) :
    readCell? ⟨written cells writes ++ tail, s⟩ ⟨i⟩ = (written cells writes)[i]? :=
  read_prefix _ _ _ _ (by simpa using bound)

theorem write_written (cells tail : List Cell) (writes : List (Nat × Cell)) (s : Evm.State)
    (i : Nat) (v : Option Value) (bound : i < cells.length) :
    writeValue? ⟨written cells writes ++ tail, s⟩ ⟨i⟩ v =
      (written cells writes)[i]?.map (fun prev =>
        ⟨written cells (updateAt i {prev with value := v} writes) ++ tail, s⟩) := by
  rw [write_prefix _ _ _ _ _ (by simpa using bound)]
  simp only [set_written]

/-- A law's read premise gives the index's bound and the cell, the two forms `simp` meets. -/
theorem bound_of_at {cells : List Cell} {l : Nat} {c : Cell} (found : cells[l]? = some c) :
    l < cells.length :=
  (List.getElem?_eq_some_iff.mp found).1

theorem getElem_of_at {cells : List Cell} {l : Nat} {c : Cell} (found : cells[l]? = some c) :
    cells[l]'(bound_of_at found) = c :=
  (List.getElem?_eq_some_iff.mp found).2

/-- A loop's law at the cells it starts from keeps them: the counter's first value is already
there. -/
theorem set_at {cells : List Cell} {l : Nat} {c : Cell} (found : cells[l]? = some c) :
    cells.set l c = cells := by
  rw [← getElem_of_at found]
  exact List.set_getElem_self _

/-! The lemmas a loop's round needs, as one simp set: `simp [solcore_loop_round, facts]`, or
`solcore_step A in p [solcore_loop_round, facts]` with the law's read premises and their
bounds as `facts`. -/
attribute [solcore_loop_round] read_set write_set List.getElem?_set_ne List.getElem?_set_self
  List.set_set read_written write_written getElem?_written_cons getElem_written_cons

end Tactic
end Solcore.Prove
