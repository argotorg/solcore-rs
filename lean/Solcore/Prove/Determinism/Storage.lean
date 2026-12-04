import Solcore.SourceSemantics.Dynamic.Evaluation

/-! Whole-heap identity for storage and the target-before-RHS write transaction. -/
namespace Solcore.SourceSemantics.Dynamic

theorem Heap.CellsWrite.functional {cells : List Cell} (first : CellsWrite cells index replacement left)
    (second : CellsWrite cells index replacement right) : left = right := by
  induction first generalizing right with
  | head => cases second; rfl
  | tail _ ih => cases second with | tail other => rw [ih other]

theorem Heap.Writes.functional (first : Writes heap loc value left)
    (second : Writes heap loc value right) : left = right := by
  cases first with
  | intro read write =>
    cases second with
    | intro otherRead otherWrite =>
      cases read.functional otherRead
      cases write.functional otherWrite
      rfl

theorem Heap.Allocates.functional (first : Allocates heap type value loc after)
    (second : Allocates heap type value loc' after') : loc = loc' ∧ after = after' := by
  cases first; cases second; exact ⟨rfl, rfl⟩

theorem Heap.AllocatesGeneralized.functional (first : AllocatesGeneralized heap closure loc after)
    (second : AllocatesGeneralized heap closure loc' after') : loc = loc' ∧ after = after' := by
  cases first; cases second; exact ⟨rfl, rfl⟩

theorem Heap.AllocatesCopy.functional (first : AllocatesCopy heap cell loc after)
    (second : AllocatesCopy heap cell loc' after') : loc = loc' ∧ after = after' := by
  cases first; cases second; exact ⟨rfl, rfl⟩

theorem BindersAllocate.functional (first : BindersAllocate env heap binders values out after)
    (second : BindersAllocate env heap binders values out' after') : out = out' ∧ after = after' := by
  induction first generalizing out' after' with
  | nil => cases second; exact ⟨rfl, rfl⟩
  | cons allocate _ ih =>
    cases second with
    | cons other tail =>
      obtain ⟨rfl, rfl⟩ := allocate.functional other
      exact ih tail

theorem ResolvedPlaceWrites.functional {modify : Option Value → Value → Prop}
    (unique : LeafModificationFunctional modify)
    (first : ResolvedPlaceWrites modify heap place root after)
    (second : ResolvedPlaceWrites modify heap place root' after') : root = root' ∧ after = after' := by
  cases first with
  | intro read _ initial update write =>
    cases second with
    | intro read' _ initial' update' write' =>
      cases read.functional read'
      cases initial.functional initial'
      cases update.functional unique update'
      exact ⟨rfl, write.functional write'⟩

theorem PlaceAssignment.functional (evaluate : ExpressionEvaluationFunctional eval)
    {combine : Option Value → Value → Value → Prop}
    (unique : ∀ old rhs a b, combine old rhs a → combine old rhs b → a = b)
    (first : PlaceAssignment eval combine env heap place rhs root after)
    (second : PlaceAssignment eval combine env heap place rhs root' after') :
    root = root' ∧ after = after' := by
  cases first with
  | intro resolve right write =>
    cases second with
    | intro resolve' right' write' =>
      obtain ⟨rfl, rfl⟩ := resolve.functional evaluate resolve'
      obtain ⟨rfl, rfl⟩ := evaluate _ _ _ _ _ _ _ right right'
      exact write.functional (fun _ => unique _ _) write'

theorem PlaceSnapshotUpdate.functional (evaluate : ExpressionEvaluationFunctional eval)
    {modify : Option Value → Value → Prop} (unique : LeafModificationFunctional modify)
    (first : PlaceSnapshotUpdate eval modify env heap place root after)
    (second : PlaceSnapshotUpdate eval modify env heap place root' after') :
    root = root' ∧ after = after' := by
  cases first with
  | intro resolve write =>
    cases second with
    | intro resolve' write' =>
      obtain ⟨rfl, rfl⟩ := resolve.functional evaluate resolve'
      exact write.functional (fun _ => unique _) write'

theorem NewArrayDefault.functional (first : NewArrayDefault heap ty v after)
    (second : NewArrayDefault heap ty v' after') : v = v' ∧ after = after' := by
  cases first with
  | word | fixed => cases second; exact ⟨rfl, rfl⟩
  | array alloc =>
    cases second with
    | array other => obtain ⟨rfl, rfl⟩ := alloc.functional other; exact ⟨rfl, rfl⟩

/-- Each hypothesis compares a child of the first transaction with a competing child
at that child's input. This lets the mutual proof supply its induction hypotheses. -/
theorem SourcePlaceAssignment.intro_functional
    {target : ResolvedPlace} {combine : Option Value → Value → Value → Prop}
    (resolveIH : ∀ {other next}, SourcePlaceResolves p c d s env heap place other next →
      target = other ∧ targetHeap = next)
    (rightIH : ∀ {other next}, ExpressionEvaluates p c d s env targetHeap rhs other next →
      right = other ∧ rhsHeap = next)
    (unique : ∀ a b, combine target.selected right a → combine target.selected right b → a = b)
    (write : ResolvedPlaceWrites (fun _ b => combine target.selected right b) rhsHeap target root after)
    (second : SourcePlaceAssignment p c d s combine env heap place rhs root' after') :
    root = root' ∧ after = after' := by
  cases second with
  | intro resolve evaluate write' =>
    obtain ⟨rfl, rfl⟩ := resolveIH resolve
    obtain ⟨rfl, rfl⟩ := rightIH evaluate
    exact write.functional (fun _ => unique) write'

theorem SourcePlaceSnapshotUpdate.intro_functional
    {target : ResolvedPlace} {modify : Option Value → Value → Prop}
    (resolveIH : ∀ {other next}, SourcePlaceResolves p c d s env heap place other next →
      target = other ∧ targetHeap = next)
    (unique : ∀ a b, modify target.selected a → modify target.selected b → a = b)
    (write : ResolvedPlaceWrites (fun _ b => modify target.selected b) targetHeap target root after)
    (second : SourcePlaceSnapshotUpdate p c d s modify env heap place root' after') :
    root = root' ∧ after = after' := by
  cases second with
  | intro resolve write' =>
    obtain ⟨rfl, rfl⟩ := resolveIH resolve
    exact write.functional (fun _ => unique) write'

end Solcore.SourceSemantics.Dynamic
