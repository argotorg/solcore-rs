import Solcore.SourceSemantics.Dynamic.Fault

/-! Array views, evaluated slice bounds, and scoped control outcomes. -/
namespace Solcore.SourceSemantics.Dynamic

private theorem array_elements_eq (read : Heap.Reads h l cell) (other : Heap.Reads h l cell')
    (stored : cell.value = some (.arrayObject ty xs)) (stored' : cell'.value = some (.arrayObject ty ys)) :
    xs = ys := by
  cases read.functional other
  exact (Value.arrayObject.inj (Option.some.inj (stored.symm.trans stored'))).2

theorem ViewLength.functional (first : ViewLength h v n) (second : ViewLength h v m) : n = m := by
  cases first with
  | array read stored =>
    cases second with | array other stored' => rw [array_elements_eq read other stored stored']
  | slice => cases second; rfl

theorem ViewReads.functional (first : ViewReads h v pos a) (second : ViewReads h v pos b) : a = b := by
  induction first generalizing b with
  | array read stored found =>
    cases second with
    | array other stored' found' =>
      cases array_elements_eq read other stored stored'
      exact Option.some.inj (found.symm.trans found')
  | slice _ _ ih => cases second with | slice _ inner => exact ih inner

theorem ViewReads.excludes_outOfBounds (first : ViewReads h v pos a) (bad : ViewOutOfBounds h v pos) : False := by
  induction first with
  | array read stored found =>
    cases bad with
    | array other stored' past =>
      cases array_elements_eq read other stored stored'
      rw [List.getElem?_eq_none past] at found
      contradiction
  | slice within _ ih =>
    cases bad with
    | slice past => exact (Nat.not_lt_of_ge past) within
    | inner _ deeper => exact ih deeper

/-- The length test used by elementRef is on an actual array reference. -/
theorem ViewLength.array_excludes_outOfBounds (counted : ViewLength h (.arrayRef ty l) count)
    (within : pos < count) (bad : ViewOutOfBounds h (.arrayRef ty l) pos) : False := by
  cases counted with
  | array read stored =>
    cases bad with
    | array other stored' past =>
      cases array_elements_eq read other stored stored'
      exact (Nat.not_lt_of_ge past) within

theorem ViewCopies.functional (first : ViewCopies h v pos count xs) (second : ViewCopies h v pos count ys) :
    xs = ys := by
  induction first generalizing ys with
  | nil => cases second; rfl
  | cons read _ ih => cases second with | cons other tail => rw [read.functional other, ih tail]

theorem SliceBounds.functional (first : SliceBounds count start stop values lo hi)
    (second : SliceBounds count start stop values lo' hi') : lo = lo' ∧ hi = hi' := by
  cases first <;> cases second <;> exact ⟨rfl, rfl⟩

theorem SliceBounds.word_of_mem (bounds : SliceBounds count start stop values lo hi)
    (mem : v ∈ values) : WordValue v := by
  cases bounds <;> simp_all [WordValue]
  rcases mem with rfl | rfl <;> trivial

theorem SliceBounds.excludes_outOfBounds (bounds : SliceBounds count start stop values lo hi)
    (ordered : lo ≤ hi) (within : hi ≤ count) (other : SliceBounds count start stop values lo' hi') :
    ¬ (hi' < lo' ∨ count < hi') := by
  obtain ⟨rfl, rfl⟩ := bounds.functional other
  omega

theorem TerminalControl.ne_fallthrough (terminal : TerminalControl out) (env : Environment) :
    out ≠ .fallthrough env := by cases terminal <;> intro eq <;> cases eq

theorem TerminalControl.restore (terminal : TerminalControl out) (outer : Environment) :
    TerminalControl (restoreControl outer out) := by cases terminal <;> constructor

theorem restoreControl_eq_fallthrough_iff {outer env : Environment} {out : ControlOutcome} :
    restoreControl outer out = .fallthrough env ↔ (∃ inner, out = .fallthrough inner) ∧ outer = env := by
  cases out <;> simp [restoreControl]

end Solcore.SourceSemantics.Dynamic
