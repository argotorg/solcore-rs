import Solcore.Prove.Determinism.FaultAdmission

namespace Solcore.Prove.Determinism.FaultPlaces
open Frontend Frontend.SourceInference SourceSemantics SourceSemantics.Dynamic

variable {p : Program} {c : SourceSemantics.Context} {d : EvidenceEnvironment} {s : TypedSource} {env : Environment}
local notation "Proj" => SourceProjectionsEvaluate p c d s env
local notation "BadProj" => SourceProjectionsFault p c d s env
local notation "Place" => SourcePlaceResolves p c d s env
local notation "BadPlace" => SourcePlaceFaults p c d s env

/-- An ordinary projection traversal cannot pass the final element projection. -/
private theorem no_element {xs : List PlaceProjection} (run : Proj h (xs ++ [.element i]) ys k) : False := by
  induction xs generalizing h ys with
  | nil => cases run
  | cons x xs ih => cases x <;> cases run <;> exact ih (by assumption)

/-- A fault on this ordinary traversal must already be a fault of the leading projections. -/
private theorem prefix_fault {xs : List PlaceProjection} (bad : BadProj h (xs ++ [.element i]) z k) : BadProj h xs z k := by
  induction xs generalizing h with
  | nil => cases bad
  | cons x xs ih =>
    cases x <;> cases bad <;> first
    | exact .memberTail (ih (by assumption))
    | exact .indexHead (by assumption)
    | exact .indexTail (by assumption) (ih (by assumption))

private theorem empty_root (root : RootInitialValue cell initial) (empty : cell.value = none)
    (no : ¬ ∃ a b, cell.type = .mapping a b) : initial = none := by
  cases root <;> simp_all

theorem ordinary (lookup : Environment.LooksUp env place.root loc) (initialRead : Heap.Reads h loc first)
    (traversal : Proj h place.projections xs k) (projs : Compared (Proj h place.projections) (BadProj h place.projections) xs k)
    (read : Heap.Reads k loc cell) (root : RootInitialValue cell v) (sel : ProjectionsRead v xs leaf) :
    NoFault (BadPlace h place) := by
  intro _ _ bad
  cases bad with
  | unbound missing => exact missing.excludes_lookup lookup
  | dangling other missing => cases lookup.functional other; exact missing.excludes_read initialRead
  | projectionExpression _ _ fault => exact projs.safe fault
  | danglingAfterProjections other _ eval missing =>
    cases lookup.functional other; cases (projs.agrees eval).2; exact missing.excludes_read read
  | projectionRead other _ eval read' root' fault =>
    cases lookup.functional other; obtain ⟨rfl, rfl⟩ := projs.agrees eval
    cases read.functional read'; cases root.functional root'; exact fault.excludes_read sel
  | uninitialized other _ eval read' empty no nonempty =>
    cases lookup.functional other; obtain ⟨rfl, rfl⟩ := projs.agrees eval
    cases read.functional read'; cases empty_root root empty no; cases sel; exact nonempty rfl
  | elementPrefix eq _ | elementIndex eq _ _ _ | elementIndexType eq _ _ _ _ _
  | elementOutOfBounds eq _ _ _ _ _ _ | elementUninitialized eq _ _ => exact no_element (eq ▸ traversal)

theorem element (eq : place.projections = leading ++ [.element i])
    (base : Compared (Place h {place with projections := leading, type := .array place.type})
      (BadPlace h {place with projections := leading, type := .array place.type}) t mid)
    (ref : t.selected = some (.arrayRef elem loc))
    (key : Compared (ExpressionEvaluates p c d s env mid i) (ExpressionFaults p c d s env mid i) (.word pos) k)
    (read : Heap.Reads k loc cell) (root : RootInitialValue cell (some (.arrayObject elem vals))) (sel : ValueAt vals pos.val v) :
    NoFault (BadPlace h place) := by
  intro _ _ bad
  cases bad with
  | unbound missing => exact base.safe (.unbound missing)
  | dangling lookup missing => exact base.safe (.dangling lookup missing)
  | projectionExpression lookup read fault => exact base.safe (.projectionExpression lookup read (prefix_fault (eq ▸ fault)))
  | danglingAfterProjections _ _ eval _ | projectionRead _ _ eval _ _ _ | uninitialized _ _ eval _ _ _ _ =>
    exact no_element (eq ▸ eval)
  | elementPrefix eq' _ | elementIndex eq' _ _ _ | elementIndexType eq' _ _ _ _ _
  | elementOutOfBounds eq' _ _ _ _ _ _ | elementUninitialized eq' _ _ =>
    obtain ⟨rfl, indices⟩ := List.append_inj' (eq.symm.trans eq') rfl
    cases indices
    expose_names
    first | exact base.safe (by assumption) | skip
    all_goals obtain ⟨rfl, rfl⟩ := base.agrees prefix_resolves
    all_goals first
    | exact key.safe (by assumption)
    | cases (key.agrees index_evaluates).1; exact not_word trivial
    | cases ref.symm.trans prefix_empty
    | cases ref.symm.trans prefix_selected
      obtain ⟨words, rfl⟩ := key.agrees index_evaluates
      cases words; cases Heap.Reads.functional read (by assumption)
      cases root.arrayObject_value.symm.trans stored
      exact (Nat.not_lt_of_ge out_of_bounds) sel.lt_length

end Solcore.Prove.Determinism.FaultPlaces
