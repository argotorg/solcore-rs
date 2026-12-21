import Solcore.Prove.Determinism.AdmittedValues

/-! Storage and projection invariants, including keys installed by a mapping write. -/
namespace Solcore.Prove.Determinism

open Frontend SourceSemantics SourceSemantics.Dynamic

variable [policy : FormAdmission]

private def cellOK (c : Cell) : Bool :=
  c.value.all valueOK && c.generalized.all (fun g => binderOK g.binder && sourceOK g.source)

theorem heapOK_of_cells_eq (good : heapOK h) (eq : next.cells = h.cells) : heapOK next := by
  change next.cells.all cellOK = true
  rw [eq]
  exact good

private theorem append_cell (good : heapOK h) (cell : cellOK c) : (h.cells ++ [c]).all cellOK := by
  simpa only [List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] using
    (show h.cells.all cellOK = true ∧ cellOK c = true from ⟨good, cell⟩)

theorem alloc_heap (a : Heap.Allocates h ty v l k) (good : heapOK h) (val : v.all valueOK) : heapOK k := by
  cases a
  exact append_cell good (Bool.and_eq_true_iff.mpr ⟨val, rfl⟩)

theorem generalized_heap (a : Heap.AllocatesGeneralized h f l k) (good : heapOK h)
    (binder : binderOK f.binder) (src : sourceOK f.source) : heapOK k := by
  cases a
  exact append_cell good (Bool.and_eq_true_iff.mpr ⟨rfl, Bool.and_eq_true_iff.mpr ⟨binder, src⟩⟩)

private theorem cells_write (w : Heap.CellsWrite cells i c updated)
    (good : cells.all cellOK) (newCell : cellOK c) : updated.all cellOK := by
  induction w with
  | head => exact Bool.and_eq_true_iff.mpr ⟨newCell, (Bool.and_eq_true_iff.mp good).2⟩
  | tail _ ih => exact Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp good).1, ih (Bool.and_eq_true_iff.mp good).2 newCell⟩

theorem write_heap (w : Heap.Writes h loc v k) (good : heapOK h) (val : v.all valueOK) : heapOK k := by
  cases w with
  | intro read update =>
    have old := List.all_eq_true.mp (show h.cells.all cellOK = true from good) _ read.member
    exact cells_write update good (Bool.and_eq_true_iff.mpr ⟨val, (Bool.and_eq_true_iff.mp old).2⟩)

theorem copy_heap (copy : EnvironmentCopies s env h out k) (good : heapOK h) : heapOK k := by
  induction copy with
  | nil => exact good
  | shared _ _ ih => exact ih good
  | copied _ read alloc _ ih =>
    cases alloc
    exact ih (append_cell good (List.all_eq_true.mp good _ read.member))

theorem bind_heap (a : BindersAllocate env h binders vs out k) (good : heapOK h) (vals : valuesOK vs) : heapOK k := by
  induction a with
  | nil => exact good
  | cons alloc _ ih =>
    obtain ⟨v, vs⟩ := values_cons.mp vals
    exact ih (alloc_heap alloc good v) vs

theorem new_default (d : NewArrayDefault h ty v k) (good : heapOK h) : valueOK v ∧ heapOK k := by
  cases d with
  | word | fixed => exact ⟨rfl, good⟩
  | array alloc => exact ⟨rfl, alloc_heap alloc good rfl⟩

theorem replicate_values (vok : valueOK v) (n : Nat) : valuesOK (List.replicate n v) :=
  valuesOK_iff.mpr fun _ mem => List.eq_of_mem_replicate mem ▸ vok

theorem view_value (read : ViewReads h view pos v) (good : heapOK h) : valueOK v := by
  induction read with
  | array read stored found => exact valuesOK_iff.mp ((heapOK_read good read).1 _ stored) _ (List.mem_of_getElem? found)
  | slice _ _ ih => exact ih

theorem view_values (copy : ViewCopies h view pos n vs) (good : heapOK h) : valuesOK vs := by
  induction copy with
  | nil => rfl
  | cons read _ ih => exact values_cons.mpr ⟨view_value read good, ih⟩

theorem root_value (read : Heap.Reads h l c) (initial : RootInitialValue c v) (good : heapOK h) :
    v.all valueOK := by
  cases initial with
  | initialized => exact (heapOK_read good read).1 _ rfl
  | emptyMapping | uninitialized => rfl

def projectionOK : EvaluatedProjection → Bool
  | .index key => valueOK key
  | _ => true

/-- A later write can install a captured index as a new mapping key. -/
def PlaceAdmitted (t : ResolvedPlace) : Prop := t.selected.all valueOK ∧ t.projections.all projectionOK

theorem projections_read (r : ProjectionsRead start xs v) (good : start.all valueOK) : v.all valueOK := by
  induction r with
  | nil => exact good
  | indexFound look _ ih => exact ih (lookup_value look good)
  | indexDefault _ d _ ih => exact ih (default_value d)
  | member atVal _ ih | element atVal _ ih => exact ih (value_at atVal good)

def ModifierPreserves (f : Option Value → Value → Prop) : Prop :=
  ∀ {old newVal}, old.all valueOK → f old newVal → valueOK newVal

def CombinePreserves (f : Option Value → Value → Value → Prop) : Prop :=
  ∀ {old rhs newVal}, old.all valueOK → valueOK rhs → f old rhs newVal → valueOK newVal

theorem projections_update {f : Option Value → Value → Prop} (op : ModifierPreserves f)
    (u : ProjectionsUpdate f start xs v) (good : start.all valueOK) (keys : xs.all projectionOK) : valueOK v := by
  induction u with
  | leaf modified => exact op good modified
  | indexFound lookup _ insert ih =>
    exact mapping_insert insert (Bool.and_eq_true_iff.mp keys).1
      (ih (lookup_value lookup good) (Bool.and_eq_true_iff.mp keys).2) good
  | indexDefault _ d _ insert ih =>
    exact mapping_insert insert (Bool.and_eq_true_iff.mp keys).1
      (ih (default_value d) (Bool.and_eq_true_iff.mp keys).2) good
  | member atVal _ replace ih | element atVal _ replace ih =>
    exact values_replace replace good (ih (value_at atVal good) (Bool.and_eq_true_iff.mp keys).2)

theorem resolved_write {f : Option Value → Value → Prop} (op : ModifierPreserves f)
    (w : ResolvedPlaceWrites f h t v k) (good : heapOK h) (keys : t.projections.all projectionOK) :
    valueOK v ∧ heapOK k := by
  cases w with
  | intro read _ initial update write =>
    have val := projections_update op update (root_value read initial good) keys
    exact ⟨val, write_heap write good val⟩

end Solcore.Prove.Determinism
