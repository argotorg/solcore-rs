import Solcore.SourceSemantics.Dynamic.Value
import Solcore.SourceSemantics.CaptureBinders
import Solcore.Evm.State

/-!
# Heaps and environments

Cells, reads, writes and allocation. Main declarations: `Dynamic.Cell`, `Dynamic.Heap`,
`Dynamic.Heap.Reads`, `Dynamic.Heap.Allocates`, `Dynamic.HeapMetadataExtend`,
`Dynamic.EnvironmentCopies`.

A heap also carries the EVM state of the running call frame, `Dynamic.Heap.evm`. No operation
of this file changes it (`evm_eq` on each of them).
-/

/-!
Declarative environment and heap operations for source evaluation.

The relations below are structural specifications.  They do not invoke the
executable runtime's lookup, allocation, or update functions.  Environment
lookup uses first-match shadowing; heap allocation appends one fresh cell; and
heap writes preserve the selected cell's declared type.
-/

set_option autoImplicit false

namespace Solcore.SourceSemantics.Dynamic

open TypeSystem

/-- One mutable cell retains its source type even when uninitialized.  A
generalized direct-lambda cell additionally retains its principal closure so
each read can materialize a use-site-specific ordinary closure. -/
structure Cell where
  type : Ty
  value : Option Value
  generalized : Option GeneralizedClosure := none
  deriving Repr

/-- A finite source heap.  Locations are stable list indices.  `evm` is the EVM state of the
running call frame.  It has no default, so a heap cannot be written without saying which state
it has; a changed heap is written `{ heap with cells := … }`. -/
structure Heap where
  cells : List Cell := []
  evm : Solcore.Evm.State
  deriving Repr

namespace Environment

/-- First-match lookup in a lexical environment. -/
inductive LooksUp : Environment → Resolved.LocalId → Location → Prop where
  | head {environment id location} :
      LooksUp ((id, location) :: environment) id location
  | tail {environment id other location found}
      (different : other ≠ id)
      (rest : LooksUp environment id found) :
      LooksUp ((other, location) :: environment) id found

theorem LooksUp.functional
    {environment : Environment} {id : Resolved.LocalId}
    {left right : Location}
    (leftLookup : LooksUp environment id left)
    (rightLookup : LooksUp environment id right) :
    left = right := by
  induction leftLookup with
  | head =>
      cases rightLookup with
      | head => rfl
      | tail different _ => exact (different rfl).elim
  | tail different rest inductionHypothesis =>
      cases rightLookup with
      | head => exact (different rfl).elim
      | tail _ rightRest => exact inductionHypothesis rightRest

theorem LooksUp.ne_of_tail
    {environment : Environment} {id other : Resolved.LocalId}
    {location found : Location}
    (lookup : LooksUp ((other, location) :: environment) id found)
    (different : other ≠ id) :
    LooksUp environment id found := by
  cases lookup with
  | head => exact (different rfl).elim
  | tail _ rest => exact rest

end Environment

namespace Heap

/-- Structural selection of the cell at a natural-number index. -/
inductive CellAt : List Cell → Nat → Cell → Prop where
  | head {cell cells} : CellAt (cell :: cells) 0 cell
  | tail {cell cells index found}
      (rest : CellAt cells index found) :
      CellAt (cell :: cells) (index + 1) found

/-- Declarative heap read. -/
inductive Reads (heap : Heap) (location : Location) (cell : Cell) : Prop where
  | intro (selected : CellAt heap.cells location.index cell) :
      Reads heap location cell

/-- Structural replacement at one existing index. -/
inductive CellsWrite : List Cell → Nat → Cell → List Cell → Prop where
  | head {previous replacement rest} :
      CellsWrite (previous :: rest) 0 replacement (replacement :: rest)
  | tail {previous rest index replacement updated}
      (write : CellsWrite rest index replacement updated) :
      CellsWrite (previous :: rest) (index + 1) replacement
        (previous :: updated)

/-- Allocate one cell at the fresh final location. -/
inductive Allocates (heap : Heap) (type : Ty) (value : Option Value) :
    Location → Heap → Prop where
  | append :
      Allocates heap type value ⟨heap.cells.length⟩
        { heap with cells := heap.cells ++ [({ type := type, value := value } : Cell)] }

/-- Allocate one principal generalized closure at the fresh final location.
The retained cell type is the binder's principal scheme body; no ordinary
value is materialized until a particular use site supplies an instantiation. -/
inductive AllocatesGeneralized (heap : Heap) (function : GeneralizedClosure) :
    Location → Heap → Prop where
  | append :
      AllocatesGeneralized heap function ⟨heap.cells.length⟩
        { heap with cells := heap.cells ++ [{
          type := function.binder.scheme.body
          value := none
          generalized := some function
        }] }

/-- Allocate a copy of an existing cell, type, optional value and principal
alike, at the fresh final location. -/
inductive AllocatesCopy (heap : Heap) (cell : Cell) : Location → Heap → Prop where
  | append :
      AllocatesCopy heap cell ⟨heap.cells.length⟩ { heap with cells := heap.cells ++ [cell] }

/-- Write only the optional value of one existing cell. -/
inductive Writes (heap : Heap) (location : Location)
    (value : Option Value) : Heap → Prop where
  | intro {previous : Cell} {updated : List Cell}
      (read : Reads heap location previous)
      (write : CellsWrite heap.cells location.index
        { previous with value := value } updated) :
      Writes heap location value { heap with cells := updated }

namespace CellAt

theorem functional {cells : List Cell} {index : Nat} {left right : Cell}
    (leftAt : CellAt cells index left)
    (rightAt : CellAt cells index right) :
    left = right := by
  induction leftAt with
  | head =>
      cases rightAt with
      | head => rfl
  | tail leftRest inductionHypothesis =>
      cases rightAt with
      | tail rightRest => exact inductionHypothesis rightRest

theorem index_lt_length {cells : List Cell} {index : Nat} {cell : Cell}
    (selected : CellAt cells index cell) : index < cells.length := by
  induction selected with
  | head => simp
  | tail _ inductionHypothesis => simpa using Nat.succ_lt_succ inductionHypothesis

theorem append_left {cells suffix : List Cell} {index : Nat} {cell : Cell}
    (selected : CellAt cells index cell) :
    CellAt (cells ++ suffix) index cell := by
  induction selected with
  | head => exact .head
  | tail _ inductionHypothesis => exact .tail inductionHypothesis

theorem append_last (cells : List Cell) (cell : Cell) :
    CellAt (cells ++ [cell]) cells.length cell := by
  induction cells with
  | nil => exact .head
  | cons head tail inductionHypothesis =>
      simpa using CellAt.tail inductionHypothesis

end CellAt

namespace Reads

theorem functional {heap : Heap} {location : Location} {left right : Cell}
    (leftRead : Reads heap location left)
    (rightRead : Reads heap location right) :
    left = right := by
  cases leftRead with
  | intro leftAt =>
      cases rightRead with
      | intro rightAt => exact leftAt.functional rightAt

theorem location_valid {heap : Heap} {location : Location} {cell : Cell}
    (read : Reads heap location cell) :
    location.index < heap.cells.length := by
  cases read with
  | intro selected => exact selected.index_lt_length

end Reads

namespace CellsWrite

theorem length_eq {cells updated : List Cell} {index : Nat}
    {replacement : Cell}
    (write : CellsWrite cells index replacement updated) :
    updated.length = cells.length := by
  induction write with
  | head => rfl
  | tail _ inductionHypothesis => simp [inductionHypothesis]

theorem reads_replacement {cells updated : List Cell} {index : Nat}
    {replacement : Cell}
    (write : CellsWrite cells index replacement updated) :
    CellAt updated index replacement := by
  induction write with
  | head => exact .head
  | tail _ inductionHypothesis => exact .tail inductionHypothesis

theorem preserves_other
    {cells updated : List Cell} {index other : Nat}
    {replacement selected : Cell}
    (write : CellsWrite cells index replacement updated)
    (different : other ≠ index)
    (read : CellAt cells other selected) :
    CellAt updated other selected := by
  induction write generalizing other with
  | head =>
      cases read with
      | head => exact (different rfl).elim
      | tail rest => exact .tail rest
  | tail write inductionHypothesis =>
      cases read with
      | head => exact .head
      | tail rest =>
          apply CellAt.tail
          apply inductionHypothesis
          · intro equal
            apply different
            simp [equal]
          · exact rest

/-- Replacing one index by one cell has one result. -/
theorem functional {cells left right : List Cell} {index : Nat} {replacement : Cell}
    (leftWrite : CellsWrite cells index replacement left)
    (rightWrite : CellsWrite cells index replacement right) :
    left = right := by
  induction leftWrite generalizing right with
  | head => cases rightWrite; rfl
  | tail _ inductionHypothesis =>
      cases rightWrite with
      | tail rightRest => rw [inductionHypothesis rightRest]

end CellsWrite

namespace Allocates

theorem location_fresh
    {heap : Heap} {type : Ty} {value : Option Value}
    {location : Location} {updated : Heap}
    (allocation : Allocates heap type value location updated) :
    location.index = heap.cells.length := by
  cases allocation
  rfl

theorem length_eq_succ
    {heap : Heap} {type : Ty} {value : Option Value}
    {location : Location} {updated : Heap}
    (allocation : Allocates heap type value location updated) :
    updated.cells.length = heap.cells.length + 1 := by
  cases allocation
  simp

theorem reads_new
    {heap : Heap} {type : Ty} {value : Option Value}
    {location : Location} {updated : Heap}
    (allocation : Allocates heap type value location updated) :
    Reads updated location { type := type, value := value } := by
  cases allocation
  exact .intro (CellAt.append_last heap.cells
    { type := type, value := value })

theorem preserves_read
    {heap : Heap} {type : Ty} {value : Option Value}
    {location : Location} {updated : Heap}
    (allocation : Allocates heap type value location updated)
    {oldLocation : Location} {cell : Cell}
    (read : Reads heap oldLocation cell) :
    Reads updated oldLocation cell := by
  cases allocation
  cases read with
  | intro selected => exact .intro selected.append_left

/-- Allocation leaves the EVM state as it is. -/
theorem evm_eq
    {heap : Heap} {type : Ty} {value : Option Value}
    {location : Location} {updated : Heap}
    (allocation : Allocates heap type value location updated) :
    updated.evm = heap.evm := by
  cases allocation
  rfl

end Allocates

namespace AllocatesGeneralized

theorem location_fresh
    {heap : Heap} {function : GeneralizedClosure}
    {location : Location} {updated : Heap}
    (allocation : AllocatesGeneralized heap function location updated) :
    location.index = heap.cells.length := by
  cases allocation
  rfl

theorem length_eq_succ
    {heap : Heap} {function : GeneralizedClosure}
    {location : Location} {updated : Heap}
    (allocation : AllocatesGeneralized heap function location updated) :
    updated.cells.length = heap.cells.length + 1 := by
  cases allocation
  simp

theorem reads_new
    {heap : Heap} {function : GeneralizedClosure}
    {location : Location} {updated : Heap}
    (allocation : AllocatesGeneralized heap function location updated) :
    Reads updated location {
      type := function.binder.scheme.body
      value := none
      generalized := some function
    } := by
  cases allocation
  exact .intro (CellAt.append_last heap.cells {
    type := function.binder.scheme.body
    value := none
    generalized := some function
  })

theorem preserves_read
    {heap : Heap} {function : GeneralizedClosure}
    {location : Location} {updated : Heap}
    (allocation : AllocatesGeneralized heap function location updated)
    {oldLocation : Location} {cell : Cell}
    (read : Reads heap oldLocation cell) :
    Reads updated oldLocation cell := by
  cases allocation
  cases read with
  | intro selected => exact .intro selected.append_left

/-- Allocating a generalized closure leaves the EVM state as it is. -/
theorem evm_eq
    {heap : Heap} {function : GeneralizedClosure}
    {location : Location} {updated : Heap}
    (allocation : AllocatesGeneralized heap function location updated) :
    updated.evm = heap.evm := by
  cases allocation
  rfl

end AllocatesGeneralized

namespace AllocatesCopy

theorem location_fresh {heap : Heap} {cell : Cell} {location : Location} {updated : Heap}
    (allocation : AllocatesCopy heap cell location updated) :
    location.index = heap.cells.length := by
  cases allocation
  rfl

theorem length_eq_succ {heap : Heap} {cell : Cell} {location : Location} {updated : Heap}
    (allocation : AllocatesCopy heap cell location updated) :
    updated.cells.length = heap.cells.length + 1 := by
  cases allocation
  simp

theorem reads_new {heap : Heap} {cell : Cell} {location : Location} {updated : Heap}
    (allocation : AllocatesCopy heap cell location updated) :
    Reads updated location cell := by
  cases allocation
  exact .intro (CellAt.append_last heap.cells cell)

theorem preserves_read {heap : Heap} {cell : Cell} {location : Location} {updated : Heap}
    (allocation : AllocatesCopy heap cell location updated)
    {oldLocation : Location} {oldCell : Cell}
    (read : Reads heap oldLocation oldCell) :
    Reads updated oldLocation oldCell := by
  cases allocation
  cases read with
  | intro selected => exact .intro selected.append_left

/-- An ordinary cell's copy is that cell's ordinary allocation. -/
theorem allocates {heap : Heap} {cell : Cell} {location : Location} {updated : Heap}
    (allocation : AllocatesCopy heap cell location updated) (ordinary : cell.generalized = none) :
    Allocates heap cell.type cell.value location updated := by
  cases allocation
  cases cell with
  | mk type value generalized =>
      simp only at ordinary
      subst generalized
      exact .append

/-- Copying a cell leaves the EVM state as it is. -/
theorem evm_eq {heap : Heap} {cell : Cell} {location : Location} {updated : Heap}
    (allocation : AllocatesCopy heap cell location updated) :
    updated.evm = heap.evm := by
  cases allocation
  rfl

end AllocatesCopy

namespace Writes

theorem length_eq
    {heap updated : Heap} {location : Location} {value : Option Value}
    (write : Writes heap location value updated) :
    updated.cells.length = heap.cells.length := by
  cases write with
  | intro _ cellsWrite => exact cellsWrite.length_eq

theorem reads_updated
    {heap updated : Heap} {location : Location} {value : Option Value}
    (write : Writes heap location value updated) :
    ∃ previous,
      Reads heap location previous ∧
      Reads updated location { previous with value := value } := by
  cases write with
  | intro read cellsWrite =>
      exact ⟨_, read, .intro cellsWrite.reads_replacement⟩

theorem preserves_other
    {heap updated : Heap} {location other : Location}
    {value : Option Value} {cell : Cell}
    (write : Writes heap location value updated)
    (different : other ≠ location)
    (read : Reads heap other cell) :
    Reads updated other cell := by
  cases write with
  | intro _ cellsWrite =>
      cases read with
      | intro selected =>
          apply Reads.intro
          apply cellsWrite.preserves_other
          · intro equal
            apply different
            cases other
            cases location
            simp_all
          · exact selected

/-- A write leaves the EVM state as it is. -/
theorem evm_eq
    {heap updated : Heap} {location : Location} {value : Option Value}
    (write : Writes heap location value updated) :
    updated.evm = heap.evm := by
  cases write
  rfl

/-- A write of one value at one location has one result. -/
theorem functional
    {heap left right : Heap} {location : Location} {value : Option Value}
    (leftWrite : Writes heap location value left)
    (rightWrite : Writes heap location value right) :
    left = right := by
  cases leftWrite with
  | intro leftRead leftCells =>
      cases rightWrite with
      | intro rightRead rightCells =>
          have same := leftRead.functional rightRead
          subst same
          rw [leftCells.functional rightCells]

end Writes

/-- Changing only the EVM state changes no read. -/
theorem reads_with_evm {heap : Heap} {state : Solcore.Evm.State} {location : Location}
    {cell : Cell} :
    Reads { heap with evm := state } location cell ↔ Reads heap location cell :=
  ⟨fun read => match read with | .intro selected => .intro selected,
    fun read => match read with | .intro selected => .intro selected⟩

end Heap

/-- A later heap preserves the static metadata of every old cell.  Ordinary
values may change, while declared types and principal generalized closures
remain fixed. -/
def HeapMetadataExtend (before after : Heap) : Prop :=
  ∀ location cell, Heap.Reads before location cell →
    ∃ updatedCell,
      Heap.Reads after location updatedCell ∧
      updatedCell.type = cell.type ∧
      updatedCell.generalized = cell.generalized

namespace HeapMetadataExtend

theorem refl (heap : Heap) : HeapMetadataExtend heap heap := by
  intro location cell read
  exact ⟨cell, read, rfl, rfl⟩

theorem trans {first middle last : Heap}
    (left : HeapMetadataExtend first middle)
    (right : HeapMetadataExtend middle last) :
    HeapMetadataExtend first last := by
  intro location cell read
  rcases left location cell read with
    ⟨middleCell, middleRead, middleType, middleGeneralized⟩
  rcases right location middleCell middleRead with
    ⟨lastCell, lastRead, lastType, lastGeneralized⟩
  exact ⟨lastCell, lastRead, lastType.trans middleType,
    lastGeneralized.trans middleGeneralized⟩

theorem of_allocation
    {before after : Heap} {type : Ty} {value : Option Value}
    {location : Location}
    (allocation : Heap.Allocates before type value location after) :
    HeapMetadataExtend before after := by
  intro oldLocation cell read
  exact ⟨cell, allocation.preserves_read read, rfl, rfl⟩

theorem of_generalized_allocation
    {before after : Heap} {function : GeneralizedClosure}
    {location : Location}
    (allocation : Heap.AllocatesGeneralized before function location after) :
    HeapMetadataExtend before after := by
  intro oldLocation cell read
  exact ⟨cell, allocation.preserves_read read, rfl, rfl⟩

theorem of_copy
    {before after : Heap} {copied : Cell} {location : Location}
    (allocation : Heap.AllocatesCopy before copied location after) :
    HeapMetadataExtend before after := by
  intro oldLocation cell read
  exact ⟨cell, allocation.preserves_read read, rfl, rfl⟩

theorem of_write
    {before after : Heap} {writtenLocation : Location}
    {value : Option Value}
    (write : Heap.Writes before writtenLocation value after) :
    HeapMetadataExtend before after := by
  intro location cell read
  by_cases same : location = writtenLocation
  · subst location
    rcases write.reads_updated with ⟨previous, previousRead, updatedRead⟩
    have cell_eq : cell = previous := read.functional previousRead
    subst cell
    exact ⟨{ previous with value := value }, updatedRead, rfl, rfl⟩
  · exact ⟨cell, write.preserves_other same read, rfl, rfl⟩

/-- Changing only the EVM state keeps every cell, so it keeps every cell's metadata. -/
theorem with_evm (heap : Heap) (state : Solcore.Evm.State) :
    HeapMetadataExtend heap { heap with evm := state } := by
  intro location cell read
  exact ⟨cell, Heap.reads_with_evm.mpr read, rfl, rfl⟩

end HeapMetadataExtend

/-- Copy a captured environment by value, most recent binding first. A binding
whose identifier has a single monomorphic declaration in `source` is copied:
a fresh cell receives a copy of its cell, and the copy binds the same
identifier. Every other binding keeps its location. A generalized local holds
an immutable principal, so sharing it is the same as copying it; a hidden
match scrutinee has no declaration and no binding. A lambda copies its
creation environment, and each closure application copies the closure's
captured environment again, so assignments never cross a closure boundary in
either direction. -/
inductive EnvironmentCopies (source : Frontend.SourceInference.TypedSource) :
    Environment → Heap → Environment → Heap → Prop where
  | nil (heap : Heap) : EnvironmentCopies source [] heap [] heap
  | shared
      {id : Resolved.LocalId} {location : Location}
      {environment copies : Environment} {heap after : Heap}
      (uncopied : CaptureBinders.copiedBinder? source id = none)
      (tail : EnvironmentCopies source environment heap copies after) :
      EnvironmentCopies source ((id, location) :: environment) heap
        ((id, location) :: copies) after
  | copied
      {id : Resolved.LocalId} {binder : Frontend.SourceInference.TypedBinder}
      {location copy : Location} {cell : Cell}
      {environment copies : Environment} {heap middle after : Heap}
      (copiedBinder : CaptureBinders.copiedBinder? source id = some binder)
      (read : Heap.Reads heap location cell)
      (allocate : Heap.AllocatesCopy heap cell copy middle)
      (tail : EnvironmentCopies source environment middle copies after) :
      EnvironmentCopies source ((id, location) :: environment) heap
        ((id, copy) :: copies) after

namespace EnvironmentCopies

variable {source : Frontend.SourceInference.TypedSource}

/-- Copying never changes or removes an existing cell. -/
theorem preserves_read {environment copies : Environment} {before after : Heap}
    (copy : EnvironmentCopies source environment before copies after)
    {location : Location} {cell : Cell}
    (read : Heap.Reads before location cell) :
    Heap.Reads after location cell := by
  induction copy with
  | nil => exact read
  | shared _ _ ih => exact ih read
  | copied _ _ allocate _ ih => exact ih (allocate.preserves_read read)

theorem length_le {environment copies : Environment} {before after : Heap}
    (copy : EnvironmentCopies source environment before copies after) :
    before.cells.length ≤ after.cells.length := by
  induction copy with
  | nil => exact Nat.le_refl _
  | shared _ _ ih => exact ih
  | copied _ _ allocate _ ih =>
      rw [allocate.length_eq_succ] at ih
      omega

theorem metadata_extends {environment copies : Environment} {before after : Heap}
    (copy : EnvironmentCopies source environment before copies after) :
    HeapMetadataExtend before after := by
  intro location cell read
  exact ⟨cell, copy.preserves_read read, rfl, rfl⟩

/-- Copying leaves the EVM state as it is. -/
theorem evm_eq {environment copies : Environment} {before after : Heap}
    (copy : EnvironmentCopies source environment before copies after) :
    after.evm = before.evm := by
  induction copy with
  | nil => rfl
  | shared _ _ ih => exact ih
  | copied _ _ allocate _ ih => exact ih.trans allocate.evm_eq

/-- The copy binds exactly the original identifiers, in the original order. -/
theorem identifiers {environment copies : Environment} {before after : Heap}
    (copy : EnvironmentCopies source environment before copies after) :
    copies.map Prod.fst = environment.map Prod.fst := by
  induction copy with
  | nil => rfl
  | shared _ _ ih => simp [ih]
  | copied _ _ _ _ ih => simp [ih]

/-- After copying, every binding of the copy reads the same cell as the
original binding of its identifier, when the original location holds one. -/
theorem looksUp {environment copies : Environment} {before after : Heap}
    (copy : EnvironmentCopies source environment before copies after)
    {id : Resolved.LocalId} {location : Location}
    (lookup : Environment.LooksUp copies id location) :
    ∃ original, Environment.LooksUp environment id original ∧
      ∀ cell, Heap.Reads before original cell → Heap.Reads after location cell := by
  induction copy generalizing location with
  | nil => cases lookup
  | @shared other shared _ _ heap _ _ tail ih =>
      cases lookup with
      | head => exact ⟨shared, .head, fun _ read => tail.preserves_read read⟩
      | tail different rest =>
          obtain ⟨original, originalLookup, reads⟩ := ih rest
          exact ⟨original, .tail different originalLookup, reads⟩
  | @copied other _ original copied cell _ _ heap middle _ _ read allocate tail ih =>
      cases lookup with
      | head =>
          refine ⟨original, .head, fun other otherRead => ?_⟩
          have same := read.functional otherRead
          subst same
          exact tail.preserves_read allocate.reads_new
      | tail different rest =>
          obtain ⟨found, originalLookup, reads⟩ := ih rest
          refine ⟨found, .tail different originalLookup, fun cell foundRead => ?_⟩
          exact reads cell (allocate.preserves_read foundRead)

/-- Copying depends on the source only through its copy decision. -/
theorem of_copiedBinder {other : Frontend.SourceInference.TypedSource}
    (same : CaptureBinders.copiedBinder? source = CaptureBinders.copiedBinder? other)
    {environment copies : Environment} {before after : Heap}
    (copy : EnvironmentCopies source environment before copies after) :
    EnvironmentCopies other environment before copies after := by
  induction copy with
  | nil heap => exact .nil heap
  | shared uncopied _ ih => exact .shared (same ▸ uncopied) ih
  | copied copiedBinder read allocate _ ih => exact .copied (same ▸ copiedBinder) read allocate ih

/-- Copying depends on the source only through which identifiers it copies. -/
theorem of_copiedIds {other : Frontend.SourceInference.TypedSource}
    (same : ∀ id, (CaptureBinders.copiedBinder? source id).isSome = (CaptureBinders.copiedBinder? other id).isSome)
    {environment copies : Environment} {before after : Heap}
    (copy : EnvironmentCopies source environment before copies after) :
    EnvironmentCopies other environment before copies after := by
  induction copy with
  | nil heap => exact .nil heap
  | @shared id _ _ _ _ _ uncopied _ ih =>
      refine .shared ?_ ih
      have absent := same id
      rw [uncopied] at absent
      cases found : CaptureBinders.copiedBinder? other id with
      | none => rfl
      | some _ => rw [found] at absent; simp at absent
  | @copied id _ _ _ _ _ _ _ _ _ copiedBinder read allocate _ ih =>
      have present := same id
      rw [copiedBinder] at present
      cases found : CaptureBinders.copiedBinder? other id with
      | none => rw [found] at present; simp at present
      | some binder => exact .copied found read allocate ih

/-- Copying is deterministic. -/
theorem functional {environment left right : Environment} {before leftHeap rightHeap : Heap}
    (first : EnvironmentCopies source environment before left leftHeap)
    (second : EnvironmentCopies source environment before right rightHeap) :
    left = right ∧ leftHeap = rightHeap := by
  induction first generalizing right rightHeap with
  | nil => cases second; exact ⟨rfl, rfl⟩
  | shared uncopied _ ih =>
      cases second with
      | shared _ tail =>
          obtain ⟨rfl, rfl⟩ := ih tail
          exact ⟨rfl, rfl⟩
      | copied copiedBinder _ _ _ =>
          rw [uncopied] at copiedBinder
          cases copiedBinder
  | copied copiedBinder read allocate _ ih =>
      cases second with
      | shared uncopied _ =>
          rw [uncopied] at copiedBinder
          cases copiedBinder
      | copied _ otherRead otherAllocate tail =>
          have same := read.functional otherRead
          subst same
          cases allocate
          cases otherAllocate
          obtain ⟨rfl, rfl⟩ := ih tail
          exact ⟨rfl, rfl⟩

end EnvironmentCopies

/-- Allocation followed by first-match lexical extension. -/
inductive Binds (environment : Environment) (heap : Heap)
    (id : Resolved.LocalId) (type : Ty) (value : Option Value) :
    Environment → Heap → Prop where
  | intro {location : Location} {updated : Heap}
      (allocation : Heap.Allocates heap type value location updated) :
      Binds environment heap id type value
        ((id, location) :: environment) updated

namespace Binds

theorem looksUp_self
    {environment before : Environment} {heap updated : Heap}
    {id : Resolved.LocalId} {type : Ty} {value : Option Value}
    (bind : Binds before heap id type value environment updated) :
    ∃ location,
      Environment.LooksUp environment id location := by
  cases bind
  exact ⟨_, .head⟩

theorem reads_bound
    {environment before : Environment} {heap updated : Heap}
    {id : Resolved.LocalId} {type : Ty} {value : Option Value}
    (bind : Binds before heap id type value environment updated) :
    ∃ location,
      Environment.LooksUp environment id location ∧
      Heap.Reads updated location { type := type, value := value } := by
  cases bind with
  | intro allocation =>
      exact ⟨_, .head, allocation.reads_new⟩

theorem preserves_read
    {environment before : Environment} {heap updated : Heap}
    {id : Resolved.LocalId} {type : Ty} {value : Option Value}
    (bind : Binds before heap id type value environment updated)
    {location : Location} {cell : Cell}
    (read : Heap.Reads heap location cell) :
    Heap.Reads updated location cell := by
  cases bind with
  | intro allocation => exact allocation.preserves_read read

/-- Binding leaves the EVM state as it is. -/
theorem evm_eq
    {environment before : Environment} {heap updated : Heap}
    {id : Resolved.LocalId} {type : Ty} {value : Option Value}
    (bind : Binds before heap id type value environment updated) :
    updated.evm = heap.evm := by
  cases bind with
  | intro allocation => exact allocation.evm_eq

end Binds

/-- Allocate a source-ordered vector of initialized binder values.  Each new
binding shadows the environment produced so far, exactly as sequential
parameter and pattern binding does at runtime. -/
inductive BindingsBind : Environment → Heap →
    List (Frontend.SourceInference.TypedBinder × Value) →
      Environment → Heap → Prop where
  | nil {environment heap} :
      BindingsBind environment heap [] environment heap
  | cons
      {environment middleEnvironment finalEnvironment : Environment}
      {before middleHeap finalHeap : Heap}
      {binder : Frontend.SourceInference.TypedBinder} {value : Value}
      {bindings : List (Frontend.SourceInference.TypedBinder × Value)}
      (head : Binds environment before binder.id binder.scheme.body
        (some value) middleEnvironment middleHeap)
      (tail : BindingsBind middleEnvironment middleHeap bindings
        finalEnvironment finalHeap) :
      BindingsBind environment before ((binder, value) :: bindings)
        finalEnvironment finalHeap

namespace BindingsBind

/-- The number of fresh cells is exactly the number of bindings. -/
theorem heap_length
    {environment finalEnvironment : Environment}
    {before after : Heap}
    {bindings : List (Frontend.SourceInference.TypedBinder × Value)}
    (bound : BindingsBind environment before bindings finalEnvironment after) :
    after.cells.length = before.cells.length + bindings.length := by
  induction bound with
  | nil => simp
  | cons head _ induction =>
      cases head with
      | intro allocation =>
          rw [induction, allocation.length_eq_succ]
          simp only [List.length_cons]
          omega

/-- Binding a vector leaves the EVM state as it is. -/
theorem evm_eq
    {environment finalEnvironment : Environment}
    {before after : Heap}
    {bindings : List (Frontend.SourceInference.TypedBinder × Value)}
    (bound : BindingsBind environment before bindings finalEnvironment after) :
    after.evm = before.evm := by
  induction bound with
  | nil => rfl
  | cons head _ induction => exact induction.trans head.evm_eq

end BindingsBind

end Solcore.SourceSemantics.Dynamic
