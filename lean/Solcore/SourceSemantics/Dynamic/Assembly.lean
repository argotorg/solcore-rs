import Solcore.SourceSemantics.Dynamic.Heap
import Solcore.Evm.Yul.Fuel

/-!
# Assembly statements

How an assembly statement's Yul block meets the source heap. The statement lists the source
locals its block may name; the block's `Var.source i` is the `i`-th of them. Main declarations:
`Dynamic.AssemblyExecutes` (the block runs to its end) and `Dynamic.AssemblyHalts` (the block
ends the call frame). Main theorems: `Dynamic.AssemblyExecutes.functional`,
`Dynamic.AssemblyHalts.functional`, `Dynamic.AssemblyExecutes.not_halts`.

A run is `Solcore.Evm.Yul.Block.run` at some fuel. The rules ask for a fuel at which the run
finishes, so a block that the Yul evaluator refuses, or that finishes at no fuel, has no
derivation. `Block.run_mono` makes the result the same at every larger fuel, which is all the
three theorems above use about the evaluator.
-/

set_option autoImplicit false

namespace Solcore.SourceSemantics.Dynamic

open Solcore.Evm (Halt)
open Solcore.Evm.Yul (Block Source Outcome)

/-- The cells of an assembly statement's listed locals, in the list's order. -/
inductive AssemblyLocals (environment : Environment) :
    List Resolved.LocalId → List Location → Prop where
  | nil : AssemblyLocals environment [] []
  | cons {id : Resolved.LocalId} {location : Location}
      {ids : List Resolved.LocalId} {locations : List Location}
      (lookup : Environment.LooksUp environment id location)
      (rest : AssemblyLocals environment ids locations) :
      AssemblyLocals environment (id :: ids) (location :: locations)

/-- The word an assembly block sees in one cell: the word the cell holds, or none while the
cell is uninitialized. A cell that holds any other value gives nothing. -/
inductive AssemblyCellWord : Cell → Option Core.Word → Prop where
  | uninitialized {cell : Cell} (empty : cell.value = none) : AssemblyCellWord cell none
  | word {cell : Cell} {word : Core.Word} (holds : cell.value = some (.word word)) :
      AssemblyCellWord cell (some word)

/-- The words of the listed cells, in order. -/
inductive AssemblyReads (heap : Heap) : List Location → List (Option Core.Word) → Prop where
  | nil : AssemblyReads heap [] []
  | cons {location : Location} {cell : Cell} {word : Option Core.Word}
      {locations : List Location} {words : List (Option Core.Word)}
      (read : Heap.Reads heap location cell)
      (seen : AssemblyCellWord cell word)
      (rest : AssemblyReads heap locations words) :
      AssemblyReads heap (location :: locations) (word :: words)

/-- The source words a block starts from: binder `i` has the `i`-th listed cell's word. A
binder past the list has none. -/
def assemblySource (words : List (Option Core.Word)) : Source :=
  fun binder => words[binder]?.join

/-- Store the words a finished block leaves. From `binder` on, each listed cell takes the
block's word for its binder. A binder the block leaves without a word, which is a cell that
was uninitialized and that the block did not write, keeps its cell. Every other listed cell is
written, also when its word did not change. -/
inductive AssemblyStores (source : Source) : Nat → Heap → List Location → Heap → Prop where
  | nil {binder : Nat} {heap : Heap} : AssemblyStores source binder heap [] heap
  | write {binder : Nat} {heap middle after : Heap} {location : Location}
      {locations : List Location} {word : Core.Word}
      (present : source binder = some word)
      (write : Heap.Writes heap location (some (.word word)) middle)
      (rest : AssemblyStores source (binder + 1) middle locations after) :
      AssemblyStores source binder heap (location :: locations) after
  | keep {binder : Nat} {heap after : Heap} {location : Location}
      {locations : List Location}
      (absent : source binder = none)
      (rest : AssemblyStores source (binder + 1) heap locations after) :
      AssemblyStores source binder heap (location :: locations) after

/-- An assembly block runs to its end from `before`: the block starts from the words of the
listed locals' cells and the heap's EVM state, and `after` has the state the run leaves and the
words it leaves in the listed cells. No other cell changes. -/
inductive AssemblyExecutes (environment : Environment) (before : Heap)
    (locals : List Resolved.LocalId) (block : Block) : Heap → Prop where
  | intro {locations : List Location} {words : List (Option Core.Word)} {fuel : Nat}
      {source : Source} {state : Solcore.Evm.State} {after : Heap}
      (resolved : AssemblyLocals environment locals locations)
      (reads : AssemblyReads before locations words)
      (run : block.run fuel (assemblySource words) before.evm = .done source state)
      (stores : AssemblyStores source 0 { before with evm := state } locations after) :
      AssemblyExecutes environment before locals block after

/-- An assembly block ends the call frame from `before` by `stop`, `return`, `revert`,
`invalid` or `selfdestruct`. The heap contains the EVM state at that point, including the
block's writes, and the cells as they were when the statement began. -/
inductive AssemblyHalts (environment : Environment) (before : Heap)
    (locals : List Resolved.LocalId) (block : Block) : Halt → Heap → Prop where
  | intro {locations : List Location} {words : List (Option Core.Word)} {fuel : Nat}
      {reason : Halt} {state : Solcore.Evm.State}
      (resolved : AssemblyLocals environment locals locations)
      (reads : AssemblyReads before locations words)
      (run : block.run fuel (assemblySource words) before.evm = .halt reason state) :
      AssemblyHalts environment before locals block reason { before with evm := state }

namespace AssemblyLocals

theorem functional {environment : Environment} {ids : List Resolved.LocalId}
    {left right : List Location}
    (leftLocals : AssemblyLocals environment ids left)
    (rightLocals : AssemblyLocals environment ids right) : left = right := by
  induction leftLocals generalizing right with
  | nil => cases rightLocals; rfl
  | cons lookup _ ih =>
      cases rightLocals with
      | cons otherLookup otherRest =>
          rw [lookup.functional otherLookup, ih otherRest]

theorem length_eq {environment : Environment} {ids : List Resolved.LocalId}
    {locations : List Location} (resolved : AssemblyLocals environment ids locations) :
    locations.length = ids.length := by
  induction resolved with
  | nil => rfl
  | cons _ _ ih => simp [ih]

end AssemblyLocals

theorem AssemblyCellWord.functional {cell : Cell} {left right : Option Core.Word}
    (leftWord : AssemblyCellWord cell left) (rightWord : AssemblyCellWord cell right) :
    left = right := by
  cases leftWord with
  | uninitialized empty =>
      cases rightWord with
      | uninitialized => rfl
      | word holds => rw [empty] at holds; cases holds
  | word holds =>
      cases rightWord with
      | uninitialized empty => rw [empty] at holds; cases holds
      | word otherHolds => rw [holds] at otherHolds; cases otherHolds; rfl

namespace AssemblyReads

theorem functional {heap : Heap} {locations : List Location}
    {left right : List (Option Core.Word)}
    (leftReads : AssemblyReads heap locations left)
    (rightReads : AssemblyReads heap locations right) : left = right := by
  induction leftReads generalizing right with
  | nil => cases rightReads; rfl
  | cons read seen _ ih =>
      cases rightReads with
      | cons otherRead otherSeen otherRest =>
          have same := read.functional otherRead
          subst same
          rw [seen.functional otherSeen, ih otherRest]

/-- Changing only the EVM state changes no word an assembly block reads. -/
theorem with_evm {heap : Heap} {state : Solcore.Evm.State} {locations : List Location}
    {words : List (Option Core.Word)} (reads : AssemblyReads heap locations words) :
    AssemblyReads { heap with evm := state } locations words := by
  induction reads with
  | nil => exact .nil
  | cons read seen _ ih => exact .cons (Heap.reads_with_evm.mpr read) seen ih

end AssemblyReads

namespace AssemblyStores

theorem functional {source : Source} {binder : Nat} {heap left right : Heap}
    {locations : List Location}
    (leftStores : AssemblyStores source binder heap locations left)
    (rightStores : AssemblyStores source binder heap locations right) : left = right := by
  induction leftStores generalizing right with
  | nil => cases rightStores; rfl
  | write present write _ ih =>
      cases rightStores with
      | write otherPresent otherWrite otherRest =>
          rw [present] at otherPresent
          cases otherPresent
          have same := write.functional otherWrite
          subst same
          exact ih otherRest
      | keep absent _ => rw [present] at absent; cases absent
  | keep absent _ ih =>
      cases rightStores with
      | write present _ _ => rw [absent] at present; cases present
      | keep _ otherRest => exact ih otherRest

/-- Storing the words leaves the EVM state as it is. -/
theorem evm_eq {source : Source} {binder : Nat} {heap after : Heap}
    {locations : List Location}
    (stores : AssemblyStores source binder heap locations after) : after.evm = heap.evm := by
  induction stores with
  | nil => rfl
  | write _ write _ ih => exact ih.trans write.evm_eq
  | keep _ _ ih => exact ih

theorem length_eq {source : Source} {binder : Nat} {heap after : Heap}
    {locations : List Location}
    (stores : AssemblyStores source binder heap locations after) :
    after.cells.length = heap.cells.length := by
  induction stores with
  | nil => rfl
  | write _ write _ ih => exact ih.trans write.length_eq
  | keep _ _ ih => exact ih

/-- Storing the words keeps every cell's type and generalized closure. -/
theorem metadata_extends {source : Source} {binder : Nat} {heap after : Heap}
    {locations : List Location}
    (stores : AssemblyStores source binder heap locations after) :
    HeapMetadataExtend heap after := by
  induction stores with
  | nil => exact .refl _
  | write _ write _ ih => exact (HeapMetadataExtend.of_write write).trans ih
  | keep _ _ ih => exact ih

end AssemblyStores

/-- Two finished runs of one block from one start agree: `Block.run_mono` carries both to the
larger fuel. -/
theorem assembly_done_functional {block : Block} {start : Source}
    {state leftState rightState : Solcore.Evm.State} {left right : Source} {m n : Nat}
    (leftRun : block.run m start state = .done left leftState)
    (rightRun : block.run n start state = .done right rightState) :
    left = right ∧ leftState = rightState := by
  have atLeft := Block.run_mono leftRun (by intro same; cases same) (Nat.le_max_left m n)
  have atRight := Block.run_mono rightRun (by intro same; cases same) (Nat.le_max_right m n)
  rw [atLeft] at atRight
  cases atRight
  exact ⟨rfl, rfl⟩

/-- A run that finishes and a run that ends the frame are not runs of one block from one
start. -/
theorem assembly_done_not_halt {block : Block} {start : Source}
    {state doneState haltState : Solcore.Evm.State} {source : Source} {reason : Halt} {m n : Nat}
    (doneRun : block.run m start state = .done source doneState)
    (haltRun : block.run n start state = .halt reason haltState) : False := by
  have atLeft := Block.run_mono doneRun (by intro same; cases same) (Nat.le_max_left m n)
  have atRight := Block.run_mono haltRun (by intro same; cases same) (Nat.le_max_right m n)
  rw [atLeft] at atRight
  cases atRight

/-- Two frame-ending runs of one block from one start agree. -/
theorem assembly_halt_functional {block : Block} {start : Source}
    {state leftState rightState : Solcore.Evm.State} {left right : Halt} {m n : Nat}
    (leftRun : block.run m start state = .halt left leftState)
    (rightRun : block.run n start state = .halt right rightState) :
    left = right ∧ leftState = rightState := by
  have atLeft := Block.run_mono leftRun (by intro same; cases same) (Nat.le_max_left m n)
  have atRight := Block.run_mono rightRun (by intro same; cases same) (Nat.le_max_right m n)
  rw [atLeft] at atRight
  cases atRight
  exact ⟨rfl, rfl⟩

namespace AssemblyExecutes

/-- An assembly statement that runs to its end has one result heap. -/
theorem functional {environment : Environment} {before left right : Heap}
    {locals : List Resolved.LocalId} {block : Block}
    (leftRun : AssemblyExecutes environment before locals block left)
    (rightRun : AssemblyExecutes environment before locals block right) : left = right := by
  cases leftRun with
  | intro resolved reads run stores =>
      cases rightRun with
      | intro otherResolved otherReads otherRun otherStores =>
          have sameLocations := resolved.functional otherResolved
          subst sameLocations
          have sameWords := reads.functional otherReads
          subst sameWords
          obtain ⟨sameSource, sameState⟩ := assembly_done_functional run otherRun
          subst sameSource
          subst sameState
          exact stores.functional otherStores

/-- An assembly statement does not both run to its end and end the frame. -/
theorem not_halts {environment : Environment} {before after halted : Heap}
    {locals : List Resolved.LocalId} {block : Block} {reason : Halt}
    (executes : AssemblyExecutes environment before locals block after)
    (halts : AssemblyHalts environment before locals block reason halted) : False := by
  cases executes with
  | intro resolved reads run _ =>
      cases halts with
      | intro otherResolved otherReads otherRun =>
          have sameLocations := resolved.functional otherResolved
          subst sameLocations
          have sameWords := reads.functional otherReads
          subst sameWords
          exact assembly_done_not_halt run otherRun

/-- The result heap has as many cells as the heap the statement began in. -/
theorem length_eq {environment : Environment} {before after : Heap}
    {locals : List Resolved.LocalId} {block : Block}
    (executes : AssemblyExecutes environment before locals block after) :
    after.cells.length = before.cells.length := by
  cases executes with
  | intro _ _ _ stores => exact stores.length_eq

/-- The result heap keeps every cell's type and generalized closure. -/
theorem metadata_extends {environment : Environment} {before after : Heap}
    {locals : List Resolved.LocalId} {block : Block}
    (executes : AssemblyExecutes environment before locals block after) :
    HeapMetadataExtend before after := by
  cases executes with
  | intro _ _ _ stores => exact (HeapMetadataExtend.with_evm before _).trans stores.metadata_extends

end AssemblyExecutes

namespace AssemblyHalts

/-- An assembly statement that ends the frame has one reason and one heap. -/
theorem functional {environment : Environment} {before left right : Heap}
    {locals : List Resolved.LocalId} {block : Block} {leftReason rightReason : Halt}
    (leftRun : AssemblyHalts environment before locals block leftReason left)
    (rightRun : AssemblyHalts environment before locals block rightReason right) :
    leftReason = rightReason ∧ left = right := by
  cases leftRun with
  | intro resolved reads run =>
      cases rightRun with
      | intro otherResolved otherReads otherRun =>
          have sameLocations := resolved.functional otherResolved
          subst sameLocations
          have sameWords := reads.functional otherReads
          subst sameWords
          obtain ⟨sameReason, sameState⟩ := assembly_halt_functional run otherRun
          subst sameReason
          subst sameState
          exact ⟨rfl, rfl⟩

/-- The heap a frame-ending block leaves has the cells the statement began with. -/
theorem cells_eq {environment : Environment} {before after : Heap}
    {locals : List Resolved.LocalId} {block : Block} {reason : Halt}
    (halts : AssemblyHalts environment before locals block reason after) :
    after.cells = before.cells := by
  cases halts
  rfl

end AssemblyHalts

end Solcore.SourceSemantics.Dynamic
