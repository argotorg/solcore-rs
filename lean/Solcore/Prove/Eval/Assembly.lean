import Solcore.Prove.Eval.Monad
import Solcore.Prove.Eval.Primitive

/-! Execution of source assembly and the fuel witness behind a terminating search. -/

set_option autoImplicit false

namespace Solcore.Prove.Eval

open Solcore.SourceSemantics.Dynamic
open Solcore.Evm (Halt)
open Solcore.Evm.Yul (Block Source Outcome)

/-- The list order supplies the indices of the Yul source binders. -/
def assemblyLocals? (environment : Environment) (ids : List Resolved.LocalId) :
    Option (List Location) :=
  ids.mapM (lookupLocal? environment)

def assemblyCellWord? (cell : Cell) : Option (Option Core.Word) :=
  match cell.value with
  | none => some none
  | some (.word w) => some (some w)
  | _ => none

def assemblyReads? (heap : Heap) (locations : List Location) :
    Option (List (Option Core.Word)) :=
  locations.mapM fun location => (readCell? heap location).bind assemblyCellWord?

/-- A later occurrence of the same location sees the preceding write during write-back. -/
def assemblyStores? (source : Source) (binder : Nat) (heap : Heap) :
    List Location → Option Heap
  | [] => some heap
  | location :: rest => do
      let next ← match source binder with
        | none => some heap
        | some w => writeValue? heap location (some (.word w))
      assemblyStores? source (binder + 1) next rest

theorem assemblyLocals?_sound {environment : Environment} {ids : List Resolved.LocalId}
    {locations : List Location} (found : assemblyLocals? environment ids = some locations) :
    AssemblyLocals environment ids locations := by
  induction ids generalizing locations with
  | nil => cases found; exact .nil
  | cons id ids ih =>
    simp only [assemblyLocals?, List.mapM_cons, Option.bind_eq_bind,
      Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at found
    obtain ⟨location, lookup, tail, rest, rfl⟩ := found
    exact .cons (lookupLocal?_sound lookup) (ih rest)

theorem assemblyCellWord?_sound {cell : Cell} {word : Option Core.Word}
    (found : assemblyCellWord? cell = some word) : AssemblyCellWord cell word := by
  unfold assemblyCellWord? at found
  split at found
  · cases found; exact .uninitialized (by assumption)
  · cases found; exact .word (by assumption)
  · cases found

theorem assemblyReads?_sound {heap : Heap} {locations : List Location}
    {words : List (Option Core.Word)} (found : assemblyReads? heap locations = some words) :
    AssemblyReads heap locations words := by
  induction locations generalizing words with
  | nil => cases found; exact .nil
  | cons loc locs ih =>
    simp only [assemblyReads?, List.mapM_cons, Option.bind_eq_bind,
      Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at found
    obtain ⟨word, ⟨cell, read, seen⟩, tail, rest, rfl⟩ := found
    exact .cons (readCell?_sound read) (assemblyCellWord?_sound seen) (ih rest)

theorem assemblyStores?_sound {source : Source} {binder : Nat} {heap after : Heap}
    {locations : List Location} (stored : assemblyStores? source binder heap locations = some after) :
    AssemblyStores source binder heap locations after := by
  induction locations generalizing binder heap with
  | nil => cases stored; exact .nil
  | cons location rest ih =>
    rw [assemblyStores?] at stored
    cases present : source binder with
    | none =>
      rw [present] at stored
      exact .keep present (ih stored)
    | some word =>
      rw [present] at stored
      obtain ⟨middle, write, tail⟩ := Option.bind_eq_some_iff.mp stored
      exact .write present (writeValue?_sound write) (ih tail)

/-- Reads put every listed location in bounds. Every preceding write keeps the length,
including a write to an alias of the next location. -/
theorem assemblyStores?_total {before : Heap} {locations : List Location}
    {words : List (Option Core.Word)} (reads : AssemblyReads before locations words)
    (source : Source) (binder : Nat) (heap : Heap) (size : heap.cells.length = before.cells.length) :
    (assemblyStores? source binder heap locations).isSome := by
  induction reads generalizing binder heap with
  | nil => rfl
  | @cons location _ _ _ _ read _ _ ih =>
    rw [assemblyStores?]
    cases present : source binder with
    | none => exact ih (binder + 1) heap size
    | some w =>
      dsimp only
      cases wrote : writeValue? heap location (some (.word w)) with
      | none =>
        have bound : location.index < heap.cells.length := size ▸ read.location_valid
        simp [writeValue?, List.getElem?_eq_getElem bound] at wrote
      | some middle =>
        exact ih (binder + 1) middle ((writeValue?_sound wrote).length_eq.trans size)

/-- The computed heap after a completed block, for the locations successfully read at entry. -/
def assemblyAfter {before : Heap} {locations : List Location} {words : List (Option Core.Word)}
    (reads : assemblyReads? before locations = some words) (source : Source) (state : Evm.State) :
    Heap :=
  (assemblyStores? source 0 { before with evm := state } locations).get
    (assemblyStores?_total (assemblyReads?_sound reads) source 0 _ rfl)

theorem assemblyAfter_eq {before locations words source state after}
    (reads : assemblyReads? before locations = some words)
    (stored : assemblyStores? source 0 { before with evm := state } locations = some after) :
    assemblyAfter reads source state = after := by simp [assemblyAfter, stored]

/-- Search until the first answer other than fuel exhaustion. The proof in the result
records a witness for the source rules and is erased during execution. -/
private def searchAssembly (block : Block) (start : Source) (state : Evm.State) (fuel : Nat) :
    Option { r : Outcome // ∃ n, block.run n start state = r } :=
  let r := block.run fuel start state
  if r matches .outOfFuel then searchAssembly block start state (fuel + 1)
  else some ⟨r, fuel, rfl⟩
partial_fixpoint

private theorem searchAssembly_of_run {block : Block} {start : Source} {state : Evm.State}
    {fuel : Nat} {r : Outcome} (run : block.run fuel start state = r)
    (finished : r ≠ .outOfFuel) (n : Nat) (le : n ≤ fuel) :
    searchAssembly block start state n = some ⟨r, fuel, run⟩ := by
  rw [searchAssembly.eq_1]
  dsimp only
  split
  · next short =>
    have empty : block.run n start state = .outOfFuel := by
      cases eq : block.run n start state <;> simp_all
    have lt : n < fuel := Nat.lt_of_le_of_ne le (by rintro rfl; exact finished (run.symm.trans empty))
    exact searchAssembly_of_run run finished (n + 1) lt
  · next enough =>
    have complete : block.run n start state ≠ .outOfFuel := by
      intro empty
      simp [empty] at enough
    have same := (block.run_mono rfl complete le).symm.trans run
    exact congrArg some (Subtype.ext same)
termination_by fuel - n
decreasing_by omega

private def finishAssembly {before locations words}
    (reads : assemblyReads? before locations = some words) : Outcome → Option (Except Stop Unit × Heap)
  | .done source state => some (.ok (), assemblyAfter reads source state)
  | .halt reason state => some (.error (.fault (.halted reason)), { before with evm := state })
  | .refused why => (refuse (.failed s!"Yul: {repr why}")).outcome before
  | .outOfFuel => none

/-- Run the block on the heap's words, installing the EVM state in both terminal cases.
A Yul refusal has no corresponding fault rule. -/
def evalAssembly (environment : Environment) (locals : List Resolved.LocalId) (block : Block) :
    EvalM Unit := fun heap =>
  match assemblyLocals? environment locals with
  | none => (refuse (.failed "assembly local binding")).outcome heap
  | some locations =>
    match reads : assemblyReads? heap locations with
    | none => (refuse (.failed "assembly cell word")).outcome heap
    | some words => do
      let reached ← searchAssembly block (assemblySource words) heap.evm 0
      finishAssembly reads reached.val

private theorem evalAssembly_spec {environment : Environment} {locals : List Resolved.LocalId}
    {block : Block} {before after : Heap} {result : Except Stop Unit}
    (ran : (evalAssembly environment locals block).outcome before = some (result, after)) :
    match result with
    | .ok _ => AssemblyExecutes environment before locals block after
    | .error (.fault reason) => ∃ halt, reason = .halted halt ∧
        AssemblyHalts environment before locals block halt after
    | .error (.refused _) => True := by
  simp only [EvalM.outcome, evalAssembly, ExceptT.run, StateT.run] at ran
  split at ran
  · cases ran; trivial
  · next locations resolved =>
    split at ran
    · cases ran; trivial
    · next words reads =>
      obtain ⟨⟨out, fuel, run⟩, _, finish⟩ := Option.bind_eq_some_iff.mp ran
      cases out with
      | done source state =>
        cases finish
        exact .intro (assemblyLocals?_sound resolved) (assemblyReads?_sound reads) run
          (assemblyStores?_sound (Option.some_get _).symm)
      | halt halt state =>
        cases finish
        exact ⟨halt, rfl, .intro (assemblyLocals?_sound resolved) (assemblyReads?_sound reads) run⟩
      | refused => cases finish; trivial
      | outOfFuel => cases finish

theorem evalAssembly_executes {env locals block before after} {value : Unit}
    (ran : (evalAssembly env locals block).Returns before value after) :
    AssemblyExecutes env before locals block after :=
  evalAssembly_spec (result := .ok value) ran

theorem evalAssembly_halts {env locals block before after reason}
    (ran : (evalAssembly env locals block).Faults before reason after) :
    ∃ halt, reason = .halted halt ∧ AssemblyHalts env before locals block halt after :=
  evalAssembly_spec (result := .error (.fault reason)) ran

private theorem evalAssembly_of_run {env locals block before locations words fuel r}
    (resolved : assemblyLocals? env locals = some locations)
    (reads : assemblyReads? before locations = some words)
    (run : block.run fuel (assemblySource words) before.evm = r) (finished : r ≠ .outOfFuel) :
    (evalAssembly env locals block).outcome before = finishAssembly reads r := by
  simp only [EvalM.outcome, evalAssembly, ExceptT.run, StateT.run, resolved]
  split
  · next absent => simp [reads] at absent
  · next seen found =>
    have same := Option.some.inj (found.symm.trans reads)
    subst seen
    rw [searchAssembly_of_run run finished 0 (Nat.zero_le _)]
    rfl

theorem evalAssembly_done {env locals block before locations words fuel source state}
    (resolved : assemblyLocals? env locals = some locations)
    (reads : assemblyReads? before locations = some words)
    (run : block.run fuel (assemblySource words) before.evm = Outcome.done source state) :
    (evalAssembly env locals block).outcome before = some (.ok (), assemblyAfter reads source state) :=
  evalAssembly_of_run resolved reads run (by intro h; cases h)

theorem evalAssembly_halt {env locals block before locations words fuel halt state}
    (resolved : assemblyLocals? env locals = some locations)
    (reads : assemblyReads? before locations = some words)
    (run : block.run fuel (assemblySource words) before.evm = Outcome.halt halt state) :
    (evalAssembly env locals block).outcome before =
      some (.error (.fault (.halted halt)), { before with evm := state }) :=
  evalAssembly_of_run resolved reads run (by intro h; cases h)

end Solcore.Prove.Eval
