import Solcore.Prove.Determinism.Terminal.Observation

/-! One call to a contract and any number of calls, as relations between the contract's storage
before and after. A storage is the word in each slot, `Word → Word`, as in `Evm.State`. -/

namespace Solcore.Prove.StdLaws.Entry
open SourceSemantics Dynamic Eval
open Core (Word)

/-- The storage a call leaves, from the storage before it and what its caller observes: the final
state's after RETURN or STOP, the storage before it after a revert. -/
def storageAfter (before : Word → Word) : TerminalObservation → Word → Word
  | .output _ final => final.storage
  | .stop final => final.storage
  | .revert _ => before

theorem storageAfter_output (before : Word → Word) (bytes : Evm.Bytes) (final : Evm.State) :
    storageAfter before (.output bytes final) = final.storage := rfl

theorem storageAfter_stop (before : Word → Word) (final : Evm.State) :
    storageAfter before (.stop final) = final.storage := rfl

theorem storageAfter_revert (before : Word → Word) (bytes : Evm.Bytes) :
    storageAfter before (.revert bytes) = before := rfl

/-- The call that enters the runtime `body` of `p` in the state `s` can leave the contract's
storage as `after`. A run that ends at RETURN, STOP or a revert leaves `storageAfter`. A run that
ends in any other way, or a return of the runtime function itself, puts no condition on `after`:
a theorem about every call has to show that no run ends so, which an `EntryTerminal` at `s`
does (`CallLeaves.storage_eq`). -/
inductive CallLeaves (p : Program) (body : BodyInstance) (s : Evm.State) : (Word → Word) → Prop
  | ends {reason : SemanticFault} {k : Heap} (run : BodyFaults p body [] ⟨[], s⟩ [] reason k)
      {obs : TerminalObservation} (seen : obs.observes reason k) :
      CallLeaves p body s (storageAfter s.storage obs)
  | other {reason : SemanticFault} {k : Heap} (run : BodyFaults p body [] ⟨[], s⟩ [] reason k)
      (unseen : ∀ obs : TerminalObservation, ¬ obs.observes reason k) (after : Word → Word) :
      CallLeaves p body s after
  | returned {value : Value} {k : Heap} (run : BodyInvokes p body [] ⟨[], s⟩ [] value k)
      (after : Word → Word) : CallLeaves p body s after

variable {p : Program} {body : BodyInstance}

/-- With an entry theorem at `s`, the call from `s` leaves the storage its observation gives. -/
theorem CallLeaves.storage_eq {s : Evm.State} {after : Word → Word} {obs : TerminalObservation}
    (call : CallLeaves p body s after) (entry : EntryTerminal p body [] [] s obs) :
    after = storageAfter s.storage obs := by
  cases call with
  | ends run seen => rw [TerminalObservation.unique seen (entry.every_terminal _ _ run)]
  | other run unseen => exact absurd (entry.every_terminal _ _ run) (unseen _)
  | returned run => exact absurd run (entry.no_source_return _ _)

/-- The call an entry theorem describes is a call from `s`. -/
theorem CallLeaves.of_entry {s : Evm.State} {obs : TerminalObservation}
    (entry : EntryTerminal p body [] [] s obs) : CallLeaves p body s (storageAfter s.storage obs) := by
  obtain ⟨_, _, run, seen⟩ := entry.exists_run
  exact .ends run seen

/-- One call to the contract takes its storage from `before` to `after`: a call from some state
with that storage, whatever its sender, value, calldata of fewer than `2^256` bytes, block,
balances, transient storage, memory and the answers of the calls it makes. -/
def OneCall (p : Program) (body : BodyInstance) (before after : Word → Word) : Prop :=
  ∃ s : Evm.State, s.storage = before ∧ s.call.calldata.length < Core.wordModulus ∧
    CallLeaves p body s after

theorem OneCall.of_entry {s : Evm.State} {obs : TerminalObservation}
    (fits : s.call.calldata.length < Core.wordModulus) (entry : EntryTerminal p body [] [] s obs) :
    OneCall p body s.storage (storageAfter s.storage obs) :=
  ⟨s, rfl, fits, .of_entry entry⟩

/-- A relation that every call's entry theorem gives between the storage before and after holds
of one call. -/
theorem OneCall.rel {R : (Word → Word) → (Word → Word) → Prop} {before after : Word → Word}
    (call : OneCall p body before after)
    (every : ∀ s : Evm.State, s.storage = before → s.call.calldata.length < Core.wordModulus →
      ∃ obs, EntryTerminal p body [] [] s obs ∧ R before (storageAfter before obs)) :
    R before after := by
  obtain ⟨s, same, fits, leaves⟩ := call
  obtain ⟨obs, entry, holds⟩ := every s same fits
  rw [leaves.storage_eq entry, same]
  exact holds

/-- Any number of calls, one after the other: each starts from the storage the one before left. -/
inductive Calls (p : Program) (body : BodyInstance) (start : Word → Word) : (Word → Word) → Prop
  | none : Calls p body start start
  | more {mid after : Word → Word} (earlier : Calls p body start mid) (call : OneCall p body mid after) :
      Calls p body start after

theorem Calls.one {before after : Word → Word} (call : OneCall p body before after) :
    Calls p body before after :=
  .more .none call

theorem Calls.trans {start mid now : Word → Word} (first : Calls p body start mid)
    (second : Calls p body mid now) : Calls p body start now := by
  induction second with
  | none => exact first
  | more _ call ih => exact .more ih call

/-- A property of the storage that every one call keeps holds after any number of calls. -/
theorem Calls.invariant {I : (Word → Word) → Prop} {start now : Word → Word}
    (calls : Calls p body start now) (init : I start)
    (step : ∀ before after, I before → OneCall p body before after → I after) : I now := by
  induction calls with
  | none => exact init
  | more _ call ih => exact step _ _ ih call

/-- A property of the storage holds after any number of calls when, from every state whose storage
has it, the call ends with an observation that leaves a storage with it. -/
theorem Calls.preserved {I : (Word → Word) → Prop} {start now : Word → Word}
    (calls : Calls p body start now) (init : I start)
    (every : ∀ s : Evm.State, I s.storage → s.call.calldata.length < Core.wordModulus →
      ∃ obs, EntryTerminal p body [] [] s obs ∧ I (storageAfter s.storage obs)) : I now := by
  refine calls.invariant init fun before after holds call => ?_
  refine call.rel (R := fun _ after => I after) fun s same fits => ?_
  subst same
  exact every s holds fits

end Solcore.Prove.StdLaws.Entry
