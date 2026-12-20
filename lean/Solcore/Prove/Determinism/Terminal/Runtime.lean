import Solcore.Prove.Determinism.Terminal.Observation

/-! How a contract's runtime entry ends its frame. The runtime entry is the body that is the
frame's code: when it faults, the frame ends with that fault; when it returns, the code runs off
its end, which ends the frame with STOP and drops the returned value. This holds only for that
body. A method's or a function's return goes back to its caller, which is why `EntryTerminal`
excludes a return instead.

Nothing here ties `runtime` to a contract: the statements say how a frame whose code is that
body ends. That the body is a contract's effective runtime entry is a separate premise of their
use (any body that returns satisfies `RuntimeStops`, also a helper whose caller then reverts).

The heap of `RuntimeEnds` is the frame's at its end, before the EVM rolls anything back. After a
REVERT the caller sees the revert data and its own state from before the call, none of the
frame's writes; that is all `RuntimeRevertsExact` states (`TerminalObservation.revert`). After a
RETURN or a STOP the frame's state is kept, and `RuntimeOutputs` and `RuntimeStops` state it. -/
namespace Solcore.Prove
open SourceSemantics SourceSemantics.Dynamic

/-- How a frame whose code is `runtime` ends: the reason and the heap at the frame's end, before
any rollback (on a revert the caller observes the reason's data only). A runtime entry takes no
argument and no evidence. -/
inductive RuntimeEnds (p : Program) (runtime : BodyInstance) (initial : Evm.State) :
    SemanticFault → Heap → Prop where
  | faults {reason k} (run : BodyFaults p runtime [] ⟨[], initial⟩ [] reason k) :
      RuntimeEnds p runtime initial reason k
  | returns {v k} (run : BodyInvokes p runtime [] ⟨[], initial⟩ [] v k) :
      RuntimeEnds p runtime initial (.halted .stop) k

/-- Every way the runtime entry ends shares the reason and the entire heap at the frame's end
(`agrees`), and one of them shows `want`, which is what a caller observes. -/
structure RuntimeTerminal (p : Program) (runtime : BodyInstance) (initial : Evm.State)
    (want : TerminalObservation) : Prop where
  exists_run : ∃ reason k, RuntimeEnds p runtime initial reason k ∧ want.observes reason k
  agrees : ∀ {r k r' k'}, RuntimeEnds p runtime initial r k →
    RuntimeEnds p runtime initial r' k' → r = r' ∧ k = k'

theorem RuntimeTerminal.every_terminal {p runtime initial want}
    (entry : RuntimeTerminal p runtime initial want) (r k)
    (run : RuntimeEnds p runtime initial r k) : want.observes r k := by
  obtain ⟨_, _, other, obs⟩ := entry.exists_run
  obtain ⟨rfl, rfl⟩ := entry.agrees run other
  exact obs

theorem RuntimeTerminal.unique {p runtime initial a b}
    (first : RuntimeTerminal p runtime initial a) (second : RuntimeTerminal p runtime initial b) :
    a = b := by
  obtain ⟨r, k, run, obs⟩ := first.exists_run
  exact TerminalObservation.unique obs (second.every_terminal r k run)

abbrev RuntimeOutputs (p : Program) (runtime : BodyInstance) (initial : Evm.State)
    (bytes : Evm.Bytes) (final : Evm.State) :=
  RuntimeTerminal p runtime initial (.output bytes final)

abbrev RuntimeRevertsExact (p : Program) (runtime : BodyInstance) (initial : Evm.State)
    (bytes : Evm.Bytes) :=
  RuntimeTerminal p runtime initial (.revert bytes)

abbrev RuntimeStops (p : Program) (runtime : BodyInstance) (initial final : Evm.State) :=
  RuntimeTerminal p runtime initial (.stop final)

/-- An entry statement of the runtime body, which excludes a return, is a runtime statement. -/
theorem EntryTerminal.runtime {p runtime initial want}
    (entry : EntryTerminal p runtime [] [] initial want) : RuntimeTerminal p runtime initial want := by
  have faults : ∀ {r k}, RuntimeEnds p runtime initial r k →
      BodyFaults p runtime [] ⟨[], initial⟩ [] r k := by
    intro r k ends
    cases ends with
    | faults run => exact run
    | returns run => exact absurd run (entry.no_source_return _ _)
  obtain ⟨r, k, run, obs⟩ := entry.exists_run
  exact ⟨⟨r, k, .faults run, obs⟩, fun first second => entry.agrees (faults first) (faults second)⟩

end Solcore.Prove
