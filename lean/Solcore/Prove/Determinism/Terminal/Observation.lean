import Solcore.Prove.Determinism.Evaluator

namespace Solcore.Prove
open SourceSemantics SourceSemantics.Dynamic Eval

/-- What a caller can observe when a frame ends at RETURN, REVERT or STOP: the output and the
frame's final state, the revert data alone (the EVM discards the frame's state changes), or the
final state. -/
inductive TerminalObservation where
  | output (bytes : Evm.Bytes) (final : Evm.State)
  | revert (bytes : Evm.Bytes)
  | stop (final : Evm.State)

def TerminalObservation.observes (want : TerminalObservation) (reason : SemanticFault)
    (after : Heap) : Prop :=
  match want with
  | .output bytes final => reason = .halted (.output bytes) ∧ after.evm = final
  | .revert bytes => revertData? reason = some bytes
  | .stop final => reason = .halted .stop ∧ after.evm = final

theorem TerminalObservation.unique {a b : TerminalObservation} (first : a.observes reason k)
    (second : b.observes reason k) : a = b := by
  cases a <;> cases b <;> simp only [observes] at first second
  all_goals first
    | obtain ⟨rfl, rfl⟩ := first
      first | obtain ⟨h, rfl⟩ := second; cases h <;> rfl | cases second
    | obtain ⟨rfl, rfl⟩ := second; cases first
    | cases Option.some.inj (first.symm.trans second); rfl

/-- The evaluator witnesses this terminal observation at the external entry heap. -/
def TerminalWitness (p : Program) (body : BodyInstance) (dict : EvidenceEnvironment)
    (args : List Value) (initial : Evm.State) (want : TerminalObservation) : Prop :=
  ∃ reason k, (invokeBody p body dict args).Faults ⟨[], initial⟩ reason k ∧ want.observes reason k

/-- An evaluator-backed specification valid for every initial heap at a given EVM state. -/
def HaltsWith (p : Program) (body : BodyInstance) (dict : EvidenceEnvironment)
    (args : List Value) (initial : Evm.State) (halt : Evm.Halt) (final : Evm.State) : Prop :=
  ∀ h : Heap, h.evm = initial → ∃ k,
    (invokeBody p body dict args).Faults h (.halted halt) k ∧ k.evm = final

abbrev Outputs (p : Program) (body : BodyInstance) (dict : EvidenceEnvironment)
    (args : List Value) (initial : Evm.State) (bytes : Evm.Bytes) (final : Evm.State) :=
  HaltsWith p body dict args initial (.output bytes) final

abbrev Stops (p : Program) (body : BodyInstance) (dict : EvidenceEnvironment)
    (args : List Value) (initial final : Evm.State) :=
  HaltsWith p body dict args initial .stop final

/-- All terminal source derivations share the witnessed reason and the entire final heap.
Revert observations expose the bytes using the proof layer's panic and revert encoding. -/
structure EntryTerminal (p : Program) (body : BodyInstance) (dict : EvidenceEnvironment)
    (args : List Value) (initial : Evm.State) (want : TerminalObservation) : Prop where
  exists_run : ∃ reason k, BodyFaults p body dict ⟨[], initial⟩ args reason k ∧ want.observes reason k
  agrees : ∀ {r k r' k'}, BodyFaults p body dict ⟨[], initial⟩ args r k →
    BodyFaults p body dict ⟨[], initial⟩ args r' k' → r = r' ∧ k = k'
  no_source_return : ∀ v k, ¬ BodyInvokes p body dict ⟨[], initial⟩ args v k

theorem EntryTerminal.every_terminal {p body dict args initial want}
    (entry : EntryTerminal p body dict args initial want) (r k)
    (run : BodyFaults p body dict ⟨[], initial⟩ args r k) : want.observes r k := by
  obtain ⟨_, _, other, obs⟩ := entry.exists_run
  obtain ⟨rfl, rfl⟩ := entry.agrees run other
  exact obs

theorem EntryTerminal.unique {p body dict args initial a b}
    (first : EntryTerminal p body dict args initial a) (second : EntryTerminal p body dict args initial b) :
    a = b := by
  obtain ⟨r, k, run, obs⟩ := first.exists_run
  exact TerminalObservation.unique obs (second.every_terminal r k run)

abbrev EntryOutputs (p : Program) (body : BodyInstance) (dict : EvidenceEnvironment)
    (args : List Value) (initial : Evm.State) (bytes : Evm.Bytes) (final : Evm.State) :=
  EntryTerminal p body dict args initial (.output bytes final)

abbrev EntryRevertsExact (p : Program) (body : BodyInstance) (dict : EvidenceEnvironment)
    (args : List Value) (initial : Evm.State) (bytes : Evm.Bytes) :=
  EntryTerminal p body dict args initial (.revert bytes)

abbrev EntryStops (p : Program) (body : BodyInstance) (dict : EvidenceEnvironment)
    (args : List Value) (initial final : Evm.State) :=
  EntryTerminal p body dict args initial (.stop final)

theorem Reverts.terminalWitness {p body dict args initial bytes}
    (spec : Reverts p body dict args initial bytes) :
    TerminalWitness p body dict args initial (.revert bytes) := by
  obtain ⟨r, k, _, obs, found⟩ := spec ⟨[], initial⟩ rfl
  exact ⟨r, k, found, obs⟩

end Solcore.Prove
