import Solcore.Prove.Determinism.Terminal.Agreement
import Solcore.Prove.Determinism.Terminal.Observation

/-! What every run of a body does from an external entry (empty cells), lifted from one run by
determinism: `EntryReturns` and `EntryReverts`, and `Returns.atEntry`, `Reverts.atEntry`,
`Reverts.atEntryExact`, `Outputs.atEntry`, `Stops.atEntry` and `TerminalWitness.atEntry`. Each takes
the library's fault catalog, the body's frame (`Frame`'s `solcore_method_frame` or
`solcore_function_frame`) and admitted arguments. -/
namespace Solcore.Prove

open SourceSemantics Dynamic Eval Determinism
local instance : FormAdmission := .withFaults

/-- At an external entry the call returns, every success agrees on the value and state,
and every fault is excluded. -/
structure EntryReturns (p : Program) (body : BodyInstance) (dict : EvidenceEnvironment)
    (args : List Value) (initial : Evm.State) (value : Value) (final : Evm.State) : Prop where
  exists_run : ∃ k, BodyInvokes p body dict ⟨[], initial⟩ args value k ∧ k.evm = final
  every : ∀ v k, BodyInvokes p body dict ⟨[], initial⟩ args v k → v = value ∧ k.evm = final
  noFault : ∀ reason k, ¬ BodyFaults p body dict ⟨[], initial⟩ args reason k

/-- A particular run reverts with these bytes, and every success is excluded. -/
structure EntryReverts (p : Program) (body : BodyInstance) (dict : EvidenceEnvironment)
    (args : List Value) (initial : Evm.State) (data : Evm.Bytes) : Prop where
  exists_run : ∃ reason k, BodyFaults p body dict ⟨[], initial⟩ args reason k ∧ revertData? reason = some data
  noSuccess : ∀ v k, ¬ BodyInvokes p body dict ⟨[], initial⟩ args v k

variable {p : Program} {body : BodyInstance} {dict : EvidenceEnvironment} {args : List Value}
    (catalog : FaultCatalog p) (frame : FrameAdmitted p body.context body.source)
    (admitted : valuesOK args)
include catalog frame admitted

theorem Returns.atEntry (spec : Returns p body dict args initial v final) :
    EntryReturns p body dict args initial v final := by
  obtain ⟨run, same, safe⟩ := returns_every_entry catalog frame admitted spec
  refine ⟨⟨_, run, rfl⟩, ?_, safe⟩
  intro other k success
  obtain ⟨value, heap⟩ := same other k success
  exact ⟨value, congrArg Heap.evm heap⟩

theorem Reverts.atEntry (spec : Reverts p body dict args initial data) :
    EntryReverts p body dict args initial data := by
  obtain ⟨⟨reason, k, run, bytes, _⟩, excluded⟩ :=
    reverts_at_heap catalog frame admitted spec (h := ⟨[], initial⟩) rfl rfl
  exact ⟨⟨reason, k, run, bytes⟩, excluded⟩

/-- Lift an evaluator terminal witness at the external entry to all source runs. -/
theorem TerminalWitness.atEntry (spec : TerminalWitness p body dict args initial want) :
    EntryTerminal p body dict args initial want := by
  obtain ⟨r, k, found, obs⟩ := spec
  have same := fun {why after} (bad : BodyFaults p body dict ⟨[], initial⟩ args why after) =>
    invokeBody_faults_every catalog frame admitted rfl found bad
  refine ⟨⟨r, k, invokeBody_faults found, obs⟩, ?_, invokeBody_faults_noSuccess catalog frame admitted rfl found⟩
  intro _ _ _ _ first second
  obtain ⟨rfl, rfl⟩ := same first
  obtain ⟨rfl, rfl⟩ := same second
  exact ⟨rfl, rfl⟩

theorem Outputs.atEntry (spec : Outputs p body dict args initial bytes final) :
    EntryOutputs p body dict args initial bytes final := by
  obtain ⟨k, found, state⟩ := spec ⟨[], initial⟩ rfl
  exact TerminalWitness.atEntry catalog frame admitted ⟨_, k, found, rfl, state⟩

theorem Reverts.atEntryExact (spec : Reverts p body dict args initial bytes) :
    EntryRevertsExact p body dict args initial bytes :=
  spec.terminalWitness.atEntry catalog frame admitted

theorem Stops.atEntry (spec : Stops p body dict args initial final) :
    EntryStops p body dict args initial final := by
  obtain ⟨k, found, state⟩ := spec ⟨[], initial⟩ rfl
  exact TerminalWitness.atEntry catalog frame admitted ⟨_, k, found, rfl, state⟩
end Solcore.Prove
