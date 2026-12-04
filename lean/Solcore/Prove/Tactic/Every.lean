import Solcore.Prove.Determinism.Evaluator

/-! State-level outcomes for all source runs from an external entry. -/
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
    (catalog : FaultCatalog p) (laws : ExclusionLaws p) (frame : FrameAdmitted p body.context body.source)
    (admitted : valuesOK args)
include catalog laws frame admitted

theorem Returns.atEntry (spec : Returns p body dict args initial v final) :
    EntryReturns p body dict args initial v final := by
  obtain ⟨run, same, safe⟩ := returns_every_entry catalog laws frame admitted spec
  refine ⟨⟨_, run, rfl⟩, ?_, safe⟩
  intro other k success
  obtain ⟨value, heap⟩ := same other k success
  exact ⟨value, congrArg Heap.evm heap⟩

theorem Reverts.atEntry (spec : Reverts p body dict args initial data) :
    EntryReverts p body dict args initial data := by
  obtain ⟨⟨reason, k, run, bytes, _⟩, excluded⟩ :=
    reverts_at_heap catalog laws frame admitted spec (h := ⟨[], initial⟩) rfl rfl
  exact ⟨⟨reason, k, run, bytes⟩, excluded⟩

namespace Tactic
export Determinism (returns_every returns_every_heap returns_every_entry reverts_noSuccess reverts_at_heap
  invokeBody_returns_every invokeBody_faults_noSuccess)
end Tactic
end Solcore.Prove
