import Solcore.Prove.Determinism.ExclusionFamily
import Solcore.Prove.Tactic.Cells

/-! What all source runs do from an admitted heap at which the evaluator returned or faulted. -/
namespace Solcore.Prove.Determinism

open SourceSemantics SourceSemantics.Dynamic Eval
local instance : FormAdmission := .withFaults

variable {p : Program} {body : BodyInstance} {dict : EvidenceEnvironment} {args : List Value} {h : Heap}
variable (catalog : FaultCatalog p) (laws : ExclusionLaws p)
  (frame : FrameAdmitted p body.context body.source) (argsOK : valuesOK args)
include catalog laws frame argsOK

theorem invokeBody_returns_every (hp : heapOK h) (found : (invokeBody p body dict args).Returns h v k) :
    (∀ v' k', BodyInvokes p body dict h args v' k' → v' = v ∧ k' = k) ∧
    (∀ reason k', ¬ BodyFaults p body dict h args reason k') := by
  have result := body_determines catalog laws (invokeBody_invokes found) frame hp argsOK
  refine ⟨?_, fun _ _ => result.safe⟩
  intro _ _ run
  obtain ⟨value, heap⟩ := result.agrees run
  exact ⟨value.symm, heap.symm⟩

theorem invokeBody_faults_noSuccess (hp : heapOK h) (found : (invokeBody p body dict args).Faults h reason k) :
    ∀ v k', ¬ BodyInvokes p body dict h args v k' :=
  fun _ _ run => (body_determines catalog laws run frame hp argsOK).safe (invokeBody_faults found)

/-- State-level observations from a proof-layer specification, at the chosen admitted heap. -/
theorem returns_every (spec : Returns p body dict args initial v final) (start : h.evm = initial) (hp : heapOK h) :
    (∀ v' k', BodyInvokes p body dict h args v' k' → v' = v ∧ k'.evm = final) ∧
    (∀ reason k', ¬ BodyFaults p body dict h args reason k') :=
  spec.every start (fun found => invokeBody_returns_every catalog laws frame argsOK hp found)

/-- The complete final heap is shared by all successes from this particular initial heap. -/
theorem returns_every_heap (spec : Returns p body dict args initial v final) (start : h.evm = initial) (hp : heapOK h) :
    ∃ k, (invokeBody p body dict args).Returns h v k ∧ k.evm = final ∧
      (∀ v' k', BodyInvokes p body dict h args v' k' → v' = v ∧ k' = k) ∧
      (∀ reason k', ¬ BodyFaults p body dict h args reason k') := by
  obtain ⟨k, _, state, found⟩ := spec h start
  exact ⟨k, found, state, invokeBody_returns_every catalog laws frame argsOK hp found⟩

/-- At an external entry every final cell belongs to the evaluator's fresh suffix. -/
theorem returns_every_entry (spec : Returns p body dict args initial v final) :
    let entry : Heap := ⟨[], initial⟩
    let after : Heap := ⟨freshCells (invokeBody p body dict args) entry, final⟩
    BodyInvokes p body dict entry args v after ∧
      (∀ v' k', BodyInvokes p body dict entry args v' k' → v' = v ∧ k' = after) ∧
      (∀ reason k', ¬ BodyFaults p body dict entry args reason k') := by
  dsimp only
  obtain ⟨k, found, state, same, safe⟩ :=
    returns_every_heap catalog laws frame argsOK spec (h := ⟨[], initial⟩) rfl rfl
  have eq : k = ⟨freshCells (invokeBody p body dict args) ⟨[], initial⟩, final⟩ := by
    cases k
    cases state
    simp [freshCells, EvalM.returns_iff_outcome.mp found]
  rw [← eq]
  exact ⟨invokeBody_invokes found, same, safe⟩

theorem reverts_noSuccess (spec : Reverts p body dict args initial data) (start : h.evm = initial) (hp : heapOK h) :
    ∀ v k, ¬ BodyInvokes p body dict h args v k :=
  spec.noSuccess start (fun run _ _ => (body_determines catalog laws run frame hp argsOK).safe)

/-- Keep the particular reason and bytes witnessed by the evaluator alongside exclusion of every success. -/
theorem reverts_at_heap (spec : Reverts p body dict args initial data) (start : h.evm = initial) (hp : heapOK h) :
    (∃ reason k, BodyFaults p body dict h args reason k ∧ revertData? reason = some data ∧
      (invokeBody p body dict args).Faults h reason k) ∧
    (∀ v k, ¬ BodyInvokes p body dict h args v k) :=
  ⟨spec h start, reverts_noSuccess catalog laws frame argsOK spec start hp⟩

end Solcore.Prove.Determinism
