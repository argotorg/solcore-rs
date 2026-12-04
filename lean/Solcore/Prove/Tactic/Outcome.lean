import Solcore.Prove.Eval
import Solcore.Frontend.SourceCore.Panics
import Lean.Meta.Tactic.Simp.RegisterCommand

register_simp_attr solcore_eval
register_simp_attr solcore_law

namespace Solcore.Prove

open Frontend Frontend.SourceInference SourceSemantics SourceSemantics.Dynamic Eval

/-- The body returns this value and EVM state for every initial heap at the given state. -/
def Returns (p : SourceSemantics.Program) (body : BodyInstance) (dict : EvidenceEnvironment)
    (args : List Value) (before : Evm.State) (result : Value) (final : Evm.State) : Prop :=
  ∀ h : Heap, h.evm = before → ∃ after,
    BodyInvokes p body dict h args result after ∧ after.evm = final ∧
      (invokeBody p body dict args).Returns h result after

/-- Bytes observed at a source fault that reverts the call. -/
def revertData? : SemanticFault → Option Evm.Bytes
  | .panic code => some (SourceCorePanics.revertData code).data.toList
  | .dirtyHigherBitsForInteger => some SourceCorePanics.dirtyRevertData.data.toList
  | .halted (.revert bytes) => some bytes
  | _ => none

/-- A fault derivation with these revert bytes, for every initial heap at the given state. -/
def Reverts (p : SourceSemantics.Program) (body : BodyInstance) (dict : EvidenceEnvironment)
    (args : List Value) (before : Evm.State) (data : Evm.Bytes) : Prop :=
  ∀ h : Heap, h.evm = before → ∃ reason after,
    BodyFaults p body dict h args reason after ∧ revertData? reason = some data ∧
      (invokeBody p body dict args).Faults h reason after

theorem returns_of_outcome {p body dict args before result final}
    (run : ∀ h : Heap, h.evm = before → ∃ after,
      (invokeBody p body dict args).outcome h = some (.ok result, after) ∧ after.evm = final) :
    Returns p body dict args before result final := by
  intro h atState
  obtain ⟨after, eq, state⟩ := run h atState
  have found := EvalM.returns_iff_outcome.mpr eq
  exact ⟨after, invokeBody_invokes found, state, found⟩

theorem reverts_of_outcome {p body dict args before data reason}
    (bytes : revertData? reason = some data)
    (run : ∀ h : Heap, h.evm = before → ∃ after,
      (invokeBody p body dict args).outcome h = some (.error (.fault reason), after)) :
    Reverts p body dict args before data := by
  intro h atState
  obtain ⟨after, eq⟩ := run h atState
  have found := EvalM.faults_iff_outcome.mpr eq
  exact ⟨reason, after, invokeBody_faults found, bytes, found⟩

theorem reverts_of_found_fault {p body dict args before data}
    (run : ∀ h : Heap, h.evm = before → ∃ reason after,
      (invokeBody p body dict args).outcome h = some (.error (.fault reason), after) ∧
      revertData? reason = some data) :
    Reverts p body dict args before data := by
  intro h start
  obtain ⟨reason, after, eq, bytes⟩ := run h start
  have found := EvalM.faults_iff_outcome.mpr eq
  exact ⟨reason, after, invokeBody_faults found, bytes, found⟩

/-- Apply the determinism corollary at the found run once admission is available. -/
theorem Returns.every {p body dict args initial result final}
    (spec : Returns p body dict args initial result final) {h : Heap} (start : h.evm = initial)
    (compare : ∀ {after}, (invokeBody p body dict args).Returns h result after →
      (∀ v h', BodyInvokes p body dict h args v h' → v = result ∧ h' = after) ∧
      (∀ reason h', ¬ BodyFaults p body dict h args reason h')) :
    (∀ v h', BodyInvokes p body dict h args v h' → v = result ∧ h'.evm = final) ∧
    (∀ reason h', ¬ BodyFaults p body dict h args reason h') := by
  obtain ⟨_, _, state, found⟩ := spec h start
  obtain ⟨same, excludes⟩ := compare found
  refine ⟨?_, excludes⟩
  intro v h' run
  obtain ⟨rfl, rfl⟩ := same v h' run
  exact ⟨rfl, state⟩

/-- Success–fault exclusion suffices even when competing faults can have different reasons. -/
theorem Reverts.noSuccess {p body dict args initial data}
    (spec : Reverts p body dict args initial data) {h : Heap} (start : h.evm = initial)
    (excludes : ∀ {v after}, BodyInvokes p body dict h args v after →
      ∀ reason h', ¬ BodyFaults p body dict h args reason h') :
    ∀ v after, ¬ BodyInvokes p body dict h args v after := by
  obtain ⟨reason, after, fault, _, _⟩ := spec h start
  exact fun _ _ success => excludes success reason after fault

theorem Reverts.every {p body dict args initial data}
    (spec : Reverts p body dict args initial data) {h : Heap} (start : h.evm = initial)
    (compare : ∀ {reason after}, (invokeBody p body dict args).Faults h reason after →
      (∀ why h', BodyFaults p body dict h args why h' → why = reason) ∧
      (∀ v h', ¬ BodyInvokes p body dict h args v h')) :
    (∀ why h', BodyFaults p body dict h args why h' → revertData? why = some data) ∧
    (∀ v h', ¬ BodyInvokes p body dict h args v h') := by
  obtain ⟨_, _, _, bytes, found⟩ := spec h start
  obtain ⟨same, excludes⟩ := compare found
  exact ⟨fun why h' run => same why h' run ▸ bytes, excludes⟩

/-- The direct call boundary also applies when only the declaration's signature is loaded. -/
theorem evalForm_applyFunction {p ctx dict src env owned callee args inst node calleeDict}
    (found : TypedSource.lookupExpression? src callee = some node)
    (direct : directCallee node inst = true)
    (valid : declarationInstantiationValid ctx inst = true)
    (produces : produceEnvironment? ctx dict owned inst.predicates = some calleeDict) :
    evalForm ⟨p, ctx, dict, src, env⟩ owned (.call callee args (.declaration inst)) = (do
      let values ← evalExpressions ⟨p, ctx, dict, src, env⟩ args
      applyFunction p inst calleeDict values) := by
  rw [evalForm.eq_1, formStep]
  simp only [found, direct, valid, produces, require_some, test_true, pure_bind, applyFunction]

end Solcore.Prove
