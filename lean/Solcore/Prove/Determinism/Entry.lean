import Solcore.Prove.Determinism.Transport

/-! Admission of catalog and closure frames independently of dispatch policy. -/
namespace Solcore.Prove.Determinism

open Frontend Frontend.SourceInference SourceSemantics SourceSemantics.Dynamic

/-- The part of program admission used when execution enters a catalog body. -/
def catalogBodiesOK (p : Program) : Bool :=
  p.functions.all (fun f => definitionOK f.body) && p.methods.all (fun m => definitionOK m.body)

theorem catalogBodiesOK_of_programOK (h : programOK p) : catalogBodiesOK p := by
  have facts := programOK_sound h
  exact Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr facts.functionBodies, List.all_eq_true.mpr facts.methodBodies⟩

/-- Lookup at entry has the program's signatures and unique requirement rows. -/
structure FrameAdmitted (p : Program) (c : SourceSemantics.Context) (s : TypedSource) : Prop where
  source : sourceOK s
  signatures : c.signatures = p.signatures
  ledger : RequirementIdsUnique c

theorem FrameAdmitted.extend (f : FrameAdmitted p c s) (fields : RuntimeContextFields c c') :
    FrameAdmitted p c' s :=
  ⟨f.source, fields.signatures.trans f.signatures, by
    unfold RequirementIdsUnique at *
    rw [fields.solvedRequirements]
    exact f.ledger⟩

theorem FrameAdmitted.bindInputs (f : FrameAdmitted p c s) (binds : MonoBindersExtend owner c inputs types c') :
    FrameAdmitted p c' s := f.extend (MonoBindersExtend.runtimeContextFields binds)

private theorem definition_frame {p : Program} {d : BodyDefinition} (hd : definitionOK d)
    (σ : TypeSystem.ParameterSubstitution) (assumptions : List ProgramPredicate) :
    FrameAdmitted p (declarationContext p.signatures d.owner [] assumptions
      (d.solvedRequirements.map (StructuralSubstitution.applySolvedRequirement σ)))
      (StructuralSubstitution.applyTypedSource σ d.source) := by
  obtain ⟨src, ids⟩ := definitionOK_iff.mp hd
  refine ⟨sourceOK_rigid σ src, rfl, ?_⟩
  change ((d.solvedRequirements.map _).map SolvedRequirement.id).Nodup
  simpa only [List.map_map, Function.comp_def, StructuralSubstitution.applySolvedRequirement] using ids

theorem function_frame (cat : catalogBodiesOK p) (h : FunctionInstantiates p i b) :
    FrameAdmitted p b.context b.source := by
  cases h with
  | intro _ mem _ _ _ src _ ctx =>
    rw [ctx, src]
    exact definition_frame (List.all_eq_true.mp (Bool.and_eq_true_iff.mp cat).1 _ mem) _ _

theorem method_frame (cat : catalogBodiesOK p) (h : TraitMethodInstantiates p impl method trait d σ b) :
    FrameAdmitted p b.context b.source := by
  cases h with
  | intro _ _ _ _ mem _ _ _ _ src _ ctx =>
    rw [ctx, src]
    exact definition_frame (List.all_eq_true.mp (Bool.and_eq_true_iff.mp cat).2 _ mem) _ _

theorem selected_frame (cat : catalogBodiesOK p) (h : MethodSelected p c ev t m tys ids b dict) :
    FrameAdmitted p b.context b.source := by
  cases h with | intro _ _ _ _ _ _ _ _ _ _ _ inst _ _ => exact method_frame cat inst

theorem fromInteger_frame (cat : catalogBodiesOK p) (h : FromIntegerMethodSelected p c ev rid ty b dict) :
    FrameAdmitted p b.context b.source := by
  cases h with
  | intro _ _ _ _ _ _ mem _ _ _ src _ ctx _ _ =>
    rw [ctx, src]
    exact definition_frame (List.all_eq_true.mp (Bool.and_eq_true_iff.mp cat).2 _ mem) _ _

theorem closure_frame (good : valueOK (.closure f)) (frame : ClosureFrame p f) :
    FrameAdmitted p f.context f.source :=
  ⟨valueOK_sound good .here, frame.signatures, frame.requirements⟩

theorem generalized_value (good : heapOK h) (read : Heap.Reads h l cell) (desc : cell.generalized = some f)
    (σ : TypeSystem.Substitution) (dict : EvidenceEnvironment) : valueOK (.closure (f.instantiate σ dict)) :=
  sourceOK_flexible σ ((heapOK_read good read).2 _ desc).2

end Solcore.Prove.Determinism
