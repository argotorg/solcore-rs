import Solcore.Prove.Determinism.Selection
import Solcore.Prove.Determinism.SuccessFamily

/-! Admission for success–fault comparison and its projection to success comparison. -/
namespace Solcore.Prove.Determinism

open Frontend Frontend.SourceInference SourceSemantics SourceSemantics.Dynamic

section
variable [policy : FormAdmission]

theorem sourceOK_success (h : @sourceOK policy s) : @sourceOK .successOnly s := h

mutual
  theorem valueOK_success (v : Value) (h : valueOK v) : @valueOK .successOnly v :=
    match v with
    | .closure _ => sourceOK_success h
    | .product a b => Bool.and_eq_true_iff.mpr ⟨valueOK_success a (Bool.and_eq_true_iff.mp h).1,
        valueOK_success b (Bool.and_eq_true_iff.mp h).2⟩
    | .constructed _ xs | .arrayObject _ xs => valuesOK_success xs h
    | .arraySlice base _ _ => valueOK_success base h
    | .mapping _ _ xs => entriesOK_success xs h
    | .unit | .bool _ | .word _ | .integer _ | .string _ | .proxy _ | .global _ | .builtin _ | .arrayRef .. | .memref .. => rfl
  termination_by structural v
  theorem valuesOK_success (xs : List Value) (h : valuesOK xs) : @valuesOK .successOnly xs :=
    match xs with
    | [] => rfl
    | v :: vs => Bool.and_eq_true_iff.mpr ⟨valueOK_success v (Bool.and_eq_true_iff.mp h).1,
        valuesOK_success vs (Bool.and_eq_true_iff.mp h).2⟩
  termination_by structural xs
  theorem entriesOK_success (xs : List (Value × Value)) (h : entriesOK xs) : @entriesOK .successOnly xs :=
    match xs with
    | [] => rfl
    | (k,v) :: rest =>
      let parts := Bool.and_eq_true_iff.mp h
      let pair := Bool.and_eq_true_iff.mp parts.1
      Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨valueOK_success k pair.1, valueOK_success v pair.2⟩,
        entriesOK_success rest parts.2⟩
  termination_by structural xs
end

theorem heapOK_success (hp : heapOK h) : @heapOK .successOnly h := by
  apply (heapOK_iff (policy := .successOnly)).mpr
  intro cell mem
  have parts := heapOK_iff.mp hp cell mem
  exact ⟨fun v eq => valueOK_success v (parts.1 v eq),
    fun g eq => ⟨(parts.2 g eq).1, sourceOK_success (parts.2 g eq).2⟩⟩

theorem definitionOK_success (h : @definitionOK policy body) : @definitionOK .successOnly body := h

theorem catalogBodiesOK_success (cat : @catalogBodiesOK policy p) : @catalogBodiesOK .successOnly p := cat

theorem programOK_success (ok : @programOK policy p) : @programOK .successOnly p := ok
end

local instance : FormAdmission := .withFaults

structure FaultCatalog (p : Program) : Prop where
  bodies : catalogBodiesOK p
  functions : (p.functions.map (·.body.owner)).Nodup
  selection : MethodSelection.selectionOK p

theorem FaultCatalog.traits (cat : FaultCatalog p) : (p.signatures.traits.map (·.id)).Nodup :=
  (MethodSelection.facts cat.selection).traits

theorem FaultCatalog.of_programOK (ok : programOK p) : FaultCatalog p :=
  ⟨catalogBodiesOK_of_programOK ok, (programOK_sound ok).functionOwners, (programOK_sound ok).selectionOK⟩

/-- A load-time certificate discharges the whole executable admission check. -/
theorem FaultCatalog.programOK (cat : FaultCatalog p) : programOK p := by
  obtain ⟨distinct, checked⟩ := Bool.and_eq_true_iff.mp cat.selection
  obtain ⟨impls, traits, methods⟩ := of_decide_eq_true distinct
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨cat.functions, methods, traits, impls⟩,
    Bool.and_eq_true_iff.mpr ⟨checked, cat.bodies⟩⟩

theorem FrameAdmitted.success (f : FrameAdmitted p c s) : @FrameAdmitted .successOnly p c s :=
  FrameAdmitted.mk (policy := .successOnly) (sourceOK_success f.source) f.signatures f.ledger

theorem FaultCatalog.success (c : FaultCatalog p) : ComparisonCatalog p := ⟨catalogBodiesOK_success c.bodies, c.functions, c.selection⟩

structure CoveredDispatch (p : Program) (c : SourceSemantics.Context) (d : EvidenceEnvironment) : Prop where
  signatures : c.signatures = p.signatures
  ledger : RequirementIdsUnique c
  covers : d.Covers c

theorem CoveredDispatch.success (f : CoveredDispatch p c d) : DispatchFrame p c d := ⟨f.signatures, f.ledger, f.covers.1⟩

structure CoveredFrame (p : Program) (c : SourceSemantics.Context) (d : EvidenceEnvironment) (s : TypedSource) : Prop
    extends FrameAdmitted p c s where
  covers : d.Covers c

theorem CoveredFrame.success (f : CoveredFrame p c d s) : RunFrame p c d s :=
  ⟨FrameAdmitted.mk (policy := .successOnly) (sourceOK_success f.source) f.signatures f.ledger, f.covers.1⟩
theorem CoveredFrame.dispatch (f : CoveredFrame p c d s) : CoveredDispatch p c d := ⟨f.signatures, f.ledger, f.covers⟩
theorem CoveredFrame.extend (f : CoveredFrame p c d s) (ext : RuntimeContextFields c c') : CoveredFrame p c' d s :=
  ⟨f.toFrameAdmitted.extend ext, ext.covers f.covers⟩

abbrev NoFault (r : SemanticFault → Heap → Prop) : Prop := ∀ {reason after}, r reason after → False
abbrev NoFaultFrom (r : SourceSemantics.Context → SemanticFault → Heap → Prop) : Prop :=
  ∀ {final reason after}, r final reason after → False

/-- Each shared prefix can either succeed at its unique outputs or be tested against a fault. -/
structure Compared (run : α → Heap → Prop) (fault : SemanticFault → Heap → Prop) (v : α) (k : Heap) : Prop where
  agrees : Agrees run v k
  safe : NoFault fault

structure ComparedControl (run : SourceSemantics.Context → α → Heap → Prop) (safety : Prop)
    (final : SourceSemantics.Context) (out : α) (k : Heap) : Prop where
  agrees : AgreesFrom run final out k
  safe : safety

end Solcore.Prove.Determinism
