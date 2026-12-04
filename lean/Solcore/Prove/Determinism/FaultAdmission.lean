import Solcore.Prove.Determinism.Selection
import Solcore.Prove.Determinism.SuccessFamily

/-! Admission for success–fault comparison and its projection to success comparison. -/
namespace Solcore.Prove.Determinism

open Frontend Frontend.SourceInference SourceSemantics SourceSemantics.Dynamic

section
variable [policy : FormAdmission]

theorem sourceOK_success (h : sourceOK s) : @sourceOK .successOnly s := by
  obtain ⟨ids, nodes⟩ := sourceOK_iff.mp h
  refine (sourceOK_iff (policy := .successOnly)).mpr ⟨ids, fun n mem => ?_⟩
  cases n with
  | expression => exact admittedForm_success (nodes _ mem)
  | statement => exact nodes _ mem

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

theorem definitionOK_success (h : definitionOK body) : @definitionOK .successOnly body :=
  (definitionOK_iff (policy := .successOnly)).mpr ⟨sourceOK_success (definitionOK_iff.mp h).1, (definitionOK_iff.mp h).2⟩

theorem catalogBodiesOK_success (cat : catalogBodiesOK p) : @catalogBodiesOK .successOnly p := by
  obtain ⟨fs, ms⟩ := Bool.and_eq_true_iff.mp cat
  exact Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr (fun f mem => definitionOK_success (List.all_eq_true.mp fs f mem)),
    List.all_eq_true.mpr (fun m mem => definitionOK_success (List.all_eq_true.mp ms m mem))⟩

theorem programOK_success (ok : programOK p) : @programOK .successOnly p := by
  obtain ⟨keys, rest⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨impls, bodies⟩ := Bool.and_eq_true_iff.mp rest
  exact Bool.and_eq_true_iff.mpr ⟨keys, Bool.and_eq_true_iff.mpr ⟨impls, catalogBodiesOK_success (p := p) bodies⟩⟩
end

local instance : FormAdmission := .withFaults

structure FaultCatalog (p : Program) : Prop where
  bodies : catalogBodiesOK p
  functions : (p.functions.map (·.body.owner)).Nodup
  traits : (p.signatures.traits.map (·.id)).Nodup

theorem FaultCatalog.of_programOK (ok : programOK p) : FaultCatalog p :=
  ⟨catalogBodiesOK_of_programOK ok, (programOK_sound ok).functionOwners, (programOK_sound ok).traitIds⟩

theorem FrameAdmitted.success (f : FrameAdmitted p c s) : @FrameAdmitted .successOnly p c s :=
  FrameAdmitted.mk (policy := .successOnly) (sourceOK_success f.source) f.signatures f.ledger

theorem FaultCatalog.success (c : FaultCatalog p) : ComparisonCatalog p := ⟨catalogBodiesOK_success c.bodies, c.functions, c.traits⟩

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

/-- Conservative raw-form admission and dictionary coverage discharge the other conflicts. -/
structure ExclusionLaws (p : Program) : Prop where
  method : MethodLaw p
  fromInteger : FromIntegerLaw p

theorem ExclusionLaws.selection (laws : ExclusionLaws p) : SelectionLaws p := selectionLaws laws.method laws.fromInteger

theorem direct_excludes_requirements {i : Frontend.SourceInference.DeclarationInstantiation}
    (ok : faultFormOK (.call callee args (.declaration i)) ids path) (ledger : RequirementIdsUnique c)
    (prod : DirectCallProducesEvidence c d ids path i.predicates dict) (bad : RequirementsFault c d ids i.predicates failed) : False := by
  change (i.predicates.isEmpty || path.isEmpty) = true at ok
  simp only [Bool.or_eq_true, List.isEmpty_iff] at ok
  rcases ok with empty | rfl
  · rw [empty] at bad; cases bad
  · exact (direct_produces_of_nil_path prod).excludes_fault ledger bad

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
