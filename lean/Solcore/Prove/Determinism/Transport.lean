import Solcore.Prove.Determinism.Checks
import Solcore.SourceSemantics.Graph
import Solcore.Frontend.SourceSpecialization

/-! Admission of retained source across structural and scoped substitutions. -/
namespace Solcore.Prove.Determinism

open Frontend Frontend.SourceInference SourceSemantics TypeSystem

/-- The ordered inputs, roots, typed node IDs and edges of a retained declaration. -/
structure SameSourceShape (s t : TypedSource) : Prop where
  owner : t.owner = s.owner
  inputs : t.inputs.map TypedBinder.id = s.inputs.map TypedBinder.id
  roots : t.roots = s.roots
  nodes : nodeIds t = nodeIds s
  occurrences : nodeOccurrenceIds t = nodeOccurrenceIds s
  children : t.nodes.map nodeChildIds = s.nodes.map nodeChildIds

theorem shape_rigid (σ : TypeSystem.ParameterSubstitution) (s : TypedSource) :
    SameSourceShape s (StructuralSubstitution.applyTypedSource σ s) := by
  refine ⟨rfl, ?_, rfl, by simp, by simp, ?_⟩ <;>
    simp [StructuralSubstitution.applyTypedSource, List.map_map, Function.comp_def,
      StructuralSubstitution.applyBinder]

theorem shape_flexible (σ : Substitution) (s : TypedSource) :
    SameSourceShape s (s.applySubstitution σ) := by
  refine ⟨rfl, ?_, rfl, by simp, by simp, ?_⟩ <;>
    simp [TypedSource.applySubstitution, List.map_map, Function.comp_def, TypedBinder.applySubstitution]

theorem shape_specialize (σ : TypeSystem.ParameterSubstitution) (s : TypedSource) :
    SameSourceShape s (SourceSpecialization.applyTypedSource σ s) := shape_rigid σ s

private theorem rigid_free {x : TypeVarId} (σ : TypeSystem.ParameterSubstitution) {t : Ty}
    (mem : x ∈ t.freeVariables) : x ∈ (σ.apply t).freeVariables := by
  induction t with
  | «variable» => exact mem
  | parameter | constructor | error => simp [Ty.freeVariables] at mem
  | application _ _ l r | function _ _ l r | product _ _ l r | mapping _ _ l r =>
    simp only [TypeSystem.ParameterSubstitution.apply, Ty.mem_freeVariables_application_iff,
      Ty.mem_freeVariables_function_iff, Ty.mem_freeVariables_product_iff,
      Ty.mem_freeVariables_mapping_iff] at mem ⊢
    exact mem.elim (Or.inl ∘ l) (Or.inr ∘ r)
  | proxy _ ih | comptime _ ih => exact ih mem

theorem binderOK_rigid (σ : TypeSystem.ParameterSubstitution) (h : binderOK b) :
    binderOK (StructuralSubstitution.applyBinder σ b) :=
  binderOK_iff.mpr fun x hx => rigid_free σ (binderOK_iff.mp h x hx)

theorem binderOK_flexible (σ : Substitution) (h : binderOK b) : binderOK (b.applySubstitution σ) := by
  apply binderOK_iff.mpr
  intro x hx
  apply FlexibleSubstitution.Substitution.mem_freeVariables_apply_of_not_mem_domain _ _ (binderOK_iff.mp h x hx)
  intro mem
  exact (FlexibleSubstitution.Substitution.mem_domain_without_iff _ _ _ |>.mp mem).2 hx

theorem binderOK_specialize (σ : TypeSystem.ParameterSubstitution) (h : binderOK b) :
    binderOK (SourceSpecialization.applyBinder σ b) := binderOK_rigid σ h

private theorem items_map {f : ForItemForm → ForItemForm} (hf : ∀ i, itemOK i → itemOK (f i))
    {xs : List ForItemForm} (h : xs.all itemOK) : (xs.map f).all itemOK := by
  rw [List.all_eq_true] at h ⊢
  intro _ mem
  obtain ⟨i, original, rfl⟩ := List.mem_map.mp mem
  exact hf i (h i original)

private theorem item_rigid (σ : TypeSystem.ParameterSubstitution) (i : ForItemForm) (h : itemOK i) :
    itemOK (StructuralSubstitution.applyForItemForm σ i) := by
  cases i with
  | letDecl _ init => cases init with | none => rfl | some _ => exact binderOK_rigid σ h
  | _ => rfl

private theorem item_flexible (σ : Substitution) (i : ForItemForm) (h : itemOK i) :
    itemOK (i.applySubstitution σ) := by
  cases i with
  | letDecl _ init => cases init with | none => rfl | some _ => exact binderOK_flexible σ h
  | _ => rfl

private theorem stmt_rigid (σ : TypeSystem.ParameterSubstitution) (f : StatementForm) (h : statementBindersOK f) :
    statementBindersOK (StructuralSubstitution.applyStatementForm σ f) := by
  cases f with
  | letDecl _ init => cases init with | none => rfl | some _ => exact binderOK_rigid σ h
  | forLoop init _ post _ =>
    obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp h
    exact Bool.and_eq_true_iff.mpr ⟨items_map (item_rigid σ) a, items_map (item_rigid σ) b⟩
  | _ => rfl

private theorem stmt_flexible (σ : Substitution) (f : StatementForm) (h : statementBindersOK f) :
    statementBindersOK (f.applySubstitution σ) := by
  cases f with
  | letDecl _ init => cases init with | none => rfl | some _ => exact binderOK_flexible σ h
  | forLoop init _ post _ =>
    obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp h
    exact Bool.and_eq_true_iff.mpr ⟨items_map (item_flexible σ) a, items_map (item_flexible σ) b⟩
  | _ => rfl

variable [policy : FormAdmission]

theorem admittedFormOK_rigid (σ : TypeSystem.ParameterSubstitution) (form : ExpressionForm) :
    admittedFormOK (StructuralSubstitution.applyExpressionForm σ form) ids
      (path.map (StructuralSubstitution.applyCoercionStep σ)) = admittedFormOK form ids path := by
  cases form <;> try rfl
  case call res =>
    cases res <;> try rfl
    simp [admittedFormOK, directLayoutOK, StructuralSubstitution.applyExpressionForm,
      StructuralSubstitution.applyCallResolution, StructuralSubstitution.applyDeclarationInstantiation]

theorem admittedFormOK_flexible (σ : Substitution) (form : ExpressionForm) :
    admittedFormOK (form.applySubstitution σ) ids (path.map (CoercionStep.applySubstitution σ)) =
      admittedFormOK form ids path := by
  cases form <;> try rfl
  case integerLiteral resolution =>
    cases h : resolution.closesAtFromInteger σ <;> simp [ExpressionForm.applySubstitution, h, admittedFormOK]
  case call res =>
    cases res <;> try rfl
    simp [admittedFormOK, directLayoutOK, ExpressionForm.applySubstitution, CallResolution.applySubstitution,
      Frontend.SourceInference.DeclarationInstantiation.applySubstitution]

omit policy in
theorem successFormOK_rigid (σ : TypeSystem.ParameterSubstitution) (form : ExpressionForm) :
    successFormOK (StructuralSubstitution.applyExpressionForm σ form) ids
      (path.map (StructuralSubstitution.applyCoercionStep σ)) = successFormOK form ids path :=
  admittedFormOK_rigid (policy := .successOnly) σ form

omit policy in
theorem successFormOK_flexible (σ : Substitution) (form : ExpressionForm) :
    successFormOK (form.applySubstitution σ) ids (path.map (CoercionStep.applySubstitution σ)) = successFormOK form ids path :=
  admittedFormOK_flexible (policy := .successOnly) σ form

theorem sourceOK_rigid (σ : TypeSystem.ParameterSubstitution) (h : sourceOK s) :
    sourceOK (StructuralSubstitution.applyTypedSource σ s) := by
  obtain ⟨ids, nodes⟩ := sourceOK_iff.mp h
  apply sourceOK_iff.mpr
  refine ⟨by simpa [NodeOccurrencesUnique] using ids, ?_⟩
  intro _ mem
  obtain ⟨n, original, rfl⟩ := List.mem_map.mp mem
  cases n with
  | expression n => exact (admittedFormOK_rigid σ n.form (ids := n.requirements) (path := n.coercions)).trans (nodes _ original)
  | statement n => exact stmt_rigid σ n.form (nodes (.statement n) original)

theorem sourceOK_flexible (σ : Substitution) (h : sourceOK s) : sourceOK (s.applySubstitution σ) := by
  obtain ⟨ids, nodes⟩ := sourceOK_iff.mp h
  apply sourceOK_iff.mpr
  refine ⟨by simpa [NodeOccurrencesUnique] using ids, ?_⟩
  intro _ mem
  obtain ⟨n, original, rfl⟩ := List.mem_map.mp mem
  cases n with
  | expression n => exact (admittedFormOK_flexible σ n.form (ids := n.requirements) (path := n.coercions)).trans (nodes _ original)
  | statement n => exact stmt_flexible σ n.form (nodes (.statement n) original)

theorem sourceOK_specialize (σ : TypeSystem.ParameterSubstitution) (h : sourceOK s) :
    sourceOK (SourceSpecialization.applyTypedSource σ s) := sourceOK_rigid σ h

end Solcore.Prove.Determinism
