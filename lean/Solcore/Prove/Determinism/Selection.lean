import Solcore.Prove.Determinism.Choices
import Solcore.SourceSemantics.CoreLowering.Internal.Callable.AppliedViews

/-! The two selection laws independent of method dispatch policy. -/
namespace Solcore.Prove.Determinism

open Frontend Frontend.SourceInference SourceSemantics SourceSemantics.Dynamic TypeSystem

private theorem filter_middle {front middle back : List RequirementId} (unique : (front ++ (middle ++ back)).Nodup) :
    (front ++ (middle ++ back)).filter (fun id => decide (id ∉ front ++ back)) = middle := by
  let keep := fun id => decide (id ∉ front ++ back)
  have left : front.filter keep = [] := List.filter_eq_nil_iff.mpr fun x hx => by simp [keep, hx]
  have right : back.filter keep = [] := List.filter_eq_nil_iff.mpr fun x hx => by simp [keep, hx]
  have mid : middle.filter keep = middle := by
    apply List.filter_eq_self.mpr
    intro x hx
    apply decide_eq_true
    intro mem
    rcases List.mem_append.mp mem with a | b
    · exact (List.nodup_append.mp unique).2.2 x a x (List.mem_append_left _ hx) rfl
    · exact (List.nodup_append.mp (List.nodup_append.mp unique).2.1).2.2 x hx x b rfl
  change (front ++ (middle ++ back)).filter keep = middle
  simp [List.filter_append, left, right, mid]

theorem direct_produces_of_nil_path (run : DirectCallProducesEvidence c d ids [] goals dict) :
    RequirementsProduceEnvironment c d ids goals dict := by
  cases run with
  | intro path layout produced =>
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp path.symm
    simpa [layout, coercionRequirementIds] using produced

theorem direct_dictionary_eq (ledger : RequirementIdsUnique c) (ok : directLayoutOK goals ids path)
    (a : DirectCallProducesEvidence c d ids path goals left) (b : DirectCallProducesEvidence c d ids path goals right) :
    left = right := by
  rcases directLayoutOK_iff.mp ok with rfl | rfl | unique
  · cases a; cases b; expose_names; cases produces; cases produces_1; rfl
  · exact (dictionary_functional ledger (direct_produces_of_nil_path a) (direct_produces_of_nil_path b)).2
  · have canonical {out} (run : DirectCallProducesEvidence c d ids path goals out) :
        RequirementsProduceEnvironment c d (ids.filter (fun i => decide (i ∉ coercionRequirementIds path))) goals out := by
      cases run with
      | intro eq layout produced =>
        rw [eq, coercionRequirementIds_append, layout, filter_middle (layout ▸ unique)]
        exact produced
    exact (dictionary_functional ledger (canonical a) (canonical b)).2

private theorem variable_action {σ τ : Substitution} (t : Ty) (eq : σ.apply t = τ.apply t)
    (mem : x ∈ t.freeVariables) : σ.apply (.variable x) = τ.apply (.variable x) := by
  induction t with
  | «variable» y => obtain rfl : x = y := by simpa [Ty.freeVariables] using mem
                    exact eq
  | parameter | constructor | error => simp [Ty.freeVariables] at mem
  | application _ _ l r | function _ _ l r | product _ _ l r | mapping _ _ l r =>
    injection eq with left right
    simp at mem
    exact mem.elim (l left) (r right)
  | proxy _ ih | comptime _ ih => injection eq with e; exact ih e mem

theorem local_selection_lookup_eq (good : binderOK binder)
    (a : LocalSchemeRuntimeSelection c binder ty ids σ) (b : LocalSchemeRuntimeSelection c binder ty ids τ) (x : TypeVarId) :
    σ.lookup? x = τ.lookup? x := by
  have domain := (a.exact.mem_domain_iff x).trans (b.exact.mem_domain_iff x).symm
  by_cases mem : x ∈ binder.scheme.quantified
  · have act := variable_action binder.scheme.body (a.result.trans b.result.symm) (binderOK_iff.mp good x mem)
    have has₁ := (a.exact.mem_domain_iff x).mpr mem
    have has₂ := domain.mp has₁
    cases l : σ.lookup? x <;> cases r : τ.lookup? x
    · rfl
    · exact ((Substitution.lookup?_eq_none_iff_not_mem_domain _ _ |>.mp l) has₁).elim
    · exact ((Substitution.lookup?_eq_none_iff_not_mem_domain _ _ |>.mp r) has₂).elim
    · simpa only [Substitution.apply, l, r, Option.getD_some, Option.some.injEq] using act
  · rw [(Substitution.lookup?_eq_none_iff_not_mem_domain _ _).mpr (mem ∘ (a.exact.mem_domain_iff x).mp),
        (Substitution.lookup?_eq_none_iff_not_mem_domain _ _).mpr (mem ∘ (b.exact.mem_domain_iff x).mp)]

private theorem evidence_action {σ τ : Substitution}
    (eq : TypedTraitResolution.applySubstitution σ = TypedTraitResolution.applySubstitution τ) (tree : TraitEvidence) :
    FlexibleSubstitution.applyTraitEvidence σ tree = FlexibleSubstitution.applyTraitEvidence τ tree := by
  cases tree with
  | assumption => simp [FlexibleSubstitution.applyTraitEvidence, eq]
  | implementation _ _ children =>
    simp only [FlexibleSubstitution.applyTraitEvidence, eq]
    congr 1
    exact List.map_congr_left fun child _ => evidence_action eq child
termination_by sizeOf tree
decreasing_by simp_wf; decreasing_trivial

theorem generalized_action_eq {g : GeneralizedClosure} (good : binderOK g.binder)
    (a : LocalSchemeRuntimeInstantiation c d g.binder ty ids σ produced)
    (b : LocalSchemeRuntimeInstantiation c d g.binder ty ids τ produced) :
    g.instantiate σ (produced ++ d.applySubstitution σ) = g.instantiate τ (produced ++ d.applySubstitution τ) := by
  have lookup := local_selection_lookup_eq good a.toSelection b.toSelection
  have types := funext (CoreLowering.CallableAncestryProfiles.SourceComposition.apply_lookup_congr lookup)
  have goals : TypedTraitResolution.applySubstitution σ = TypedTraitResolution.applySubstitution τ := by
    funext goal; simp only [TypedTraitResolution.applySubstitution, types]
  have dict : d.applySubstitution σ = d.applySubstitution τ := by
    apply List.map_congr_left
    intro entry _
    simp only [goals, evidence_action goals]
  rw [dict]
  exact CoreLowering.CallableFlexibleSubstitutionAgreement.instantiate_congr lookup _ _

abbrev MethodLaw (p : Program) : Prop := ∀ {c d t m args ids b₁ b₂ e₁ e₂}, DispatchFrame p c d →
  MethodSelected p c d t m args ids b₁ e₁ → MethodSelected p c d t m args ids b₂ e₂ → b₁ = b₂ ∧ e₁ = e₂

abbrev FromIntegerLaw (p : Program) : Prop := ∀ {c d id} {ty : Ty} {b₁ b₂ e₁ e₂}, DispatchFrame p c d →
  ¬ ty.IntegerLiteralCarrier → FromIntegerMethodSelected p c d id ty b₁ e₁ →
  FromIntegerMethodSelected p c d id ty b₂ e₂ → b₁ = b₂ ∧ e₁ = e₂

theorem selectionLaws (method : MethodLaw p) (fromInteger : FromIntegerLaw p) : SelectionLaws p where
  method := method
  fromInteger := fromInteger
  direct frame _ ok := direct_dictionary_eq frame.ledger ok
  generalized _ good _ _ := generalized_action_eq good

end Solcore.Prove.Determinism
