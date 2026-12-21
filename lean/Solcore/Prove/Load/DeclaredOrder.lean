import Solcore.SourceSemantics.Instantiation

/-! A declaration instantiation's substitution in its declaration's parameter order, and why that
keeps its meaning: under an exact substitution the reordered one is exact at the same parameters
and looks up, so instantiates, every parameter alike. -/

set_option autoImplicit false

namespace Solcore.Prove.Load
open TypeSystem

/-- A substitution listed in its declaration's parameter order, as a SAIL document writes it. -/
def declaredOrder (parameters : List TypeParameterId) (substitution : ParameterSubstitution) :
    ParameterSubstitution :=
  parameters.filterMap fun p => (substitution.lookup? p).map (p, ·)

namespace DeclaredOrder

theorem mem_of_lookup? : ∀ {s : ParameterSubstitution} {p : TypeParameterId} {v : Ty},
    s.lookup? p = some v → (p, v) ∈ s
  | [], _, _, h => by simp [ParameterSubstitution.lookup?] at h
  | (q, w) :: rest, p, v, h => by
      unfold ParameterSubstitution.lookup? at h
      split at h
      · cases h; subst_vars; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_of_lookup? h)

theorem lookup?_isSome : ∀ {s : ParameterSubstitution} {p : TypeParameterId},
    p ∈ s.map Prod.fst → (s.lookup? p).isSome
  | [], _, h => by simp at h
  | (q, w) :: rest, p, h => by
      unfold ParameterSubstitution.lookup?
      split
      · rfl
      · rename_i differ
        have : p ∈ rest.map Prod.fst := by
          rcases List.mem_cons.mp h with same | member
          · exact absurd same.symm differ
          · exact member
        exact lookup?_isSome this

theorem lookup?_none : ∀ {s : ParameterSubstitution} {p : TypeParameterId},
    p ∉ s.map Prod.fst → s.lookup? p = none
  | [], _, _ => rfl
  | (q, w) :: rest, p, h => by
      unfold ParameterSubstitution.lookup?
      split
      · rename_i same; exact absurd (List.mem_cons.mpr (.inl same.symm)) h
      · exact lookup?_none fun member => h (List.mem_cons_of_mem _ member)

/-- Every entry of the reordered substitution is an entry of the original. -/
theorem mem {parameters : List TypeParameterId} {s : ParameterSubstitution}
    {p : TypeParameterId} {v : Ty} (h : (p, v) ∈ declaredOrder parameters s) : (p, v) ∈ s := by
  unfold declaredOrder at h
  obtain ⟨q, _, hq⟩ := List.mem_filterMap.mp h
  cases found : s.lookup? q with
  | none => simp [found] at hq
  | some w =>
      simp [found] at hq
      obtain ⟨rfl, rfl⟩ := hq
      exact mem_of_lookup? found

theorem lookup?_filterMap (f : TypeParameterId → Option Ty) :
    ∀ {parameters : List TypeParameterId}, parameters.Nodup → ∀ p,
      ParameterSubstitution.lookup? (parameters.filterMap fun q => (f q).map (q, ·)) p =
        if p ∈ parameters then f p else none
  | [], _, p => by simp [ParameterSubstitution.lookup?]
  | q :: rest, nodup, p => by
      have tail := lookup?_filterMap f (List.nodup_cons.mp nodup).2 p
      have fresh := (List.nodup_cons.mp nodup).1
      cases fq : f q with
      | none =>
          rw [List.filterMap_cons, fq]
          simp only [Option.map_none]
          rw [tail]
          by_cases same : p = q
          · subst same; simp [fresh, fq]
          · simp [same]
      | some w =>
          rw [List.filterMap_cons, fq]
          simp only [Option.map_some]
          unfold ParameterSubstitution.lookup?
          by_cases same : q = p
          · subst same; simp [fq]
          · rw [ite_eq_right same, tail]
            have : p ≠ q := fun h => same h.symm
            simp [this]

/-- Under an exact substitution, the reordered one looks up every parameter alike. -/
theorem lookup? {parameters : List TypeParameterId} {s : ParameterSubstitution}
    (exact : SourceSemantics.ParameterSubstitution.Exact s parameters) (p : TypeParameterId) :
    (declaredOrder parameters s).lookup? p = s.lookup? p := by
  unfold declaredOrder
  rw [lookup?_filterMap _ exact.parameters_nodup]
  by_cases member : p ∈ parameters
  · rw [ite_eq_left member]
  · rw [ite_eq_right member]
    refine (lookup?_none fun inDomain => member ?_).symm
    exact exact.domain_permutation.mem_iff.mp inDomain

theorem apply_congr {s t : ParameterSubstitution} (same : ∀ p, s.lookup? p = t.lookup? p) :
    ∀ ty : Ty, s.apply ty = t.apply ty
  | .variable _ => rfl
  | .parameter p => by simp [ParameterSubstitution.apply, same p]
  | .constructor _ => rfl
  | .application f a => by simp [ParameterSubstitution.apply, apply_congr same f, apply_congr same a]
  | .function a b => by simp [ParameterSubstitution.apply, apply_congr same a, apply_congr same b]
  | .product a b => by simp [ParameterSubstitution.apply, apply_congr same a, apply_congr same b]
  | .mapping a b => by simp [ParameterSubstitution.apply, apply_congr same a, apply_congr same b]
  | .proxy a => by simp [ParameterSubstitution.apply, apply_congr same a]
  | .comptime a => by simp [ParameterSubstitution.apply, apply_congr same a]
  | .error => rfl

/-- Under an exact substitution, the reordered one instantiates every type alike. -/
theorem apply {parameters : List TypeParameterId} {s : ParameterSubstitution}
    (exact : SourceSemantics.ParameterSubstitution.Exact s parameters) (ty : Ty) :
    (declaredOrder parameters s).apply ty = s.apply ty :=
  apply_congr (lookup? exact) ty

theorem domain {parameters : List TypeParameterId} {s : ParameterSubstitution}
    (covered : ∀ p ∈ parameters, (s.lookup? p).isSome) :
    (declaredOrder parameters s).map Prod.fst = parameters := by
  induction parameters with
  | nil => rfl
  | cons q rest ih =>
      have some := covered q List.mem_cons_self
      obtain ⟨w, found⟩ := Option.isSome_iff_exists.mp some
      unfold declaredOrder at ih ⊢
      rw [List.filterMap_cons, found]
      simp only [Option.map_some, List.map_cons]
      rw [ih fun p member => covered p (List.mem_cons_of_mem _ member)]

/-- The reordered substitution is exact at the declaration's parameters, in their order. -/
theorem exact {parameters : List TypeParameterId} {s : ParameterSubstitution}
    (exact : SourceSemantics.ParameterSubstitution.Exact s parameters) :
    SourceSemantics.ParameterSubstitution.Exact (declaredOrder parameters s) parameters := by
  refine ⟨exact.parameters_nodup, ?_⟩
  have covered : ∀ p ∈ parameters, (s.lookup? p).isSome := fun p member =>
    lookup?_isSome (exact.domain_permutation.mem_iff.mpr member)
  unfold SourceSemantics.ParameterSubstitution.domain
  rw [domain covered]

/-- A valid instantiation stays valid with its substitution in its function's parameter order:
the published body's instantiations are valid wherever the checked body's are. -/
theorem valid {context : SourceSemantics.Context}
    {f : Frontend.SourceInference.DeclarationInstantiation}
    (valid : SourceSemantics.DeclarationInstantiation.Valid context f) :
    ∃ signature ∈ context.signatures.functions, signature.id = f.declaration ∧
      SourceSemantics.DeclarationInstantiation.Valid context
        { f with parameterSubstitution :=
            declaredOrder signature.scheme.parameters f.parameterSubstitution } := by
  cases valid with
  | intro signature member declaration exact' range type predicates parameterComptime
      returnComptime =>
    refine ⟨signature, member, declaration.symm, .intro signature member declaration
      (DeclaredOrder.exact exact') (fun p r entry => range p r (mem entry)) ?_ ?_
      parameterComptime returnComptime⟩
    · show f.type = _
      rw [apply exact']; exact type
    · show f.predicates = _
      have same : (declaredOrder signature.scheme.parameters f.parameterSubstitution).apply =
          f.parameterSubstitution.apply := funext (apply exact')
      rw [predicates]
      unfold Frontend.ProgramPredicate.applyParameters
      simp only [same]

end DeclaredOrder
end Solcore.Prove.Load
