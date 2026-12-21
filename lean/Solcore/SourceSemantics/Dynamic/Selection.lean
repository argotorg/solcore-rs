import Solcore.SourceSemantics.Internal.Substitution.StructuralLaws

/-! Catalog admission and equality of method selections from one ordered ledger. -/
namespace Solcore.SourceSemantics.Dynamic.MethodSelection
open Frontend Frontend.SourceInference TypeSystem
open StructuralSubstitution (eq_of_mem_of_mapped_nodup)

mutual
  theorem closes_functional {caller : EvidenceEnvironment} {openTree first second : TraitEvidence}
      (left : EvidenceCloses caller openTree first) (right : EvidenceCloses caller openTree second) : first = second := by
    cases left with
    | assumption first => cases right with | assumption second => exact first.functional second
    | implementation premises =>
      cases right with
      | implementation others => exact congrArg (TraitEvidence.implementation _ _) (closes_spine_functional premises others)

  theorem closes_spine_functional {caller : EvidenceEnvironment} {openTrees first second : List TraitEvidence}
      (left : Forall₂ (EvidenceCloses caller) openTrees first) (right : Forall₂ (EvidenceCloses caller) openTrees second) : first = second := by
    cases left with
    | nil => cases right; rfl
    | cons head tail =>
      cases right with
      | cons otherHead otherTail => rw [closes_functional head otherHead, closes_spine_functional tail otherTail]
end

theorem requirement_functional {id : RequirementId} (ids : RequirementIdsUnique c)
    (first : RequirementProducesEvidence c d id g a) (second : RequirementProducesEvidence c d id g' b) :
    g = g' ∧ a = b := by
  cases first with
  | intro mem pred rep _ close _ =>
    cases second with
    | intro mem' pred' rep' _ close' _ =>
      cases ids.contains_unique mem mem'
      cases rep.functional rep'
      exact ⟨pred.symm.trans pred', closes_functional close close'⟩

theorem dictionary_functional (ledger : RequirementIdsUnique c)
    (first : RequirementsProduceEnvironment c d ids gs a) (second : RequirementsProduceEnvironment c d ids gs' b) :
    gs = gs' ∧ a = b := by
  induction first generalizing gs' b with
  | nil => cases second; exact ⟨rfl, rfl⟩
  | cons head _ ih =>
    cases second with
    | cons other tail =>
      obtain ⟨rfl, rfl⟩ := requirement_functional ledger head other
      obtain ⟨rfl, rfl⟩ := ih tail
      exact ⟨rfl, rfl⟩

theorem at_occurrence {a b : TypeSystem.ParameterSubstitution} {parameter : TypeParameterId}
    {type : TypeSystem.Ty} (occurs : TypeSystem.TypeParameterOccurs parameter type)
    (same : a.apply type = b.apply type) :
    (a.lookup? parameter).getD (.parameter parameter) = (b.lookup? parameter).getD (.parameter parameter) := by
  induction type with
  | «variable» _ | constructor _ | error => cases occurs
  | parameter found => cases occurs; exact same
  | application left right leftIH rightIH
  | function left right leftIH rightIH
  | product left right leftIH rightIH
  | mapping left right leftIH rightIH =>
    simp only [TypeSystem.ParameterSubstitution.apply, Ty.application.injEq, Ty.function.injEq,
      Ty.product.injEq, Ty.mapping.injEq] at same
    rcases occurs with occurs | occurs
    · exact leftIH occurs same.1
    · exact rightIH occurs same.2
  | proxy inner ih | comptime inner ih =>
    simp only [TypeSystem.ParameterSubstitution.apply, Ty.proxy.injEq, Ty.comptime.injEq] at same
    exact ih occurs same

theorem predicate_occurrence {a b : TypeSystem.ParameterSubstitution} {parameter : TypeParameterId}
    {predicate : ProgramPredicate} (occurs : TypeParameterOccursInPredicate parameter predicate)
    (same : ProgramPredicate.applyParameters a predicate = ProgramPredicate.applyParameters b predicate) :
    (a.lookup? parameter).getD (.parameter parameter) = (b.lookup? parameter).getD (.parameter parameter) := by
  rcases occurs with subject | ⟨argument, member, occurs⟩
  · exact at_occurrence subject (congrArg (fun p : ProgramPredicate => p.subject) same)
  · have arguments := congrArg (fun p : ProgramPredicate => p.arguments) same
    change predicate.arguments.map a.apply = predicate.arguments.map b.apply at arguments
    exact at_occurrence occurs ((List.map_inj_left.mp arguments) argument member)

theorem ordered_eq {a b : TypeSystem.ParameterSubstitution}
    (domain : a.map Prod.fst = b.map Prod.fst) (unique : (a.map Prod.fst).Nodup)
    (agrees : ∀ parameter ∈ a.map Prod.fst,
      (a.lookup? parameter).getD (.parameter parameter) = (b.lookup? parameter).getD (.parameter parameter)) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons head rest ih =>
    rcases head with ⟨parameter, value⟩
    cases b with
    | nil => simp at domain
    | cons other tail =>
      rcases other with ⟨other, replacement⟩
      simp only [List.map_cons, List.cons.injEq] at domain
      rcases domain with ⟨rfl, domain⟩
      have values := agrees parameter (by simp)
      simp only [TypeSystem.ParameterSubstitution.lookup?, ite_true, Option.getD_some] at values
      subst replacement
      congr 1
      apply ih domain (List.nodup_cons.mp unique).2
      intro key member
      have ne : parameter ≠ key := by
        intro same
        subst key
        exact (List.nodup_cons.mp unique).1 member
      have same := agrees key (by simp [member])
      simpa only [TypeSystem.ParameterSubstitution.lookup?, ne, ite_false] using same

def occursOK (i : ProgramImplementationSignature) : Bool :=
  i.parameters.all fun x => (i.head :: i.wherePredicates).any fun g =>
    (TypedTraitResolution.predicateParameters g).contains x

def selectionOK (p : Program) : Bool :=
  decide ((p.signatures.implementations.map (·.id)).Nodup ∧
    (p.signatures.traits.map (·.id)).Nodup ∧ (p.methods.map (·.id)).Nodup) &&
    p.signatures.implementations.all fun i => decide (i.methods.map (·.name)).Nodup && occursOK i

structure Facts (p : Program) : Prop where
  implementations : (p.signatures.implementations.map (·.id)).Nodup
  traits : (p.signatures.traits.map (·.id)).Nodup
  definitions : (p.methods.map (·.id)).Nodup
  names : ∀ i ∈ p.signatures.implementations, (i.methods.map (·.name)).Nodup
  parameters : ∀ i ∈ p.signatures.implementations, ∀ x ∈ i.parameters,
    ∃ g ∈ i.head :: i.wherePredicates, TypeParameterOccursInPredicate x g

theorem facts (check : selectionOK p) : Facts p := by
  simp only [selectionOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at check
  obtain ⟨⟨a,b,c⟩, each⟩ := check
  refine ⟨a,b,c, fun i mem => (each i mem).1, ?_⟩
  intro i mem
  simpa [occursOK, TypedTraitResolution.mem_predicateParameters_iff,
    TypedTraitResolution.ParameterOccursInPredicate, TypeParameterOccursInPredicate] using (each i mem).2

theorem substitution_eq {i : ProgramImplementationSignature} {σ τ : ParameterSubstitution}
    (occurs : ∀ x ∈ i.parameters, ∃ g ∈ i.head :: i.wherePredicates, TypeParameterOccursInPredicate x g)
    (a : ImplementationHeadDetermines i goal σ) (b : ImplementationHeadDetermines i goal τ)
    (children : i.wherePredicates.map (ProgramPredicate.applyParameters σ) =
                i.wherePredicates.map (ProgramPredicate.applyParameters τ)) : σ = τ := by
  apply ordered_eq (a.1.trans b.1.symm)
  · rw [a.1]; exact a.2.1.parameters_nodup
  · intro x mem
    obtain ⟨g, member, occ⟩ := occurs x (a.1 ▸ mem)
    apply predicate_occurrence occ
    rcases List.mem_cons.mp member with rfl | tail
    · exact a.2.2.trans b.2.2.symm
    · exact List.map_inj_left.mp children g tail

private theorem primary_eq (ledger : RequirementIdsUnique c)
    (a : RequirementSelectsMethod p c caller rid g name defn t)
    (b : RequirementSelectsMethod p c caller rid g' name defn' t') : g = g' ∧ t = t' := by
  cases a with | intro x _ => cases b with | intro y _ => exact requirement_functional ledger x y

private theorem instance_eq (cat : Facts p)
    (left : TraitMethodInstantiates p i m tr defn σ a) (right : TraitMethodInstantiates p i m tr other σ b) :
    defn = other ∧ a = b := by
  cases left with | intro _ _ _ _ mem id _ _ _ src ty ctx =>
    cases right with | intro _ _ _ _ mem' id' _ _ _ src' ty' ctx' =>
      cases eq_of_mem_of_mapped_nodup cat.definitions mem mem' (id.trans id'.symm)
      refine ⟨rfl, ?_⟩
      cases a; cases b
      congr 1 <;> first | exact ctx.trans ctx'.symm | exact src.trans src'.symm | exact ty.trans ty'.symm

theorem method_functional_of_facts (cat : Facts p) (ledger : RequirementIdsUnique c)
    (left : MethodSelected p c caller traitName name tys ids b d)
    (right : MethodSelected p c caller otherName name tys ids b' d') : b = b' ∧ d = d' := by
  cases left with
  | intro sel shape im tm _ gt head mm mn _ req inst des _ =>
    cases right with
    | intro sel' shape' im' tm' _ gt' head' mm' mn' _ req' inst' des' _ =>
      obtain ⟨rfl, rfl⟩ := primary_eq ledger sel sel'
      obtain ⟨_, eq⟩ := shape
      obtain ⟨_, eq'⟩ := shape'
      have iid := (TraitEvidence.implementation.inj (eq.symm.trans eq')).2.1
      cases eq_of_mem_of_mapped_nodup cat.implementations im im' (ProgramImplId.declaration.inj iid)
      cases eq_of_mem_of_mapped_nodup cat.traits tm tm' (ProgramTraitId.declaration.inj (gt.symm.trans gt'))
      cases eq_of_mem_of_mapped_nodup (cat.names _ im) mm mm' (mn.trans mn'.symm)
      cases substitution_eq (cat.parameters _ im) head head' (des.where_goals.trans des'.where_goals.symm)
      cases (dictionary_functional ledger req req').2
      obtain ⟨rfl, body⟩ := instance_eq cat inst inst'
      exact ⟨body, Option.some.inj (des.dictionary.symm.trans des'.dictionary)⟩

theorem method_functional (admitted : selectionOK p) (ledger : RequirementIdsUnique c)
    (left : MethodSelected p c caller traitName name tys ids b d)
    (right : MethodSelected p c caller otherName name tys ids b' d') : b = b' ∧ d = d' :=
  method_functional_of_facts (facts admitted) ledger left right

theorem integer_functional (admitted : selectionOK p) (ledger : RequirementIdsUnique c)
    (left : FromIntegerMethodSelected p c caller rid ty b d)
    (right : FromIntegerMethodSelected p c caller rid ty b' d') : b = b' ∧ d = d' := by
  have cat := facts admitted
  cases left with
  | intro sel shape im head mm mn dm di _ _ src result ctx des _ =>
    cases right with
    | intro sel' shape' im' head' mm' mn' dm' di' _ _ src' result' ctx' des' _ =>
      cases (primary_eq ledger sel sel').2
      obtain ⟨_, eq⟩ := shape
      obtain ⟨_, eq'⟩ := shape'
      have iid := (TraitEvidence.implementation.inj (eq.symm.trans eq')).2.1
      cases eq_of_mem_of_mapped_nodup cat.implementations im im' (ProgramImplId.declaration.inj iid)
      cases eq_of_mem_of_mapped_nodup (cat.names _ im) mm mm' (mn.trans mn'.symm)
      cases eq_of_mem_of_mapped_nodup cat.definitions dm dm' (di.trans di'.symm)
      cases substitution_eq (cat.parameters _ im) head head' (des.where_goals.trans des'.where_goals.symm)
      refine ⟨?_, Option.some.inj (des.dictionary.symm.trans des'.dictionary)⟩
      cases b; cases b'
      congr 1 <;> first | exact ctx.trans ctx'.symm | exact src.trans src'.symm | exact result.trans result'.symm

end Solcore.SourceSemantics.Dynamic.MethodSelection
