import Solcore.Prove.Determinism.Preservation
import Solcore.Prove.Determinism.Operators
import Solcore.Prove.Determinism.Patterns
import Solcore.Prove.Determinism.Views
import Solcore.SourceSemantics.CoreLowering.Internal.Callable.CallEvidence

/-! Inputs to success comparison and the evidence facts already fixed by a ledger. -/
namespace Solcore.Prove.Determinism

open Frontend Frontend.SourceInference SourceSemantics SourceSemantics.Dynamic

/-- Admission of every catalog body and the identities used by dispatch. -/
structure ComparisonCatalog (p : Program) : Prop where
  bodies : catalogBodiesOK p
  functions : (p.functions.map (·.body.owner)).Nodup
  selection : MethodSelection.selectionOK p

theorem ComparisonCatalog.traits (cat : ComparisonCatalog p) : (p.signatures.traits.map (·.id)).Nodup := (MethodSelection.facts cat.selection).traits

theorem ComparisonCatalog.of_programOK (h : programOK p) : ComparisonCatalog p :=
  ⟨catalogBodiesOK_of_programOK h, (programOK_sound h).functionOwners, (programOK_sound h).selectionOK⟩

structure DispatchFrame (p : Program) (c : SourceSemantics.Context) (d : EvidenceEnvironment) : Prop where
  signatures : c.signatures = p.signatures
  ledger : RequirementIdsUnique c
  valid : d.Valid c.signatures.resolutionRules

structure RunFrame (p : Program) (c : SourceSemantics.Context) (d : EvidenceEnvironment) (s : TypedSource) : Prop
    extends FrameAdmitted p c s where
  valid : d.Valid c.signatures.resolutionRules

theorem RunFrame.dispatch (f : RunFrame p c d s) : DispatchFrame p c d := ⟨f.signatures, f.ledger, f.valid⟩

theorem RunFrame.extend (f : RunFrame p c d s) (ext : RuntimeContextFields c c') : RunFrame p c' d s :=
  ⟨f.toFrameAdmitted.extend ext, by simpa only [ext.signatures] using f.valid⟩

/-- Only data consumed by a successful continuation occurs in the conclusions.
The rigid body substitution in method selection is internal to the judgment. -/
structure SelectionLaws (p : Program) : Prop where
  /-- Two calls select the same specialized catalog body and its designated dictionary. -/
  method {c d t m args ids b₁ b₂ e₁ e₂} : DispatchFrame p c d →
    MethodSelected p c d t m args ids b₁ e₁ → MethodSelected p c d t m args ids b₂ e₂ →
    b₁ = b₂ ∧ e₁ = e₂
  /-- The literal falls through to the builtin Int trait's method. -/
  fromInteger {c d id} {ty : TypeSystem.Ty} {b₁ b₂ e₁ e₂} : DispatchFrame p c d → ¬ ty.IntegerLiteralCarrier →
    FromIntegerMethodSelected p c d id ty b₁ e₁ → FromIntegerMethodSelected p c d id ty b₂ e₂ →
    b₁ = b₂ ∧ e₁ = e₂
  /-- The signature segment produces the same dictionary for every valid cut. -/
  direct {c d ids path i e₁ e₂} : DispatchFrame p c d → SourceSemantics.DeclarationInstantiation.Valid c i →
    directLayoutOK i.predicates ids path →
    DirectCallProducesEvidence c d ids path i.predicates e₁ → DirectCallProducesEvidence c d ids path i.predicates e₂ →
    e₁ = e₂
  /-- The unique ledger already fixes the produced prefix. Only the fully
  instantiated closure is observed by the coercion path. -/
  generalized {c d ty ids σ τ produced} {g : GeneralizedClosure} :
    DispatchFrame p c d → binderOK g.binder → sourceOK g.source → RuntimeContextFields g.definitionContext c →
    LocalSchemeRuntimeInstantiation c d g.binder ty ids σ produced → LocalSchemeRuntimeInstantiation c d g.binder ty ids τ produced →
    g.instantiate σ (produced ++ d.applySubstitution σ) = g.instantiate τ (produced ++ d.applySubstitution τ)

theorem requirement_functional {id : RequirementId} (ids : RequirementIdsUnique c)
    (first : RequirementProducesEvidence c d id g a) (second : RequirementProducesEvidence c d id g' b) :
    g = g' ∧ a = b := by
  cases first with
  | intro mem pred rep _ close _ =>
    cases second with
    | intro mem' pred' rep' _ close' _ =>
      cases ids.contains_unique mem mem'
      cases rep.functional rep'
      exact ⟨pred.symm.trans pred', CoreLowering.CallableEvidenceEnvironment.closes_functional close close'⟩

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

theorem function_instance_eq (catalog : ComparisonCatalog p)
    (first : FunctionInstantiates p i a) (second : FunctionInstantiates p i b) : a = b := by
  cases first with
  | intro _ mem decl owner _ src result ctx =>
    cases second with
    | intro _ mem' decl' owner' _ src' result' ctx' =>
      have same := StructuralSubstitution.eq_of_mem_of_mapped_nodup catalog.functions mem mem'
        ((owner.trans decl.symm).trans (decl'.trans owner'.symm))
      cases same
      cases a; cases b; congr
      · exact ctx.trans ctx'.symm
      · exact src.trans src'.symm
      · exact result.trans result'.symm

private theorem method_header (h : MethodSelected p c d t m args ids b e) :
    ∃ id rest goal tree, ∃ trait : ProgramTraitSignature, ids = id :: rest ∧ RequirementProducesEvidence c d id goal tree ∧
      trait ∈ p.signatures.traits ∧ goal.trait = .declaration trait.id ∧ trait.name = t := by
  cases h
  expose_names
  cases selects
  exact ⟨_, _, _, _, _, rfl, by assumption, by assumption, by assumption, by assumption⟩

theorem method_trait_eq (catalog : ComparisonCatalog p) (ledger : RequirementIdsUnique c)
    (a : MethodSelected p c d t m args ids b e) (b' : MethodSelected p c d t' m args ids b₂ e₂) : t = t' := by
  obtain ⟨_, _, _, _, _, rfl, row, mem, goal, rfl⟩ := method_header a
  obtain ⟨_, _, _, _, _, eq, row', mem', goal', rfl⟩ := method_header b'
  cases eq
  cases (requirement_functional ledger row row').1
  exact congrArg ProgramTraitSignature.name (StructuralSubstitution.eq_of_mem_of_mapped_nodup catalog.traits mem mem'
    (ProgramTraitId.declaration.inj (goal.symm.trans goal')))

theorem owned_eq (a : OrdinaryRequirementLayout ids path xs) (b : OrdinaryRequirementLayout ids path ys) : xs = ys :=
  List.append_cancel_right (a.symm.trans b)

theorem captured_eq (src : sourceOK s) (a : GeneralizedClosureCaptures c s env binder init f)
    (b : GeneralizedClosureCaptures c s env binder init g) : f = g := by
  cases a with
  | directLambda mem form =>
    cases b with
    | directLambda mem' form' =>
      cases expression_eq src mem mem'
      cases form.symm.trans form'
      rfl

theorem roots_eq (a : StatementRoots roots xs) (b : StatementRoots roots ys) : xs = ys :=
  a.filterMap_eq.symm.trans b.filterMap_eq

/-- A pointwise child hypothesis leaves the competing outputs universally quantified. -/
abbrev Agrees (r : α → Heap → Prop) (v : α) (k : Heap) : Prop :=
  ∀ {w l}, r w l → v = w ∧ k = l

abbrev AgreesFrom (r : SourceSemantics.Context → α → Heap → Prop) (c : SourceSemantics.Context) (v : α) (k : Heap) : Prop :=
  ∀ {c' w l}, r c' w l → c = c' ∧ v = w ∧ k = l

end Solcore.Prove.Determinism
