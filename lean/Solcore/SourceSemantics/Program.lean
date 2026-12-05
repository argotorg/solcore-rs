import Solcore.SourceSemantics.Graph
import Solcore.SourceSemantics.Ownership
import Solcore.SourceSemantics.Static

/-!
# Whole programs

A source program and its validity. Main declarations: `Program`, `Program.ofChecked`,
`BodyDefinition`, `FunctionDefinition`, `MethodDefinition`, `ProgramWellFormed`.
-/

/-!
Declarative resolved-source declaration bodies and whole programs.

The carriers in this file are forgeable semantic inputs.  Their validity is
defined entirely by the judgments below, not by possession of a frontend
checker result.  Implementation methods are first-class bodies as well as
top-level functions, so trait evidence has a source body to invoke.
-/

set_option autoImplicit false

namespace Solcore.SourceSemantics

open Frontend
open Frontend.SourceInference

/-- A primary requirement occurrence retained by a source prefix is also
retained by every append-only typing-source extension. -/
theorem TypingSourceExtends.primaryRequirementOccursAt
    {before after : TypedSource} {occurrence : NodeId}
    {requirement : RequirementId}
    (extension : TypingSourceExtends before after)
    (occurs : PrimaryRequirementOccursAt before occurrence requirement) :
    PrimaryRequirementOccursAt after occurrence requirement := by
  unfold PrimaryRequirementOccursAt primaryRequirementOccurrences at occurs ⊢
  rcases List.mem_flatMap.mp occurs with
    ⟨node, nodeMember, occurrenceMember⟩
  exact List.mem_flatMap.mpr
    ⟨node, extension.nodes_prefix.subset nodeMember, occurrenceMember⟩

/-- A resolved body together with all retained metadata needed by static and
dynamic source semantics. -/
structure BodyDefinition where
  owner : Resolved.DeclarationId
  type : TypeSystem.Ty
  resultType : TypeSystem.Ty
  returnComptime : Bool := false
  solvedRequirements : List SolvedRequirement
  source : TypedSource
  deriving Repr

namespace BodyDefinition

/-- Forget the algorithmic substitution from a forgeable checked-function
carrier while retaining all proof-relevant resolved source data. -/
def ofChecked (function : CheckedFunction) : BodyDefinition := {
  owner := function.declaration
  type := function.type
  resultType := function.inferredBodyType
  returnComptime := function.returnComptime
  solvedRequirements := function.solvedRequirements
  source := function.typedBody
}

end BodyDefinition

/-- A top-level function definition. -/
structure FunctionDefinition where
  body : BodyDefinition
  deriving Repr

/-- A loaded implementation supplies its head superclasses at the end of its primary
proof. A native definition retains the exact resolver input used by its producer. -/
inductive MethodHeaderRecipe where
  | primarySuffix
  | native (rules : List ProgramImplRule)
  deriving Repr

/-- A cataloged implementation method with an independently validated body. -/
structure MethodDefinition where
  withHeader ::
  id : ProgramImplMethodId
  body : BodyDefinition
  headerRecipe : MethodHeaderRecipe := .primarySuffix
  deriving Repr

/-- SAIL definitions use the superclass proof positions supplied by their document. -/
def MethodDefinition.mk (id : ProgramImplMethodId) (body : BodyDefinition) : MethodDefinition :=
  { id, body }

/-- Semantic whole-program body catalog. -/
structure Program where
  signatures : ProgramSignatures
  functions : List FunctionDefinition
  methods : List MethodDefinition
  deriving Repr

/-- Base assumptions for one generic declaration body. -/
def declarationContext (signatures : ProgramSignatures)
    (owner : Resolved.DeclarationId)
    (parameters : List TypeSystem.TypeParameterId)
    (assumptions : List ProgramPredicate)
    (requirements : List SolvedRequirement) : Context :=
  (((((Context.ofSignatures signatures).forDeclaration owner parameters)
    |>.withAssumptions assumptions)
    |>.withSolvedRequirements requirements)
    |>.withResidualTypeVariables)

/-- One solved row is valid for a whole source either as ordinary evidence in
the declaration context or as an assumption template with a primary use
scoped by its owning generalized initializer.  `RequirementOwnership`
separately makes the primary use unique at the body boundary. -/
inductive ScopedRequirementEntryValid (context : Context)
    (source : TypedSource) (row : SolvedRequirement) : Prop where
  | ordinary
      (not_template : row.id ∉ sourceLocalSchemeTemplateIds source)
      (valid : SolvedRequirementValid context row) :
      ScopedRequirementEntryValid context source row
  | template
      (scopeProof : LocalSchemeTemplateRowScoped source row) :
      ScopedRequirementEntryValid context source row

/-- A whole-body requirement ledger separates declaration-wide evidence from
qualified local-scheme templates.  Template identities are source-unique,
each ledger row obeys its corresponding validation mode, and every declared
template owner has a retained row. -/
structure ScopedRequirementLedgerWellFormed (context : Context)
    (source : TypedSource) : Prop where
  idsUnique : RequirementIdsUnique context
  templateOwnership : LocalSchemeTemplateOwnership source
  entriesValid :
    ∀ row, row ∈ context.solvedRequirements →
      ScopedRequirementEntryValid context source row
  templatesComplete :
    ∀ owner, ContainsLocalSchemeTemplate source owner →
      ∃ row, row ∈ context.solvedRequirements ∧
        row.id = owner.requirement.templateRequirement

/-- The part of a solved-requirement ledger that must survive at runtime.
Stable identity uniqueness supports dispatch agreement.  Only
implementation-backed rows need independent semantic validity: assumption
rows are justified by the evidence environment at their use site, while
qualified local-scheme templates are validated at the static body boundary. -/
structure RuntimeRequirementLedgerValid (context : Context) : Prop where
  idsUnique : RequirementIdsUnique context
  implementationEntries :
    ∀ row evidence, row ∈ context.solvedRequirements →
      row.evidence = .implementation evidence →
        SolvedRequirementValid context row

namespace ScopedRequirementLedgerWellFormed

/-- Transport a scoped ledger between contexts with the same signatures,
declaration assumptions, and solved rows.  The remaining context fields are
irrelevant to retained evidence and source-scoped template bookkeeping. -/
theorem transportContext
    {source target : Context} {typedSource : TypedSource}
    (signatures_eq : target.signatures = source.signatures)
    (assumptions_eq : target.assumptions = source.assumptions)
    (solved_eq : target.solvedRequirements = source.solvedRequirements)
    (wellFormed : ScopedRequirementLedgerWellFormed source typedSource) :
    ScopedRequirementLedgerWellFormed target typedSource := by
  refine {
    idsUnique := ?_
    templateOwnership := wellFormed.templateOwnership
    entriesValid := ?_
    templatesComplete := ?_
  }
  · simpa [RequirementIdsUnique, solved_eq] using wellFormed.idsUnique
  · intro row member
    have sourceMember : row ∈ source.solvedRequirements := by
      simpa [solved_eq] using member
    have transportValid (valid : SolvedRequirementValid source row) :
        SolvedRequirementValid target row := by
      cases valid with
      | intro evidenceValid =>
          exact .intro (by
            simpa [signatures_eq, assumptions_eq] using evidenceValid)
    cases wellFormed.entriesValid row sourceMember with
    | ordinary notTemplate valid =>
        exact .ordinary notTemplate (transportValid valid)
    | template scopeProof => exact .template scopeProof
  · intro owner contains
    obtain ⟨row, member, idEq⟩ :=
      wellFormed.templatesComplete owner contains
    exact ⟨row, by simpa [solved_eq] using member, idEq⟩

/-- A non-template ledger row retains ordinary declaration-context evidence
validity. -/
theorem ordinary_valid
    {context : Context} {source : TypedSource}
    (wellFormed : ScopedRequirementLedgerWellFormed context source)
    {row : SolvedRequirement}
    (member : row ∈ context.solvedRequirements)
    (notTemplate : row.id ∉ sourceLocalSchemeTemplateIds source) :
    SolvedRequirementValid context row := by
  cases wellFormed.entriesValid row member with
  | ordinary _ valid => exact valid
  | template scopeProof =>
      exact False.elim (notTemplate scopeProof.template_id_mem)

/-- A ledger row whose identity is owned by a local template has an exact
initializer-scoped primary use. -/
theorem template_scoped
    {context : Context} {source : TypedSource}
    (wellFormed : ScopedRequirementLedgerWellFormed context source)
    {row : SolvedRequirement}
    (member : row ∈ context.solvedRequirements)
    (templateId : row.id ∈ sourceLocalSchemeTemplateIds source) :
    LocalSchemeTemplateRowScoped source row := by
  cases wellFormed.entriesValid row member with
  | ordinary notTemplate _ => exact False.elim (notTemplate templateId)
  | template scopeProof => exact scopeProof

/-- A retained ledger row proves its exact predicate at a primary source
occurrence when every qualified template active at that occurrence is covered
by the local assumption context.  Unlike `requirementValidAt`, this theorem
preserves the row's predicate rather than existentially forgetting it. -/
theorem requirementProvesAt
    {base active : Context} {source : TypedSource}
    {occurrence : NodeId} {row : SolvedRequirement}
    (wellFormed : ScopedRequirementLedgerWellFormed base source)
    (ownership : RequirementOwnership base source)
    (signatures_eq : active.signatures = base.signatures)
    (requirements_eq :
      active.solvedRequirements = base.solvedRequirements)
    (assumptions_mono : base.assumptions ⊆ active.assumptions)
    (covered : TemplateScopeCovered source active occurrence)
    (row_mem : row ∈ base.solvedRequirements)
    (occurs : PrimaryRequirementOccursAt source occurrence row.id) :
    RequirementProves active row.id row.predicate := by
  have activeMember : row ∈ active.solvedRequirements := by
    rw [requirements_eq]
    exact row_mem
  refine ⟨row, ⟨activeMember, rfl⟩, rfl, ?_⟩
  cases wellFormed.entriesValid row row_mem with
  | ordinary _ valid =>
      cases valid with
      | intro evidenceValid =>
          apply SolvedRequirementValid.intro
          simpa [signatures_eq] using
            evidenceValid.weakenAssumptions assumptions_mono
  | template rowScoped =>
      rcases rowScoped.exact_owner with
        ⟨owner, scopedOccurrence, _, _, predicateEq, evidenceEq,
          scopedOccurs, inScope⟩
      have occurrenceEq : scopedOccurrence = occurrence :=
        ownership.primaryOccurrence_unique scopedOccurs occurs
      subst scopedOccurrence
      have assumptionMember :
          owner.requirement.predicate ∈ active.assumptions :=
        covered owner inScope
      apply SolvedRequirementValid.intro
      rw [predicateEq, evidenceEq]
      exact .intro (.assumption _) (.assumption assumptionMember)

/-- A primary requirement is valid at its exact source occurrence when every
qualified template whose initializer scope contains that occurrence is active
in the local assumption context.  Ordinary ledger evidence is transported by
assumption weakening; template evidence is justified by scope coverage. -/
theorem requirementValidAt
    {base active : Context} {source : TypedSource}
    {occurrence : NodeId} {id : RequirementId}
    (wellFormed : ScopedRequirementLedgerWellFormed base source)
    (ownership : RequirementOwnership base source)
    (signatures_eq : active.signatures = base.signatures)
    (requirements_eq :
      active.solvedRequirements = base.solvedRequirements)
    (assumptions_mono : base.assumptions ⊆ active.assumptions)
    (covered : TemplateScopeCovered source active occurrence)
    (occurs : PrimaryRequirementOccursAt source occurrence id) :
    RequirementValid active id := by
  have primaryMember : id ∈ primaryRequirementIds source :=
    primaryRequirementIds_mem_iff_occursAt.mpr ⟨occurrence, occurs⟩
  have ledgerMember : id ∈
      base.solvedRequirements.map (fun requirement => requirement.id) :=
    (ownership.primary_mem_iff_ledger id).mp primaryMember
  rcases List.mem_map.mp ledgerMember with
    ⟨row, rowMember, rowIdEq⟩
  have rowOccurs :
      PrimaryRequirementOccursAt source occurrence row.id := by
    simpa [rowIdEq] using occurs
  refine ⟨row.predicate, ?_⟩
  simpa [rowIdEq] using
    (wellFormed.requirementProvesAt ownership signatures_eq requirements_eq
      assumptions_mono covered rowMember rowOccurs)

/-- Pointwise source ownership lifts `requirementValidAt` to every stable
requirement identity attached at one occurrence. -/
theorem requirementIdsValidAt
    {base active : Context} {source : TypedSource}
    {occurrence : NodeId} {ids : List RequirementId}
    (wellFormed : ScopedRequirementLedgerWellFormed base source)
    (ownership : RequirementOwnership base source)
    (signatures_eq : active.signatures = base.signatures)
    (requirements_eq :
      active.solvedRequirements = base.solvedRequirements)
    (assumptions_mono : base.assumptions ⊆ active.assumptions)
    (covered : TemplateScopeCovered source active occurrence)
    (occurs : ∀ id, id ∈ ids →
      PrimaryRequirementOccursAt source occurrence id) :
    RequirementIdsValid active ids := by
  intro id member
  exact wellFormed.requirementValidAt ownership signatures_eq requirements_eq
    assumptions_mono covered (occurs id member)

/-- Recover the exact scoped ledger row promised for one source template
owner. -/
theorem template_row
    {context : Context} {source : TypedSource}
    (wellFormed : ScopedRequirementLedgerWellFormed context source)
    {owner : LocalSchemeTemplateOwner}
    (contains : ContainsLocalSchemeTemplate source owner) :
    ∃ row, row ∈ context.solvedRequirements ∧
      row.id = owner.requirement.templateRequirement ∧
      LocalSchemeTemplateRowScoped source row := by
  rcases wellFormed.templatesComplete owner contains with
    ⟨row, member, idEq⟩
  have templateId : row.id ∈ sourceLocalSchemeTemplateIds source := by
    rw [idEq]
    exact sourceLocalSchemeTemplateIds_mem_iff.mpr
      ⟨owner, contains, rfl⟩
  exact ⟨row, member, idEq, wellFormed.template_scoped member templateId⟩

/-- Recover the exact retained assumption row for one source-owned qualified
local-scheme template.  In addition to matching the owner's predicate and
evidence, identity uniqueness gives the singleton filtering equation required
by local-scheme formation. -/
theorem template_exact
    {context : Context} {source : TypedSource}
    (wellFormed : ScopedRequirementLedgerWellFormed context source)
    {owner : LocalSchemeTemplateOwner}
    (contains : ContainsLocalSchemeTemplate source owner) :
    ∃ row,
      context.solvedRequirements.filter (fun candidate =>
        candidate.id == owner.requirement.templateRequirement) = [row] ∧
      row.id = owner.requirement.templateRequirement ∧
      row.predicate = owner.requirement.predicate ∧
      row.evidence = .assumption owner.requirement.predicate := by
  rcases wellFormed.template_row contains with
    ⟨row, member, idEq, rowScoped⟩
  rcases rowScoped.exact_owner with
    ⟨scopedOwner, _, scopedContains, scopedIdEq, predicateEq, evidenceEq,
      _, _⟩
  have ownerEq : scopedOwner = owner :=
    wellFormed.templateOwnership.owner_unique scopedContains contains
      (scopedIdEq.symm.trans idEq)
  subst scopedOwner
  have singleton := wellFormed.idsUnique.filter_id_eq_singleton member
  exact ⟨row, by simpa [idEq] using singleton,
    idEq, predicateEq, evidenceEq⟩

/-- A globally duplicate-free flattened inventory makes every retained inner
inventory duplicate-free. -/
private theorem sublist_flatMap_of_mem
    {alpha beta : Type} (f : alpha → List beta)
    {value : alpha} {values : List alpha} (member : value ∈ values) :
    (f value).Sublist (values.flatMap f) := by
  induction values with
  | nil => simp at member
  | cons head tail induction =>
      simp only [List.mem_cons] at member
      rcases member with rfl | member
      · exact List.sublist_append_left _ _
      · exact (induction member).trans (List.sublist_append_right _ _)

private theorem localSchemeTemplateIds_nodup_of_binding_mem
    {source : TypedSource}
    (ownership : LocalSchemeTemplateOwnership source)
    {binding : InitializedLetBinding}
    (member : binding ∈ initializedLetBindings source) :
    (localSchemeTemplateIds binding.binder).Nodup := by
  have ownersSublist :
      (InitializedLetBinding.templateOwners binding).Sublist
        (localSchemeTemplateOwners source) := by
    unfold localSchemeTemplateOwners
    exact sublist_flatMap_of_mem InitializedLetBinding.templateOwners member
  have idsSublist := ownersSublist.map fun owner =>
    owner.requirement.templateRequirement
  have idsUnique := idsSublist.nodup ownership.owner_ids_unique
  simpa [InitializedLetBinding.templateOwners, localSchemeTemplateIds,
    List.map_map, Function.comp_def] using idsUnique

/-- A source-owned scoped template supplies the exact ledger component of one
qualified local-scheme requirement.  Predicate admissibility and dependency
on a quantified variable remain local formation obligations of the caller. -/
theorem localSchemeRequirementWellFormed
    {context : Context} {source : TypedSource}
    (wellFormed : ScopedRequirementLedgerWellFormed context source)
    {binder : TypedBinder} {initializer : NodeId}
    {requirement : LocalSchemeRequirement}
    (contains : ContainsLocalSchemeTemplate source {
      binder := binder
      initializer := initializer
      requirement := requirement
    })
    (predicate : PredicateAdmissible
      (localSchemeInitializerContext context binder) requirement.predicate)
    (dependsOnQuantified : ∃ metavariable,
      metavariable ∈ binder.scheme.quantified ∧
        metavariable ∈
          Frontend.TypedTraitResolution.predicateVariables
            requirement.predicate) :
    LocalSchemeRequirementWellFormed context binder requirement := by
  refine {
    predicate
    depends_on_quantified := dependsOnQuantified
    template := ?_
  }
  exact wellFormed.template_exact contains

/-- A common initialized-let owner and pointwise predicate formation facts
lift a scoped whole-body ledger to the complete qualified-requirement
formation judgment for that binder. -/
theorem localSchemeRequirementsWellFormed
    {context : Context} {source : TypedSource}
    (wellFormed : ScopedRequirementLedgerWellFormed context source)
    {binder : TypedBinder} {initializer : NodeId}
    (contains : ∀ requirement, requirement ∈ binder.schemeRequirements →
      ContainsLocalSchemeTemplate source {
        binder := binder
        initializer := initializer
        requirement := requirement
      })
    (predicates : ∀ requirement,
      requirement ∈ binder.schemeRequirements →
      PredicateAdmissible (localSchemeInitializerContext context binder)
        requirement.predicate)
    (dependsOnQuantified : ∀ requirement,
      requirement ∈ binder.schemeRequirements →
      ∃ metavariable,
        metavariable ∈ binder.scheme.quantified ∧
          metavariable ∈
            Frontend.TypedTraitResolution.predicateVariables
              requirement.predicate) :
    LocalSchemeRequirementsWellFormed context binder := by
  refine {
    ids_unique := ?_
    entries := ?_
  }
  · cases requirementsEq : binder.schemeRequirements with
    | nil => simp [localSchemeTemplateIds, requirementsEq]
    | cons first rest =>
        have firstMem : first ∈ binder.schemeRequirements := by
          simp [requirementsEq]
        have bindingMem :
            ({ binder := binder, initializer := initializer } :
              InitializedLetBinding) ∈ initializedLetBindings source :=
          LocalSchemeTemplateOwner.binding_mem (contains first firstMem)
        exact localSchemeTemplateIds_nodup_of_binding_mem
          wellFormed.templateOwnership bindingMem
  · intro requirement member
    exact wellFormed.localSchemeRequirementWellFormed
      (contains requirement member)
      (predicates requirement member)
      (dependsOnQuantified requirement member)

/-- An ordinary well-formed ledger is a scoped ledger whenever the source
declares no qualified local templates. -/
theorem ofRequirementLedger
    {context : Context} {source : TypedSource}
    (wellFormed : RequirementLedgerWellFormed context)
    (templatesEmpty : sourceLocalSchemeTemplateIds source = []) :
    ScopedRequirementLedgerWellFormed context source := by
  constructor
  · exact wellFormed.idsUnique
  · constructor
    simp [templatesEmpty]
  · intro row member
    exact ScopedRequirementEntryValid.ordinary (by simp [templatesEmpty])
      (wellFormed.entriesValid row member)
  · intro owner contains
    have member : owner.requirement.templateRequirement ∈
        sourceLocalSchemeTemplateIds source :=
      sourceLocalSchemeTemplateIds_mem_iff.mpr ⟨owner, contains, rfl⟩
    simp [templatesEmpty] at member

/-- Forget source-scoped template bookkeeping after static validation while
retaining exactly the requirement facts needed by execution and flexible
closure materialization. -/
theorem toRuntime
    {context : Context} {source : TypedSource}
    (wellFormed : ScopedRequirementLedgerWellFormed context source) :
    RuntimeRequirementLedgerValid context := by
  refine {
    idsUnique := wellFormed.idsUnique
    implementationEntries := ?_
  }
  intro row evidence member implementationEq
  cases wellFormed.entriesValid row member with
  | ordinary _ valid => exact valid
  | template rowScoped =>
      rcases rowScoped.exact_owner with
        ⟨owner, occurrence, contains, idEq, predicateEq, evidenceEq,
          occurs, scope⟩
      have impossible :
          PredicateEvidence.assumption owner.requirement.predicate =
            .implementation evidence :=
        evidenceEq.symm.trans implementationEq
      cases impossible

end ScopedRequirementLedgerWellFormed

namespace RuntimeRequirementLedgerValid

/-- Entering a generalized local initializer preserves the runtime ledger.
The ledger rows and their stable identities are unchanged, while retained
implementation evidence remains valid after the initializer's qualified
predicates are appended to the available assumptions. -/
theorem localSchemeInitializer
    {context : Context} {binder : TypedBinder}
    (valid : RuntimeRequirementLedgerValid context) :
    RuntimeRequirementLedgerValid
      (localSchemeInitializerContext context binder) := by
  refine {
    idsUnique := ?_
    implementationEntries := ?_
  }
  · simpa [RequirementIdsUnique, localSchemeInitializerContext,
      Context.withTypeVariables, Context.withAssumptions] using valid.idsUnique
  · intro row evidence member implementationEq
    have sourceMember : row ∈ context.solvedRequirements := by
      simpa [localSchemeInitializerContext, Context.withTypeVariables,
        Context.withAssumptions] using member
    cases valid.implementationEntries row evidence sourceMember
        implementationEq with
    | intro evidenceValid =>
        exact .intro (evidenceValid.weakenAssumptions (by
          intro predicate predicateMember
          change predicate ∈ context.assumptions ++ _
          exact List.mem_append_left _ predicateMember))

end RuntimeRequirementLedgerValid

/-- Pointwise closed type well-formedness. -/
def TypesWellFormed (context : Context) (types : List TypeSystem.Ty) : Prop :=
  ∀ type, type ∈ types → TypeWellFormed context type

/-- Stable type-parameter indices agree with their source-order positions. -/
def TypeParameterPositionsCanonical
    (parameters : List TypeSystem.TypeParameterId) : Prop :=
  ∀ index : Fin parameters.length,
    (parameters.get index).index = index.val

/-- All source declaration categories share the same resolved identity space.
This combined projection prevents a forged catalog from assigning one
declaration identity to (for example) both a function and a trait. -/
def signatureDeclarationIds (signatures : ProgramSignatures) :
    List Resolved.DeclarationId :=
  signatures.functions.map (fun signature => signature.id) ++
    signatures.dataTypes.map (fun signature => signature.id) ++
    signatures.traits.map (fun signature => signature.id) ++
    signatures.implementations.map (fun signature => signature.id) ++
    signatures.contracts.map (fun signature => signature.id)

/-- The declarative type context used to validate one catalog signature. -/
def signatureContext (signatures : ProgramSignatures)
    (owner : Resolved.DeclarationId)
    (parameters : List TypeSystem.TypeParameterId)
    (assumptions : List ProgramPredicate := []) : Context :=
  ((Context.ofSignatures signatures).forDeclaration owner parameters)
    |>.withAssumptions assumptions

/-- A top-level function signature is internally closed and its redundant
callable projections agree exactly. -/
structure FunctionSignatureWellFormed (signatures : ProgramSignatures)
    (signature : ProgramFunctionSignature) : Prop where
  parameters_nodup : signature.scheme.parameters.Nodup
  parameters_owned : ∀ parameter, parameter ∈ signature.scheme.parameters →
    parameter.owner = signature.id
  parameter_positions :
    TypeParameterPositionsCanonical signature.scheme.parameters
  parameter_names_nodup : signature.parameterNames.Nodup
  parameter_types : TypesWellFormed
    (signatureContext signatures signature.id signature.scheme.parameters
      signature.scheme.predicates) signature.parameterTypes
  return_types : TypesWellFormed
    (signatureContext signatures signature.id signature.scheme.parameters
      signature.scheme.predicates) signature.returnTypes
  predicates : PredicatesWellFormed
    (signatureContext signatures signature.id signature.scheme.parameters
      signature.scheme.predicates) signature.scheme.predicates
  scheme_body : signature.scheme.body = .function
    (TypeSystem.Ty.productMany signature.parameterTypes)
    (TypeSystem.Ty.productMany signature.returnTypes)

/-- A nominal data signature binds all constructor payload types in the data
declaration's rigid parameter scope. -/
structure DataSignatureWellFormed (signatures : ProgramSignatures)
    (signature : ProgramDataSignature) : Prop where
  parameters_nodup : signature.parameters.Nodup
  parameters_owned : ∀ parameter, parameter ∈ signature.parameters →
    parameter.owner = signature.id
  parameter_positions : TypeParameterPositionsCanonical signature.parameters
  constructor_names_nodup :
    (signature.constructors.map fun constructor => constructor.name).Nodup
  constructor_owners : ∀ constructor, constructor ∈ signature.constructors →
    constructor.id.dataType = signature.id
  constructor_positions : ∀ index : Fin signature.constructors.length,
    (signature.constructors.get index).id.constructorIndex = index.val
  constructor_payloads : ∀ constructor,
    constructor ∈ signature.constructors →
      TypesWellFormed
        (signatureContext signatures signature.id signature.parameters)
        constructor.payloadTypes

/-- A contract signature has a unique, canonically indexed generic scope
owned by the contract declaration.  Contract members are deliberately not
treated as data constructors; their semantics will be added through a
separate contract-member catalog. -/
structure ContractSignatureWellFormed
    (_signatures : ProgramSignatures)
    (signature : ProgramContractSignature) : Prop where
  parameters_nodup : signature.parameters.Nodup
  parameters_owned : ∀ parameter, parameter ∈ signature.parameters →
    parameter.owner = signature.id
  parameter_positions : TypeParameterPositionsCanonical signature.parameters

/-- One trait method is closed in the enclosing trait's rigid scope with its
own type parameters, which the trait owns at the indices after its own. -/
structure TraitMethodSignatureWellFormed (signatures : ProgramSignatures)
    (trait : ProgramTraitSignature)
    (method : ProgramTraitMethodSignature) : Prop where
  owner : method.id.trait = trait.id
  parameter_names_nodup : method.parameterNames.Nodup
  type_parameters_nodup : (trait.parameters ++ method.typeParameters).Nodup
  type_parameters_owned : ∀ parameter, parameter ∈ method.typeParameters →
    parameter.owner = trait.id
  type_parameter_positions :
    TypeParameterPositionsCanonical (trait.parameters ++ method.typeParameters)
  parameter_types : TypesWellFormed
    (signatureContext signatures trait.id (trait.parameters ++ method.typeParameters)
      (trait.wherePredicates ++ method.wherePredicates)) method.parameterTypes
  return_types : TypesWellFormed
    (signatureContext signatures trait.id (trait.parameters ++ method.typeParameters)
      (trait.wherePredicates ++ method.wherePredicates)) method.returnTypes
  predicates : PredicatesWellFormed
    (signatureContext signatures trait.id (trait.parameters ++ method.typeParameters)
      (trait.wherePredicates ++ method.wherePredicates)) method.wherePredicates

/-- A trait signature validates its declaration predicates and every method. -/
structure TraitSignatureWellFormed (signatures : ProgramSignatures)
    (signature : ProgramTraitSignature) : Prop where
  parameters_nodup : signature.parameters.Nodup
  parameters_owned : ∀ parameter, parameter ∈ signature.parameters →
    parameter.owner = signature.id
  parameter_positions : TypeParameterPositionsCanonical signature.parameters
  method_names_nodup : (signature.methods.map fun method => method.name).Nodup
  method_positions : ∀ index : Fin signature.methods.length,
    (signature.methods.get index).id.methodIndex = index.val
  predicates : PredicatesWellFormed
    (signatureContext signatures signature.id signature.parameters
      signature.wherePredicates) signature.wherePredicates
  methods : ∀ method, method ∈ signature.methods →
    TraitMethodSignatureWellFormed signatures signature method

/-- The builtin `Int`'s one method, `fromInteger(x: integer) returns (T)`, as an
implementation of `Int<T>` declares it: its parameter type is `integer` and its
result the head's subject, its trait-method identity names the implementation,
as no trait signature declares the builtin trait, and its `where` predicates are
among the implementation's, as the builtin method has none of its own. -/
def BuiltinIntImplMethod (implementation : ProgramImplementationSignature)
    (method : ProgramImplMethodSignature) : Prop :=
  implementation.head.trait = .builtin .int ∧
    method.name = "fromInteger" ∧
    method.traitMethod.trait = implementation.id ∧
    method.parameterTypes = [.integer] ∧
    method.returnTypes = [implementation.head.subject] ∧
    ∀ predicate, predicate ∈ method.wherePredicates →
      predicate ∈ implementation.wherePredicates

/-- The builtin `Int`'s method belongs to an implementation whose head names the
builtin trait, so an implementation whose head names a declared trait has none. -/
theorem BuiltinIntImplMethod.not_declared
    {implementation : ProgramImplementationSignature}
    {method : ProgramImplMethodSignature} {trait : Resolved.DeclarationId}
    (builtin : BuiltinIntImplMethod implementation method)
    (head : implementation.head.trait = .declaration trait) : False := by
  rw [builtin.1] at head
  cases head

/-- An implementation whose head instantiates to a goal of a declared trait has no
builtin `Int` method. -/
theorem BuiltinIntImplMethod.not_of_goal
    {implementation : ProgramImplementationSignature}
    {method : ProgramImplMethodSignature}
    {substitution : TypeSystem.ParameterSubstitution} {goal : ProgramPredicate}
    {trait : Resolved.DeclarationId}
    (headEq : ProgramPredicate.applyParameters substitution implementation.head =
      goal)
    (goalTrait : goal.trait = .declaration trait) :
    ¬ BuiltinIntImplMethod implementation method := by
  intro builtin
  have traitEq := congrArg (fun predicate : ProgramPredicate => predicate.trait) headEq
  simp only [ProgramPredicate.applyParameters, builtin.1] at traitEq
  rw [goalTrait] at traitEq
  cases traitEq

/-- One implementation method has a closed signature in the implementation's
rigid scope with its own type parameters, which the implementation owns at the
indices after its own, and names a cataloged method of the implemented trait, or
is the builtin `Int`'s method of an implementation of `Int`
(`BuiltinIntImplMethod`), which has none. Its own type parameters are as many as
its trait method's and stand for them by position: its types and predicates are
compared with the trait method's at the head, the trait method's own parameters
renamed to its own. It may require only predicates that its callers or its
implementation provide: its trait method's, instantiated so, and the
implementation's own. -/
structure ImplMethodSignatureWellFormed (signatures : ProgramSignatures)
    (implementation : ProgramImplementationSignature)
    (method : ProgramImplMethodSignature) : Prop where
  owner : method.id.implementation = implementation.id
  trait_method : (∃ trait methodSignature,
    trait ∈ signatures.traits ∧
    implementation.head.trait = .declaration trait.id ∧
    methodSignature ∈ trait.methods ∧
    methodSignature.id = method.traitMethod ∧
    methodSignature.name = method.name ∧
    method.typeParameters.length = methodSignature.typeParameters.length ∧
    let substitution : TypeSystem.ParameterSubstitution :=
      trait.parameters.zip
          (implementation.head.subject :: implementation.head.arguments) ++
        methodSignature.typeParameters.zip
          (method.typeParameters.map TypeSystem.Ty.parameter)
    method.parameterTypes =
      methodSignature.parameterTypes.map substitution.apply ∧
    method.returnTypes =
      methodSignature.returnTypes.map substitution.apply ∧
    method.parameterComptime = methodSignature.parameterComptime ∧
    method.returnComptime = methodSignature.returnComptime ∧
    ∀ predicate, predicate ∈ method.wherePredicates →
      predicate ∈ methodSignature.wherePredicates.map
        (ProgramPredicate.applyParameters substitution) ++
          implementation.wherePredicates) ∨
    (BuiltinIntImplMethod implementation method ∧ method.typeParameters = [])
  parameter_names_nodup : method.parameterNames.Nodup
  type_parameters_nodup : (implementation.parameters ++ method.typeParameters).Nodup
  type_parameters_owned : ∀ parameter, parameter ∈ method.typeParameters →
    parameter.owner = implementation.id
  type_parameter_positions :
    TypeParameterPositionsCanonical (implementation.parameters ++ method.typeParameters)
  parameter_types : TypesWellFormed
    (signatureContext signatures implementation.id
      (implementation.parameters ++ method.typeParameters)
      (implementation.wherePredicates ++ method.wherePredicates))
    method.parameterTypes
  return_types : TypesWellFormed
    (signatureContext signatures implementation.id
      (implementation.parameters ++ method.typeParameters)
      (implementation.wherePredicates ++ method.wherePredicates))
    method.returnTypes
  predicates : PredicatesWellFormed
    (signatureContext signatures implementation.id
      (implementation.parameters ++ method.typeParameters)
      (implementation.wherePredicates ++ method.wherePredicates))
    method.wherePredicates

/-- A source implementation is a closed trait rule with a complete,
name-unique method signature catalog: of a declared trait, or of the builtin
`Int` with its one method `fromInteger`. -/
structure ImplementationSignatureWellFormed (signatures : ProgramSignatures)
    (signature : ProgramImplementationSignature) : Prop where
  parameters_nodup : signature.parameters.Nodup
  parameters_owned : ∀ parameter, parameter ∈ signature.parameters →
    parameter.owner = signature.id
  parameter_positions : TypeParameterPositionsCanonical signature.parameters
  parameters_in_head : ∀ parameter, parameter ∈ signature.parameters →
    TypeParameterOccursInPredicate parameter signature.head
  method_names_nodup : (signature.methods.map fun method => method.name).Nodup
  method_positions : ∀ index : Fin signature.methods.length,
    (signature.methods.get index).id.methodIndex = index.val
  head : PredicateWellFormed
    (signatureContext signatures signature.id signature.parameters
      signature.wherePredicates) signature.head
  predicates : PredicatesWellFormed
    (signatureContext signatures signature.id signature.parameters
      signature.wherePredicates) signature.wherePredicates
  rule_projection : signature.implRule ∈ signatures.implRules
  trait_catalog : (∃ trait ∈ signatures.traits,
    signature.head.trait = .declaration trait.id ∧
    let substitution : TypeSystem.ParameterSubstitution :=
      trait.parameters.zip
        (signature.head.subject :: signature.head.arguments)
    ParameterSubstitution.Exact substitution trait.parameters ∧
      ParameterSubstitution.RangeWellFormed
        (signatureContext signatures signature.id signature.parameters
          signature.wherePredicates) substitution ∧
      ∀ predicate, predicate ∈ trait.wherePredicates.map
        (ProgramPredicate.applyParameters substitution) →
        predicate ∈ signature.wherePredicates) ∨
    (signature.head.trait = .builtin .int ∧
      ∃ method ∈ signature.methods, method.name = "fromInteger")
  methods : ∀ method, method ∈ signature.methods →
    ImplMethodSignatureWellFormed signatures signature method
  methods_complete : ∀ trait method,
    trait ∈ signatures.traits →
    signature.head.trait = .declaration trait.id →
    method ∈ trait.methods →
    ∃ implementationMethod ∈ signature.methods,
      implementationMethod.traitMethod = method.id

/-- A generic body implements one exact callable signature. -/
inductive BodyDefinitionHasType
    (signatures : ProgramSignatures)
    (parameters : List TypeSystem.TypeParameterId)
    (assumptions : List ProgramPredicate)
    (parameterNames : List String)
    (parameterTypes : List TypeSystem.Ty)
    (parameterComptime : List Bool)
    (returnTypes : List TypeSystem.Ty)
    (returnComptime : Bool)
    (definition : BodyDefinition)
    (facts : BodyFacts) : Prop where
  | intro
      {lexicalContext : Context}
      (source_owner : definition.source.owner = definition.owner)
      (parameter_binders : TypeParameterBindersWellFormed
        (declarationContext signatures definition.owner parameters assumptions
          definition.solvedRequirements))
      (parameter_types_well_formed : TypesWellFormed
        (declarationContext signatures definition.owner parameters assumptions
          definition.solvedRequirements) parameterTypes)
      (return_types_well_formed : TypesWellFormed
        (declarationContext signatures definition.owner parameters assumptions
          definition.solvedRequirements) returnTypes)
      (callable_type_eq : definition.type = .function
        (TypeSystem.Ty.productMany parameterTypes)
        (TypeSystem.Ty.productMany returnTypes))
      (result_type_eq :
        definition.resultType = TypeSystem.Ty.productMany returnTypes)
      (return_comptime_eq : definition.returnComptime = returnComptime)
      (input_names_eq :
        definition.source.inputs.map (fun binder => binder.name) = parameterNames)
      (input_comptime_eq :
        definition.source.inputs.map (fun binder => binder.comptime) =
          parameterComptime)
      (inputs_extend : MonoBindersExtend definition.owner
        (declarationContext signatures definition.owner parameters assumptions
          definition.solvedRequirements)
        definition.source.inputs parameterTypes lexicalContext)
      (graph_closed : OccurrenceGraphClosed definition.source)
      (local_ownership : LocalIdentityOwnership definition.source)
      (requirement_ledger : ScopedRequirementLedgerWellFormed
        (declarationContext signatures definition.owner parameters assumptions
          definition.solvedRequirements) definition.source)
      (requirement_ownership : RequirementOwnership
        (declarationContext signatures definition.owner parameters assumptions
          definition.solvedRequirements) definition.source)
      (body_type : BodyHasType definition.source lexicalContext
        (TypeSystem.Ty.productMany returnTypes) facts)
      (body_annotation_eq : facts.type = TypeSystem.Ty.productMany returnTypes) :
      BodyDefinitionHasType signatures parameters assumptions parameterNames
        parameterTypes parameterComptime returnTypes returnComptime definition facts

/-- Exact generic trait assumptions available to an implementation method. -/
def methodAssumptions (trait : ProgramTraitSignature)
    (implementation : ProgramImplementationSignature)
    (method : ProgramImplMethodSignature) : List ProgramPredicate :=
  implementation.methodAssumptions trait method

/-- The predicates that a caller proves for a call answered by an
implementation method: the where predicates of its trait method, the trait's
method of the same name, instantiated at the implementation head, the trait
method's own type parameters renamed to the method's own by position, so that
the call's own type arguments instantiate them.  The method's own predicates are
among these and the implementation's, so its dictionary is assembled from the
caller's evidence and the implementation's premises. -/
def dispatchPredicates (trait : ProgramTraitSignature)
    (implementation : ProgramImplementationSignature)
    (method : ProgramImplMethodSignature) : List ProgramPredicate :=
  match trait.methods.find? fun traitMethod =>
      traitMethod.name == method.name with
  | some traitMethod => traitMethod.wherePredicates.map
      (ProgramPredicate.applyParameters
        (trait.parameters.zip
            (implementation.head.subject :: implementation.head.arguments) ++
          traitMethod.typeParameters.zip
            (method.typeParameters.map TypeSystem.Ty.parameter)))
  | none => []

/-- At a method with no type parameters of its own, the dispatched predicates
are the trait method's instantiated at the implementation head alone. -/
theorem dispatchPredicates_of_typeParameters_nil {trait : ProgramTraitSignature}
    {implementation : ProgramImplementationSignature}
    {method : ProgramImplMethodSignature} (noOwn : method.typeParameters = []) :
    dispatchPredicates trait implementation method =
      match trait.methods.find? fun traitMethod =>
          traitMethod.name == method.name with
      | some traitMethod => traitMethod.wherePredicates.map
          (ProgramPredicate.applyParameters
            (trait.parameters.zip
              (implementation.head.subject :: implementation.head.arguments)))
      | none => [] := by
  unfold dispatchPredicates
  cases trait.methods.find? fun traitMethod => traitMethod.name == method.name <;>
    simp [noOwn]

namespace FunctionDefinition

/-- One function definition implements one catalog entry. -/
inductive Valid (signatures : ProgramSignatures)
    (definition : FunctionDefinition) : Prop where
  | intro
      {signature : ProgramFunctionSignature} {facts : BodyFacts}
      (signature_mem : signature ∈ signatures.functions)
      (owner_eq : definition.body.owner = signature.id)
      (body_valid : BodyDefinitionHasType signatures signature.scheme.parameters
        signature.scheme.predicates signature.parameterNames
        signature.parameterTypes signature.parameterComptime signature.returnTypes
        signature.returnComptime definition.body facts) :
      Valid signatures definition

end FunctionDefinition

namespace MethodDefinition

/-- One implementation-method body implements its cataloged method and is
typed under trait-, implementation-, and method-level generic assumptions, at
the implementation's type parameters and then the method's own. -/
inductive Valid (signatures : ProgramSignatures)
    (definition : MethodDefinition) : Prop where
  | intro
      {implementation : ProgramImplementationSignature}
      {method : ProgramImplMethodSignature}
      {trait : ProgramTraitSignature}
      {trait_method : ProgramTraitMethodSignature}
      {facts : BodyFacts}
      (implementation_mem : implementation ∈ signatures.implementations)
      (method_mem : method ∈ implementation.methods)
      (method_id_eq : definition.id = method.id)
      (method_owner : method.id.implementation = implementation.id)
      (trait_mem : trait ∈ signatures.traits)
      (trait_method_mem : trait_method ∈ trait.methods)
      (trait_method_id_eq : method.traitMethod = trait_method.id)
      (trait_owner : trait_method.id.trait = trait.id)
      (owner_eq : definition.body.owner = implementation.id)
      (body_valid : BodyDefinitionHasType signatures
        (implementation.parameters ++ method.typeParameters)
        (methodAssumptions trait implementation method)
        method.parameterNames method.parameterTypes method.parameterComptime
        method.returnTypes method.returnComptime definition.body facts) :
      Valid signatures definition
  /-- A body of the builtin `Int`'s method `fromInteger` in an implementation
  of `Int` at a program's type, typed at the method's signature under the
  implementation's and the method's `where` predicates, as the builtin trait
  has none of its own (`BuiltinIntImplMethod`). -/
  | builtinInt
      {implementation : ProgramImplementationSignature}
      {method : ProgramImplMethodSignature}
      {facts : BodyFacts}
      (implementation_mem : implementation ∈ signatures.implementations)
      (method_mem : method ∈ implementation.methods)
      (method_id_eq : definition.id = method.id)
      (method_owner : method.id.implementation = implementation.id)
      (builtin : BuiltinIntImplMethod implementation method)
      (owner_eq : definition.body.owner = implementation.id)
      (body_valid : BodyDefinitionHasType signatures implementation.parameters
        (implementation.wherePredicates ++ method.wherePredicates)
        method.parameterNames method.parameterTypes method.parameterComptime
        method.returnTypes method.returnComptime definition.body facts) :
      Valid signatures definition

end MethodDefinition

/-- Stable identity uniqueness and ownership for the whole signature catalog. -/
structure SignatureCatalogWellFormed (signatures : ProgramSignatures) : Prop where
  impl_rules_eq : signatures.implRules =
    signatures.implementations.map ProgramImplementationSignature.implRule
  declaration_ids : (signatureDeclarationIds signatures).Nodup
  function_ids : (signatures.functions.map fun signature => signature.id).Nodup
  data_ids : (signatures.dataTypes.map fun signature => signature.id).Nodup
  trait_ids : (signatures.traits.map fun signature => signature.id).Nodup
  implementation_ids :
    (signatures.implementations.map fun signature => signature.id).Nodup
  contract_ids : (signatures.contracts.map fun signature => signature.id).Nodup
  constructor_ids :
    (signatures.dataTypes.flatMap fun signature =>
      signature.constructors.map fun constructor => constructor.id).Nodup
  trait_method_ids :
    (signatures.traits.flatMap fun signature =>
      signature.methods.map fun method => method.id).Nodup
  implementation_method_ids :
    (signatures.implementations.flatMap fun signature =>
      signature.methods.map fun method => method.id).Nodup
  function_parameters : ∀ signature, signature ∈ signatures.functions →
    signature.scheme.parameters.Nodup ∧
      ∀ parameter, parameter ∈ signature.scheme.parameters →
        parameter.owner = signature.id
  data_parameters : ∀ signature, signature ∈ signatures.dataTypes →
    signature.parameters.Nodup ∧
      ∀ parameter, parameter ∈ signature.parameters →
        parameter.owner = signature.id
  trait_parameters : ∀ signature, signature ∈ signatures.traits →
    signature.parameters.Nodup ∧
      ∀ parameter, parameter ∈ signature.parameters →
        parameter.owner = signature.id
  implementation_parameters :
    ∀ signature, signature ∈ signatures.implementations →
      signature.parameters.Nodup ∧
        ∀ parameter, parameter ∈ signature.parameters →
          parameter.owner = signature.id
  contract_parameters : ∀ signature, signature ∈ signatures.contracts →
    signature.parameters.Nodup ∧
      ∀ parameter, parameter ∈ signature.parameters →
        parameter.owner = signature.id
  functions_semantic : ∀ signature, signature ∈ signatures.functions →
    FunctionSignatureWellFormed signatures signature
  data_semantic : ∀ signature, signature ∈ signatures.dataTypes →
    DataSignatureWellFormed signatures signature
  traits_semantic : ∀ signature, signature ∈ signatures.traits →
    TraitSignatureWellFormed signatures signature
  implementations_semantic :
    ∀ signature, signature ∈ signatures.implementations →
      ImplementationSignatureWellFormed signatures signature
  contracts_semantic : ∀ signature, signature ∈ signatures.contracts →
    ContractSignatureWellFormed signatures signature

namespace SignatureCatalogWellFormed

/-- A well-formed catalog cannot assign one declaration identity both
data-constructor semantics and contract semantics. -/
theorem data_contract_ids_ne
    {signatures : ProgramSignatures}
    (catalog : SignatureCatalogWellFormed signatures)
    {dataType : ProgramDataSignature}
    (data_mem : dataType ∈ signatures.dataTypes)
    {contract : ProgramContractSignature}
    (contract_mem : contract ∈ signatures.contracts) :
    dataType.id ≠ contract.id := by
  have ids := catalog.declaration_ids
  simp only [signatureDeclarationIds] at ids
  have separated := (List.nodup_append.mp ids).2.2
  have dataIdMem :
      dataType.id ∈
        signatures.functions.map (fun signature => signature.id) ++
          signatures.dataTypes.map (fun signature => signature.id) ++
          signatures.traits.map (fun signature => signature.id) ++
          signatures.implementations.map (fun signature => signature.id) := by
    exact List.mem_append_left _
      (List.mem_append_left _
        (List.mem_append_right _
          (List.mem_map.mpr ⟨dataType, data_mem, rfl⟩)))
  have contractIdMem :
      contract.id ∈ signatures.contracts.map (fun signature => signature.id) :=
    List.mem_map.mpr ⟨contract, contract_mem, rfl⟩
  exact separated dataType.id dataIdMem contract.id contractIdMem

/-- A well-formed catalog never gives a trait and an implementation one
declaration identity, so the builtin `Int`'s method, whose trait-method
identity names its implementation (`BuiltinIntImplMethod`), answers no trait's
method. -/
theorem trait_implementation_ids_ne
    {signatures : ProgramSignatures}
    (catalog : SignatureCatalogWellFormed signatures)
    {trait : ProgramTraitSignature}
    (trait_mem : trait ∈ signatures.traits)
    {implementation : ProgramImplementationSignature}
    (implementation_mem : implementation ∈ signatures.implementations) :
    trait.id ≠ implementation.id := by
  have ids := catalog.declaration_ids
  simp only [signatureDeclarationIds] at ids
  have withoutContracts := (List.nodup_append.mp ids).1
  have separated := (List.nodup_append.mp withoutContracts).2.2
  have traitIdMem :
      trait.id ∈
        signatures.functions.map (fun signature => signature.id) ++
          signatures.dataTypes.map (fun signature => signature.id) ++
          signatures.traits.map (fun signature => signature.id) :=
    List.mem_append_right _ (List.mem_map.mpr ⟨trait, trait_mem, rfl⟩)
  have implementationIdMem :
      implementation.id ∈
        signatures.implementations.map (fun signature => signature.id) :=
    List.mem_map.mpr ⟨implementation, implementation_mem, rfl⟩
  exact separated trait.id traitIdMem implementation.id implementationIdMem

end SignatureCatalogWellFormed

/-- A method whose trait-method identity the catalog finds among its traits is no
builtin `Int` method, whose identity names its implementation. -/
theorem BuiltinIntImplMethod.not_of_trait_find?
    {signatures : ProgramSignatures}
    (catalog : SignatureCatalogWellFormed signatures)
    {implementation : ProgramImplementationSignature}
    {method : ProgramImplMethodSignature} {trait : ProgramTraitSignature}
    (implementation_mem : implementation ∈ signatures.implementations)
    (lookup : signatures.traits.find?
      (fun candidate => decide (candidate.id = method.traitMethod.trait)) =
        some trait) :
    ¬ BuiltinIntImplMethod implementation method := by
  intro builtin
  have member : trait ∈ signatures.traits := List.mem_of_find?_eq_some lookup
  have idEq : trait.id = method.traitMethod.trait :=
    of_decide_eq_true (List.find?_some
      (p := fun candidate : ProgramTraitSignature =>
        decide (candidate.id = method.traitMethod.trait)) lookup)
  exact catalog.trait_implementation_ids_ne member implementation_mem
    (idEq.trans builtin.2.2.1)

/-- `not_of_trait_find?` through the catalog's trait lookup. -/
theorem BuiltinIntImplMethod.not_of_trait?
    {signatures : ProgramSignatures}
    (catalog : SignatureCatalogWellFormed signatures)
    {implementation : ProgramImplementationSignature}
    {method : ProgramImplMethodSignature} {trait : ProgramTraitSignature}
    (implementation_mem : implementation ∈ signatures.implementations)
    (lookup : signatures.trait? method.traitMethod.trait = some trait) :
    ¬ BuiltinIntImplMethod implementation method :=
  BuiltinIntImplMethod.not_of_trait_find? catalog implementation_mem
    (by simpa [ProgramSignatures.trait?] using lookup)

/-- Every cataloged function and implementation method has exactly one valid
semantic body, with no extra body identities. -/
structure ProgramWellFormed (program : Program) : Prop where
  signatures : SignatureCatalogWellFormed program.signatures
  function_ids : (program.functions.map fun definition =>
    definition.body.owner).Nodup
  method_ids : (program.methods.map fun definition => definition.id).Nodup
  functions_valid : ∀ definition, definition ∈ program.functions →
    FunctionDefinition.Valid program.signatures definition
  methods_valid : ∀ definition, definition ∈ program.methods →
    MethodDefinition.Valid program.signatures definition
  functions_complete : ∀ signature, signature ∈ program.signatures.functions →
    ∃ definition ∈ program.functions, definition.body.owner = signature.id
  methods_complete :
    ∀ implementation, implementation ∈ program.signatures.implementations →
      ∀ method, method ∈ implementation.methods →
        ∃ definition ∈ program.methods, definition.id = method.id

end Solcore.SourceSemantics
