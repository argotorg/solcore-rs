import Solcore.Frontend.SourceInference.SourceProxy
import Solcore.Frontend.SourceInference.SourceOperators
import Solcore.Frontend.WordLiteral
import Solcore.Frontend.SourceInference.Assembly

/-!
# Expression and body inference

Fuel-bounded inference of expressions, statements and simple bodies, with the shift and unchecked
operator branches. Main declarations: `SourceInference.Detail.inferExprFuel`,
`SourceInference.Detail.inferStatementFuel`, `SourceInference.Detail.inferStatementsFuel`.
-/

section
-- leanmerge: from Solcore.Frontend.SourceInference.Expression
/-! Fuel-bounded inference for canonical expressions and simple bodies. -/

set_option autoImplicit false

namespace Solcore.Frontend.SourceInference.Detail

open TypeSystem

structure StatementResult where
  id : StatementId
  type : Ty
  hasValue : Bool
  sawReturn : Bool
  state : State

structure BlockResult where
  statements : List StatementId
  type : Ty
  sawReturn : Bool
  state : State

def bindLambdaParameters (context : Context) :
    List Syntax.LambdaParameter → Nat → List String → State →
      Except Error (List TypedBinder × List Ty × State)
  | [], _, _, state => .ok ([], [], state)
  | parameter :: rest, index, seen, state => do
      let (name, type, comptime, state) ← match parameter.value with
        | .error => throw (.malformedLambdaParameter index)
        | .inferred name =>
            let (type, state) := state.fresh
            pure (name.value, type, false, state)
        | .typed marker name sourceType =>
            pure (name.value, (← resolveSourceType context sourceType),
              marker.isSome, state)
      if seen.contains name then
        throw (.duplicateLambdaParameter name)
      else
        let (binder, state) :=
          state.allocateBinder name (.mono type) (some parameter.span)
            (comptime := comptime)
        let (binders, types, state) ← bindLambdaParameters context rest
          (index + 1) (name :: seen) state
        pure (binder :: binders, type :: types, state)

/-- Keep every literal created in the current argument subtree, plus an older
literal whose still-flexible target flows through an argument type.  The
second case covers monomorphic let-bound literals without making unrelated
earlier literals affect overload ranking. -/
def relevantIntegerLiterals (state : State) (start : Nat)
    (arguments : List InferredExpression) : List IntegerLiteralOrigin :=
  let introduced := state.integerLiterals.drop start
  state.integerLiterals.filter fun origin =>
    introduced.contains origin ||
      (state.resolve (.variable origin.metavariable)).freeVariables.any
        fun metavariable => arguments.any fun argument =>
          (state.resolve argument.type).freeVariables.contains metavariable

structure GeneralizedValue where
  scheme : Scheme
  requirements : List LocalSchemeRequirement

private def requirementVariables (state : State)
    (requirements : List Requirement) : List TypeVarId :=
  requirements.flatMap fun requirement =>
    TypedTraitResolution.predicateVariables
      (applyPredicate state requirement.predicate)

private theorem requirementId_beq_iff_eq
    (left right : RequirementId) : (left == right) = true ↔ left = right := by
  rw [show (left == right) = (left.index == right.index) by rfl]
  rw [beq_iff_eq]
  constructor
  · intro indicesEq
    cases left
    cases right
    cases indicesEq
    rfl
  · intro same
    exact congrArg RequirementId.index same

private theorem requirementId_contains_iff_mem
    (ids : List RequirementId) (id : RequirementId) :
    ids.contains id = true ↔ id ∈ ids := by
  induction ids with
  | nil => simp
  | cons head tail induction =>
      simp only [List.contains_cons, List.mem_cons]
      rw [Bool.or_eq_true, requirementId_beq_iff_eq, induction]

/-- Requirements whose variables prevent local generalization.  Requirements
that predate the initializer remain visible, while newly introduced direct
declaration-call requirements are candidates for qualified generalization
rather than blockers. -/
def generalizeValueBlockingRequirements (state : State)
    (requirementStart : Nat) : List Requirement :=
  state.requirements.take requirementStart ++
    (state.requirements.drop requirementStart).filter fun requirement =>
      !state.directCallRequirements.contains requirement.id

/-- A blocking row either predates the initializer or is a row introduced by
the initializer whose identity is not classified as a direct declaration
call. -/
@[simp] theorem mem_generalizeValueBlockingRequirements_iff
    (state : State) (requirementStart : Nat) (requirement : Requirement) :
    requirement ∈
        generalizeValueBlockingRequirements state requirementStart ↔
      requirement ∈ state.requirements.take requirementStart ∨
      (requirement ∈ state.requirements.drop requirementStart ∧
        requirement.id ∉ state.directCallRequirements) := by
  unfold generalizeValueBlockingRequirements
  rw [List.mem_append]
  constructor
  · rintro (prior | operational)
    · exact Or.inl prior
    · rcases List.mem_filter.mp operational with ⟨introduced, selected⟩
      refine Or.inr ⟨introduced, ?_⟩
      intro direct
      have present :
          state.directCallRequirements.contains requirement.id = true :=
        (requirementId_contains_iff_mem _ _).mpr direct
      simp [present] at selected
  · rintro (prior | ⟨introduced, notDirect⟩)
    · exact Or.inl prior
    · apply Or.inr
      apply List.mem_filter.mpr
      refine ⟨introduced, ?_⟩
      have absent :
          state.directCallRequirements.contains requirement.id = false := by
        apply Bool.eq_false_iff.mpr
        intro present
        exact notDirect ((requirementId_contains_iff_mem _ _).mp present)
      simp [absent]

/-- Flexible variables that the executable local-value generalizer must not
quantify: variables free in the lexical environment together with variables
mentioned by every blocking requirement after applying the current inference
substitution. -/
def generalizeValueBlockedVariables (state : State)
    (locals : TypeSystem.Environment) (requirementStart : Nat) :
    List TypeVarId :=
  locals.freeVariables ++
    requirementVariables state
      (generalizeValueBlockingRequirements state requirementStart)

/-- Membership in the executable generalization barrier has either an exact
lexical-scheme witness or an exact blocking-requirement witness. -/
@[simp] theorem mem_generalizeValueBlockedVariables_iff
    (state : State) (locals : TypeSystem.Environment)
    (requirementStart : Nat) (metavariable : TypeVarId) :
    metavariable ∈
        generalizeValueBlockedVariables state locals requirementStart ↔
      (∃ entry ∈ locals, metavariable ∈ entry.2.freeVariables) ∨
      ∃ requirement ∈
          generalizeValueBlockingRequirements state requirementStart,
        metavariable ∈ TypedTraitResolution.predicateVariables
          (applyPredicate state requirement.predicate) := by
  simp [generalizeValueBlockedVariables, requirementVariables,
    TypeSystem.Environment.mem_freeVariables_iff]

/-- Generalize one local value together with the proof-only declaration-call
requirements introduced while inferring its initializer.  Every older
requirement, and every new operational requirement, continues to block its
variables exactly as before. -/
def generalizeValue (state : State) (locals : TypeSystem.Environment)
    (requirementStart : Nat) (type : Ty) : GeneralizedValue :=
  let introducedRequirements := state.requirements.drop requirementStart
  let eligibleRequirements := introducedRequirements.filter fun requirement =>
    state.directCallRequirements.contains requirement.id &&
      !state.localSchemeAssumptions.contains requirement.id
  let blockedVariables :=
    generalizeValueBlockedVariables state locals requirementStart
  let quantified := type.freeVariables.filter fun metavariable =>
    !(blockedVariables.contains metavariable)
  let requirements := eligibleRequirements.filterMap fun requirement =>
    let predicate := applyPredicate state requirement.predicate
    let dependsOnQuantified :=
      (TypedTraitResolution.predicateVariables predicate).any fun metavariable =>
        quantified.contains metavariable
    if dependsOnQuantified then
      some {
        templateRequirement := requirement.id
        predicate
      }
    else
      none
  {
    scheme := {
      quantified
      body := type
    }
    requirements
  }

/-- Local generalization retains the inferred value type as the scheme body. -/
@[simp] theorem generalizeValue_scheme_body (state : State)
    (locals : TypeSystem.Environment) (requirementStart : Nat) (type : Ty) :
    (generalizeValue state locals requirementStart type).scheme.body = type := by
  rfl

/-- Local generalization quantifies exactly the inferred type variables that
are absent from the executable lexical-and-requirement barrier. -/
@[simp] theorem generalizeValue_scheme_quantified (state : State)
    (locals : TypeSystem.Environment) (requirementStart : Nat) (type : Ty) :
    (generalizeValue state locals requirementStart type).scheme.quantified =
      type.freeVariables.filter fun metavariable =>
        !(generalizeValueBlockedVariables state locals requirementStart).contains
          metavariable := by
  rfl

/-- Local generalization quantifies each flexible metavariable at most once. -/
theorem generalizeValue_scheme_quantified_nodup (state : State)
    (locals : TypeSystem.Environment) (requirementStart : Nat) (type : Ty) :
    (generalizeValue state locals requirementStart type).scheme.quantified.Nodup := by
  rw [generalizeValue_scheme_quantified]
  exact (Ty.freeVariables_nodup type).filter _

private theorem generalizeValue_requirement_witness
    (state : State) (locals : TypeSystem.Environment)
    (requirementStart : Nat) (type : Ty) (template : LocalSchemeRequirement)
    (member : template ∈
      (generalizeValue state locals requirementStart type).requirements) :
    ∃ rawRequirement, rawRequirement ∈ state.requirements ∧
      rawRequirement.id = template.templateRequirement ∧
      template.predicate = applyPredicate state rawRequirement.predicate ∧
      ∃ metavariable,
        metavariable ∈
          (generalizeValue state locals requirementStart type).scheme.quantified ∧
        metavariable ∈
          TypedTraitResolution.predicateVariables template.predicate := by
  let introducedRequirements := state.requirements.drop requirementStart
  let eligibleRequirements := introducedRequirements.filter fun requirement =>
    state.directCallRequirements.contains requirement.id &&
      !state.localSchemeAssumptions.contains requirement.id
  let blockedVariables :=
    generalizeValueBlockedVariables state locals requirementStart
  let quantified := type.freeVariables.filter fun metavariable =>
    !(blockedVariables.contains metavariable)
  let select : Requirement → Option LocalSchemeRequirement := fun requirement =>
    let predicate := applyPredicate state requirement.predicate
    let dependsOnQuantified :=
      (TypedTraitResolution.predicateVariables predicate).any fun metavariable =>
        quantified.contains metavariable
    if dependsOnQuantified then
      some { templateRequirement := requirement.id, predicate }
    else
      none
  change template ∈ eligibleRequirements.filterMap select at member
  rw [List.mem_filterMap] at member
  obtain ⟨rawRequirement, rawMember, produced⟩ := member
  simp only [select] at produced
  split at produced
  · rename_i dependsOnQuantified
    injection produced with templateEq
    subst template
    obtain ⟨metavariable, predicateMember, quantifiedMember⟩ :=
      List.any_eq_true.mp dependsOnQuantified
    have eligibleSublist : eligibleRequirements.Sublist state.requirements :=
      List.filter_sublist.trans (List.drop_sublist _ _)
    refine ⟨rawRequirement, eligibleSublist.subset rawMember, rfl, rfl,
      metavariable, ?_, predicateMember⟩
    simpa [generalizeValue, introducedRequirements, eligibleRequirements,
      blockedVariables, quantified]
      using quantifiedMember
  · contradiction

/-- Every retained local-scheme row depends on a metavariable quantified by
the generalized scheme. -/
theorem generalizeValue_requirement_depends_on_quantified
    (state : State) (locals : TypeSystem.Environment)
    (requirementStart : Nat) (type : Ty) (requirement : LocalSchemeRequirement)
    (member : requirement ∈
      (generalizeValue state locals requirementStart type).requirements) :
    ∃ metavariable,
      metavariable ∈
        (generalizeValue state locals requirementStart type).scheme.quantified ∧
      metavariable ∈
        TypedTraitResolution.predicateVariables requirement.predicate := by
  obtain ⟨_, _, _, _, witness⟩ :=
    generalizeValue_requirement_witness state locals requirementStart type
      requirement member
  exact witness

/-- A monomorphic generalization cannot retain qualified requirements: every
retained row must mention at least one variable quantified by the scheme. -/
theorem generalizeValue_requirements_empty_of_quantified_eq_nil
    (state : State) (locals : TypeSystem.Environment)
    (requirementStart : Nat) (type : Ty)
    (quantifiedEmpty :
      (generalizeValue state locals requirementStart type).scheme.quantified =
        []) :
    (generalizeValue state locals requirementStart type).requirements = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro requirement member
  obtain ⟨metavariable, quantifiedMember, _⟩ :=
    generalizeValue_requirement_depends_on_quantified state locals
      requirementStart type requirement member
  rw [quantifiedEmpty] at quantifiedMember
  simp at quantifiedMember

/-- Every retained local-scheme row comes from a raw inference-ledger row
with the same identity and its predicate under the final substitution. -/
theorem generalizeValue_requirement_source
    (state : State) (locals : TypeSystem.Environment)
    (requirementStart : Nat) (type : Ty) (requirement : LocalSchemeRequirement)
    (member : requirement ∈
      (generalizeValue state locals requirementStart type).requirements) :
    ∃ rawRequirement, rawRequirement ∈ state.requirements ∧
      rawRequirement.id = requirement.templateRequirement ∧
      requirement.predicate = applyPredicate state rawRequirement.predicate := by
  obtain ⟨rawRequirement, rawMember, idEq, predicateEq, _⟩ :=
    generalizeValue_requirement_witness state locals requirementStart type
      requirement member
  exact ⟨rawRequirement, rawMember, idEq, predicateEq⟩

private theorem filterMap_templateRequirementIds_sublist
    (requirements : List Requirement)
    (select : Requirement → Option LocalSchemeRequirement)
    (selectedId : ∀ requirement template,
      select requirement = some template →
      template.templateRequirement = requirement.id) :
    ((requirements.filterMap select).map
      (fun requirement => requirement.templateRequirement)).Sublist
      (requirements.map (fun requirement => requirement.id)) := by
  induction requirements with
  | nil => exact .slnil
  | cons requirement rest induction =>
      cases selected : select requirement with
      | none =>
          simp only [List.filterMap_cons, selected, List.map_cons]
          exact .cons _ induction
      | some template =>
          simp only [List.filterMap_cons, selected, List.map_cons]
          rw [selectedId requirement template selected]
          exact .cons_cons _ induction

/-- Every template identity retained by local generalization comes from the
input state's requirement ledger. -/
theorem generalizeValue_templateIds_sublist (state : State)
    (locals : TypeSystem.Environment) (requirementStart : Nat) (type : Ty) :
    ((generalizeValue state locals requirementStart type).requirements.map
      (fun requirement => requirement.templateRequirement)).Sublist
      (state.requirements.map (fun requirement => requirement.id)) := by
  let introducedRequirements := state.requirements.drop requirementStart
  let eligibleRequirements := introducedRequirements.filter fun requirement =>
    state.directCallRequirements.contains requirement.id &&
      !state.localSchemeAssumptions.contains requirement.id
  let blockedVariables :=
    generalizeValueBlockedVariables state locals requirementStart
  let quantified := type.freeVariables.filter fun metavariable =>
    !(blockedVariables.contains metavariable)
  let select : Requirement → Option LocalSchemeRequirement := fun requirement =>
    let predicate := applyPredicate state requirement.predicate
    let dependsOnQuantified :=
      (TypedTraitResolution.predicateVariables predicate).any fun metavariable =>
        quantified.contains metavariable
    if dependsOnQuantified then
      some { templateRequirement := requirement.id, predicate }
    else
      none
  have selected :
      ((eligibleRequirements.filterMap select).map
        (fun requirement => requirement.templateRequirement)).Sublist
        (eligibleRequirements.map (fun requirement => requirement.id)) := by
    apply filterMap_templateRequirementIds_sublist
    intro requirement template produced
    simp only [select] at produced
    split at produced
    · cases produced
      rfl
    · contradiction
  have eligible : eligibleRequirements.Sublist state.requirements := by
    exact List.filter_sublist.trans (List.drop_sublist _ _)
  change ((eligibleRequirements.filterMap select).map
      (fun requirement => requirement.templateRequirement)).Sublist
    (state.requirements.map (fun requirement => requirement.id))
  exact selected.trans (eligible.map _)

/-- Canonical local generalization never reclassifies an identity that was
already owned by an enclosing local scheme. -/
theorem generalizeValue_templateIds_fresh (state : State)
    (locals : TypeSystem.Environment) (requirementStart : Nat) (type : Ty)
    (id : RequirementId)
    (member : id ∈
      (generalizeValue state locals requirementStart type).requirements.map
        (fun requirement => requirement.templateRequirement)) :
    id ∉ state.localSchemeAssumptions := by
  let introducedRequirements := state.requirements.drop requirementStart
  let eligibleRequirements := introducedRequirements.filter fun requirement =>
    state.directCallRequirements.contains requirement.id &&
      !state.localSchemeAssumptions.contains requirement.id
  let blockedVariables :=
    generalizeValueBlockedVariables state locals requirementStart
  let quantified := type.freeVariables.filter fun metavariable =>
    !(blockedVariables.contains metavariable)
  let select : Requirement → Option LocalSchemeRequirement := fun requirement =>
    let predicate := applyPredicate state requirement.predicate
    let dependsOnQuantified :=
      (TypedTraitResolution.predicateVariables predicate).any fun metavariable =>
        quantified.contains metavariable
    if dependsOnQuantified then
      some { templateRequirement := requirement.id, predicate }
    else
      none
  change id ∈ (eligibleRequirements.filterMap select).map
      (fun requirement => requirement.templateRequirement) at member
  rw [List.mem_map] at member
  obtain ⟨template, templateMember, idEq⟩ := member
  rw [List.mem_filterMap] at templateMember
  obtain ⟨requirement, requirementMember, produced⟩ := templateMember
  simp only [select] at produced
  split at produced
  · injection produced with templateEq
    subst template
    subst id
    have selected := (List.mem_filter.mp requirementMember).2
    have absent := (Bool.and_eq_true_iff.mp selected).2
    intro oldMember
    have present : state.localSchemeAssumptions.contains requirement.id = true :=
      (requirementId_contains_iff_mem _ _).mpr oldMember
    simp [present] at absent
  · contradiction

def coercionRequirements (coercions : List CoercionStep) :
    List RequirementId :=
  coercions.flatMap (·.requirements)

private def nominalTypePartsAux? (type : Ty) (arguments : List Ty) :
    Option (Resolved.DeclarationId × List Ty) :=
  match type with
  | .application function argument =>
      nominalTypePartsAux? function (argument :: arguments)
  | .constructor (.declaration declaration) => some (declaration, arguments)
  | _ => none

def nominalTypeParts? (type : Ty) :
    Option (Resolved.DeclarationId × List Ty) :=
  nominalTypePartsAux? type []

private theorem nominalTypePartsAux?_success_reconstruct
    {type : Ty} {arguments : List Ty}
    {declaration : Resolved.DeclarationId} {resultArguments : List Ty}
    (success : nominalTypePartsAux? type arguments =
      some (declaration, resultArguments)) :
    Ty.applyMany type arguments = Ty.nominal declaration resultArguments := by
  induction type generalizing arguments with
  | application function argument induction =>
      exact induction success
  | constructor constructor =>
      cases constructor with
      | builtin builtin => simp [nominalTypePartsAux?] at success
      | declaration candidate =>
          simp only [nominalTypePartsAux?, Option.some.injEq,
            Prod.mk.injEq] at success
          rcases success with ⟨rfl, rfl⟩
          rfl
  | «variable» | parameter | function | product | mapping | proxy | comptime
  | error =>
      simp [nominalTypePartsAux?] at success

theorem nominalTypeParts?_success_reconstruct
    {type : Ty} {declaration : Resolved.DeclarationId}
    {arguments : List Ty}
    (success : nominalTypeParts? type = some (declaration, arguments)) :
    type = Ty.nominal declaration arguments := by
  simpa only [nominalTypeParts?, Ty.applyMany, List.foldl_nil] using
    nominalTypePartsAux?_success_reconstruct success

private structure AccessibleDataType where
  signature : ProgramDataSignature
  constructors : ProgramConstructorVisibility

private def fullyAccessibleDataType
    (signature : ProgramDataSignature) : AccessibleDataType := {
  signature
  constructors := .ofVisible (signature.constructors.map (·.name))
}

private def dataSignaturesForImportedTypes (context : Context)
    (types : List ProgramImportedType) : List AccessibleDataType :=
  types.filterMap fun imported => do
    let signature ← context.signatures.dataType? imported.declaration.id
    pure { signature, constructors := imported.constructors }

private def dataSignaturesForPublicEntities (context : Context)
    (entities : List ProgramPublicEntity) : List AccessibleDataType :=
  entities.filterMap fun entity => do
    let signature ← context.signatures.dataType? entity.declaration.id
    pure { signature, constructors := entity.constructors }

private theorem dataType?_success_member
    {signatures : ProgramSignatures} {id : Resolved.DeclarationId}
    {dataType : ProgramDataSignature}
    (success : signatures.dataType? id = some dataType) :
    dataType ∈ signatures.dataTypes := by
  apply List.mem_of_find?_eq_some
  simpa [ProgramSignatures.dataType?] using success

private theorem dataType?_success_id
    {signatures : ProgramSignatures} {id : Resolved.DeclarationId}
    {dataType : ProgramDataSignature}
    (success : signatures.dataType? id = some dataType) :
    dataType.id = id := by
  have rawFound : signatures.dataTypes.find?
      (fun candidate => decide (candidate.id = id)) = some dataType := by
    simpa [ProgramSignatures.dataType?] using success
  have accepted : decide (dataType.id = id) = true :=
    List.find?_some
      (p := fun candidate : ProgramDataSignature =>
        decide (candidate.id = id)) rawFound
  exact of_decide_eq_true accepted

private theorem dataSignaturesForImportedTypes_members
    (context : Context) (types : List ProgramImportedType) :
    ∀ accessible ∈ dataSignaturesForImportedTypes context types,
      accessible.signature ∈ context.signatures.dataTypes := by
  intro accessible member
  simp only [dataSignaturesForImportedTypes, List.mem_filterMap] at member
  obtain ⟨imported, _, produced⟩ := member
  cases found : context.signatures.dataType? imported.declaration.id with
  | none => simp [found, pure, Pure.pure] at produced
  | some signature =>
      simp [found, pure, Pure.pure] at produced
      subst accessible
      exact dataType?_success_member found

private theorem dataSignaturesForPublicEntities_members
    (context : Context) (entities : List ProgramPublicEntity) :
    ∀ accessible ∈ dataSignaturesForPublicEntities context entities,
      accessible.signature ∈ context.signatures.dataTypes := by
  intro accessible member
  simp only [dataSignaturesForPublicEntities, List.mem_filterMap] at member
  obtain ⟨entity, _, produced⟩ := member
  cases found : context.signatures.dataType? entity.declaration.id with
  | none => simp [found, pure, Pure.pure] at produced
  | some signature =>
      simp [found, pure, Pure.pure] at produced
      subst accessible
      exact dataType?_success_member found

private def visibleDataTypesNamed (context : Context) (name : String) :
    Except Error (List AccessibleDataType) :=
  let localDataTypes := context.signatures.dataTypes.filter fun dataType =>
    dataType.name == name &&
      decide (dataType.id.moduleId = context.scope.currentModule)
  if !localDataTypes.isEmpty then
    pure (localDataTypes.map fullyAccessibleDataType)
  else
    match context.visibility with
    | .error errors => throw (.importVisibility errors)
    | .ok visibility =>
        pure (dataSignaturesForImportedTypes context
          (visibility.typeBindingsNamed name))

private theorem visibleDataTypesNamed_success_members
    {context : Context} {name : String} {dataTypes : List AccessibleDataType}
    (success : visibleDataTypesNamed context name = .ok dataTypes) :
    ∀ accessible ∈ dataTypes,
      accessible.signature ∈ context.signatures.dataTypes := by
  let localDataTypes := context.signatures.dataTypes.filter fun dataType =>
    dataType.name == name &&
      decide (dataType.id.moduleId = context.scope.currentModule)
  by_cases localEmpty : localDataTypes = []
  · cases imported : context.visibility with
    | error errors =>
        simp [visibleDataTypesNamed, localDataTypes, localEmpty, imported]
          at success
    | ok visibility =>
        simp [visibleDataTypesNamed, localDataTypes, localEmpty, imported,
          pure, Pure.pure, Except.pure] at success
        subst dataTypes
        exact dataSignaturesForImportedTypes_members context
          (visibility.typeBindingsNamed name)
  · simp [visibleDataTypesNamed, localDataTypes, localEmpty, pure,
      Pure.pure, Except.pure] at success
    subst dataTypes
    intro accessible member
    rcases List.mem_map.mp member with ⟨dataType, dataTypeMember, rfl⟩
    exact (List.mem_filter.mp dataTypeMember).1

private def qualifiedDataTypesNamed (context : Context)
    (qualifiers : List String) : Except Error (List AccessibleDataType) := do
  let typeName ← match qualifiers.getLast? with
    | some name => pure name
    | none => pure ""
  let modulePath := qualifiers.dropLast
  if modulePath.isEmpty then
    visibleDataTypesNamed context typeName
  else
    match context.visibility with
    | .error errors => throw (.importVisibility errors)
    | .ok visibility =>
        if visibility.hasNamespaceRoot modulePath then
          pure (dataSignaturesForPublicEntities context
            (visibility.typeEntitiesInNamespacePathNamed modulePath typeName))
        else
          pure []

private theorem qualifiedDataTypesNamed_success_members
    {context : Context} {qualifiers : List String}
    {dataTypes : List AccessibleDataType}
    (success : qualifiedDataTypesNamed context qualifiers = .ok dataTypes) :
    ∀ accessible ∈ dataTypes,
      accessible.signature ∈ context.signatures.dataTypes := by
  have afterTypeName : ∀ typeName,
      (if qualifiers.dropLast.isEmpty then
        visibleDataTypesNamed context typeName
      else
        match context.visibility with
        | .error errors => throw (.importVisibility errors)
        | .ok visibility =>
            if visibility.hasNamespaceRoot qualifiers.dropLast then
              pure (dataSignaturesForPublicEntities context
                (visibility.typeEntitiesInNamespacePathNamed
                  qualifiers.dropLast typeName))
            else
              pure []) = .ok dataTypes →
        ∀ accessible ∈ dataTypes,
          accessible.signature ∈ context.signatures.dataTypes := by
    intro typeName reduced
    cases pathEmpty : qualifiers.dropLast.isEmpty with
    | true =>
        apply visibleDataTypesNamed_success_members
        simpa [pathEmpty] using reduced
    | false =>
        cases imported : context.visibility with
        | error errors =>
            simp [pathEmpty, imported] at reduced
        | ok visibility =>
            cases namespaceRoot : visibility.hasNamespaceRoot
                qualifiers.dropLast with
            | false =>
                simp [pathEmpty, imported, namespaceRoot, pure, Pure.pure,
                  Except.pure] at reduced
                subst dataTypes
                simp
            | true =>
                simp [pathEmpty, imported, namespaceRoot, pure, Pure.pure,
                  Except.pure] at reduced
                subst dataTypes
                exact dataSignaturesForPublicEntities_members context
                  (visibility.typeEntitiesInNamespacePathNamed
                    qualifiers.dropLast typeName)
  cases last : qualifiers.getLast? with
  | none =>
      apply afterTypeName ""
      simpa [qualifiedDataTypesNamed, last, bind, Except.bind, pure, Pure.pure,
        Except.pure] using success
  | some typeName =>
      apply afterTypeName typeName
      simpa [qualifiedDataTypesNamed, last, bind, Except.bind, pure, Pure.pure,
        Except.pure] using success

private def constructorsInDataTypes (dataTypes : List AccessibleDataType)
    (name : String) :
    List (ProgramDataSignature × ProgramDataConstructorSignature) :=
  dataTypes.flatMap fun dataType =>
    dataType.signature.constructors.filterMap fun constructor =>
      if constructor.name == name && dataType.constructors.contains name then
        some (dataType.signature, constructor)
      else none

private theorem constructorsInDataTypes_member_origin
    {dataTypes : List AccessibleDataType} {name : String}
    {dataType : ProgramDataSignature}
    {constructor : ProgramDataConstructorSignature}
    (member : (dataType, constructor) ∈
      constructorsInDataTypes dataTypes name) :
    ∃ accessible ∈ dataTypes,
      dataType = accessible.signature ∧
        constructor ∈ accessible.signature.constructors ∧
        constructor.name = name := by
  unfold constructorsInDataTypes at member
  rcases List.mem_flatMap.mp member with
    ⟨accessible, accessibleMember, constructorMember⟩
  simp only [List.mem_filterMap] at constructorMember
  obtain ⟨candidate, candidateMember, produced⟩ := constructorMember
  split at produced <;> rename_i accepted
  · simp only [Option.some.injEq, Prod.mk.injEq] at produced
    rcases produced with ⟨dataTypeEq, rfl⟩
    exact ⟨accessible, accessibleMember, dataTypeEq.symm, candidateMember,
      beq_iff_eq.mp (Bool.and_eq_true_iff.mp accepted).1⟩
  · contradiction

private theorem constructorsInDataTypes_member_facts
    {context : Context} {dataTypes : List AccessibleDataType} {name : String}
    (cataloged : ∀ accessible ∈ dataTypes,
      accessible.signature ∈ context.signatures.dataTypes)
    {dataType : ProgramDataSignature}
    {constructor : ProgramDataConstructorSignature}
    (member : (dataType, constructor) ∈
      constructorsInDataTypes dataTypes name) :
    dataType ∈ context.signatures.dataTypes ∧
      constructor ∈ dataType.constructors := by
  rcases constructorsInDataTypes_member_origin member with
    ⟨accessible, accessibleMember, rfl, constructorMember, _⟩
  exact ⟨cataloged accessible accessibleMember, constructorMember⟩

private theorem constructorsInDataTypes_member_name
    {dataTypes : List AccessibleDataType} {name : String}
    {dataType : ProgramDataSignature}
    {constructor : ProgramDataConstructorSignature}
    (member : (dataType, constructor) ∈
      constructorsInDataTypes dataTypes name) :
    constructor.name = name := by
  rcases constructorsInDataTypes_member_origin member with
    ⟨_, _, _, _, nameEqual⟩
  exact nameEqual

private def exactConstructorCandidate (qualifiers : List String) (name : String) :
    List (ProgramDataSignature × ProgramDataConstructorSignature) →
      Except Error (ProgramDataSignature × ProgramDataConstructorSignature)
  | [] => throw (.unknownConstructor qualifiers name)
  | [candidate] => pure candidate
  | candidates => throw (.ambiguousConstructor qualifiers name
      (candidates.map fun candidate => candidate.2.id))

private theorem exactConstructorCandidate_success_member
    {qualifiers : List String} {name : String}
    {candidates : List
      (ProgramDataSignature × ProgramDataConstructorSignature)}
    {candidate : ProgramDataSignature × ProgramDataConstructorSignature}
    (success : exactConstructorCandidate qualifiers name candidates =
      .ok candidate) :
    candidate ∈ candidates := by
  cases candidates with
  | nil =>
      simp [exactConstructorCandidate] at success
  | cons head tail =>
      cases tail with
      | nil =>
          simp [exactConstructorCandidate, pure, Pure.pure, Except.pure]
            at success
          subst candidate
          simp
      | cons second rest =>
          simp [exactConstructorCandidate] at success

def explicitConstructorCandidate (context : Context)
    (qualifiers : List String) (name : String) :
    Except Error (ProgramDataSignature × ProgramDataConstructorSignature) := do
  exactConstructorCandidate qualifiers name
    (constructorsInDataTypes (← qualifiedDataTypesNamed context qualifiers) name)

/-- An explicitly selected constructor comes from the whole-program data
catalog and from the constructor list of its selected data declaration. -/
theorem explicitConstructorCandidate_success_members
    {context : Context} {qualifiers : List String} {name : String}
    {dataType : ProgramDataSignature}
    {constructor : ProgramDataConstructorSignature}
    (success : explicitConstructorCandidate context qualifiers name =
      .ok (dataType, constructor)) :
    dataType ∈ context.signatures.dataTypes ∧
      constructor ∈ dataType.constructors := by
  cases found : qualifiedDataTypesNamed context qualifiers with
  | error errors =>
      simp [explicitConstructorCandidate, found, bind, Except.bind] at success
  | ok dataTypes =>
      have selected : (dataType, constructor) ∈
          constructorsInDataTypes dataTypes name := by
        apply exactConstructorCandidate_success_member
        simpa [explicitConstructorCandidate, found, bind, Except.bind, pure,
          Pure.pure, Except.pure] using success
      exact constructorsInDataTypes_member_facts
        (qualifiedDataTypesNamed_success_members found) selected

/-- An explicitly selected constructor has the name requested by the source
path. -/
theorem explicitConstructorCandidate_success_name
    {context : Context} {qualifiers : List String} {name : String}
    {dataType : ProgramDataSignature}
    {constructor : ProgramDataConstructorSignature}
    (success : explicitConstructorCandidate context qualifiers name =
      .ok (dataType, constructor)) :
    constructor.name = name := by
  cases found : qualifiedDataTypesNamed context qualifiers with
  | error errors =>
      simp [explicitConstructorCandidate, found, bind, Except.bind] at success
  | ok dataTypes =>
      apply constructorsInDataTypes_member_name
      apply exactConstructorCandidate_success_member
      simpa [explicitConstructorCandidate, found, bind, Except.bind, pure,
        Pure.pure, Except.pure] using success

/-- The complete stable provenance boundary for explicit constructor
selection. -/
theorem explicitConstructorCandidate_success_facts
    {context : Context} {qualifiers : List String} {name : String}
    {dataType : ProgramDataSignature}
    {constructor : ProgramDataConstructorSignature}
    (success : explicitConstructorCandidate context qualifiers name =
      .ok (dataType, constructor)) :
    dataType ∈ context.signatures.dataTypes ∧
      constructor ∈ dataType.constructors ∧
      constructor.name = name := by
  exact ⟨(explicitConstructorCandidate_success_members success).1,
    (explicitConstructorCandidate_success_members success).2,
    explicitConstructorCandidate_success_name success⟩

def contextualConstructorCandidate (context : Context) (state : State)
    (expected : Option Ty) (name : String) :
    Except Error (ProgramDataSignature × ProgramDataConstructorSignature × List Ty) := do
  let expected ← match expected with
    | some expected => pure (state.resolve expected)
    | none => throw (.constructorNeedsExpectedType name)
  let (declaration, arguments) ← match nominalTypeParts? expected with
    | some parts => pure parts
    | none => throw (.constructorNeedsExpectedType name)
  let dataType ← match context.signatures.dataType? declaration with
    | some dataType => pure dataType
    | none => throw (.unknownConstructor [] name)
  -- The builtin `sum`'s constructors are visible everywhere, as upstream's builtin ones are.
  let constructorVisibility ←
    if decide (dataType.id.moduleId = context.scope.currentModule) ||
        isBuiltinSumModule dataType.id.moduleId then
      pure (fullyAccessibleDataType dataType).constructors
    else
      match context.visibility with
      | .error errors => throw (.importVisibility errors)
      | .ok visibility =>
          pure <| (visibility.constructorVisibilityForDeclaration? dataType.id).getD
            .opaqueData
  let constructor ← exactConstructorCandidate [] name
    (constructorsInDataTypes [{
      signature := dataType
      constructors := constructorVisibility
    }] name)
  pure (constructor.1, constructor.2, arguments)

/-- Contextual constructor selection preserves catalog provenance, the
queried constructor name, and the nominal expected type that supplied its
type arguments. -/
theorem contextualConstructorCandidate_success_facts_with_name
    {context : Context} {state : State} {expected : Option Ty} {name : String}
    {dataType : ProgramDataSignature}
    {constructor : ProgramDataConstructorSignature} {arguments : List Ty}
    (success : contextualConstructorCandidate context state expected name =
      .ok (dataType, constructor, arguments)) :
    dataType ∈ context.signatures.dataTypes ∧
      constructor ∈ dataType.constructors ∧
      constructor.name = name ∧
      ∃ expectedType,
          expected = some expectedType ∧
            state.resolve expectedType = Ty.nominal dataType.id arguments := by
  cases expected with
  | none =>
      simp [contextualConstructorCandidate, bind, Except.bind, pure,
        Pure.pure, Except.pure] at success
  | some expectedType =>
      cases parts : nominalTypeParts? (state.resolve expectedType) with
      | none =>
          simp [contextualConstructorCandidate, parts, bind, Except.bind, pure,
            Pure.pure, Except.pure] at success
      | some result =>
          rcases result with ⟨declaration, sourceArguments⟩
          have nominal := nominalTypeParts?_success_reconstruct parts
          cases found : context.signatures.dataType? declaration with
          | none =>
              simp [contextualConstructorCandidate, parts, found, bind,
                Except.bind, pure, Pure.pure, Except.pure] at success
          | some sourceDataType =>
              have sourceDataTypeMember :
                  sourceDataType ∈ context.signatures.dataTypes :=
                dataType?_success_member found
              have nominalSource : state.resolve expectedType =
                  Ty.nominal sourceDataType.id sourceArguments := by
                rw [dataType?_success_id found]
                exact nominal
              have selectedFacts : ∀ visibility selectedDataType
                  selectedConstructor,
                  exactConstructorCandidate [] name
                    (constructorsInDataTypes [{
                      signature := sourceDataType
                      constructors := visibility
                    }] name) = .ok (selectedDataType, selectedConstructor) →
                  selectedDataType = sourceDataType ∧
                    selectedDataType ∈ context.signatures.dataTypes ∧
                    selectedConstructor ∈ selectedDataType.constructors ∧
                    selectedConstructor.name = name := by
                intro visibility selectedDataType selectedConstructor selected
                rcases constructorsInDataTypes_member_origin
                    (exactConstructorCandidate_success_member selected) with
                  ⟨accessible, accessibleMember, selectedOwner,
                    constructorMember, constructorName⟩
                simp only [List.mem_singleton] at accessibleMember
                subst accessible
                subst selectedDataType
                exact ⟨rfl, sourceDataTypeMember, constructorMember,
                  constructorName⟩
              cases isLocal : (decide
                  (sourceDataType.id.moduleId = context.scope.currentModule) ||
                    isBuiltinSumModule sourceDataType.id.moduleId) with
              | true =>
                  cases selected : exactConstructorCandidate [] name
                      (constructorsInDataTypes [{
                        signature := sourceDataType
                        constructors :=
                          (fullyAccessibleDataType sourceDataType).constructors
                      }] name) with
                  | error error =>
                      simp [contextualConstructorCandidate, parts, found,
                        isLocal, selected, bind, Except.bind, pure, Pure.pure,
                        Except.pure] at success
                  | ok selectedConstructor =>
                      rcases selectedConstructor with
                        ⟨selectedDataType, selectedConstructor⟩
                      have provenance := selectedFacts
                        (fullyAccessibleDataType sourceDataType).constructors
                        selectedDataType selectedConstructor selected
                      simp [contextualConstructorCandidate, parts, found,
                        isLocal, selected, bind, Except.bind, pure, Pure.pure,
                        Except.pure] at success
                      rcases success with ⟨rfl, rfl, rfl⟩
                      have nominalSelected : state.resolve expectedType =
                          Ty.nominal selectedDataType.id sourceArguments := by
                        rw [provenance.1]
                        exact nominalSource
                      exact ⟨provenance.2.1, provenance.2.2.1,
                        provenance.2.2.2, expectedType, rfl, nominalSelected⟩
              | false =>
                  cases imported : context.visibility with
                  | error errors =>
                      simp [contextualConstructorCandidate, parts, found,
                        isLocal, imported, bind, Except.bind, pure, Pure.pure,
                        Except.pure] at success
                  | ok visibility =>
                      let constructorVisibility :=
                        (visibility.constructorVisibilityForDeclaration?
                          sourceDataType.id).getD .opaqueData
                      cases selected : exactConstructorCandidate [] name
                          (constructorsInDataTypes [{
                            signature := sourceDataType
                            constructors := constructorVisibility
                          }] name) with
                      | error error =>
                          simp [contextualConstructorCandidate, parts, found,
                            isLocal, imported, constructorVisibility, selected,
                            bind, Except.bind, pure, Pure.pure, Except.pure]
                            at success
                      | ok selectedConstructor =>
                          rcases selectedConstructor with
                            ⟨selectedDataType, selectedConstructor⟩
                          have provenance := selectedFacts
                            constructorVisibility selectedDataType
                            selectedConstructor selected
                          simp [contextualConstructorCandidate, parts, found,
                            isLocal, imported, constructorVisibility, selected,
                            bind, Except.bind, pure, Pure.pure, Except.pure]
                            at success
                          rcases success with ⟨rfl, rfl, rfl⟩
                          have nominalSelected : state.resolve expectedType =
                              Ty.nominal selectedDataType.id sourceArguments := by
                            rw [provenance.1]
                            exact nominalSource
                          exact ⟨provenance.2.1, provenance.2.2.1,
                            provenance.2.2.2, expectedType, rfl,
                            nominalSelected⟩

/-- Contextual constructor selection preserves both catalog provenance and
the nominal expected type that supplied its type arguments. -/
theorem contextualConstructorCandidate_success_facts
    {context : Context} {state : State} {expected : Option Ty} {name : String}
    {dataType : ProgramDataSignature}
    {constructor : ProgramDataConstructorSignature} {arguments : List Ty}
    (success : contextualConstructorCandidate context state expected name =
      .ok (dataType, constructor, arguments)) :
    dataType ∈ context.signatures.dataTypes ∧
      constructor ∈ dataType.constructors ∧
      ∃ expectedType,
        expected = some expectedType ∧
          state.resolve expectedType = Ty.nominal dataType.id arguments := by
  rcases contextualConstructorCandidate_success_facts_with_name success with
    ⟨dataTypeMember, constructorMember, _, expectedFacts⟩
  exact ⟨dataTypeMember, constructorMember, expectedFacts⟩

/-- A contextually selected constructor has the name requested by the source
pattern. -/
theorem contextualConstructorCandidate_success_name
    {context : Context} {state : State} {expected : Option Ty} {name : String}
    {dataType : ProgramDataSignature}
    {constructor : ProgramDataConstructorSignature} {arguments : List Ty}
    (success : contextualConstructorCandidate context state expected name =
      .ok (dataType, constructor, arguments)) :
    constructor.name = name :=
  (contextualConstructorCandidate_success_facts_with_name success).2.2.1

/-- `.true` and `.false` at an expected type that is `bool`, with no arguments or with `()`: the
booleans, as upstream reads a leading dot at a builtin type (`builtin_ctor_for_expected`). With no
expected type, or one that is not `bool`, the name is left to the data types, which refuse it. -/
def leadingDotBoolean? (state : State) (expected : Option Ty) (name : String)
    (arguments : Option (Syntax.DelimitedList Syntax.Expr)) : Option Bool :=
  match expected with
  | some type =>
      if (name == "true" || name == "false") &&
          (arguments.map (·.elements.isEmpty)).getD true &&
          decide (state.resolve type = Ty.bool) then
        some (name == "true")
      else none
  | none => none

/-- The leading-dot arm's choice: the boolean that `leadingDotBoolean?` reads, or else the data
type's constructor. It is a function, not a branch of the arm, so the arm stays one case of
`inferExprFuel.mutual_induct`; `leadingDotChoice_eq` unfolds it to a `match` for `simp` and
`split`. -/
def leadingDotChoice {β : Type} (boolean : Option Bool) (data : β) (record : Bool → β) : β :=
  match boolean with
  | some value => record value
  | none => data

@[simp] theorem leadingDotChoice_eq {β : Type} (boolean : Option Bool) (data : β)
    (record : Bool → β) :
    leadingDotChoice boolean data record =
      (match boolean with
       | some value => record value
       | none => data) := rfl

/-- A boolean that `leadingDotBoolean?` reads has an expected type that resolves to `bool`, and is
the one its name spells. -/
theorem leadingDotBoolean?_some
    {state : State} {expected : Option Ty} {name : String}
    {arguments : Option (Syntax.DelimitedList Syntax.Expr)} {value : Bool}
    (boolean : leadingDotBoolean? state expected name arguments = some value) :
    ∃ type, expected = some type ∧ state.resolve type = Ty.bool ∧
      (name == "true" || name == "false") = true ∧ value = (name == "true") := by
  cases expected with
  | none => simp [leadingDotBoolean?] at boolean
  | some type =>
      simp only [leadingDotBoolean?] at boolean
      split at boolean
      · rename_i condition
        simp only [Bool.and_eq_true, decide_eq_true_eq] at condition
        cases boolean
        exact ⟨type, rfl, condition.2, condition.1.1, rfl⟩
      · cases boolean

private theorem foldl_application_ne_constructor :
    ∀ (arguments : List Ty) (function argument : Ty) (head : TypeConstructorId),
      arguments.foldl Ty.application (.application function argument) ≠ .constructor head
  | [], _, _, _ => by intro equal; cases equal
  | next :: rest, function, argument, head =>
      foldl_application_ne_constructor rest (.application function argument) next head

/-- A nominal type is never `bool`. -/
theorem nominal_ne_bool (declaration : Resolved.DeclarationId) (arguments : List Ty) :
    Ty.nominal declaration arguments ≠ Ty.bool := by
  cases arguments with
  | nil => intro equal; simp [Ty.nominal, Ty.applyMany, Ty.bool] at equal
  | cons first rest => exact foldl_application_ne_constructor rest _ first _

/-- No data type's constructor is selected where the expected type resolves to `bool`. -/
theorem contextualConstructorCandidate_ne_ok_of_bool
    {context : Context} {state : State} {type : Ty} {name : String}
    (resolved : state.resolve type = Ty.bool) (result) :
    contextualConstructorCandidate context state (some type) name ≠ .ok result := by
  intro success
  rcases contextualConstructorCandidate_success_facts success with
    ⟨_, _, expectedType, expectedEq, nominalEq⟩
  cases expectedEq
  exact nominal_ne_bool _ _ (nominalEq.symm.trans resolved)

/-- Where `leadingDotBoolean?` reads a boolean, no data type's constructor is selected. -/
theorem contextualConstructorCandidate_ne_ok_of_leadingDotBoolean
    {context : Context} {state : State} {expected : Option Ty} {name : String}
    {arguments : Option (Syntax.DelimitedList Syntax.Expr)} {value : Bool}
    (boolean : leadingDotBoolean? state expected name arguments = some value) (result) :
    contextualConstructorCandidate context state expected name ≠ .ok result := by
  rcases leadingDotBoolean?_some boolean with ⟨type, rfl, resolved, _, _⟩
  exact contextualConstructorCandidate_ne_ok_of_bool resolved result

/-- Where a data type's constructor is selected, `leadingDotBoolean?` reads no boolean. -/
theorem leadingDotBoolean?_eq_none_of_contextual_success
    {context : Context} {state : State} {expected : Option Ty} {name : String}
    {arguments : Option (Syntax.DelimitedList Syntax.Expr)} {result}
    (success : contextualConstructorCandidate context state expected name = .ok result) :
    leadingDotBoolean? state expected name arguments = none := by
  cases boolean : leadingDotBoolean? state expected name arguments with
  | none => rfl
  | some value =>
      exact absurd success (contextualConstructorCandidate_ne_ok_of_leadingDotBoolean boolean _)

/-- Applying constructor parameters cannot introduce an out-of-range flexible
variable when both the actual arguments and source payload types are bounded. -/
theorem instantiateDataConstructor_types_variablesBelow
    {dataType : ProgramDataSignature}
    {constructor : ProgramDataConstructorSignature} {arguments : List Ty}
    {next : Nat}
    (argumentsBelow : ∀ argument ∈ arguments,
      argument.VariablesBelow next)
    (payloadTypesBelow : ∀ payload ∈ constructor.payloadTypes,
      payload.VariablesBelow next) :
    (∀ payload ∈
        (instantiateDataConstructor dataType constructor arguments).payloadTypes,
      payload.VariablesBelow next) ∧
      Ty.VariablesBelow next
        (instantiateDataConstructor dataType constructor arguments).resultType := by
  constructor
  · intro payload member
    change payload ∈ constructor.payloadTypes.map
      (TypeSystem.ParameterSubstitution.apply
        (dataType.parameters.zip arguments)) at member
    rcases List.mem_map.mp member with
      ⟨sourcePayload, sourceMember, rfl⟩
    apply TypeSystem.ParameterSubstitution.apply_variables_below
    · intro parameter replacement entryMember
      exact argumentsBelow replacement (List.of_mem_zip entryMember).2
    · exact payloadTypesBelow sourcePayload sourceMember
  · exact Ty.variablesBelow_nominal argumentsBelow

def freshDataConstructorInstantiation
    (dataType : ProgramDataSignature)
    (constructor : ProgramDataConstructorSignature)
    (state : State) : DataConstructorInstantiation × State :=
  let (arguments, state) := dataType.parameters.foldl
    (fun (result : List Ty × State) _ =>
      let (type, state) := result.2.fresh
      (result.1 ++ [type], state)) ([], state)
  (instantiateDataConstructor dataType constructor arguments, state)

/-- Whether a declared function or a builtin takes an unqualified name before a constructor
that shares its type's name: upstream calls the function or the builtin, as a bare name in an
expression reads it first. -/
def functionOrBuiltinNamed (context : Context) (name : String) : Bool :=
  match functionsNamed context name with
  | .ok (_ :: _) => true
  | _ => (builtinNamed? context name).isSome

/-- The one method named `name` among the traits the current module declares, which a bare call
`name(args)` reaches after the module's locals, functions and builtins and before a constructor
that shares its type's name, as upstream's `lookup_unqualified_class_method` finds it. Two traits
with such a method give none, and so does a method of an imported trait. A function of std the
module imports by that name, selected or by a wildcard, comes before the method, as upstream's
`lookup_qualified_term` does, so it gives none too (`standardFunctionBound`). -/
def ownTraitMethodNamed? (context : Context) (name : String) :
    Option (ProgramTraitSignature × ProgramTraitMethodSignature) :=
  if standardFunctionBound context.environment context.scope.currentModule name then none
  else
  match context.signatures.traits.filter (fun signature =>
      decide (signature.id.moduleId = context.scope.currentModule) &&
        signature.methods.any fun method => method.name == name) with
  | [signature] =>
      match signature.methods.filter fun method => method.name == name with
      | [method] => some (signature, method)
      | _ => none
  | _ => none

/-- What a bare call's trait method is: the one method of its name of one of the catalog's traits.
-/
theorem ownTraitMethodNamed?_some {context : Context} {name : String}
    {signature : ProgramTraitSignature} {method : ProgramTraitMethodSignature}
    (found : ownTraitMethodNamed? context name = some (signature, method)) :
    signature ∈ context.signatures.traits ∧
      signature.methods.filter (fun candidate => candidate.name == name) = [method] := by
  unfold ownTraitMethodNamed? at found
  split at found
  · cases found
  · split at found
    · rename_i owner listed
      split at found
      · rename_i only methods
        cases found
        have member : signature ∈ context.signatures.traits.filter (fun signature =>
            decide (signature.id.moduleId = context.scope.currentModule) &&
              signature.methods.any fun method => method.name == name) := by
          rw [listed]; exact List.mem_singleton_self _
        exact ⟨(List.mem_filter.mp member).1, methods⟩
      · cases found
    · cases found

/-- The traits a module sees: its own, the ones it imports, selected or by a wildcard, under
whatever name an import gives them, and those of the modules an imported namespace reaches, which
it sees qualified (`namespaceTraitIds`). -/
def visibleTraitIds (context : Context) : List Resolved.DeclarationId :=
  (context.signatures.traits.filter fun signature =>
      decide (signature.id.moduleId = context.scope.currentModule)).map (·.id) ++
    match context.visibility with
    | .ok visibility => visibility.traits.map (·.declaration.id) ++ visibility.namespaceTraitIds
    | .error _ => []

/-- Whether a std trait the module's imports show, by its name, a wildcard or a namespace, directly
or through a user module's exports, declares a method `name` (`standardTraitsImported`,
`namespaceStandardTraits`, `standardTraitMethods`). Lean has none of their declarations, but
upstream counts std's method among a receiver's candidates. -/
def standardTraitMethodVisible (context : Context) (name : String) : Bool :=
  match context.visibility with
  | .ok visibility =>
      (standardTraitsImported context.environment visibility.publicInterfaces
          context.scope.currentModule ++ visibility.namespaceStandardTraits).any
        fun (module, trait) => (standardTraitMethods module trait).contains name
  | .error _ => false

/-- The one method named `name` among the traits a module sees, its own or imported ones, which a
call `e.name(args)` reaches with `e` its receiver, as upstream's
`lookup_unique_visible_class_method` finds it. Two traits with such a method give none, and so
does a std trait the module's imports show with one (`standardTraitMethodVisible`), since std's
method is a second one. -/
def visibleTraitMethodNamed? (context : Context) (name : String) :
    Option (ProgramTraitSignature × ProgramTraitMethodSignature) :=
  if standardTraitMethodVisible context name then none
  else
  match context.signatures.traits.filter (fun signature =>
      (visibleTraitIds context).contains signature.id &&
        signature.methods.any fun method => method.name == name) with
  | [signature] =>
      match signature.methods.filter fun method => method.name == name with
      | [method] => some (signature, method)
      | _ => none
  | _ => none

/-- What a receiver's trait method is: the one method of its name of one of the catalog's traits.
-/
theorem visibleTraitMethodNamed?_some {context : Context} {name : String}
    {signature : ProgramTraitSignature} {method : ProgramTraitMethodSignature}
    (found : visibleTraitMethodNamed? context name = some (signature, method)) :
    signature ∈ context.signatures.traits ∧
      signature.methods.filter (fun candidate => candidate.name == name) = [method] := by
  unfold visibleTraitMethodNamed? at found
  split at found
  · cases found
  split at found
  · rename_i only listed
    split at found
    · rename_i methods
      cases found
      have member : signature ∈ context.signatures.traits.filter (fun signature =>
          (visibleTraitIds context).contains signature.id &&
            signature.methods.any fun method => method.name == name) := by
        rw [listed]; exact List.mem_singleton_self _
      exact ⟨(List.mem_filter.mp member).1, methods⟩
    · cases found
  · cases found

/-- The builtin `sum`'s data type, where the load added its module (`isBuiltinSumModule`), whose
`inl` and `inr` construct it unqualified after a program's own names, as upstream's builtin terms
come last. -/
def builtinSumDataTypes (context : Context) : List AccessibleDataType :=
  (context.signatures.dataTypes.filter fun dataType =>
    isBuiltinSumModule dataType.id.moduleId).map fullyAccessibleDataType

private theorem builtinSumDataTypes_members {context : Context} :
    ∀ accessible ∈ builtinSumDataTypes context,
      accessible.signature ∈ context.signatures.dataTypes := by
  intro accessible member
  rcases List.mem_map.mp member with ⟨dataType, dataTypeMember, rfl⟩
  exact (List.mem_filter.mp dataTypeMember).1

def constructorCalleeCandidates (context : Context) (state : State)
    (callee : Syntax.Expr) :
    Except Error
      (List (ProgramDataSignature × ProgramDataConstructorSignature)) := do
  match calleeQualifiedIdentifier? callee with
  | some (qualifiers, name) =>
      match qualifiers with
      | root :: _ =>
          if (state.lookupBinder? root).isSome then pure []
          else
            pure (constructorsInDataTypes
              (← qualifiedDataTypesNamed context qualifiers) name)
      | [] => pure []
  | none =>
      match calleeIdentifier? callee with
      | none => pure []
      | some name =>
          if (state.lookupBinder? name).isSome then pure []
          else if functionOrBuiltinNamed context name then pure []
          else
            let sameName := (← visibleDataTypesNamed context name).filter fun dataType =>
              dataType.signature.name == name
            if sameName.isEmpty && (name == "inl" || name == "inr") then
              pure (constructorsInDataTypes (builtinSumDataTypes context) name)
            -- A trait method of the module's own comes before a constructor that shares its
            -- type's name, as upstream's lookup order has it.
            else if (ownTraitMethodNamed? context name).isSome then pure []
            else
              pure (constructorsInDataTypes sameName name)

/-- Constructor-callee discovery only returns constructors paired with their
owning declarations from the whole-program data catalog. -/
theorem constructorCalleeCandidates_success_members
    {context : Context} {state : State} {callee : Syntax.Expr}
    {candidates : List
      (ProgramDataSignature × ProgramDataConstructorSignature)}
    (success : constructorCalleeCandidates context state callee =
      .ok candidates) :
    ∀ dataType constructor, (dataType, constructor) ∈ candidates →
      dataType ∈ context.signatures.dataTypes ∧
        constructor ∈ dataType.constructors := by
  intro dataType constructor member
  cases qualified : calleeQualifiedIdentifier? callee with
  | some qualifiedName =>
      rcases qualifiedName with ⟨qualifiers, name⟩
      cases qualifiers with
      | nil =>
          simp [constructorCalleeCandidates, qualified, pure, Pure.pure,
            Except.pure] at success
          subst candidates
          simp at member
      | cons root rest =>
          cases binder : state.lookupBinder? root with
          | some binding =>
              simp [constructorCalleeCandidates, qualified, binder, pure,
                Pure.pure, Except.pure] at success
              subst candidates
              simp at member
          | none =>
              cases found : qualifiedDataTypesNamed context (root :: rest) with
              | error errors =>
                  simp [constructorCalleeCandidates, qualified, binder, found,
                    bind, Except.bind] at success
              | ok dataTypes =>
                  simp [constructorCalleeCandidates, qualified, binder, found,
                    bind, Except.bind, pure, Pure.pure, Except.pure] at success
                  subst candidates
                  exact constructorsInDataTypes_member_facts
                    (qualifiedDataTypesNamed_success_members found) member
  | none =>
      cases identifier : calleeIdentifier? callee with
      | none =>
          simp [constructorCalleeCandidates, qualified, identifier, pure,
            Pure.pure, Except.pure] at success
          subst candidates
          simp at member
      | some name =>
          cases binder : state.lookupBinder? name with
          | some binding =>
              simp [constructorCalleeCandidates, qualified, identifier, binder,
                pure, Pure.pure, Except.pure] at success
              subst candidates
              simp at member
          | none =>
              cases taken : functionOrBuiltinNamed context name with
              | true =>
                  simp [constructorCalleeCandidates, qualified, identifier, binder,
                    taken, pure, Pure.pure, Except.pure] at success
                  subst candidates
                  simp at member
              | false =>
                  cases found : visibleDataTypesNamed context name with
                  | error errors =>
                      simp [constructorCalleeCandidates, qualified, identifier,
                        binder, taken, found, bind, Except.bind] at success
                  | ok dataTypes =>
                      simp only [constructorCalleeCandidates, qualified, identifier,
                        binder, taken, found, bind, Except.bind, pure, Pure.pure,
                        Except.pure, Option.isSome_none, Bool.false_eq_true, if_false] at success
                      split at success
                      · simp only [Except.ok.injEq] at success
                        subst candidates
                        exact constructorsInDataTypes_member_facts builtinSumDataTypes_members member
                      · split at success
                        · simp only [Except.ok.injEq] at success
                          subst candidates
                          simp at member
                        · simp only [Except.ok.injEq] at success
                          subst candidates
                          apply constructorsInDataTypes_member_facts _ member
                          intro accessible accessibleMember
                          exact visibleDataTypesNamed_success_members found accessible
                            (List.mem_filter.mp accessibleMember).1

/-- Distinguish an existing data namespace with a missing constructor from an
ordinary qualified function/member expression.  Local roots continue to shadow
type namespaces. -/
private def missingExplicitConstructor? (context : Context) (state : State)
    (callee : Syntax.Expr) : Except Error (Option (List String × String)) := do
  match calleeQualifiedIdentifier? callee with
  | some (qualifiers, name) =>
      match qualifiers with
      | root :: _ =>
          if (state.lookupBinder? root).isSome then pure none
          else
            let dataTypes ← qualifiedDataTypesNamed context qualifiers
            if dataTypes.isEmpty then pure none
            else if (constructorsInDataTypes dataTypes name).isEmpty then
              pure (some (qualifiers, name))
            else pure none
      | [] => pure none
  | none => pure none

/-- Append an already allocated coercion path to one expression node.  The
node's authoritative type advances to the final coercion target while its
requirements and retained path preserve source order. -/
def appendExpressionCoercions (node : ExpressionNode)
    (coercions : List CoercionStep) : ExpressionNode := {
  node with
  type := coercions.foldl (fun _ step => step.target) node.type
  requirements := node.requirements ++ coercionRequirements coercions
  coercions := node.coercions ++ coercions
}

def attachExpressionCoercions (state : State)
    (entries : List ExpressionCoercions) : State :=
  entries.foldl (fun state entry =>
    state.modifyExpressionNode entry.expression fun node =>
      appendExpressionCoercions node entry.coercions) state

def recordExpression (source : Syntax.Expr) (expression : InferredExpression)
    (form : ExpressionForm) (requirements : List RequirementId)
    (coercions : List CoercionStep) (state : State)
    (localSchemeInstantiationStart : Option Nat := none) :
    InferredExpression × State :=
  let node : ExpressionNode := {
    id := expression.id
    span := source.span
    type := expression.type
    form
    requirements
    coercions
    localSchemeInstantiationStart
  }
  (expression, state.recordNode (.expression node))

def recordExpressionWithExpected (context : Context) (source : Syntax.Expr)
    (id : ExpressionId) (type : Ty) (form : ExpressionForm)
    (requirements : List RequirementId) (expected : Option Ty) (state : State)
    (localSchemeInstantiationStart : Option Nat := none) :
    Except Error (InferredExpression × State) := do
  let fitted ← withExpected context state { id, type } expected
  pure <| recordExpression source fitted.expression form
    (requirements ++ coercionRequirements fitted.coercions)
    fitted.coercions fitted.state localSchemeInstantiationStart

def recordSelectedCallResult (source callee : Syntax.Expr) (name : String)
    (arguments : List InferredExpression) (attempt : CandidateAttemptResult)
    (result : InferredExpression) (trailingCoercions : List CoercionStep)
    (state : State) :
    InferredExpression × State :=
  let state := attachExpressionCoercions state attempt.argumentCoercions
  let (calleeId, state) := state.allocateExpressionId
  let calleeExpression : InferredExpression := {
    id := calleeId
    type := state.resolve attempt.instantiation.type
  }
  let (_, state) := recordExpression callee calleeExpression
    (.reference name (.declaration attempt.instantiation)) [] [] state
  recordExpression source result
    (.call calleeId (arguments.map (·.id))
      (.declaration attempt.instantiation))
    (coercionRequirements attempt.callCoercions ++
      attempt.signatureRequirements ++
      coercionRequirements trailingCoercions)
    (attempt.callCoercions ++ trailingCoercions) state

def recordSelectedCall (source callee : Syntax.Expr) (name : String)
    (arguments : List InferredExpression) (attempt : CandidateAttemptResult) :
    InferredExpression × State :=
  recordSelectedCallResult source callee name arguments attempt
    attempt.result [] attempt.state

def recordIndirectCall (source : Syntax.Expr) (callee : InferredExpression)
    (arguments : List InferredExpression) (result : IndirectApplicationResult) :
    InferredExpression × State :=
  let argumentType := Ty.productMany (arguments.map (·.type))
  let coercedArgumentType := result.argumentCoercions.foldl
    (fun _ step => step.target) argumentType
  recordExpression source result.result
    (.call callee.id (arguments.map (·.id)) (.indirect {
      argumentCount := arguments.length
      argumentTypeBeforeCoercion := argumentType
      argumentTypeAfterCoercion := coercedArgumentType
      argumentCoercions := result.argumentCoercions
    }))
    (coercionRequirements result.argumentCoercions ++
      coercionRequirements result.callCoercions)
    result.callCoercions result.state

def unifyBuiltinFunctionArgumentsEqual :
    List InferredExpression → List Ty → State → Except Error State
  | [], _, state => .ok state
  | _, [], state => .ok state
  | argument :: arguments, parameter :: parameters, state => do
      let state ← unify state argument.type parameter
      unifyBuiltinFunctionArgumentsEqual arguments parameters state

/-- Check one fixed compiler-function signature without overload, coercion, or
source-declaration metadata.  The caller has already established that no
source-visible function shadows this lowest-priority fallback. -/
def recordBuiltinFunctionCall (source callee : Syntax.Expr) (name : String)
    (function : BuiltinFunctionId) (arguments : List InferredExpression)
    (call : ExpressionId) (expected : Option Ty) (state : State) :
    Except Error (InferredExpression × State) := do
  let parameters := function.parameterTypes
  unless arguments.length = parameters.length do
    throw (.builtinFunctionArityMismatch function parameters.length
      arguments.length)
  let state ← unifyBuiltinFunctionArgumentsEqual arguments parameters state
  let state ← match expected with
    | none => pure state
    | some expected => unify state function.returnType expected
  let (calleeId, state) := state.allocateExpressionId
  let calleeExpression : InferredExpression := {
    id := calleeId
    type := function.type
  }
  let (_, state) := recordExpression callee calleeExpression
    (.reference name (.builtinFunction function)) [] [] state
  let result : InferredExpression := {
    id := call
    type := state.resolve function.returnType
  }
  pure <| recordExpression source result
    (.call calleeId (arguments.map (·.id)) (.builtinFunction function))
    [] [] state

/-- The trait method a qualified call `T.m(args)` names: `T` the one trait the module declares or
imports under that name (`traitCandidates`), and `m` its one method of that name, as upstream
reads the term `T.m`. A longer path, such as a module's `M.T.m`, names none, as upstream refuses
it. -/
def qualifiedTraitMethod? (context : Context) (namespacePath : List String) (name : String) :
    Option (ProgramTraitSignature × ProgramTraitMethodSignature) :=
  match namespacePath with
  | [traitName] =>
      match SourceOperators.traitCandidatesForCall context traitName name with
      | .ok [declaration] =>
          match context.signatures.trait? declaration.id with
          | some signature =>
              match signature.methods.filter fun method => method.name == name with
              | [method] => some (signature, method)
              | _ => none
          | none => none
      | _ => none
  | _ => none

/-- What a qualified call's trait method is: the one method of its name of one of the catalog's
traits. -/
theorem qualifiedTraitMethod?_some {context : Context} {namespacePath : List String}
    {name : String} {signature : ProgramTraitSignature} {method : ProgramTraitMethodSignature}
    (found : qualifiedTraitMethod? context namespacePath name = some (signature, method)) :
    signature ∈ context.signatures.traits ∧
      signature.methods.filter (fun candidate => candidate.name == name) = [method] := by
  unfold qualifiedTraitMethod? at found
  split at found
  · split at found
    · split at found
      · rename_i traitFound
        split at found
        · rename_i methods
          cases found
          exact ⟨List.mem_of_find?_eq_some traitFound, methods⟩
        · cases found
      · cases found
    · cases found
  · cases found

/-- The method a trait method's call names is one of its trait's methods. -/
theorem traitMethod_member_of_named {signature : ProgramTraitSignature}
    {method : ProgramTraitMethodSignature}
    (named : ∃ name, signature.methods.filter (fun candidate => candidate.name == name) =
      [method]) :
    method ∈ signature.methods := by
  obtain ⟨name, filtered⟩ := named
  have member : method ∈ signature.methods.filter (fun candidate => candidate.name == name) := by
    rw [filtered]
    simp
  exact (List.mem_filter.mp member).1

/-- The fresh types a trait's parameters take at one call of its method, in their order, as a data
type's parameters take theirs at a constructor (`freshDataConstructorInstantiation`). -/
def freshTraitArguments (signature : ProgramTraitSignature) (state : State) : List Ty × State :=
  signature.parameters.foldl
    (fun (result : List Ty × State) _ =>
      let (type, state) := result.2.fresh
      (result.1 ++ [type], state)) ([], state)

/-- The fresh types a trait method's own type parameters take at one call of it, in their order,
as its trait's take theirs (`freshTraitArguments`). A method with none takes none, and the state
is unchanged. -/
def freshMethodArguments (method : ProgramTraitMethodSignature) (state : State) :
    List Ty × State :=
  method.typeParameters.foldl
    (fun (result : List Ty × State) _ =>
      let (type, state) := result.2.fresh
      (result.1 ++ [type], state)) ([], state)

/-- The fresh types of one call of a trait method: its trait's parameters', then the method's
own, and the state with all of them allocated. -/
def freshMethodCallArguments (signature : ProgramTraitSignature)
    (method : ProgramTraitMethodSignature) (state : State) : List Ty × List Ty × State :=
  ((freshTraitArguments signature state).1,
    (freshMethodArguments method (freshTraitArguments signature state).2).1,
    (freshMethodArguments method (freshTraitArguments signature state).2).2)

/-- A trait method call's substitution: its trait's parameters at the trait's arguments, then the
method's own type parameters at the method's, as `MethodProfileInstantiates` instantiates them. -/
def methodCallSubstitution (signature : ProgramTraitSignature)
    (method : ProgramTraitMethodSignature) (traitArguments methodArguments : List Ty) :
    ParameterSubstitution :=
  signature.parameters.zip traitArguments ++ method.typeParameters.zip methodArguments

/-- A call's substitution replaces with the trait's arguments and the method's. -/
theorem methodCallSubstitution_replacement {signature : ProgramTraitSignature}
    {method : ProgramTraitMethodSignature} {traitArguments methodArguments : List Ty}
    {parameter : TypeParameterId} {replacement : Ty}
    (entry : (parameter, replacement) ∈
      methodCallSubstitution signature method traitArguments methodArguments) :
    replacement ∈ traitArguments ++ methodArguments := by
  rcases List.mem_append.mp entry with entry | entry
  · exact List.mem_append_left _ (List.of_mem_zip entry).2
  · exact List.mem_append_right _ (List.of_mem_zip entry).2

/-- The requirements a trait method's call proves, at the types its trait's parameters and its
own take there: the trait, then the method's `where` predicates, as an operator's are
(`MethodProfileInstantiates`). A trait with no parameter gives none. -/
def traitMethodCallPredicates (signature : ProgramTraitSignature)
    (method : ProgramTraitMethodSignature) (traitArguments methodArguments : List Ty) :
    Option (List ProgramPredicate) :=
  match traitArguments with
  | [] => none
  | subject :: arguments =>
      some ({ trait := .declaration signature.id, subject, arguments } ::
        method.wherePredicates.map (ProgramPredicate.applyParameters
          (methodCallSubstitution signature method traitArguments methodArguments)))

/-- A trait method called by its name, `m(args)` or `T.m(args)`, once its arguments are inferred:
its trait's parameters take fresh types, and then the method's own type parameters
(`freshMethodCallArguments`), the arguments unify with the method's parameter types there and the
call has the product of its result types, and its requirements are the trait at its trait's
types, then the method's `where` predicates there (`traitMethodCallPredicates`). It records
`ExpressionForm.methodCall` with the method's own type arguments, whose rule is
`MethodProfileInstantiates`. -/
def recordTraitMethodCall (context : Context) (source : Syntax.Expr) (call : ExpressionId)
    (signature : ProgramTraitSignature) (method : ProgramTraitMethodSignature)
    (arguments : List InferredExpression) (expected : Option Ty) (state : State) :
    Except Error (InferredExpression × State) := do
  let (traitArguments, methodArguments, state) := freshMethodCallArguments signature method state
  let substitution := methodCallSubstitution signature method traitArguments methodArguments
  let parameters := method.parameterTypes.map substitution.apply
  unless arguments.length = parameters.length do
    throw (.noMatchingOverload method.name [signature.id])
  let some predicates := traitMethodCallPredicates signature method traitArguments methodArguments
    | throw (.noMatchingOverload method.name [signature.id])
  let state ← unifyBuiltinFunctionArgumentsEqual arguments parameters state
  let (requirements, state) := state.addRequirementsWithIds predicates
  recordExpressionWithExpected context source call
    (Ty.productMany (method.returnTypes.map substitution.apply))
    (.methodCall signature.id method.name methodArguments (arguments.map (·.id))) requirements
    expected state

/-- The steps of a successful trait method call: the fresh types its trait's parameters and its
own take, its arguments' unification with the method's parameter types there, its requirements
and its node, which records the method's own type arguments. -/
theorem recordTraitMethodCall_ok {context : Context} {source : Syntax.Expr} {call : ExpressionId}
    {signature : ProgramTraitSignature} {method : ProgramTraitMethodSignature}
    {arguments : List InferredExpression} {expected : Option Ty} {state : State}
    {result : InferredExpression × State}
    (success : recordTraitMethodCall context source call signature method arguments expected state =
      .ok result) :
    ∃ traitArguments methodArguments freshState predicates unifiedState,
      freshMethodCallArguments signature method state =
        (traitArguments, methodArguments, freshState) ∧
      arguments.length = method.parameterTypes.length ∧
      traitMethodCallPredicates signature method traitArguments methodArguments =
        some predicates ∧
      unifyBuiltinFunctionArgumentsEqual arguments
        (method.parameterTypes.map (ParameterSubstitution.apply
          (methodCallSubstitution signature method traitArguments methodArguments))) freshState =
          .ok unifiedState ∧
      recordExpressionWithExpected context source call
        (Ty.productMany (method.returnTypes.map (ParameterSubstitution.apply
          (methodCallSubstitution signature method traitArguments methodArguments))))
        (.methodCall signature.id method.name methodArguments (arguments.map (·.id)))
        (unifiedState.addRequirementsWithIds predicates).1 expected
        (unifiedState.addRequirementsWithIds predicates).2 = .ok result := by
  unfold recordTraitMethodCall at success
  simp only [bind, Except.bind] at success
  generalize freshEq : freshMethodCallArguments signature method state = fresh at success
  rcases fresh with ⟨traitArguments, methodArguments, freshState⟩
  simp only [List.length_map] at success
  by_cases lengthEq : arguments.length = method.parameterTypes.length
  · simp only [lengthEq, ↓reduceIte] at success
    cases predicatesEq :
        traitMethodCallPredicates signature method traitArguments methodArguments with
    | none => simp [predicatesEq, throw, throwThe, MonadExceptOf.throw] at success
    | some predicates =>
        simp only [predicatesEq] at success
        cases unified : unifyBuiltinFunctionArgumentsEqual arguments
            (method.parameterTypes.map (ParameterSubstitution.apply
              (methodCallSubstitution signature method traitArguments methodArguments)))
            freshState with
        | error error => simp [unified] at success
        | ok unifiedState =>
            simp only [unified] at success
            exact ⟨traitArguments, methodArguments, freshState, predicates, unifiedState, rfl,
              lengthEq, predicatesEq, unified, success⟩
  · simp [lengthEq, throw, throwThe, MonadExceptOf.throw] at success

/-- The two functions of upstream's `Typedef` trait, which Lean has as
compiler functions rather than a trait. -/
inductive TypedefCall where
  | abs
  | rep
  deriving Repr, DecidableEq

/-- `Typedef.abs` and `Typedef.rep`: the qualified names of compiler
functions, found only when no source namespace or local is named `Typedef`. -/
def typedefCall? : List String → String → Option TypedefCall
  | ["Typedef"], "abs" => some .abs
  | ["Typedef"], "rep" => some .rep
  | _, _ => none

/-- The compiler function of a `Typedef` call, chosen by the type already
known at the call once its arguments are inferred: the expected type for
`abs` and the argument's type for `rep`. `word` gives the identity and one of
the twelve fixed-width types its conversion. Any other type, including one
still open, is rejected: the choice is made here and does not wait for later
uses, as upstream's instance resolution would. -/
def typedefFunction (call : TypedefCall) (arguments : List InferredExpression)
    (expected : Option Ty) (state : State) : Except Error BuiltinFunctionId :=
  let known : Option Ty := match call with
    | .abs => expected.map state.resolve
    | .rep => arguments.head?.map fun (argument : InferredExpression) =>
        state.resolve argument.type
  match known with
  | some .word => .ok .wordIdentity
  | some (.fixed type) =>
      .ok (match call with
        | .abs => .fixedFromWord type
        | .rep => .fixedToWord type)
  | some other => .error (.operatorNotSupported "Typedef" other)
  | none => .error (.operatorNotSupported "Typedef" state.fresh.1)

/-- `Length.length`, the function of upstream's `Length` trait, which Lean has
as a memory array's length rather than a trait: the qualified name of a
compiler form, found only when no source namespace or local is named `Length`,
as `Typedef`'s are. -/
def lengthCall : List String → String → Bool
  | ["Length"], "length" => true
  | _, _ => false

/-- Whether inference has made `array`'s type a memory array or a slice, as a
length needs, as `typedefFunction` reads `Typedef.rep`'s argument. A type still
open is rejected: the choice is made here and does not wait for later uses. -/
def arrayLengthOf (array : InferredExpression) (state : State) : Except Error Unit :=
  match (state.resolve array.type).viewElement? with
  | some _ => .ok ()
  | none => .error (.operatorNotSupported "Length" (state.resolve array.type))

/-- The field a read names on a struct type, as upstream's `infer_struct_field`: the type is a data
type of the program whose one constructor has field names and is visible here, the field is the
first of that name, and its type is the constructor's payload type there at the type's arguments.
Any other type has no field. -/
def structFieldOf? (context : Context) (type : Ty) (name : String) : Option (Nat × Ty) :=
  match nominalTypeParts? type with
  | none => none
  | some (id, arguments) =>
      match context.signatures.dataType? id with
      | none => none
      | some dataType =>
          match dataType.constructors with
          | [constructor] =>
              if dataConstructorVisibleHere context dataType constructor.name then
                match constructor.source.value.fieldNames with
                | none => none
                | some names =>
                    match names.findIdx? (fun field => field.value == name) with
                    | none => none
                    | some index =>
                        match (instantiateDataConstructor dataType constructor
                            arguments).payloadTypes[index]? with
                        | none => none
                        | some member => some (index, member)
              else none
          | _ => none

/-- A field a read finds is a payload position of a cataloged struct's one constructor, at the
arguments of the nominal type it reads. -/
theorem structFieldOf?_some {context : Context} {type : Ty} {name : String} {index : Nat}
    {member : Ty} (found : structFieldOf? context type name = some (index, member)) :
    ∃ dataType constructor arguments,
      type = Ty.nominal dataType.id arguments ∧
        dataType ∈ context.signatures.dataTypes ∧
        dataType.constructors = [constructor] ∧
        (instantiateDataConstructor dataType constructor arguments).payloadTypes[index]? =
          some member := by
  cases parts : nominalTypeParts? type with
  | none => simp [structFieldOf?, parts] at found
  | some pair =>
      rcases pair with ⟨id, arguments⟩
      cases lookup : context.signatures.dataType? id with
      | none => simp [structFieldOf?, parts, lookup] at found
      | some dataType =>
          cases constructorsEq : dataType.constructors with
          | nil => simp [structFieldOf?, parts, lookup, constructorsEq] at found
          | cons constructor rest =>
              cases rest with
              | cons second tail =>
                  simp [structFieldOf?, parts, lookup, constructorsEq] at found
              | nil =>
                  simp only [structFieldOf?, parts, lookup, constructorsEq] at found
                  split at found
                  · split at found
                    · contradiction
                    · split at found
                      · contradiction
                      · split at found
                        · contradiction
                        · rename_i found_index _ payload payloadEq
                          cases found
                          refine ⟨dataType, constructor, arguments, ?_,
                            dataType?_success_member lookup, constructorsEq, payloadEq⟩
                          rw [nominalTypeParts?_success_reconstruct parts, dataType?_success_id lookup]
                  · contradiction

/-- Whether a field read infers its base: a `length`, which any base may have, or a field of a
base that reads a value, one that is no name or names a local. A base that names no local, a
module, a trait or a type, refuses the read (`unsupportedExpression "field"`) with no
inference. -/
def fieldReadsBase (name : Syntax.Identifier) (base : Syntax.Expr) (state : State) : Bool :=
  name.value == "length" ||
    match base.value with
    | .identifier baseName => (state.lookupBinder? baseName.value).isSome
    | _ => true

/-- A field place's base and field, `e.f`; any other target the place grammar does not take is no
place. -/
def fieldPlaceParts (target : Syntax.Expr) : Except Error (Syntax.Expr × Syntax.Identifier) :=
  match target.value with
  | .field base _ name => .ok (base, name)
  | _ => .error (.invalidAssignmentTarget target.span)

/-- The field a place names on its base place's struct type, as a read finds it
(`structFieldOf?`); a name the base's type has no field of is refused as a read of it is. -/
def fieldPlaceStep (context : Context) (base : PlaceResolution) (name : Syntax.Identifier)
    (state : State) : Except Error (Nat × Ty) :=
  match structFieldOf? context (state.resolve base.type) name.value with
  | some found => .ok found
  | none => .error (.unsupportedExpression "field")

/-- The array of `Length.length(a)`: its one argument, once inference has made
its type a memory array (`arrayLengthOf`). Another row of arguments is
rejected. -/
def arrayLengthArgument (arguments : List InferredExpression) (state : State) :
    Except Error InferredExpression :=
  match arguments with
  | [array] => do
      arrayLengthOf array state
      pure array
  | arguments => .error (.operatorNotSupported "Length"
      (state.resolve (Ty.productMany (arguments.map (·.type)))))

/-- `a.length()`: a call of a field named `length` with no arguments, which is
the field itself, as upstream's method call of `Length.length` is. -/
def lengthMethodCall (callee : Syntax.Expr) (arguments : List InferredExpression) : Bool :=
  match callee.value, arguments with
  | .field _ _ name, [] => name.value == "length"
  | _, _ => false

/-- An array whose length is taken has a memory array or slice type once
resolved. -/
theorem arrayLengthOf_ok {array : InferredExpression} {state : State} {checked : Unit}
    (success : arrayLengthOf array state = .ok checked) :
    ∃ element, (state.resolve array.type).viewElement? = some element := by
  unfold arrayLengthOf at success
  cases found : (state.resolve array.type).viewElement? with
  | none => simp [found] at success
  | some element => exact ⟨element, rfl⟩

/-- `Length.length(a)`'s argument row is its one array, whose type is a memory
array once resolved. -/
theorem arrayLengthArgument_ok {arguments : List InferredExpression} {state : State}
    {array : InferredExpression}
    (success : arrayLengthArgument arguments state = .ok array) :
    arguments = [array] ∧ ∃ element, (state.resolve array.type).viewElement? = some element := by
  match arguments with
  | [only] =>
      unfold arrayLengthArgument at success
      cases checked : arrayLengthOf only state with
      | error error => simp [checked, bind, Except.bind] at success
      | ok _ =>
          simp only [checked, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at success
          subst success
          exact ⟨rfl, arrayLengthOf_ok checked⟩
  | [] => simp [arrayLengthArgument] at success
  | _ :: _ :: _ => simp [arrayLengthArgument] at success

/-- `CanStore.load`, the load of std's `CanStore` trait through a memref, which
Lean has as a compiler form rather than a trait: the qualified name of a call,
found only when no source namespace or local is named `CanStore`, as `Length`'s
is. -/
def loadCall : List String → String → Bool
  | ["CanStore"], "load" => true
  | _, _ => false

/-- The memref of `CanStore.load(r)` and the type it loads: its one argument,
once inference has made its type a memref (`Ty.memrefElement?`), and that
memref's element. Another row of arguments, or a type still open, is rejected:
the choice is made here and does not wait for later uses, as a length's
(`arrayLengthOf`). -/
def memrefLoadArgument (arguments : List InferredExpression) (state : State) :
    Except Error (InferredExpression × Ty) :=
  match arguments with
  | [reference] =>
      match (state.resolve reference.type).memrefElement? with
      | some element => .ok (reference, element)
      | none => .error (.operatorNotSupported "CanStore" (state.resolve reference.type))
  | arguments => .error (.operatorNotSupported "CanStore"
      (state.resolve (Ty.productMany (arguments.map (·.type)))))

/-- `CanStore.load(r)`'s argument row is its one memref, whose type is a memref
of the loaded type once resolved. -/
theorem memrefLoadArgument_ok {arguments : List InferredExpression} {state : State}
    {loaded : InferredExpression × Ty}
    (success : memrefLoadArgument arguments state = .ok loaded) :
    arguments = [loaded.1] ∧ state.resolve loaded.1.type = Ty.memref loaded.2 := by
  match arguments with
  | [only] =>
      unfold memrefLoadArgument at success
      cases found : (state.resolve only.type).memrefElement? with
      | none => simp [found] at success
      | some element =>
          simp only [found, Except.ok.injEq] at success
          subst success
          exact ⟨rfl, Ty.memrefElement?_eq_some found⟩
  | [] => simp [memrefLoadArgument] at success
  | _ :: _ :: _ => simp [memrefLoadArgument] at success

/-- `CanStore.store`, the store of std's `CanStore` trait through a memref,
which Lean has as a compiler form rather than a trait, found as `CanStore.load`
is. -/
def storeCall : List String → String → Bool
  | ["CanStore"], "store" => true
  | _, _ => false

/-- The memref and the value of `CanStore.store(r, v)` and the memref's element:
its two arguments, once inference has made the first's type a memref
(`Ty.memrefElement?`), and that memref's element, which the value's type then
unifies with. Another row of arguments, or a memref type still open, is
rejected, as a load's is (`memrefLoadArgument`). -/
def memrefStoreArguments (arguments : List InferredExpression) (state : State) :
    Except Error (InferredExpression × InferredExpression × Ty) :=
  match arguments with
  | [reference, value] =>
      match (state.resolve reference.type).memrefElement? with
      | some element => .ok (reference, value, element)
      | none => .error (.operatorNotSupported "CanStore" (state.resolve reference.type))
  | arguments => .error (.operatorNotSupported "CanStore"
      (state.resolve (Ty.productMany (arguments.map (·.type)))))

/-- `CanStore.store(r, v)`'s argument row is its memref and its value, the
memref's type a memref of the stored element once resolved. -/
theorem memrefStoreArguments_ok {arguments : List InferredExpression} {state : State}
    {stored : InferredExpression × InferredExpression × Ty}
    (success : memrefStoreArguments arguments state = .ok stored) :
    arguments = [stored.1, stored.2.1] ∧
      state.resolve stored.1.type = Ty.memref stored.2.2 := by
  match arguments with
  | [reference, value] =>
      unfold memrefStoreArguments at success
      cases found : (state.resolve reference.type).memrefElement? with
      | none => simp [found] at success
      | some element =>
          simp only [found, Except.ok.injEq] at success
          subst success
          exact ⟨rfl, Ty.memrefElement?_eq_some found⟩
  | [] => simp [memrefStoreArguments] at success
  | [_] => simp [memrefStoreArguments] at success
  | _ :: _ :: _ :: _ => simp [memrefStoreArguments] at success

/-- `toArray(s)`, std's copy of a slice into a fresh memory array, which Lean
has as a compiler form rather than a function: the name of a call, found only
when no source function, local or compiler function is named `toArray`. -/
def toArrayCall (name : String) : Bool :=
  name == "toArray"

/-- The slice of `toArray(s)` and the element type of its copy: its one
argument, once inference has made its type a slice (`Ty.arraySliceBase?`), and
the element of that slice's base's view (`Ty.viewElement?`). Another row of
arguments, or a type still open, is rejected: the choice is made here and does
not wait for later uses, as a length's (`arrayLengthOf`). -/
def sliceCopyArgument (arguments : List InferredExpression) (state : State) :
    Except Error (InferredExpression × Ty) :=
  match arguments with
  | [slice] =>
      match (state.resolve slice.type).arraySliceBase? with
      | some base =>
          match base.viewElement? with
          | some element => .ok (slice, element)
          | none => .error (.operatorNotSupported "toArray" (state.resolve slice.type))
      | none => .error (.operatorNotSupported "toArray" (state.resolve slice.type))
  | arguments => .error (.operatorNotSupported "toArray"
      (state.resolve (Ty.productMany (arguments.map (·.type)))))

/-- `toArray(s)`'s argument row is its one slice, whose type is a slice once
resolved, of a base whose view's element is the copy's. -/
theorem sliceCopyArgument_ok {arguments : List InferredExpression} {state : State}
    {copied : InferredExpression × Ty}
    (success : sliceCopyArgument arguments state = .ok copied) :
    arguments = [copied.1] ∧ ∃ base, state.resolve copied.1.type = Ty.arraySlice base ∧
      base.viewElement? = some copied.2 := by
  match arguments with
  | [only] =>
      unfold sliceCopyArgument at success
      cases found : (state.resolve only.type).arraySliceBase? with
      | none => simp [found] at success
      | some base =>
          cases view : base.viewElement? with
          | none => simp [found, view] at success
          | some element =>
              simp only [found, view, Except.ok.injEq] at success
              subst success
              exact ⟨rfl, base, Ty.arraySliceBase?_eq_some found, view⟩
  | [] => simp [sliceCopyArgument] at success
  | _ :: _ :: _ => simp [sliceCopyArgument] at success

/-- `lidx(a, i)`, std's checked reference to an element of a memory array, which
Lean has as a compiler form rather than a function: the name of a call, found
only when no source function, local or compiler function is named `lidx`. -/
def lidxCall (name : String) : Bool :=
  name == "lidx"

/-- The array and the index of `lidx(a, i)` and the element type of its memref:
its two arguments, once inference has made the first's type a memory array
(`Ty.arrayElement?`). Another row of arguments, or a type still open, is
rejected: the choice is made here and does not wait for later uses, as a
length's (`arrayLengthOf`). The index waits for finalization, as a read's does
(`validateArrayIndex`). -/
def elementRefArguments (arguments : List InferredExpression) (state : State) :
    Except Error (InferredExpression × InferredExpression × Ty) :=
  match arguments with
  | [array, index] =>
      match (state.resolve array.type).arrayElement? with
      | some element => .ok (array, index, element)
      | none => .error (.operatorNotSupported "lidx" (state.resolve array.type))
  | arguments => .error (.operatorNotSupported "lidx"
      (state.resolve (Ty.productMany (arguments.map (·.type)))))

/-- `lidx(a, i)`'s argument row is its array and its index, the array's type a
memory array of the memref's element once resolved. -/
theorem elementRefArguments_ok {arguments : List InferredExpression} {state : State}
    {reference : InferredExpression × InferredExpression × Ty}
    (success : elementRefArguments arguments state = .ok reference) :
    arguments = [reference.1, reference.2.1] ∧
      state.resolve reference.1.type = Ty.array reference.2.2 := by
  match arguments with
  | [array, index] =>
      unfold elementRefArguments at success
      cases found : (state.resolve array.type).arrayElement? with
      | none => simp [found] at success
      | some element =>
          simp only [found, Except.ok.injEq] at success
          subst success
          exact ⟨rfl, Ty.arrayElement?_eq_some found⟩
  | [] => simp [elementRefArguments] at success
  | [_] => simp [elementRefArguments] at success
  | _ :: _ :: _ :: _ => simp [elementRefArguments] at success

/-- Result of checking every explicit case in source order. -/
structure MatchCasesResult where
  cases : List TypedMatchCase
  hasWildcard : Bool
  allReturn : Bool
  state : State

structure InferredForItems where
  items : List ForItemForm
  state : State

/-- Internal result of recursively checking one source pattern.  The prefix
instruction stream is self-delimiting because constructor and tuple nodes
retain their child counts. -/
structure InferredPattern where
  source : MatchPatternSource
  resolution : MatchPatternResolution
  instructions : List MatchPatternInstruction
  requirements : List RequirementId
  names : List String
  state : State

structure InferredPatterns where
  instructions : List MatchPatternInstruction
  requirements : List RequirementId
  names : List String
  state : State

/-- The one pattern of `case uint256(p)`, which a `uint256` value's word is
matched with: spelled `uint256` with no qualifier and no leading dot, at a type
that is `uint256` or still open. Upstream rejects a constructor pattern at the
other eleven types (`SC0107`), and `uint256` at any other type. -/
def uint256PatternArgument? (leadingDot : Option Syntax.SourceSpan)
    (qualifiers : List Syntax.Identifier) (name : String) (arguments : List Syntax.Pattern)
    (expected : Ty) : Option Syntax.Pattern :=
  match leadingDot, qualifiers, arguments, expected with
  | none, [], [argument], .variable _ => if name = "uint256" then some argument else none
  | none, [], [argument], .constructor (.builtin (.fixed ⟨false, .w256⟩)) =>
      if name = "uint256" then some argument else none
  | _, _, _, _ => none

/-- `.true` and `.false` as a pattern, with no qualifier and no argument list, at a scrutinee type
that is `bool`: the boolean, as upstream reads a leading dot at a builtin type
(`builtin_ctor_for_expected`). At any other type, an open one among them, or with an argument
list, the name is left to the data types, which refuse it. -/
def leadingDotBooleanPattern? (leadingDot : Option Syntax.SourceSpan)
    (qualifiers : List Syntax.Identifier) (name : String) (argumentList : Bool)
    (expected : Ty) : Option Bool :=
  match leadingDot, qualifiers, argumentList with
  | some _, [], false =>
      if (name = "true" ∨ name = "false") ∧ expected = Ty.bool then some (decide (name = "true"))
      else none
  | _, _, _ => none

/-- What `leadingDotBooleanPattern?` reads: a leading dot, no qualifier, no argument list, a
`bool` scrutinee, and the boolean's spelling. -/
theorem leadingDotBooleanPattern?_some {leadingDot : Option Syntax.SourceSpan}
    {qualifiers : List Syntax.Identifier} {name : String} {argumentList : Bool}
    {expected : Ty} {value : Bool}
    (found : leadingDotBooleanPattern? leadingDot qualifiers name argumentList expected =
      some value) :
    (∃ dot, leadingDot = some dot) ∧ qualifiers = [] ∧ argumentList = false ∧
      expected = Ty.bool ∧ name = boolPatternSpelling value := by
  unfold leadingDotBooleanPattern? at found
  split at found
  · rename_i dot
    split at found
    · rename_i condition
      injection found with valueEq
      subst valueEq
      obtain ⟨spelling, expectedEq⟩ := condition
      refine ⟨⟨dot, rfl⟩, rfl, rfl, expectedEq, ?_⟩
      rcases spelling with rfl | rfl <;> simp [boolPatternSpelling]
    · cases found
  · cases found

/-- A bare pattern name that names a constructor of the type of the same name, visible
unqualified, as upstream reads a bare `m` for `m.m` (`lookup_ctor(qualify(name, name))`). -/
def sameNameConstructorVisible (context : Context) (name : String) : Bool :=
  match explicitConstructorCandidate context [name] name with
  | .ok _ => true
  | .error _ => false

/-- Whether a constructor of that name is visible: one of the current module's data types', or
one that an import makes visible, selected, wildcard or plain, as upstream's
`has_user_constructor_leaf` counts them. An opaque import's constructors are not visible. -/
def constructorLeafVisible (context : Context) (name : String) : Bool :=
  let ownConstructor := context.signatures.dataTypes.any fun dataType =>
    decide (dataType.id.moduleId = context.scope.currentModule) &&
      dataType.constructors.any (·.name == name)
  ownConstructor ||
    match context.visibility with
    | .error _ => false
    | .ok visibility => context.signatures.dataTypes.any fun dataType =>
        match visibility.constructorVisibilityForDeclaration? dataType.id with
        | some (.visible names) => names.contains name
        | _ => false

/-- The constructors upstream builds in (`builtin_term`): `true`, `false`, `pair`, `inl` and `inr`.
An unqualified head of one of these names is left to the scrutinee's type, as upstream defers it,
even where a program's own constructor has that name. -/
def builtinConstructorSpelling (name : String) : Bool :=
  name == "true" || name == "false" || name == "pair" || name == "inl" || name == "inr"

/-- The qualifiers a constructor pattern's head is resolved under: an unqualified head that names a
constructor sharing its type's name is that constructor, as upstream reads `Box(v)` for
`Box.Box(v)`; any other head keeps its own. -/
def constructorHeadQualifiers (context : Context) (leadingDot : Option Syntax.SourceSpan)
    (qualifiers : List Syntax.Identifier) (name : String) : List String :=
  if leadingDot.isNone && qualifiers.isEmpty && sameNameConstructorVisible context name then [name]
  else qualifiers.map (·.value)

/-- An unqualified head, under no leading dot and no qualifier it is resolved under, that spells a
visible constructor other than one of upstream's builtin ones: refused, as upstream's `SC0106`
refuses it, whatever the scrutinee's type. -/
def unqualifiedConstructorRefused (context : Context) (leadingDot : Option Syntax.SourceSpan)
    (qualifiers : List Syntax.Identifier) (name : String) : Bool :=
  leadingDot.isNone && (constructorHeadQualifiers context leadingDot qualifiers name).isEmpty &&
    constructorLeafVisible context name && !builtinConstructorSpelling name

def freshTypes : Nat → State → List Ty × State
  | 0, state => ([], state)
  | count + 1, state =>
      let (type, state) := state.fresh
      let (types, state) := freshTypes count state
      (type :: types, state)

mutual

  def inferMatchPatternFlatFuel (fuel : Nat) (context : Context)
      (pattern : Syntax.Pattern) (expected : Ty) (seen : List String)
      (state : State) : Except Error InferredPattern :=
    match fuel with
    | 0 => .error .nestingLimit
    | fuel + 1 => match pattern.value with
      | .wildcard marker =>
          pure {
            source := .wildcard pattern.span marker
            resolution := .wildcard
            instructions := [.wildcard]
            requirements := []
            names := seen
            state
          }
      | .literal literal =>
          match literal.value with
          | value@(.decimal _) | value@(.hexadecimal _) => do
              -- A negative pattern (`case -1`) keeps its sign in the spelling and
              -- its magnitude here, as a negative literal expression does.
              let rawValue ← match literalMagnitude? value with
                | some rawValue => pure rawValue
                | none => throw (.unsupportedPattern pattern.span
                    "malformed integer literal")
              let (target, state) := state.fresh
              let .variable metavariable := target
                | throw (.unsupportedPattern pattern.span
                    "integer target allocation")
              let (requirement, state) := state.addRequirementWithId
                (ProgramSignatures.builtinIntPredicate target)
              let origin : IntegerPatternOrigin := {
                metavariable
                span := pattern.span
                requirement
                rawValue
                negative := isNegativeLiteral value
                spelling := match value with
                  | .decimal spelling | .hexadecimal spelling | .string spelling => spelling
              }
              let state := {
                state with integerPatterns := state.integerPatterns ++ [origin]
              }
              let normalizedExpected := state.resolve expected
              let state ← match normalizedExpected with
                | .variable _ | .constructor (.builtin .word)
                | .constructor (.builtin .integer)
                | .constructor (.builtin (.fixed ⟨false, .w256⟩)) =>
                    unify state target normalizedExpected
                | _ => throw (Error.nonNumericPatternType pattern.span
                    normalizedExpected)
              let resolution : IntegerLiteralResolution := {
                rawValue
                targetType := target
                requirement
              }
              pure {
                source := .integerLiteral pattern.span literal
                resolution := .integerLiteral value resolution
                instructions := [.integerLiteral value resolution]
                requirements := [requirement]
                names := seen
                state
              }
          | .string _ =>
              .error (.unsupportedPattern pattern.span "string literal")
      | .binder name => do
          -- `true` and `false` name the booleans, as they do in an expression, and bind
          -- nothing.
          if name.value == "true" || name.value == "false" then
            let state ← unify state expected .bool
            pure {
              source := .binder pattern.span name.value
              resolution := .boolLiteral (name.value == "true")
              instructions := [.boolLiteral (name.value == "true")]
              requirements := []
              names := seen
              state
            }
          else if sameNameConstructorVisible context name.value then
            -- A constructor that shares its type's name, written bare, is that constructor:
            -- `name.name` with no arguments, its source kept as written.
            let result ← inferMatchPatternFlatFuel fuel context
              { span := pattern.span, value := .constructor none [name] name none } expected
              seen state
            pure { result with source := .binder pattern.span name.value }
          else if constructorLeafVisible context name.value then
            -- Any other visible constructor of that spelling is refused, as upstream's `SC0106`
            -- refuses it, whatever the scrutinee's type.
            throw (.unqualifiedConstructorPattern name.value)
          else
            if seen.contains name.value then
              throw (.duplicatePatternBinder name.value)
            let (binder, state) := state.allocateBinder name.value
              (.mono (state.resolve expected)) (some name.span)
            pure {
              source := .binder pattern.span name.value
              resolution := .binder binder
              instructions := [.binder binder]
              requirements := []
              names := seen ++ [name.value]
              state
            }
      | .constructor leadingDot qualifiers name arguments => do
          let qualifierNames := qualifiers.map (·.value)
          let sourceArguments := arguments.map (·.elements.toList) |>.getD []
          match uint256PatternArgument? leadingDot qualifiers name.value
              (arguments.map (·.elements.toList) |>.getD []) (state.resolve expected) with
          | none =>
              if unqualifiedConstructorRefused context leadingDot qualifiers name.value then
                throw (.unqualifiedConstructorPattern name.value)
              else
                -- `.true` and `.false` at `bool` are the booleans, their source kept as written.
                match leadingDotBooleanPattern? leadingDot qualifiers name.value
                    arguments.isSome (state.resolve expected) with
                | some value =>
                    let state ← unify state expected .bool
                    pure {
                      source := .constructor pattern.span leadingDot qualifierNames name.value 0
                      resolution := .boolLiteral value
                      instructions := [.boolLiteral value]
                      requirements := []
                      names := seen
                      state
                    }
                | none =>
                    let (constructor, instantiation, state) ←
                      -- The source keeps the head as written.
                      if leadingDot.isSome ||
                          (constructorHeadQualifiers context leadingDot qualifiers name.value).isEmpty then
                        let (dataType, constructor, typeArguments) ←
                          contextualConstructorCandidate context state (some expected)
                            name.value
                        pure (constructor,
                          instantiateDataConstructor dataType constructor typeArguments,
                          state)
                      else
                        let (dataType, constructor) ←
                          explicitConstructorCandidate context
                            (constructorHeadQualifiers context leadingDot qualifiers name.value) name.value
                        let (instantiation, state) :=
                          freshDataConstructorInstantiation dataType constructor state
                        pure (constructor, instantiation, state)
                    unless sourceArguments.length = instantiation.payloadTypes.length do
                      throw (.constructorArityMismatch constructor.id
                        instantiation.payloadTypes.length sourceArguments.length)
                    let state ← unify state instantiation.resultType expected
                    let children ← inferMatchPatternsFlatFuel fuel context sourceArguments
                      instantiation.payloadTypes seen state
                    let instantiation := {
                      instantiation with
                      payloadTypes := instantiation.payloadTypes.map children.state.resolve
                      resultType := children.state.resolve instantiation.resultType
                    }
                    pure {
                      source := .constructor pattern.span leadingDot qualifierNames
                        name.value sourceArguments.length
                      resolution := .constructor instantiation children.instructions
                      instructions := .constructor instantiation sourceArguments.length ::
                        children.instructions
                      requirements := children.requirements
                      names := children.names
                      state := children.state
                    }
          | some argument =>
              let state ← unify state expected (.fixed .uint256)
              let children ← inferMatchPatternsFlatFuel fuel context [argument] [.word] seen
                state
              pure {
                source := .constructor pattern.span leadingDot qualifierNames name.value 1
                resolution := .uint256Word children.instructions
                instructions := .uint256Word :: children.instructions
                requirements := children.requirements
                names := children.names
                state := children.state
              }
      | .group inner => do
          let result ← inferMatchPatternFlatFuel fuel context inner expected seen
            state
          pure { result with source := .group pattern.span result.source }
      | .tuple elements => do
          let sources := elements.elements
          let (elementTypes, state) := freshTypes sources.length state
          let state ← unify state expected (Ty.productMany elementTypes)
          let children ← inferMatchPatternsFlatFuel fuel context sources
            elementTypes seen state
          pure {
            source := .tuple pattern.span sources.length
            resolution := .tuple children.instructions
            instructions := .tuple sources.length :: children.instructions
            requirements := children.requirements
            names := children.names
            state := children.state
          }
      | .comptime .. =>
          .error (.unsupportedPattern pattern.span "comptime")
      | .error => .error (.unsupportedPattern pattern.span "parser recovery")

  def inferMatchPatternsFlatFuel (fuel : Nat) (context : Context) :
      List Syntax.Pattern → List Ty → List String → State →
        Except Error InferredPatterns
    | [], [], seen, state => pure {
        instructions := []
        requirements := []
        names := seen
        state
      }
    | pattern :: patterns, expected :: expectedTypes, seen, state => do
        let head ← inferMatchPatternFlatFuel fuel context pattern expected seen
          state
        let tail ← inferMatchPatternsFlatFuel fuel context patterns expectedTypes
          head.names head.state
        pure {
          instructions := head.instructions ++ tail.instructions
          requirements := head.requirements ++ tail.requirements
          names := tail.names
          state := tail.state
        }
    | _, _, _, _ => throw .nestingLimit

end

/-- Check an arbitrary nested source pattern, retaining a first-order prefix
program for execution while entering every binder into the arm scope. -/
def inferMatchPatternFuel (fuel : Nat) (context : Context)
    (pattern : Syntax.Pattern) (expected : Ty) (state : State) :
    Except Error (TypedMatchPattern × State) := do
  let result ← inferMatchPatternFlatFuel fuel context pattern expected [] state
  pure ({
    source := result.source
    type := result.state.resolve expected
    resolution := result.resolution
    requirements := result.requirements
  }, result.state)

mutual

  def consumeIrrefutableInstruction (fuel : Nat) :
      List MatchPatternInstruction → Option (Bool × List MatchPatternInstruction)
    | [] => none
    | instruction :: rest =>
        match fuel with
        | 0 => none
        | fuel + 1 =>
            match instruction with
            | .wildcard | .binder _ => some (true, rest)
            | .integerLiteral .. | .boolLiteral _ => some (false, rest)
            | .constructor _ count => do
                let (_, rest) ← consumeIrrefutableInstructions fuel count rest
                pure (false, rest)
            | .tuple count => consumeIrrefutableInstructions fuel count rest
            | .uint256Word => consumeIrrefutableInstructions fuel 1 rest

  def consumeIrrefutableInstructions (fuel : Nat) :
      Nat → List MatchPatternInstruction →
        Option (Bool × List MatchPatternInstruction)
    | 0, instructions => some (true, instructions)
    | count + 1, instructions => do
        let (head, instructions) ←
          consumeIrrefutableInstruction fuel instructions
        let (tail, instructions) ←
          consumeIrrefutableInstructions fuel count instructions
        pure (head && tail, instructions)

end

def constructorArgumentsIrrefutable
    (instantiation : DataConstructorInstantiation)
    (instructions : List MatchPatternInstruction) : Bool :=
  match consumeIrrefutableInstructions (instructions.length + 1)
      instantiation.payloadTypes.length instructions with
  | some (true, []) => true
  | _ => false

def typedPatternIsCatchall (pattern : TypedMatchPattern) : Bool :=
  match pattern.resolution with
  | .wildcard | .binder _ => true
  | .tuple instructions =>
      match pattern.source with
      | .tuple _ count =>
          match consumeIrrefutableInstructions (instructions.length + 1) count
              instructions with
          | some (true, []) => true
          | _ => false
      | _ => false
  | .uint256Word instructions =>
      match consumeIrrefutableInstructions (instructions.length + 1) 1 instructions with
      | some (true, []) => true
      | _ => false
  | .integerLiteral .. | .constructor .. | .boolLiteral _ | .integerLiteralVia .. => false

def exhaustsNominalConstructors (context : Context) (state : State)
    (scrutineeType : Ty) (cases : List TypedMatchCase) : Bool :=
  if cases.isEmpty then false else
  match nominalTypeParts? (state.resolve scrutineeType) with
  | none => false
  | some (declaration, _) =>
      match context.signatures.dataType? declaration with
      | none => false
      | some dataType =>
          let covered := cases.filterMap fun arm =>
            match arm.pattern.resolution with
            | .constructor instantiation arguments =>
                if constructorArgumentsIrrefutable instantiation arguments then
                  some instantiation.constructor
                else none
            | _ => none
          dataType.constructors.all fun constructor =>
            covered.contains constructor.id

/-- Whether the boolean `value` heads some row of a column. -/
def coverageHeadsBool (value : Bool) (rows : List (List MatchPatternInstruction)) : Bool :=
  rows.any fun row =>
    match row with
    | .boolLiteral literal :: _ => decide (literal = value)
    | _ => false

/-- Whether `uint256(p)` heads some row of a column. -/
def coverageHeadsWord (rows : List (List MatchPatternInstruction)) : Bool :=
  rows.any fun row =>
    match row with
    | .uint256Word :: _ => true
    | _ => false

/-- The arity of the first tuple that heads a row of a column. -/
def coverageHeadsTuple? (rows : List (List MatchPatternInstruction)) : Option Nat :=
  rows.findSome? fun row =>
    match row with
    | .tuple count :: _ => some count
    | _ => none

/-- Whether a constructor heads some row of a column. -/
def coverageHeadsConstructor (constructor : ProgramDataConstructorId)
    (rows : List (List MatchPatternInstruction)) : Bool :=
  rows.any fun row =>
    match row with
    | .constructor instantiation _ :: _ => decide (instantiation.constructor = constructor)
    | _ => false

/-- The `count` elements of a product type. -/
def productElements? : Nat → Ty → Option (List Ty)
  | 0, type => if type = Ty.unit then some [] else none
  | 1, type => some [type]
  | count + 2, type =>
      match type with
      | .product head tail => (productElements? (count + 1) tail).map (head :: ·)
      | _ => none

/-- How coverage splits a column of type `type`: the columns and rows of each branch, when the
column's heads name every constructor of its type (both booleans, a tuple, `uint256`'s word or
every constructor of a data type); none when only its catch-all rows go on. -/
def coverageSplit? (context : Context) (state : State) (type : Ty) (types : List Ty)
    (rows : List (List MatchPatternInstruction)) :
    Option (List (List Ty × List (List MatchPatternInstruction))) :=
  let resolved := state.resolve type
  if resolved = Ty.bool then
    if coverageHeadsBool true rows && coverageHeadsBool false rows then
      some [(types, rows.filterMap (coverageBoolRow true)),
        (types, rows.filterMap (coverageBoolRow false))]
    else none
  else if resolved = Ty.fixed .uint256 then
    if coverageHeadsWord rows then
      some [(Ty.word :: types, rows.filterMap coverageWordRow)]
    else none
  else
    match coverageHeadsTuple? rows with
    | some arity =>
        (productElements? arity resolved).map fun elements =>
          [(elements ++ types, rows.filterMap (coverageTupleRow arity))]
    | none =>
        match nominalTypeParts? resolved with
        | none => none
        | some (declaration, arguments) =>
            match context.signatures.dataType? declaration with
            | none => none
            | some dataType =>
                if arguments.length = dataType.parameters.length &&
                    dataType.constructors.all fun constructor =>
                      coverageHeadsConstructor constructor.id rows then
                  some (dataType.constructors.map fun constructor =>
                    ((instantiateDataConstructor dataType constructor arguments).payloadTypes ++
                        types,
                      rows.filterMap
                        (coverageConstructorRow constructor.id constructor.payloadTypes.length)))
                else none

/-- Maranget's usefulness check of a catch-all row against rows of pattern programs, as
`RowsCover` states it: a column splits when its heads name every constructor of its type, and
otherwise only its catch-all rows go on. -/
def rowsCoverFuel (context : Context) (state : State) :
    Nat → List Ty → List (List MatchPatternInstruction) → Bool
  | 0, _, _ => false
  | _ + 1, [], rows => rows.any List.isEmpty
  | fuel + 1, type :: types, rows =>
      match coverageSplit? context state type types rows with
      | some branches =>
          branches.all fun branch => rowsCoverFuel context state fuel branch.1 branch.2
      | none => rowsCoverFuel context state fuel types (rows.filterMap coverageDefaultRow)

/-- Fuel for coverage: each split consumes a head that is not a catch-all, and each column a
split adds is one of its children, so the square of the rows' size bounds a check's depth. -/
def coverageFuel (rows : List (List MatchPatternInstruction)) : Nat :=
  let size := (rows.map List.length).sum + 2
  size * size

/-- The cases of a match cover its scrutinee's type, as upstream's coverage decides it. -/
def coversMatchCases (context : Context) (state : State) (scrutineeType : Ty)
    (cases : List TypedMatchCase) : Bool :=
  if cases.isEmpty then false else
  let rows := cases.map fun arm => arm.pattern.coverageRow
  rowsCoverFuel context state (coverageFuel rows) [scrutineeType] rows

private def statementIsMatch (statement : Syntax.Statement) : Bool :=
  match statement.value with
  | .matchWith .. => true
  | _ => false

/-- The form of the expression occurrence `id`, when `node` is it. -/
def expressionFormAt? (id : ExpressionId) : Node → Option ExpressionForm
  | .expression node => if node.id = id then some node.form else none
  | .statement _ => none

/-- The scrutinees a match statement writes, when it writes two or more: the elements of the
tuple occurrence `scrutinee` that inference records for them, as `nodes` holds it. A match of
one scrutinee, a tuple-valued one among them, has none. -/
def matchScrutineeParts (statement : Syntax.Statement) (scrutinee : ExpressionId)
    (nodes : List Node) : List ExpressionId :=
  match statement.value with
  | .matchWith scrutinees _ =>
      if scrutinees.elements.toList.length < 2 then []
      else
        match nodes.findSome? (expressionFormAt? scrutinee) with
        | some (.tuple elements) => elements
        | _ => []
  | _ => []

/-- The equation an index of an assignable place unifies: on a memory array, its
value type is the array's element, as a read's type is; otherwise the base is a
mapping from the key type to it. -/
def placeIndexEquation (state : State) (base keyType valueType : Ty) : Ty × Ty :=
  match (state.resolve base).arrayElement? with
  | some element => (valueType, element)
  | none => (base, .mapping keyType valueType)

/-- The expected type of an assignable place's index: none on a memory array,
whose index waits for its type until finalization checks it, as a read's does;
otherwise the key type, resolved at the later state. -/
def placeIndexExpected (state later : State) (base keyType : Ty) : Option Ty :=
  match (state.resolve base).arrayElement? with
  | some _ => none
  | none => some (later.resolve keyType)

/-- An assignable place's index projection: an element of a memory array, or a
mapping index. -/
def placeIndexProjection (state : State) (base : Ty) (key : ExpressionId) : PlaceProjection :=
  match (state.resolve base).arrayElement? with
  | some _ => .element key
  | none => .index key

/-- Either projection of an index names its index expression. -/
@[simp high] theorem placeIndexProjection_references (state : State) (base : Ty)
    (key : ExpressionId) :
    (placeIndexProjection state base key).references = [.expression key] := by
  unfold placeIndexProjection
  split <;> rfl

/-- On a base that is not a memory array, an index unifies the base with a
mapping, takes the key type and is a mapping index. -/
theorem placeIndex_of_notArray {state : State} {base : Ty}
    (notArray : (state.resolve base).arrayElement? = none) (later : State)
    (keyType valueType : Ty) (key : ExpressionId) :
    placeIndexEquation state base keyType valueType = (base, .mapping keyType valueType) ∧
      placeIndexExpected state later base keyType = some (later.resolve keyType) ∧
      placeIndexProjection state base key = .index key := by
  simp [placeIndexEquation, placeIndexExpected, placeIndexProjection, notArray]

/-- On a memory array, an index's value type is the element type, the index has no
expected type and is an element. -/
theorem placeIndex_of_array {state : State} {base element : Ty}
    (array : (state.resolve base).arrayElement? = some element) (later : State)
    (keyType valueType : Ty) (key : ExpressionId) :
    placeIndexEquation state base keyType valueType = (valueType, element) ∧
      placeIndexExpected state later base keyType = none ∧
      placeIndexProjection state base key = .element key := by
  simp [placeIndexEquation, placeIndexExpected, placeIndexProjection, array]

/-- Every expected type of an assignable place's index has a property that its
resolved key type has. -/
theorem placeIndexExpected_forall {state later : State} {base keyType : Ty}
    {property : Ty → Prop} (holds : property (later.resolve keyType)) :
    ∀ expectedType ∈ placeIndexExpected state later base keyType, property expectedType := by
  intro expectedType member
  unfold placeIndexExpected at member
  cases found : (state.resolve base).arrayElement? with
  | some _ => simp [found] at member
  | none =>
      simp only [found, Option.mem_def, Option.some.injEq] at member
      subst expectedType
      exact holds

/-- The element type of `new T[](n)`'s resolved array type `T[]`, which a memory
array admits once type resolution has checked it. -/
def newArrayElement (type : Ty) : Except Error Ty :=
  match type.arrayElement? with
  | some element =>
      if element.arrayElementAllowed then pure element
      else .error (.unsupportedExpression "new")
  | none => .error (.unsupportedExpression "new")

/-- A slice's start and stop in its typed form, from its present bounds' inferred
results in order, the start first. -/
def sliceBoundIds (start stop : Option Syntax.Expr) (bounds : List InferredExpression) :
    Option ExpressionId × Option ExpressionId :=
  match start, stop, bounds with
  | some _, some _, first :: last :: _ => (some first.id, some last.id)
  | some _, none, first :: _ => (some first.id, none)
  | none, some _, last :: _ => (none, some last.id)
  | _, _, _ => (none, none)

/-- The coercion steps planned on a state's expression nodes, in total. A coercion is planned by
adding steps to a node and none is removed, so an inference that leaves the total as it was
planned none. -/
def plannedCoercionCount (state : State) : Nat :=
  state.nodes.foldl (fun count node =>
    match node with
    | .expression expression => count + expression.coercions.length
    | .statement _ => count) 0

/-- A call's or a tuple's arguments: where there are hints, inferred against the hinted types
from the state the hints give, and kept if that inference planned no coercion, since a hint only
unifies; otherwise, as with no hints, the arguments inferred on their own (`plain`). An error of
the hinted inference is the arguments' error. It is a function, not a branch of the arm, so each
arm stays one case of `inferExprFuel.mutual_induct`, and a proof that needs no fact of the
arguments' inference takes it whole; `argumentsWithHints_eq` unfolds it, and
`argumentsWithHints_cases` and `argumentsWithHints_property` take its two ways. -/
def argumentsWithHints (hinted : Option (List Ty × State))
    (plain : Except Error (List InferredExpression × State))
    (infer : List Ty → State → Except Error (List InferredExpression × State)) :
    Except Error (List InferredExpression × State) :=
  match hinted with
  | none => plain
  | some (hints, start) =>
      match infer hints start with
      | .ok (arguments, state) =>
          if plannedCoercionCount state = plannedCoercionCount start then
            .ok (arguments, state)
          else plain
      | .error error => .error error

theorem argumentsWithHints_eq (hinted : Option (List Ty × State))
    (plain : Except Error (List InferredExpression × State))
    (infer : List Ty → State → Except Error (List InferredExpression × State)) :
    argumentsWithHints hinted plain infer =
      (match hinted with
       | none => plain
       | some (hints, start) =>
           match infer hints start with
           | .ok (arguments, state) =>
               if plannedCoercionCount state = plannedCoercionCount start then
                 .ok (arguments, state)
               else plain
           | .error error => .error error) := rfl

/-- What `argumentsWithHints` returned: the arguments inferred on their own, or, with hints, the
ones inferred against them, which planned no coercion. -/
theorem argumentsWithHints_cases {hinted : Option (List Ty × State)}
    {plain : Except Error (List InferredExpression × State)}
    {infer : List Ty → State → Except Error (List InferredExpression × State)}
    {result : List InferredExpression × State}
    (success : argumentsWithHints hinted plain infer = .ok result) :
    plain = .ok result ∨
      ∃ hints start, hinted = some (hints, start) ∧ infer hints start = .ok result ∧
        plannedCoercionCount result.2 = plannedCoercionCount start := by
  unfold argumentsWithHints at success
  split at success
  · exact .inl success
  · rename_i hints start
    split at success
    · rename_i arguments state inferred
      split at success
      · rename_i unchanged
        cases success
        exact .inr ⟨hints, start, rfl, inferred, unchanged⟩
      · exact .inl success
    · cases success

/-- A property of every result of the arguments inferred on their own, and of every result of
the ones inferred against hints that planned no coercion, holds of `argumentsWithHints`' result. -/
theorem argumentsWithHints_property {hinted : Option (List Ty × State)}
    {plain : Except Error (List InferredExpression × State)}
    {infer : List Ty → State → Except Error (List InferredExpression × State)}
    {property : List InferredExpression × State → Prop}
    (plainProperty : ∀ result, plain = .ok result → property result)
    (hintedProperty : ∀ hints start result, hinted = some (hints, start) →
      infer hints start = .ok result →
        plannedCoercionCount result.2 = plannedCoercionCount start → property result)
    {result : List InferredExpression × State}
    (success : argumentsWithHints hinted plain infer = .ok result) : property result := by
  rcases argumentsWithHints_cases success with plainSuccess |
      ⟨hints, start, hintedEq, inferred, unchanged⟩
  · exact plainProperty result plainSuccess
  · exact hintedProperty hints start result hintedEq inferred unchanged

/-- `argumentsWithHints` keeps its result when both ways keep theirs, as a larger budget does. -/
theorem argumentsWithHints_mono {hinted : Option (List Ty × State)}
    {plain plain' : Except Error (List InferredExpression × State)}
    {infer infer' : List Ty → State → Except Error (List InferredExpression × State)}
    {result : List InferredExpression × State}
    (success : argumentsWithHints hinted plain infer = .ok result)
    (plainMono : ∀ result, plain = .ok result → plain' = .ok result)
    (inferMono : ∀ hints start result, infer hints start = .ok result →
      infer' hints start = .ok result) :
    argumentsWithHints hinted plain' infer' = .ok result := by
  unfold argumentsWithHints at success ⊢
  split at success
  · exact plainMono result success
  · rename_i hints start
    cases inferred : infer hints start with
    | error error => simp [inferred] at success
    | ok pair =>
        rcases pair with ⟨arguments, state⟩
        rw [inferred] at success
        rw [inferMono hints start (arguments, state) inferred]
        dsimp only at success ⊢
        split at success
        · rename_i unchanged
          simp only [unchanged, ↓reduceIte]
          exact success
        · rename_i changed
          simp only [changed, ↓reduceIte]
          exact plainMono result success

/-- What holds of every hint a call or a tuple gives: one type per argument, and a state to
infer the arguments from that differs from the arm's only in having allocated more type
variables. -/
structure ArgumentHintsFrame (state : State) (arity : Nat) (hints : List Ty) (start : State) :
    Prop where
  length_eq : hints.length = arity
  start_eq : start =
    { state with inference := { state.inference with next := start.inference.next } }
  next_le : state.inference.next ≤ start.inference.next

/-- The types a program function's call infers its arguments against: the function's parameter
types, their type parameters freshly instantiated, from the state with the instantiation's
variables allocated, where the arity matches. -/
def functionArgumentHints (signature : ProgramFunctionSignature) (arity : Nat) (state : State) :
    Option (List Ty × State) :=
  if signature.parameterTypes.length = arity then
    some (signature.parameterTypes.map
        (signature.scheme.instantiate state.inference.next).parameterSubstitution.apply,
      { state with inference := { state.inference with
        next := (signature.scheme.instantiate state.inference.next).next } })
  else none

/-- The types a call through a local infers its arguments against, as upstream infers the callee
first and takes its function type's parameters: where the local's scheme quantifies nothing and
its resolved type is a function's, that function's parameter types at the call's arity, from the
state itself. -/
def localArgumentHints (binder : TypedBinder) (arity : Nat) (state : State) :
    Option (List Ty × State) :=
  if binder.scheme.quantified = [] then
    match functionParts? (state.resolve binder.scheme.body) with
    | some (parameter, _) =>
        match parameterTypesForArity? arity parameter with
        | some parameters =>
            if parameters.length = arity then some (parameters, state) else none
        | none => none
    | none => none
  else none

/-- The types a trait method's call infers its arguments against, as upstream infers the method
first and takes its function type's parameters: the method's parameter types at fresh types for
its trait's parameters and its own (`freshMethodCallArguments`), from the state with them
allocated, where the arity matches. The call gives them fresh types again
(`recordTraitMethodCall`), as a function's call instantiates its scheme again. -/
def traitMethodArgumentHints (signature : ProgramTraitSignature)
    (method : ProgramTraitMethodSignature) (arity : Nat) (state : State) :
    Option (List Ty × State) :=
  if method.parameterTypes.length = arity then
    some (method.parameterTypes.map (ParameterSubstitution.apply
        (methodCallSubstitution signature method (freshMethodCallArguments signature method state).1
          (freshMethodCallArguments signature method state).2.1)),
      (freshMethodCallArguments signature method state).2.2)
  else none

/-- Whether a receiver is a value, as upstream asks its base to be: a path whose root a local binds,
or any other expression. A path whose root no local binds is a qualified name. -/
def receiverIsValue (state : State) (base : Syntax.Expr) : Bool :=
  match calleeNameComponents? base with
  | some (root :: _) => (state.lookupBinder? root).isSome
  | some [] => false
  | none => true

/-- Where a call's callee is an unparenthesized `base.name` whose base is a value, a path whose
root a local binds or any other expression, and a trait the module sees has the one method `name`
(`visibleTraitMethodNamed?`): the receiver `base` and the method, as upstream reads
`base.name(args)` as the method's call with `base` its first argument (`call_field_callee`,
`ufcs_logical_args`). A path whose root no local binds is a qualified name, and a parenthesized
`(base.name)(args)` is the call of the field's value, as Rust reads them. -/
def receiverMethodCall? (context : Context) (state : State) (callee : Syntax.Expr) :
    Option (Syntax.Expr × ProgramTraitSignature × ProgramTraitMethodSignature) :=
  match callee.value with
  | .field base _ name =>
      if receiverIsValue state base then
        match visibleTraitMethodNamed? context name.value with
        | some found => some (base, found)
        | none => none
      else none
  | _ => none

/-- What a receiver's method call is: its callee's base, and the one method of its name of one of
the catalog's traits. -/
theorem receiverMethodCall?_some {context : Context} {state : State} {callee : Syntax.Expr}
    {receiver : Syntax.Expr} {signature : ProgramTraitSignature}
    {method : ProgramTraitMethodSignature}
    (found : receiverMethodCall? context state callee = some (receiver, signature, method)) :
    (∃ dot name, callee.value = .field receiver dot name ∧
      visibleTraitMethodNamed? context name.value = some (signature, method)) ∧
      signature ∈ context.signatures.traits ∧
      ∃ name, signature.methods.filter (fun candidate => candidate.name == name) = [method] := by
  unfold receiverMethodCall? at found
  split at found
  · rename_i base dot name calleeEq
    split at found
    · split at found
      · rename_i visible
        cases found
        have facts := visibleTraitMethodNamed?_some visible
        exact ⟨⟨dot, name, calleeEq, visible⟩, facts.1, ⟨_, facts.2⟩⟩
      · cases found
    · cases found
  · cases found

/-- Whether a trait the module sees, its own or an import's, has a method `name`. -/
def programTraitMethodVisible (context : Context) (name : String) : Bool :=
  context.signatures.traits.any fun signature =>
    (visibleTraitIds context).contains signature.id &&
      signature.methods.any fun method => method.name == name

/-- Where a call's callee is an unparenthesized `base.rep` or `base.abs` whose base is a value
(`receiverIsValue`), an import shows a std trait with the method (`standardTraitMethodVisible`;
only `Typedef` has them) and no trait of the program that the module sees has one
(`programTraitMethodVisible`): the receiver `base` and `Typedef`'s function. Upstream reads
`base.rep()` as std's `Typedef.rep(base)`, the one method of its name the module sees, and Lean
has `Typedef`'s functions as compiler functions (`typedefCall?`), so the call is the qualified
call's. Beside a program's method of the name, upstream finds two, and the call is refused. -/
def receiverTypedefCall? (context : Context) (state : State) (callee : Syntax.Expr) :
    Option (Syntax.Expr × TypedefCall) :=
  match callee.value with
  | .field base _ name =>
      match typedefCall? ["Typedef"] name.value with
      | some call =>
          if receiverIsValue state base && standardTraitMethodVisible context name.value &&
              !programTraitMethodVisible context name.value then some (base, call)
          else none
      | none => none
  | _ => none

/-- The refusal of a call `base.name(args)`, unparenthesized, that no receiver's method takes:
Rust reads `e.f(args)` as a method's call and calls a field's value only as `(e.f)(args)`, and
upstream refuses it too (`SC0101`). A `length()` with no arguments stays Lean's form for std's
`Length.length` where no trait the module sees has a method `length`; beside one, upstream finds
two methods of the name, the program's and std's or two of the program's, and refuses it. -/
def fieldCallWithoutMethod? (context : Context) (callee : Syntax.Expr)
    (arguments : List InferredExpression) : Option Error :=
  match callee.value with
  | .field _ _ name =>
      if lengthMethodCall callee arguments && !programTraitMethodVisible context "length" then none
      else some (.noMatchingOverload name.value [])
  | _ => none

/-- A call's elements at its arm's state, the expressions its arguments are inferred from: its
receiver, where its callee is the receiver's method (`receiverMethodCall?`) or std's `Typedef`
method on it (`receiverTypedefCall?`), then its arguments, as upstream prepends the receiver
(`ufcs_logical_args`). It is a definition of its own, so that a proof splitting the call arm on the
receiver leaves the arguments' inference as it is written. -/
def callElements (context : Context) (state : State) (callee : Syntax.Expr)
    (arguments : List Syntax.Expr) : List Syntax.Expr :=
  match receiverMethodCall? context state callee with
  | some (base, _) => base :: arguments
  | none =>
      match receiverTypedefCall? context state callee with
      | some (base, _) => base :: arguments
      | none => arguments

/-- A call's elements are its arguments where its callee is no receiver's method and no std
`Typedef` method on a receiver. -/
theorem callElements_of_none {context : Context} {state : State} {callee : Syntax.Expr}
    {arguments : List Syntax.Expr} (none : receiverMethodCall? context state callee = none)
    (typedefNone : receiverTypedefCall? context state callee = Option.none) :
    callElements context state callee arguments = arguments := by
  simp [callElements, none, typedefNone]

/-- A call's elements are its receiver, then its arguments, where its callee is the receiver's
method. -/
theorem callElements_of_some {context : Context} {state : State} {callee : Syntax.Expr}
    {arguments : List Syntax.Expr} {receiver : Syntax.Expr} {signature : ProgramTraitSignature}
    {method : ProgramTraitMethodSignature}
    (found : receiverMethodCall? context state callee = some (receiver, signature, method)) :
    callElements context state callee arguments = receiver :: arguments := by
  simp [callElements, found]

/-- The types a call's arguments are inferred against, as upstream infers each argument against
its parameter's type (`infer_call_arg_expected`), with the state to infer them from: those of the
method a receiver's call names, at its elements, the receiver first (`receiverMethodCall?`), of the
one program function a plain or qualified name calls (`functionArgumentHints`), of the local a
plain name reads (`localArgumentHints`), or of the trait method a name calls where it finds no
function and no builtin, in the call's order (`traitMethodArgumentHints`); none where the name
finds several functions or none of these, or reaches through a local, or the callee is no name.
It is irreducible, so that the inference proofs take its hints through what holds of every hint
(`callArgumentHints_frame`) and the specification lemmas, and not through its definition. -/
@[irreducible] def callArgumentHints (context : Context) (callee : Syntax.Expr) (arity : Nat)
    (state : State) : Option (List Ty × State) :=
  match receiverMethodCall? context state callee with
  | some (_, signature, method) => traitMethodArgumentHints signature method arity state
  | none =>
    match calleeQualifiedIdentifier? callee with
    | some (namespacePath, name) =>
        match state.lookupBinder? namespacePath.head! with
        | some _ => none
        | none =>
            match qualifiedFunctionsNamed context namespacePath name with
            | .ok (some [signature]) => functionArgumentHints signature arity state
            | .ok none =>
                match qualifiedBuiltinNamed? context namespacePath name with
                | some _ => none
                | none =>
                    match qualifiedTraitMethod? context namespacePath name with
                    | some (signature, method) =>
                        traitMethodArgumentHints signature method arity state
                    | none => none
            | _ => none
    | none =>
        match calleeIdentifier? callee with
        | some name =>
            match state.lookupBinder? name with
            | some binder => localArgumentHints binder arity state
            | none =>
                match functionsNamed context name with
                | .ok [signature] => functionArgumentHints signature arity state
                | .ok [] =>
                    match builtinNamed? context name with
                    | some _ => none
                    | none =>
                        match ownTraitMethodNamed? context name with
                        | some (signature, method) =>
                            traitMethodArgumentHints signature method arity state
                        | none => none
                | _ => none
        | none => none

/-- The types a tuple's elements are inferred against, with the state to infer them from: the
components of its resolved expected type, where their number is the tuple's, from the state
itself. It is irreducible, as `callArgumentHints` is. -/
@[irreducible] def tupleElementHints (expected : Option Ty) (arity : Nat) (state : State) :
    Option (List Ty × State) :=
  match expected with
  | some type =>
      match parameterTypesForArity? arity (state.resolve type) with
      | some parameters => if parameters.length = arity then some (parameters, state) else none
      | none => none
  | none => none

theorem functionArgumentHints_frame {signature : ProgramFunctionSignature} {arity : Nat}
    {state start : State} {hints : List Ty}
    (hinted : functionArgumentHints signature arity state = some (hints, start)) :
    ArgumentHintsFrame state arity hints start := by
  unfold functionArgumentHints at hinted
  split at hinted
  · cases hinted
    exact ⟨by rw [List.length_map]; assumption, rfl,
      ConstrainedDeclarationScheme.instantiate_next_le signature.scheme state.inference.next⟩
  · cases hinted

/-- A function's hints are its parameter types under the instantiation's parameter substitution,
from the state with the instantiation's variables allocated. -/
theorem functionArgumentHints_some {signature : ProgramFunctionSignature} {arity : Nat}
    {state start : State} {hints : List Ty}
    (hinted : functionArgumentHints signature arity state = some (hints, start)) :
    signature.parameterTypes.length = arity ∧
      hints = signature.parameterTypes.map
        (signature.scheme.instantiate state.inference.next).parameterSubstitution.apply ∧
      start = { state with inference := { state.inference with
        next := (signature.scheme.instantiate state.inference.next).next } } := by
  unfold functionArgumentHints at hinted
  split at hinted
  · cases hinted
    exact ⟨by assumption, rfl, rfl⟩
  · cases hinted

theorem localArgumentHints_frame {binder : TypedBinder} {arity : Nat} {state start : State}
    {hints : List Ty}
    (hinted : localArgumentHints binder arity state = some (hints, start)) :
    ArgumentHintsFrame state arity hints start := by
  unfold localArgumentHints at hinted
  split at hinted
  · split at hinted
    · split at hinted
      · split at hinted
        · cases hinted
          exact ⟨by assumption, rfl, Nat.le_refl _⟩
        · cases hinted
      · cases hinted
    · cases hinted
  · cases hinted

/-- A local's hints are the parameter types of its resolved function type, where its scheme
quantifies nothing, from the state itself. -/
theorem localArgumentHints_some {binder : TypedBinder} {arity : Nat} {state start : State}
    {hints : List Ty}
    (hinted : localArgumentHints binder arity state = some (hints, start)) :
    binder.scheme.quantified = [] ∧ ∃ parameter result,
      functionParts? (state.resolve binder.scheme.body) = some (parameter, result) ∧
        parameterTypesForArity? arity parameter = some hints ∧ start = state := by
  unfold localArgumentHints at hinted
  split at hinted
  · rename_i monomorphic
    split at hinted
    · rename_i parameter result parts
      split at hinted
      · rename_i parameters found
        split at hinted
        · cases hinted
          exact ⟨monomorphic, parameter, result, parts, found, rfl⟩
        · cases hinted
      · cases hinted
    · cases hinted
  · cases hinted

/-- A trait method's hints are its parameter types at its call's fresh types, its trait's and its
own, from the state with them allocated. -/
theorem traitMethodArgumentHints_some {signature : ProgramTraitSignature}
    {method : ProgramTraitMethodSignature} {arity : Nat} {state start : State} {hints : List Ty}
    (hinted : traitMethodArgumentHints signature method arity state = some (hints, start)) :
    method.parameterTypes.length = arity ∧
      hints = method.parameterTypes.map (ParameterSubstitution.apply
        (methodCallSubstitution signature method (freshMethodCallArguments signature method state).1
          (freshMethodCallArguments signature method state).2.1)) ∧
      start = (freshMethodCallArguments signature method state).2.2 := by
  unfold traitMethodArgumentHints at hinted
  split at hinted
  · cases hinted
    exact ⟨by assumption, rfl, rfl⟩
  · cases hinted

/-- A tuple's hints are the components of its resolved expected type, from the state itself. -/
theorem tupleElementHints_some {expected : Option Ty} {arity : Nat} {state start : State}
    {hints : List Ty}
    (hinted : tupleElementHints expected arity state = some (hints, start)) :
    ∃ type, expected = some type ∧
      parameterTypesForArity? arity (state.resolve type) = some hints ∧ start = state := by
  unfold tupleElementHints at hinted
  split at hinted
  · rename_i type
    split at hinted
    · rename_i parameters found
      split at hinted
      · cases hinted
        exact ⟨type, rfl, found, rfl⟩
      · cases hinted
    · cases hinted
  · cases hinted

theorem tupleElementHints_frame {expected : Option Ty} {arity : Nat} {state start : State}
    {hints : List Ty}
    (hinted : tupleElementHints expected arity state = some (hints, start)) :
    ArgumentHintsFrame state arity hints start := by
  unfold tupleElementHints at hinted
  split at hinted
  · split at hinted
    · split at hinted
      · cases hinted
        exact ⟨by assumption, rfl, Nat.le_refl _⟩
      · cases hinted
    · cases hinted
  · cases hinted

private theorem freshTraitArguments_fold (state : State) :
    ∀ (parameters : List TypeParameterId) (types : List Ty) (current : State),
      current =
        { state with inference := { state.inference with next := current.inference.next } } →
      state.inference.next ≤ current.inference.next →
      let result := parameters.foldl
        (fun (result : List Ty × State) _ =>
          let (type, state) := result.2.fresh
          (result.1 ++ [type], state)) (types, current)
      result.1.length = types.length + parameters.length ∧
        result.2 =
          { state with inference := { state.inference with next := result.2.inference.next } } ∧
        state.inference.next ≤ result.2.inference.next
  | [], types, current, currentEq, le => ⟨by simp, currentEq, le⟩
  | _ :: parameters, types, current, currentEq, le => by
      have step := freshTraitArguments_fold state parameters (types ++ [current.fresh.1])
        current.fresh.2 (by rw [currentEq]; rfl) (Nat.le_trans le (Nat.le_succ _))
      intro result
      have lengths : (types ++ [current.fresh.1]).length + parameters.length =
          types.length + (parameters.length + 1) := by
        simp only [List.length_append, List.length_singleton]
        omega
      exact ⟨step.1.trans lengths, step.2.1, step.2.2⟩

/-- A trait method call's fresh types are a frame for its arguments' hints, as a call's hints
are (`ArgumentHintsFrame`): one per trait parameter, and a state that differs from the one before
only in having allocated more type variables. -/
theorem freshTraitArguments_frame (signature : ProgramTraitSignature) (state : State) :
    ArgumentHintsFrame state signature.parameters.length (freshTraitArguments signature state).1
      (freshTraitArguments signature state).2 := by
  have fold := freshTraitArguments_fold state signature.parameters [] state rfl (Nat.le_refl _)
  exact ⟨by simpa [freshTraitArguments] using fold.1, fold.2.1, fold.2.2⟩

private theorem freshTraitArguments_fold_below :
    ∀ (parameters : List TypeParameterId) (types : List Ty) (current : State),
      (∀ type ∈ types, type.VariablesBelow current.inference.next) →
      let result := parameters.foldl
        (fun (result : List Ty × State) _ =>
          let (type, state) := result.2.fresh
          (result.1 ++ [type], state)) (types, current)
      ∀ type ∈ result.1, type.VariablesBelow result.2.inference.next
  | [], _, _, below => below
  | _ :: parameters, types, current, below => by
      apply freshTraitArguments_fold_below parameters (types ++ [current.fresh.1]) current.fresh.2
      intro type member
      rcases List.mem_append.mp member with member | member
      · exact (below type member).weaken (Nat.le_succ _)
      · rw [List.mem_singleton] at member
        subst member
        simp [State.fresh, InferState.fresh, Ty.VariablesBelow, Ty.freeVariables]

private theorem freshTraitArguments_fold_variables :
    ∀ (parameters : List TypeParameterId) (types : List Ty) (current : State),
      (∀ type ∈ types, ∃ metavariable, type = .variable metavariable) →
      let result := parameters.foldl
        (fun (result : List Ty × State) _ =>
          let (type, state) := result.2.fresh
          (result.1 ++ [type], state)) (types, current)
      ∀ type ∈ result.1, ∃ metavariable, type = .variable metavariable
  | [], _, _, variables => variables
  | _ :: parameters, types, current, variables => by
      apply freshTraitArguments_fold_variables parameters (types ++ [current.fresh.1])
        current.fresh.2
      intro type member
      rcases List.mem_append.mp member with member | member
      · exact variables type member
      · rw [List.mem_singleton] at member
        subst member
        exact ⟨_, rfl⟩

/-- A trait method call's fresh types are type variables. -/
theorem freshTraitArguments_variables (signature : ProgramTraitSignature) (state : State) :
    ∀ type ∈ (freshTraitArguments signature state).1,
      ∃ metavariable, type = .variable metavariable :=
  freshTraitArguments_fold_variables signature.parameters [] state (by simp)

/-- A trait method call's fresh types are variables below the state's next one after them. -/
theorem freshTraitArguments_variablesBelow (signature : ProgramTraitSignature) (state : State) :
    ∀ type ∈ (freshTraitArguments signature state).1,
      type.VariablesBelow (freshTraitArguments signature state).2.inference.next :=
  freshTraitArguments_fold_below signature.parameters [] state (by simp)

/-- A method's own fresh types, from a state that differs from `state` only in its counter: one
per own type parameter, and a state that still differs from `state` only in its counter. -/
private theorem freshMethodArguments_fold (method : ProgramTraitMethodSignature)
    {state current : State}
    (currentEq : current =
      { state with inference := { state.inference with next := current.inference.next } })
    (le : state.inference.next ≤ current.inference.next) :
    (freshMethodArguments method current).1.length = method.typeParameters.length ∧
      (freshMethodArguments method current).2 =
        { state with inference := { state.inference with
          next := (freshMethodArguments method current).2.inference.next } } ∧
      state.inference.next ≤ (freshMethodArguments method current).2.inference.next := by
  have fold := freshTraitArguments_fold state method.typeParameters [] current currentEq le
  exact ⟨by simpa [freshMethodArguments] using fold.1, fold.2.1, fold.2.2⟩

/-- A trait method call's fresh types, its trait's and then its own, are a frame for its
arguments' hints (`ArgumentHintsFrame`): one per type parameter of the trait and of the method,
and a state that differs from the one before only in having allocated more type variables. -/
theorem freshMethodCallArguments_frame (signature : ProgramTraitSignature)
    (method : ProgramTraitMethodSignature) (state : State) :
    ArgumentHintsFrame state (signature.parameters.length + method.typeParameters.length)
      ((freshMethodCallArguments signature method state).1 ++
        (freshMethodCallArguments signature method state).2.1)
      (freshMethodCallArguments signature method state).2.2 := by
  have traitFrame := freshTraitArguments_frame signature state
  have methodFold := freshMethodArguments_fold method traitFrame.start_eq traitFrame.next_le
  refine ⟨?_, methodFold.2.1, methodFold.2.2⟩
  show ((freshTraitArguments signature state).1 ++
    (freshMethodArguments method (freshTraitArguments signature state).2).1).length = _
  rw [List.length_append, traitFrame.length_eq, methodFold.1]

/-- A trait method call's fresh types number its trait's parameters, then the method's own. -/
theorem freshMethodCallArguments_lengths (signature : ProgramTraitSignature)
    (method : ProgramTraitMethodSignature) (state : State) :
    (freshMethodCallArguments signature method state).1.length = signature.parameters.length ∧
      (freshMethodCallArguments signature method state).2.1.length =
        method.typeParameters.length := by
  have traitFrame := freshTraitArguments_frame signature state
  exact ⟨traitFrame.length_eq,
    (freshMethodArguments_fold method traitFrame.start_eq traitFrame.next_le).1⟩

/-- A trait method call's fresh types, its trait's and its own, are type variables. -/
theorem freshMethodCallArguments_variables (signature : ProgramTraitSignature)
    (method : ProgramTraitMethodSignature) (state : State) :
    ∀ type ∈ (freshMethodCallArguments signature method state).1 ++
        (freshMethodCallArguments signature method state).2.1,
      ∃ metavariable, type = .variable metavariable := by
  intro type member
  rcases List.mem_append.mp member with member | member
  · exact freshTraitArguments_variables signature state type member
  · exact freshTraitArguments_fold_variables method.typeParameters []
      (freshTraitArguments signature state).2 (by simp) type member

/-- A trait method call's fresh types, its trait's and its own, are variables below the state's
next one after all of them. -/
theorem freshMethodCallArguments_variablesBelow (signature : ProgramTraitSignature)
    (method : ProgramTraitMethodSignature) (state : State) :
    ∀ type ∈ (freshMethodCallArguments signature method state).1 ++
        (freshMethodCallArguments signature method state).2.1,
      type.VariablesBelow (freshMethodCallArguments signature method state).2.2.inference.next := by
  intro type member
  rcases List.mem_append.mp member with member | member
  · have methodFold := freshMethodArguments_fold method
      (state := (freshTraitArguments signature state).2)
      (current := (freshTraitArguments signature state).2) rfl (Nat.le_refl _)
    exact (freshTraitArguments_variablesBelow signature state type member).weaken
      methodFold.2.2
  · exact freshTraitArguments_fold_below method.typeParameters []
      (freshTraitArguments signature state).2 (by simp) type member

theorem traitMethodArgumentHints_frame {signature : ProgramTraitSignature}
    {method : ProgramTraitMethodSignature} {arity : Nat} {state start : State} {hints : List Ty}
    (hinted : traitMethodArgumentHints signature method arity state = some (hints, start)) :
    ArgumentHintsFrame state arity hints start := by
  obtain ⟨lengthEq, hintsEq, startEq⟩ := traitMethodArgumentHints_some hinted
  subst hintsEq
  subst startEq
  have frame := freshMethodCallArguments_frame signature method state
  exact ⟨by rw [List.length_map]; exact lengthEq, frame.start_eq, frame.next_le⟩

theorem callArgumentHints_frame {context : Context} {callee : Syntax.Expr} {arity : Nat}
    {state start : State} {hints : List Ty}
    (hinted : callArgumentHints context callee arity state = some (hints, start)) :
    ArgumentHintsFrame state arity hints start := by
  unfold callArgumentHints at hinted
  repeat' split at hinted
  all_goals first
    | exact functionArgumentHints_frame hinted
    | exact localArgumentHints_frame hinted
    | exact traitMethodArgumentHints_frame hinted
    | cases hinted

/-- Statement features are selected once for the mutually recursive body checker.
Existing compiler calls use the ordinary profile. -/
class StatementInferenceProfile where
  sourceAssemblyAndLocals : Bool

@[reducible] instance compilerStatements : StatementInferenceProfile := ⟨false⟩

@[simp, grind =] theorem compilerStatements_disabled :
    compilerStatements.sourceAssemblyAndLocals = false := rfl

private def sourceTypeArgs? (context : Context) (item : SourceTypeItem) (type : Ty) : Option (List Ty) := do
  let (head, args) ← nominalTypeParts? type
  let d ← item.declaration? context.environment
  guard (d.id == head)
  return args

@[reducible] private def compilerFallback [p : StatementInferenceProfile] (context : Context) : Bool :=
  !(p.sourceAssemblyAndLocals && context.environment.profile == .fullSource)

/-- Named comparisons resolve in the module's ordinary function namespace. They keep
their boolean result constraint even when a caller supplies another expected type. -/
@[reducible] private def operatorFunctions [p : StatementInferenceProfile] (context : Context)
    (name : String) : Except Error (List ProgramFunctionSignature) :=
  if compilerFallback context then functionsNamed context name
  else do
    let candidates ← functionsNamed context name
    if candidates.isEmpty then throw (.noMatchingOverload name [])
    return candidates

@[reducible] private def qualifiedBodyFunctions [p : StatementInferenceProfile] (context : Context)
    (path : List String) (name : String) :=
  if !compilerFallback context && path == ["$std"] then
    pure (some (signaturesForDeclarations context (context.environment.standardFunction? ["std"] name).toList))
  else qualifiedFunctionsNamed context path name

theorem compiler_operatorFunctions (context name) :
    @operatorFunctions compilerStatements context name = functionsNamed context name := rfl

theorem compiler_qualifiedBodyFunctions (context path name) :
    @qualifiedBodyFunctions compilerStatements context path name = qualifiedFunctionsNamed context path name := rfl

theorem compiler_fallback (context) : @compilerFallback compilerStatements context = true := rfl

/-- Only the two-argument data definition named `mapping` is reserved for
std's indexing rule. Aliases have already been normalized at this point. -/
def nonStandardMapping (context : Context) (type : Ty) : Bool := Id.run do
  let base := match sourceTypeArgs? context .storage type with
    | some [t] => t
    | _ => type
  let some (id, [_, _]) := nominalTypeParts? base | return false
  let some d := context.environment.declaration? id | return false
  return d.kind == .enum && d.name == some "mapping" && !SourceTypeItem.mapping.isDeclaration d

/-- The optional key constraint and element reference of a storage mapping or array. -/
private def storageIndexType? (context : Context) (type : Ty) : Option (Option Ty × Ty) := do
  let (head, [collection]) ← nominalTypeParts? type | none
  let storage ← SourceTypeItem.storage.declaration? context.environment
  guard (head == storage.id)
  match sourceTypeArgs? context .mapping collection with
  | some [key, value] => return (some key, Ty.nominal head [value])
  | _ =>
    let [value] ← sourceTypeArgs? context .array collection | none
    return (none, Ty.nominal head [value])

/-- The element type of std's memory array `memory<DynArray<t>>`, `t`. -/
private def memoryArrayElement? (context : Context) (type : Ty) : Option Ty :=
  ((sourceTypeArgs? context .memory type).bind List.head?).bind fun t =>
    (sourceTypeArgs? context .dynArray t).bind List.head?

private def memoryElementRef? (context : Context) (element : Ty) : Option Ty :=
  (SourceTypeItem.memref.declaration? context.environment).map fun d => Ty.nominal d.id [element]

/-- Select the getter or setter and any known operand types after binding the collection.
A memory array store checks the right side at the element type, including when its
index is still open. The saved reference of a compound store has the same type as
a plain store's `lidx`. Storage uses CanWrite and other collections use Assign. -/
private def sourceUpdateTarget (context : Context) (state : State)
    (callee : Syntax.Expr) (args : Syntax.DelimitedList Syntax.Expr) :
    Syntax.Expr × Syntax.DelimitedList Syntax.Expr × Option (List Ty) :=
  let original := (callee, args, (none : Option (List Ty)))
  Id.run do
    let some (["$update"], op) := calleeQualifiedIdentifier? callee | return original
    let [base, second, third] := args.elements | return original
    let some name := calleeIdentifier? base | return original
    let some binder := state.lookupBinder? name | return original
    let baseType := state.resolve binder.scheme.body
    let storage := (storageIndexType? context baseType).isSome
    let element := memoryArrayElement? context baseType
    let (qualifier, name, operands) := if op == "load" then
        if storage || element.isSome then ("$stdTrait.CanStore", "load", [third])
        else ("$index.read", "lookup", [base, second])
      else if storage then ("$stdTrait.CanWrite", "write", [second, third])
      else ("$std", "assignRef", [second, third])
    let span := callee.span
    let receiver : Syntax.Expr := ⟨span, .identifier ⟨span, qualifier⟩⟩
    let target : Syntax.Expr := ⟨span, .field receiver span ⟨span, name⟩⟩
    let args := {args with elements := operands}
    if op == "store" then
      if let some t := element then
        if let some ref := memoryElementRef? context t then
          return (target, args, some [ref, t])
    return (target, args, none)

/-- A generated memory array store supplies one known type per operand from the current state.
Other calls take their hints from the selected callee. -/
@[irreducible] def sourceCallArgumentHints (context : Context) (callee : Syntax.Expr)
    (operands : Option (List Ty)) (arity : Nat) (state : State) : Option (List Ty × State) :=
  match operands with
  | some types => if types.length = arity then some (types, state) else none
  | none => callArgumentHints context callee arity state

theorem sourceCallArgumentHints_frame {context : Context} {callee : Syntax.Expr}
    {operands : Option (List Ty)} {arity : Nat} {state start : State} {hints : List Ty}
    (hinted : sourceCallArgumentHints context callee operands arity state = some (hints, start)) :
    ArgumentHintsFrame state arity hints start := by
  unfold sourceCallArgumentHints at hinted
  split at hinted
  · split at hinted
    · rename_i lengthEq
      cases hinted
      exact ⟨lengthEq, rfl, Nat.le_refl _⟩
    · cases hinted
  · exact callArgumentHints_frame hinted

/-- The effective callee, arguments and hint provider of a call in the current profile. -/
def sourceUpdateCall [p : StatementInferenceProfile] (context : Context) (state : State)
    (callee : Syntax.Expr) (args : Syntax.DelimitedList Syntax.Expr) :
    Syntax.Expr × Syntax.DelimitedList Syntax.Expr × (Nat → Option (List Ty × State)) :=
  if p.sourceAssemblyAndLocals && context.environment.profile == .fullSource then
    let target := sourceUpdateTarget context state callee args
    (target.1, target.2.1, fun arity => sourceCallArgumentHints context target.1 target.2.2 arity state)
  else (callee, args, fun arity => callArgumentHints context callee arity state)

theorem compiler_sourceUpdateCall (context state callee args) :
    @sourceUpdateCall compilerStatements context state callee args =
      (callee, args, fun arity => callArgumentHints context callee arity state) := rfl

/-- The compiler's hints use the same effective callee as the recursive hypotheses. -/
@[simp] theorem compiler_sourceUpdateCall_hints (context state callee args arity) :
    (@sourceUpdateCall compilerStatements context state callee args).2.2 arity =
      callArgumentHints context (@sourceUpdateCall compilerStatements context state callee args).1
        arity state := rfl

theorem sourceUpdateCall_frame [p : StatementInferenceProfile] {context : Context}
    {callee : Syntax.Expr} {args : Syntax.DelimitedList Syntax.Expr} {arity : Nat}
    {state start : State} {hints : List Ty}
    (hinted : (sourceUpdateCall context state callee args).2.2 arity = some (hints, start)) :
    ArgumentHintsFrame state arity hints start := by
  unfold sourceUpdateCall at hinted
  split at hinted
  · exact sourceCallArgumentHints_frame hinted
  · exact callArgumentHints_frame hinted

/-- A generated indexed access uses the actual std helper, even under selective imports.
The reference result of a storage index is fixed by its collection. Its loaded value
is independently determined by CanStore. -/
private def sourceIndexCall (context : Context) (source callee : Syntax.Expr) (id : ExpressionId)
    (mode : String) (args : List InferredExpression) (expected : Option Ty) (state : State) :
    Except Error (InferredExpression × State) := do
  let [base, key] := args | throw (.unsupportedExpression "indexed access arity")
  let baseType := state.resolve base.type
  if nonStandardMapping context baseType then
    let site := match source.value with
      | .call _ xs => (xs.elements.head?.map (·.span)).getD source.span
      | _ => source.span
    throw (.nonStandardMapping site)
  unless (nominalTypeParts? baseType).isSome do
    throw (.unsupportedExpression "index requires a collection")
  if mode == "$index.compound" && baseType.viewElement?.isSome then
    throw (.unsupportedExpression "compound assignment to a view")
  let storageElement := storageIndexType? context baseType
  let state ← match storageElement.bind Prod.fst with
    | some keyType => unify state key.type keyType
    | none => pure state
  let reference := mode == "$index.ref" || mode == "$index.compound" || storageElement.isSome
  let load := mode == "$index.read" && storageElement.isSome
  let name := if reference then "lidx" else "ridx"
  let some decl := context.environment.standardFunction? ["std"] name | throw (.noMatchingOverload name [])
  let candidates := signaturesForDeclarations context [decl]
  let (callId, state) := if load then state.allocateExpressionId else (id, state)
  -- A memory array's element is its index's result, as upstream types it from the array's type
  -- (`infer_memory_array_index_read`), before any literal index defaults: a reference to it
  -- (`memref<t>`) where the place is written, the element itself where it is read.
  let memoryResult := (memoryArrayElement? context baseType).bind fun element =>
    if reference then memoryElementRef? context element else some element
  let hint := ((storageElement.map Prod.snd).orElse fun _ => memoryResult).orElse fun _ => expected
  let attempt ← selectFunctionCandidateFrom context name candidates args
    (relevantIntegerLiterals state 0 args) callId hint state
  let (ref, state) := recordSelectedCall source callee name args attempt
  if load then
    let some (trait, method) := qualifiedTraitMethod? context ["$stdTrait.CanStore"] "load"
      | throw (.noMatchingOverload "CanStore.load" [])
    recordTraitMethodCall context source id trait method [ref] expected state
  else
    let state ← match expected with
      | none => pure state
      | some t => unify state ref.type t
    return (ref, state)

/-- `new T[](n)` in a full-source body is a call of std's allocation, as upstream lowers it
(`new_array_expr`): `newNestedArray` when the element type is itself in memory, each element then
starting as the empty array, else `newArray`, at `type`, the resolved `T[]`. -/
private def sourceNewArrayCall (context : Context) (source : Syntax.Expr) (keyword : Syntax.SourceSpan)
    (id : ExpressionId) (type : Ty) (length : InferredExpression) (expected : Option Ty)
    (state : State) : Except Error (InferredExpression × State) := do
  let some element := memoryArrayElement? context type
    | throw (.unsupportedExpression "new requires a memory array type")
  let name := if (sourceTypeArgs? context .memory element).isSome then "newNestedArray"
    else "newArray"
  let some decl := context.environment.standardFunction? ["std"] name
    | throw (.noMatchingOverload name [])
  let callee : Syntax.Expr := ⟨keyword, .identifier ⟨keyword, name⟩⟩
  let attempt ← selectFunctionCandidateFrom context name (signaturesForDeclarations context [decl])
    [length] (relevantIntegerLiterals state 0 [length]) id (some type) state
  let (call, state) := recordSelectedCall source callee name [length] attempt
  let state ← unify state call.type type
  let state ← match expected with
    | none => pure state
    | some t => unify state call.type t
  return (call, state)

/-- What `new T[](n)` takes from the resolved `T[]`: in a full-source body the array type itself,
for `newArrayRecord` to select std's allocation at; else its element (`newArrayElement`). A
function of the resolved type, not a branch, so `.newArray` stays one case of
`inferExprFuel.mutual_induct`. -/
def newArrayTarget [p : StatementInferenceProfile] (context : Context) (type : Ty) :
    Except Error Ty :=
  if p.sourceAssemblyAndLocals && context.environment.profile == .fullSource then pure type
  else newArrayElement type

@[simp] theorem compiler_newArrayTarget (context type) :
    @newArrayTarget compilerStatements context type = newArrayElement type := rfl

/-- The type `new T[](n)`'s length is inferred at: in a full-source body std's `uint256`, the one
std's allocation takes, or none without it; else the builtin `uint256`. -/
def newArrayLength [p : StatementInferenceProfile] (context : Context) : Option Ty :=
  if p.sourceAssemblyAndLocals && context.environment.profile == .fullSource then
    ((SourceTypeItem.fixed .uint256).declaration? context.environment).map fun d =>
      Ty.nominal d.id []
  else some (.fixed .uint256)

@[simp] theorem compiler_newArrayLength (context) :
    @newArrayLength compilerStatements context = some (.fixed .uint256) := rfl

/-- What `new T[](n)` records once its length is inferred: in a full-source body std's
allocation at `target`, the resolved `T[]` (`sourceNewArrayCall`); else the `newArray` node over
`target`, the element. -/
def newArrayRecord [p : StatementInferenceProfile] (context : Context) (source : Syntax.Expr)
    (keyword : Syntax.SourceSpan) (id : ExpressionId) (target : Ty) (length : InferredExpression)
    (expected : Option Ty) (state : State) : Except Error (InferredExpression × State) :=
  if p.sourceAssemblyAndLocals && context.environment.profile == .fullSource then
    sourceNewArrayCall context source keyword id target length expected state
  else
    recordExpressionWithExpected context source id (Ty.array target)
      (.newArray target length.id) [] expected state

@[simp] theorem compiler_newArrayRecord (context source keyword id target length expected state) :
    @newArrayRecord compilerStatements context source keyword id target length expected state =
      recordExpressionWithExpected context source id (Ty.array target)
        (.newArray target length.id) [] expected state := rfl

/-- The type a conditional's branches are inferred at. A full-source body's `l && r` and `l || r`
are conditionals whose `?` and `:` are both the operator (`SourceOperators`), which no written
one has: their operands are at `bool` whatever the context, as upstream types a logical
operator's. Any other conditional's are at the context's type. -/
def logicalBranches [p : StatementInferenceProfile] (context : Context)
    (question colon : Syntax.SourceSpan) (expected : Option Ty) : Option Ty :=
  if p.sourceAssemblyAndLocals && context.environment.profile == .fullSource && question == colon
  then some .bool else expected

@[simp] theorem compiler_logicalBranches (context question colon expected) :
    @logicalBranches compilerStatements context question colon expected = expected := rfl

def qualifiedSourceMethod [p : StatementInferenceProfile] (context : Context)
    (source callee : Syntax.Expr) (id : ExpressionId) (tr : ProgramTraitSignature)
    (m : ProgramTraitMethodSignature) (args : List InferredExpression) (expected : Option Ty) (state : State) :
    Except Error (InferredExpression × State) :=
  do
    if p.sourceAssemblyAndLocals && context.environment.profile == .fullSource then
      if let some ([mode], name) := calleeQualifiedIdentifier? callee then
        if mode.startsWith "$index." then
          return ← sourceIndexCall context source callee id mode args expected state
        if (mode == "$operator.Eq" && name == "eq") || (mode == "$operator.Ord" && name == "gt") then
          let state ← match expected with
            | none => pure state
            | some t => unify state .bool t
          return ← recordTraitMethodCall context source id tr m args (some .bool) state
    recordTraitMethodCall context source id tr m args expected state

@[simp] theorem compiler_qualifiedSourceMethod (context source callee id tr m args expected state) :
    @qualifiedSourceMethod compilerStatements context source callee id tr m args expected state =
      recordTraitMethodCall context source id tr m args expected state := rfl

/-- Called after struct projection has had first choice, including a real field called
`length`. A source-owned collection uses its declared Length method. -/
def collectionLength [p : StatementInferenceProfile] (context : Context)
    (source : Syntax.Expr) (id : ExpressionId) (base : InferredExpression)
    (expected : Option Ty) (state : State) : Except Error (InferredExpression × State) := do
  if p.sourceAssemblyAndLocals && context.environment.profile == .fullSource then
    let some (trait, method) := qualifiedTraitMethod? context ["$stdTrait.Length"] "length"
      | throw (.noMatchingOverload "Length.length" [])
    recordTraitMethodCall context source id trait method [base] expected state
  else
    arrayLengthOf base state
    recordExpressionWithExpected context source id (.fixed .uint256) (.arrayLength base.id) [] expected state

@[simp] theorem compiler_collectionLength (context source id base expected state) :
    @collectionLength compilerStatements context source id base expected state =
      (do arrayLengthOf base state
          recordExpressionWithExpected context source id (.fixed .uint256) (.arrayLength base.id)
            [] expected state) := rfl

def singletonInitializer (context : Context) (type : Ty) (span : Syntax.SourceSpan) (state : State) :
    Option ExpressionId × State := Id.run do
  let some (head, args) := nominalTypeParts? type | return (none, state)
  let some dataType := context.signatures.dataType? head | return (none, state)
  let [ctor] := dataType.constructors | return (none, state)
  unless ctor.payloadTypes.isEmpty && args.length == dataType.parameters.length do return (none, state)
  let inst : DataConstructorInstantiation := ⟨ctor.id, dataType.parameters.zip args, [], type⟩
  let (id, state) := state.allocateExpressionId
  return (some id, state.recordNode (.expression {id, span, type, form := .constructor inst []}))

def annotatedLocal [p : StatementInferenceProfile] (context : Context) (type : Ty)
    (span : Syntax.SourceSpan) (state : State) : Ty × Option ExpressionId × State :=
  (type, if p.sourceAssemblyAndLocals then singletonInitializer context type span state else (none, state))

def bareLocal [p : StatementInferenceProfile] (name : String) (state : State) :
    Except Error (Ty × Option ExpressionId × State) :=
  if p.sourceAssemblyAndLocals then
    let (type, state) := state.fresh
    pure (type, none, state)
  else throw (.missingInitializer name)

def generalizeBinding [p : StatementInferenceProfile] (init : Option Syntax.Expr)
    (state : State) (locals : TypeSystem.Environment) (start : Nat) (type : Ty) (name : String := "") : GeneralizedValue :=
  if p.sourceAssemblyAndLocals && (init.isNone || name.startsWith "$place") then ⟨.mono type, []⟩
  else generalizeValue state locals start type

def inferAssembly [p : StatementInferenceProfile] (fuel : Nat) (id : StatementId)
    (span : Syntax.SourceSpan) (ss : List Syntax.YulStmt) (state : State) : Except Error StatementResult :=
  if p.sourceAssemblyAndLocals then do
    let (form, type, state) ← NativeAssembly.infer fuel ss state
    return ⟨id, type, true, false, state.recordNode (.statement ⟨id, span, .unit, form⟩)⟩
  else .error (.unsupportedStatement "assembly")

@[simp, grind =] theorem compiler_inferAssembly (fuel id span ss state) :
    @inferAssembly compilerStatements fuel id span ss state = .error (.unsupportedStatement "assembly") := rfl

@[simp, grind =] theorem compiler_annotatedLocal (context type span state) :
    @annotatedLocal compilerStatements context type span state = (type, none, state) := rfl

@[simp, grind =] theorem compiler_bareLocal (name state) :
    @bareLocal compilerStatements name state = .error (.missingInitializer name) := rfl

@[simp, grind =] theorem compiler_generalizeBinding (init state locals start type) (name : String := "") :
    @generalizeBinding compilerStatements init state locals start type name = generalizeValue state locals start type := rfl

mutual

  def inferExprFuel [profile : StatementInferenceProfile] (fuel : Nat) (context : Context)
      (expression : Syntax.Expr) (expected : Option Ty) (state : State) :
      Except Error (InferredExpression × State) :=
    match fuel with
    | 0 => .error .nestingLimit
    | fuel + 1 =>
      let (id, state) := state.allocateExpressionId
      match expression.value with
      | .literal literal =>
          match literal.value with
          | value@(.decimal _) | value@(.hexadecimal _) => do
              -- A negative literal (`-128`, folded by `Syntax.Unchecked.mark`)
              -- keeps its sign in the spelling and its magnitude here.
              let rawValue ← match literalMagnitude? value with
                | some rawValue => pure rawValue
                | none => throw (.unsupportedLiteral "malformed integer")
              let (type, state) := state.fresh
              let .variable metavariable := type
                | throw (.unsupportedLiteral "integer target allocation")
              let (requirement, state) := state.addRequirementWithId
                (ProgramSignatures.builtinIntPredicate type)
              let state := {
                state with integerLiterals := state.integerLiterals ++ [{
                  metavariable
                  expression := id
                  requirement
                }]
              }
              recordExpressionWithExpected context expression id type
                (.integerLiteral value {
                  rawValue
                  targetType := type
                  requirement
                }) [requirement] expected state
          | .string _ => .error (.unsupportedLiteral "string")
      | .group inner => do
          let (inner, state) ← inferExprFuel fuel context inner expected state
          recordExpressionWithExpected context expression id inner.type
            (.group inner.id) [] expected state
      | .tuple elements => do
          let (elements, state) ← argumentsWithHints
            (tupleElementHints expected elements.elements.length state)
            (inferExprsFuel fuel context elements.elements state)
            fun hints start =>
              inferConstructorArgumentsFuel fuel context elements.elements hints start
          recordExpressionWithExpected context expression id
            (Ty.productMany (elements.map (·.type)))
            (.tuple (elements.map (·.id))) [] expected state
      | .unary operator operand => do
          let integerLiteralStart := state.integerLiterals.length
          let (operand, state) ← inferExprFuel fuel context operand none state
          let integerLiterals :=
            relevantIntegerLiterals state integerLiteralStart [operand]
          match unaryOperatorDispatch operator.value with
          | .function name =>
              match ← operatorFunctions context name with
              | [] =>
                  match operatorBuiltin? context
                      (unaryCallsFunctionInScope operator.value) name with
                  | some function =>
                      let callee : Syntax.Expr := {
                        span := operator.span
                        value := .identifier { span := operator.span, value := name }
                      }
                      recordBuiltinFunctionCall expression callee name function
                        [operand] id expected state
                  | none =>
                      let inferred ← inferUnaryOperator context operator.value
                        operand.type expected integerLiterals state
                      recordExpressionWithExpected context expression id
                        inferred.type (.unary operator.value operand.id)
                        inferred.requirements expected inferred.state
              | candidates =>
                  let attempt ← selectFunctionCandidateFrom context name
                    candidates [operand] integerLiterals id expected state
                  let callee : Syntax.Expr := {
                    span := operator.span
                    value := .identifier { span := operator.span, value := name }
                  }
                  pure <| recordSelectedCall expression callee name
                    [operand] attempt
          | .traitMethod _ _ =>
              -- Outside Lean's profile, `~` calls its trait's method, as upstream reads it.
              match ← unaryOperatorMethodCall? context operator.value
                  (state.resolve operand.type) with
              | some (signature, method) =>
                  recordTraitMethodCall context expression id signature method [operand]
                    expected state
              | none =>
                  let inferred ← inferUnaryOperator context operator.value
                    operand.type expected integerLiterals state
                  recordExpressionWithExpected context expression id inferred.type
                    (.unary operator.value operand.id) inferred.requirements expected
                    inferred.state
      | .binary left operator right => do
          let integerLiteralStart := state.integerLiterals.length
          -- The operands of `&&` and `||` at `bool` (`logicalOperandExpected`).
          let (left, state) ←
            inferExprFuel fuel context left (logicalOperandExpected operator.value) state
          let (right, state) ←
            inferExprFuel fuel context right (logicalOperandExpected operator.value) state
          let integerLiterals :=
            relevantIntegerLiterals state integerLiteralStart [left, right]
          match binaryOperatorDispatch operator.value with
          | .function name =>
              match ← operatorFunctions context name with
              | [] =>
                  match operatorBuiltin? context
                      (binaryCallsFunctionInScope operator.value) name with
                  | some function =>
                      -- Upstream calls the function with a bool expected. Each of the 26 gives a
                      -- word, so the call is refused, as upstream refuses it.
                      let callee : Syntax.Expr := {
                        span := operator.span
                        value := .identifier { span := operator.span, value := name }
                      }
                      recordBuiltinFunctionCall expression callee name function
                        [left, right] id (some .bool) state
                  | none =>
                      -- A shift at a type no builtin shift takes calls `Shl.bshl` or `Shr.bshr`.
                      match ← binaryOperatorMethodCall? context operator.value
                          (state.resolve left.type) with
                      | some (signature, method) =>
                          recordTraitMethodCall context expression id signature method
                            [left, right] expected state
                      | none =>
                          let inferred ← inferBinaryOperator context operator.value
                            left.type right.type expected integerLiterals state
                          recordExpressionWithExpected context expression id inferred.type
                            (.binary left.id operator.value right.id)
                            inferred.requirements expected inferred.state
              | candidates =>
                  let attempt ← selectFunctionCandidateFrom context name
                    candidates [left, right] integerLiterals id (some .bool)
                      state
                  let fitted ← withExpected context attempt.state
                    attempt.result expected
                  let callee : Syntax.Expr := {
                    span := operator.span
                    value := .identifier { span := operator.span, value := name }
                  }
                  pure <| recordSelectedCallResult expression callee name
                    [left, right] attempt fitted.expression fitted.coercions
                    fitted.state
          | .traitMethod _ _ =>
              -- Outside Lean's profile, the operator calls its trait's method on its operands,
              -- as upstream reads every operator.
              match ← binaryOperatorMethodCall? context operator.value
                  (state.resolve left.type) with
              | some (signature, method) =>
                  recordTraitMethodCall context expression id signature method [left, right]
                    expected state
              | none =>
                  let inferred ← inferBinaryOperator context operator.value
                    left.type right.type expected integerLiterals state
                  recordExpressionWithExpected context expression id inferred.type
                    (.binary left.id operator.value right.id) inferred.requirements
                    expected inferred.state
      | .conditional condition question thenBranch colon elseBranch => do
          let (condition, state) ← inferExprFuel fuel context condition
            (some .bool) state
          let (thenBranch, state) ← inferExprFuel fuel context thenBranch
            (logicalBranches context question colon expected) state
          let (elseBranch, state) ← inferExprFuel fuel context elseBranch
            (logicalBranches context question colon expected) state
          let state ← unify state thenBranch.type elseBranch.type
          recordExpressionWithExpected context expression id
            (state.resolve thenBranch.type)
            (.conditional condition.id thenBranch.id elseBranch.id) []
            expected state
      | .lambda _ parameters returnType body => do
          let outerScope := state.lexicalScope
          let (parameters, parameterTypes, state) ← bindLambdaParameters context
            parameters.elements 0 [] state
          let parameterType := Ty.productMany parameterTypes
          let expectedParts := expected.bind fun type =>
            functionParts? (state.resolve type)
          let state ← match expectedParts with
            | some (expectedParameter, _) =>
                unify state parameterType expectedParameter
            | none => pure state
          let (resultType, state) ← match returnType with
            | some sourceType =>
                pure ((← resolveSourceType context sourceType), state)
            | none =>
                match expectedParts with
                | some (_, result) => pure (result, state)
                | none => pure state.fresh
          let lambdaContext := { context with loopDepth := 0 }
          let bodyResult ← inferStatementsFuel fuel lambdaContext body.value
            resultType state
          let state ← unify bodyResult.state bodyResult.type resultType
          let state := state.restoreLexicalScope outerScope
          recordExpressionWithExpected context expression id
            (.function (state.resolve parameterType) (state.resolve resultType))
            (.lambda parameters (state.resolve resultType)
              bodyResult.statements) [] expected state
      | .call callee arguments => do
          let effective := sourceUpdateCall context state callee arguments
          let callee := effective.1
          let arguments := effective.2.1
          let constructorCandidates ←
            constructorCalleeCandidates context state callee
          match constructorCandidates with
          | [(dataType, constructor)] =>
              let (instantiation, state) :=
                freshDataConstructorInstantiation dataType constructor state
              inferConstructorApplicationFuel fuel context expression id
                instantiation arguments.elements expected state
          | _ :: _ :: _ =>
              let name := (calleeNameComponents? callee).bind (·.getLast?)
                |>.getD "<constructor>"
              throw (.ambiguousConstructor [] name
                (constructorCandidates.map fun candidate => candidate.2.id))
          | [] =>
              match ← missingExplicitConstructor? context state callee with
              | some (qualifiers, name) =>
                  throw (.unknownConstructor qualifiers name)
              | none => pure ()
              -- `e.m(args)`: the receiver's method, its receiver the first of the call's
              -- elements (`receiverMethodCall?`).
              let receiver := receiverMethodCall? context state callee
              let typedefReceiver := receiverTypedefCall? context state callee
              let integerLiteralStart := state.integerLiterals.length
              let (arguments, state) ← argumentsWithHints
                (effective.2.2 (callElements context state callee arguments.elements).length)
                (inferExprsFuel fuel context (callElements context state callee arguments.elements)
                  state)
                fun hints start =>
                  inferConstructorArgumentsFuel fuel context
                    (callElements context state callee arguments.elements) hints start
              let integerLiterals :=
                relevantIntegerLiterals state integerLiteralStart arguments
              -- `e.rep()` and `e.abs()`: std's `Typedef` method on its receiver, the call's first
              -- element, as the qualified call's `Typedef` branch (`receiverTypedefCall?`).
              match typedefReceiver with
              | some (_, call) =>
                  let function ← typedefFunction call arguments expected state
                  recordBuiltinFunctionCall expression callee function.spelling function arguments
                    id expected state
              | none => match calleeQualifiedIdentifier? callee with
              | some (namespacePath, name) =>
                  let namespaceName := namespacePath.head!
                  match state.lookupBinder? namespaceName with
                  | some _ =>
                      match receiver with
                      | some (_, signature, method) =>
                          recordTraitMethodCall context expression id signature method
                            arguments expected state
                      | none =>
                          match fieldCallWithoutMethod? context callee arguments with
                          | some error => .error error
                          | none => do
                            let (calleeResult, state) ←
                              inferExprFuel fuel context callee none state
                            if lengthMethodCall callee arguments then
                              recordExpressionWithExpected context expression id
                                calleeResult.type (.group calleeResult.id) [] expected state
                            else
                              let result ← applyFunctionType context id calleeResult.type
                                arguments expected state
                              pure <| recordIndirectCall expression calleeResult
                                arguments result
                  | none =>
                      match ← qualifiedBodyFunctions context namespacePath name with
                      | some candidates =>
                          let displayName :=
                            String.intercalate "." (namespacePath ++ [name])
                          let attempt ← selectFunctionCandidateFrom context
                            displayName candidates arguments integerLiterals id
                            expected state
                          pure <| recordSelectedCall expression callee displayName
                            arguments attempt
                      | none =>
                          match qualifiedBuiltinNamed? context namespacePath name with
                          | some function =>
                              recordBuiltinFunctionCall expression callee
                                (String.intercalate "." (namespacePath ++ [name])) function
                                arguments id expected state
                          | none =>
                              -- `T.m(args)`: the method `m` of the trait the module declares or
                              -- imports as `T`, before the compiler forms Lean gives std's
                              -- `Typedef`, `Length` and `CanStore`, which stand where the name is
                              -- std's, since Lean has none of std's declarations.
                              match qualifiedTraitMethod? context namespacePath name with
                              | some (signature, method) =>
                                  qualifiedSourceMethod context expression callee id signature method
                                    arguments expected state
                              | none =>
                                  match (if compilerFallback context then typedefCall? namespacePath name else none) with
                                  | some call =>
                                      let function ← typedefFunction call arguments
                                        expected state
                                      recordBuiltinFunctionCall expression callee
                                        function.spelling function arguments id expected
                                        state
                                  | none =>
                                      if compilerFallback context && lengthCall namespacePath name then
                                        let array ← arrayLengthArgument arguments state
                                        recordExpressionWithExpected context expression id
                                          (.fixed .uint256) (.arrayLength array.id) []
                                          expected state
                                      else if compilerFallback context && loadCall namespacePath name then
                                        let loaded ← memrefLoadArgument arguments state
                                        recordExpressionWithExpected context expression id
                                          loaded.2 (.memrefLoad loaded.1.id) [] expected state
                                      else if compilerFallback context && storeCall namespacePath name then
                                        let stored ← memrefStoreArguments arguments state
                                        let state ← unify state stored.2.1.type stored.2.2
                                        recordExpressionWithExpected context expression id
                                          Ty.unit (.memrefStore stored.1.id stored.2.1.id) []
                                          expected state
                                      else
                                        let (calleeResult, state) ←
                                          inferExprFuel fuel context callee none state
                                        let result ← applyFunctionType context id
                                          calleeResult.type arguments expected state
                                        pure <| recordIndirectCall expression calleeResult
                                          arguments result
              | none =>
                  match calleeIdentifier? callee with
                  | some name =>
                      match state.lookupBinder? name with
                      | none => do
                          let candidates ← functionsNamed context name
                          match candidates with
                          | [] =>
                              match builtinNamed? context name with
                              | some function =>
                                  recordBuiltinFunctionCall expression callee name
                                    function arguments id expected state
                              | none =>
                                  -- The one method of the name among the module's own traits,
                                  -- after its locals, functions, builtins and the functions of
                                  -- std it imports by that name, and before the compiler forms
                                  -- Lean gives std's `toArray` and `lidx`.
                                  match ownTraitMethodNamed? context name with
                                  | some (signature, method) =>
                                      recordTraitMethodCall context expression id signature method
                                        arguments expected state
                                  | none =>
                                      if compilerFallback context && toArrayCall name then
                                        let copied ← sliceCopyArgument arguments state
                                        recordExpressionWithExpected context expression id
                                          (Ty.array copied.2) (.toArray copied.2 copied.1.id) []
                                          expected state
                                      else if compilerFallback context && lidxCall name then
                                        let reference ← elementRefArguments arguments state
                                        recordExpressionWithExpected context expression id
                                          (Ty.memref reference.2.2)
                                          (.elementRef reference.1.id reference.2.1.id) [] expected
                                          state
                                      else
                                        throw (.noMatchingOverload name [])
                          | candidates =>
                              let attempt ← selectFunctionCandidateFrom context name
                                candidates arguments integerLiterals id expected state
                              pure <| recordSelectedCall expression callee name arguments
                                attempt
                      | some _ =>
                          let (calleeResult, state) ←
                            inferExprFuel fuel context callee none state
                          let result ← applyFunctionType context id calleeResult.type
                            arguments expected state
                          pure <| recordIndirectCall expression calleeResult
                            arguments result
                  | none =>
                      match receiver with
                      | some (_, signature, method) =>
                          recordTraitMethodCall context expression id signature method
                            arguments expected state
                      | none =>
                          match fieldCallWithoutMethod? context callee arguments with
                          | some error => .error error
                          | none => do
                            let (calleeResult, state) ←
                              inferExprFuel fuel context callee none state
                            if lengthMethodCall callee arguments then
                              recordExpressionWithExpected context expression id
                                calleeResult.type (.group calleeResult.id) [] expected state
                            else
                              let result ← applyFunctionType context id calleeResult.type
                                arguments expected state
                              pure <| recordIndirectCall expression calleeResult arguments result
      | .dotConstructor _ name arguments =>
          -- `.true` and `.false` at `bool` are the booleans. The choice is an application, not a
          -- branch, so this arm stays one case of `inferExprFuel.mutual_induct`.
          leadingDotChoice (leadingDotBoolean? state expected name.value arguments)
            (do
              let (dataType, constructor, typeArguments) ←
                contextualConstructorCandidate context state expected name.value
              let instantiation := instantiateDataConstructor dataType constructor
                typeArguments
              inferConstructorApplicationFuel fuel context expression id instantiation
                (arguments.map (·.elements) |>.getD []) expected state)
            fun value =>
              recordExpressionWithExpected context expression id .bool
                (.reference name.value (.builtinBoolean value)) [] expected state
      | .proxy _ sourceType => do
          let inner ← resolveSourceType context sourceType
          let witness ← resolveProxyWitness context inner (expected.map state.resolve)
          recordExpressionWithExpected context expression id (witness.type inner)
            (witness.form inner) [] expected state
      | .index base _ index => do
          let (base, state) ← inferExprFuel fuel context base none state
          match (state.resolve base.type).viewElement? with
          | none =>
              let (keyType, state) := state.fresh
              let (valueType, state) := state.fresh
              let state ← unify state base.type (.mapping keyType valueType)
              let (index, state) ← inferExprFuel fuel context index
                (some (state.resolve keyType)) state
              recordExpressionWithExpected context expression id
                (state.resolve valueType) (.index base.id index.id) [] expected state
          -- A read of a memory array or of a slice infers its index on its own, which
          -- finalization checks (`validateArrayIndex`), and has the element type.
          | some element =>
              let (index, state) ← inferExprFuel fuel context index none state
              recordExpressionWithExpected context expression id element
                (.arrayIndex base.id index.id) [] expected state
      | .field base _ name => do
          let candidates ← constructorCalleeCandidates context state expression
          match candidates with
          | [(dataType, constructor)] =>
              let (instantiation, state) :=
                freshDataConstructorInstantiation dataType constructor state
              inferConstructorApplicationFuel fuel context expression id
                instantiation [] expected state
          | [] =>
              match ← missingExplicitConstructor? context state expression with
              | some (qualifiers, missing) =>
                  throw (.unknownConstructor qualifiers missing)
              | none =>
                  match qualifiedValueReference? context state expression with
                  | some (reference, .builtin function) =>
                      recordExpressionWithExpected context expression id function.type
                        (.reference reference (.builtinFunction function)) [] expected state
                  -- A function named qualified is the reference its unqualified name gives.
                  | some (reference, .declaration signature) =>
                      let instantiated := signature.scheme.instantiate state.inference.next
                      let inference := { state.inference with next := instantiated.next }
                      let (requirements, state) :=
                        ({ state with inference }).addRequirementsWithIds
                          instantiated.predicates
                      recordExpressionWithExpected context expression id instantiated.body
                        (.reference reference (.declaration
                          (DeclarationInstantiation.ofInstantiated signature instantiated)))
                        requirements expected state
                  -- A read of a value: a struct's field, which comes first, so that a
                  -- struct's own `length` wins, or else a memory array's length.
                  | none =>
                      if fieldReadsBase name base state then do
                        let (value, state) ← inferExprFuel fuel context base none state
                        match structFieldOf? context (state.resolve value.type) name.value with
                        | some (index, member) =>
                            recordExpressionWithExpected context expression id member
                              (.member value.id name.value index) [] expected state
                        | none =>
                            if name.value == "length" then do
                              collectionLength context expression id value expected state
                            else .error (.unsupportedExpression "field")
                      else .error (.unsupportedExpression "field")
          | _ => throw (.ambiguousConstructor [] name.value
              (candidates.map fun candidate => candidate.2.id))
      -- A literal infers its elements with no expected type, as a tuple does, and
      -- unifies their types with one fresh element type, as upstream's
      -- `infer_array_expr` does. Finalization checks that type (`validateArrayLiteral`).
      | .array elements => do
          let (values, state) ← inferExprsFuel fuel context elements.elements state
          let (element, state) := state.fresh
          let state ← unify state (Ty.productMany (values.map (·.type)))
            (Ty.productMany (List.replicate values.length element))
          recordExpressionWithExpected context expression id (Ty.array element)
            (.arrayLiteral element (values.map (·.id))) [] expected state
      | .newArray keyword sourceType length => do
          let element ← newArrayTarget context (← resolveSourceType context sourceType)
          let (length, state) ← inferExprFuel fuel context length
            (newArrayLength context) state
          newArrayRecord context expression keyword id element length expected state
      -- A slice infers its base, then its present bounds, with no expected type, as
      -- a tuple's elements, takes its base only when the base's type is a memory array
      -- or a slice there, as a read decides on its base, and unifies the bounds' types
      -- with `uint256`s, as a literal's elements' with its element type.
      | .slice base _ start _ stop => do
          let (values, state) ← inferExprsFuel fuel context
            (base :: (start.toList ++ stop.toList)) state
          let some baseResult := values.head? | throw (.unsupportedExpression "slice")
          unless (state.resolve baseResult.type).arraySliceBaseAllowed do
            throw (.unsupportedExpression "slice")
          let state ← unify state (Ty.productMany (values.tail.map (·.type)))
            (Ty.productMany (List.replicate values.tail.length (.fixed .uint256)))
          recordExpressionWithExpected context expression id
            (Ty.arraySlice (state.resolve baseResult.type))
            (.arraySlice baseResult.id (sliceBoundIds start stop values.tail).1
              (sliceBoundIds start stop values.tail).2) [] expected state
      -- A name. This arm comes after the others so that the call graph's order, and with it the
      -- order of the motives of `inferExprFuel.mutual_induct`, stays as it was: its constructor
      -- branch is the body's first call of `inferConstructorApplicationFuel` otherwise.
      | .identifier name =>
          match state.lookupBinder? name.value with
          | some binder =>
              let localSchemeInstantiationStart := state.inference.next
              let instantiated :=
                binder.scheme.instantiateWithSubstitution
                  localSchemeInstantiationStart
              let inference := {
                state.inference with next := instantiated.next
              }
              let state := { state with inference }
              let type := state.resolve instantiated.body
              let predicates := binder.schemeRequirements.map fun requirement =>
                applyPredicate state
                  (TypedTraitResolution.applySubstitution
                    instantiated.substitution requirement.predicate)
              let (requirements, state) :=
                state.addRequirementsWithIds predicates
              recordExpressionWithExpected context expression id type
                (.reference name.value (.local binder.id)) requirements expected
                state (localSchemeInstantiationStart :=
                  some localSchemeInstantiationStart)
          | none =>
              if name.value == "true" || name.value == "false" then
                recordExpressionWithExpected context expression id .bool
                  (.reference name.value
                    (.builtinBoolean (name.value == "true"))) [] expected state
              else do
                match ← functionsNamed context name.value with
                | [] =>
                    match builtinNamed? context name.value with
                    | some function =>
                        recordExpressionWithExpected context expression id
                          function.type
                          (.reference name.value (.builtinFunction function))
                          [] expected state
                    | none => do
                        -- A constructor that shares its type's name, visible unqualified and
                        -- written bare, is that constructor applied to no payload, as upstream
                        -- reads a bare `thing` for `thing.thing`.
                        let candidates ← constructorCalleeCandidates context state expression
                        match candidates with
                        | [(dataType, constructor)] =>
                            let (instantiation, state) :=
                              freshDataConstructorInstantiation dataType constructor state
                            inferConstructorApplicationFuel fuel context expression id
                              instantiation [] expected state
                        | _ :: _ :: _ =>
                            throw (.ambiguousConstructor [] name.value
                              (candidates.map fun candidate => candidate.2.id))
                        | [] => .error (.unknownVariable name.value)
                | [signature] =>
                    let instantiated :=
                      signature.scheme.instantiate state.inference.next
                    let inference := {
                      state.inference with next := instantiated.next
                    }
                    let (requirements, state) :=
                      ({ state with inference }).addRequirementsWithIds
                        instantiated.predicates
                    recordExpressionWithExpected context expression id
                      instantiated.body
                      (.reference name.value (.declaration
                        (DeclarationInstantiation.ofInstantiated
                          signature instantiated)))
                      requirements expected state
                | candidates =>
                    .error (.ambiguousOverload name.value (candidates.map (·.id)))
      -- The parser's recovery nodes.
      | _ => .error (.unsupportedExpression "parser recovery")

  def inferExprsFuel [profile : StatementInferenceProfile] (fuel : Nat) (context : Context) :
      List Syntax.Expr → State →
        Except Error (List InferredExpression × State)
    | expressions, state =>
      match fuel with
      | 0 => .error .nestingLimit
      | fuel + 1 =>
        match expressions with
        | [] => .ok ([], state)
        | expression :: rest => do
            let (expression, state) ←
              inferExprFuel fuel context expression none state
            let (expressions, state) ←
              inferExprsFuel fuel context rest state
            pure (expression :: expressions, state)

  def inferConstructorArgumentsFuel [profile : StatementInferenceProfile] (fuel : Nat) (context : Context) :
      List Syntax.Expr → List Ty → State →
        Except Error (List InferredExpression × State)
    | [], [], state => pure ([], state)
    | source :: sources, expected :: expectedTypes, state => do
        let (expression, state) ← inferExprFuel fuel context source
          (some (state.resolve expected)) state
        let (expressions, state) ← inferConstructorArgumentsFuel fuel context
          sources expectedTypes state
        pure (expression :: expressions, state)
    | _, _, _ => throw .nestingLimit

  def inferConstructorApplicationFuel [profile : StatementInferenceProfile] (fuel : Nat) (context : Context)
      (source : Syntax.Expr) (id : ExpressionId)
      (instantiation : DataConstructorInstantiation)
      (arguments : List Syntax.Expr) (expected : Option Ty) (state : State) :
      Except Error (InferredExpression × State) := do
    unless arguments.length = instantiation.payloadTypes.length do
      throw (.constructorArityMismatch instantiation.constructor
        instantiation.payloadTypes.length arguments.length)
    let state ← match expected with
      | none => pure state
      | some expected => unify state instantiation.resultType expected
    let (arguments, state) ← inferConstructorArgumentsFuel fuel context
      arguments instantiation.payloadTypes state
    recordExpressionWithExpected context source id
      (state.resolve instantiation.resultType)
      (.constructor instantiation (arguments.map (·.id))) [] expected state

  /-- Resolve the deliberately narrow assignable-place grammar.  A place is
  rooted at a monomorphic local and may traverse mapping indexes, memory array
  elements and struct fields; every index expression is inferred exactly once
  and retained by occurrence identity. -/
  def inferPlaceFuel [profile : StatementInferenceProfile] (fuel : Nat) (context : Context)
      (target : Syntax.Expr) (state : State) :
      Except Error (PlaceResolution × State) :=
    match fuel with
    | 0 => throw .nestingLimit
    | fuel + 1 =>
        match target.value with
        | .identifier name =>
            match state.lookupBinder? name.value with
            | some binder =>
                if binder.scheme.quantified.isEmpty then
                  pure ({
                    root := binder.id
                    projections := []
                    type := state.resolve binder.scheme.body
                  }, state)
                else
                  throw (.invalidAssignmentTarget target.span)
            | none => throw (.invalidAssignmentTarget target.span)
        | .group inner => inferPlaceFuel fuel context inner state
        -- An element of a memory array infers its index on its own, as a read does;
        -- otherwise the base is a mapping (`placeIndexEquation`).
        | .index base _ key => do
            let (base, state) ← inferPlaceFuel fuel context base state
            let (keyType, state) := state.fresh
            let (valueType, valueState) := state.fresh
            let state ← unify valueState
              (placeIndexEquation valueState base.type keyType valueType).1
              (placeIndexEquation valueState base.type keyType valueType).2
            let (key, state) ← inferExprFuel fuel context key
              (placeIndexExpected valueState state base.type keyType) state
            pure ({
              base with
              projections := base.projections ++ [placeIndexProjection valueState base.type key.id]
              type := state.resolve valueType
            }, state)
        -- A struct's field, `e.f`, on a base place, at the field's type as a read finds it. The
        -- choice of the base (`fieldPlaceParts`) keeps this the arm's one case of
        -- `inferExprFuel.mutual_induct`; any other target is no place.
        | _ => do
            let (base, name) ← fieldPlaceParts target
            let (base, state) ← inferPlaceFuel fuel context base state
            let (index, member) ← fieldPlaceStep context base name state
            pure ({
              base with
              projections := base.projections ++ [.member name.value index]
              type := member
            }, state)

  def inferAssignedValueFuel [profile : StatementInferenceProfile] (fuel : Nat) (context : Context)
      (target : Syntax.Expr) (operator : Syntax.ValueAssignOp)
      (value : Syntax.Expr) (state : State) :
      Except Error (AssignmentResolution × InferredExpression × State) := do
    let (target, state) ← inferPlaceFuel fuel context target state
    let state ← match operator with
      | .equal => pure state
      | _ => unify state target.type (compoundOperandType operator (state.resolve target.type))
    -- A shift's amount is typed on its own, as upstream's `x = x << n` types it.
    let (value, state) ← inferExprFuel fuel context value
      (match operator with
        | .equal => some (state.resolve target.type)
        | .shiftLeft | .shiftRight => none
        | .add | .subtract | .multiply | .divide | .modulo | .bitAnd | .bitXor | .bitOr
        | .uncheckedAdd | .uncheckedSubtract | .uncheckedMultiply | .uncheckedDivide
        | .uncheckedModulo => some (compoundOperandType operator (state.resolve target.type))) state
    pure ({ target := { target with type := state.resolve target.type } }, value,
      state)

  def inferForItemFuel [profile : StatementInferenceProfile] (fuel : Nat) (context : Context)
      (item : Syntax.ForItem) (state : State) :
      Except Error (ForItemForm × State) :=
    match fuel with
    | 0 => throw .nestingLimit
    | fuel + 1 =>
        match item.value with
        | .letDecl name sourceType initializer => do
            let requirementStart := state.nextRequirement
            let (valueType, initializerId, state) ←
              match sourceType, initializer with
              | none, none => bareLocal name.value state
              | some sourceType, none =>
                  pure (annotatedLocal context (← resolveSourceType context sourceType) name.span state)
              | none, some initializer => do
                  let (initializer, state) ←
                    inferExprFuel fuel context initializer none state
                  pure (initializer.type, some initializer.id, state)
              | some sourceType, some initializer => do
                  let type ← resolveSourceType context sourceType
                  let (initializer, state) ← inferExprFuel fuel context
                    initializer (some type) state
                  pure (initializer.type, some initializer.id, state)
            let locals :=
              state.binderEnvironment.apply state.inference.substitution
            let valueType := state.resolve valueType
            let generalized :=
              generalizeBinding initializer state locals requirementStart valueType name.value
            let (binder, state) := ({ state with locals }).allocateBinder
              name.value generalized.scheme (some name.span)
              (schemeRequirements := generalized.requirements)
            pure (.letDecl binder initializerId, state)
        | .expression expression => do
            let (expression, state) ←
              inferExprFuel fuel context expression none state
            pure (.expression expression.id, state)
        | .assignValue target operator value => do
            let (assignment, value, state) ← inferAssignedValueFuel fuel context
              target operator.value value state
            pure (.assignValue assignment operator.value value.id, state)
        | .assignBitNot target _ => do
            let (target, state) ← inferPlaceFuel fuel context target state
            let state ← unify state target.type (bitNotTargetType (state.resolve target.type))
            pure (.assignBitNot {
              target := { target with type := state.resolve target.type }
            }, state)

  def inferForItemsFuel [profile : StatementInferenceProfile] (fuel : Nat) (context : Context) :
      List Syntax.ForItem → State → Except Error InferredForItems
    | [], state => pure { items := [], state }
    | item :: items, state => do
        let (item, state) ← inferForItemFuel fuel context item state
        let tail ← inferForItemsFuel fuel context items state
        pure { items := item :: tail.items, state := tail.state }

  def inferMatchCasesFuel [profile : StatementInferenceProfile] (fuel : Nat) (context : Context)
      (scrutineeType expectedReturn : Ty) (outerScope : LexicalScope) :
      List Syntax.MatchCase → State → Except Error MatchCasesResult
    | cases, state =>
      match fuel with
      | 0 => .error .nestingLimit
      | fuel + 1 =>
        match cases with
        | [] => .ok {
            cases := []
            hasWildcard := false
            allReturn := true
            state
          }
        | arm :: rest => do
            let (pattern, state) ← inferMatchPatternFuel fuel context
              arm.value.pattern scrutineeType state
            let body ← inferStatementsFuel fuel context arm.value.body.value
              expectedReturn state
            let state := body.state.restoreLexicalScope outerScope
            let tail ← inferMatchCasesFuel fuel context scrutineeType
              expectedReturn outerScope rest state
            pure {
              cases := {
                span := arm.span
                pattern
                body := body.statements
              } :: tail.cases
              hasWildcard := typedPatternIsCatchall pattern ||
                tail.hasWildcard
              allReturn := body.sawReturn && tail.allReturn
              state := tail.state
            }

  def inferStatementFuel [profile : StatementInferenceProfile] (fuel : Nat) (context : Context)
      (statement : Syntax.Statement) (expectedReturn : Ty) (state : State) :
      Except Error StatementResult :=
    match fuel with
    | 0 => .error .nestingLimit
    | fuel + 1 =>
      let (id, state) := state.allocateStatementId
      match statement.value with
      | .letDecl name sourceType initializer => do
          let requirementStart := state.nextRequirement
          let (valueType, initializerId, state) ←
            match sourceType, initializer with
            | none, none => bareLocal name.value state
            | some sourceType, none =>
                pure (annotatedLocal context (← resolveSourceType context sourceType) name.span state)
            | none, some initializer => do
                let (initializer, state) ←
                  inferExprFuel fuel context initializer none state
                pure (initializer.type, some initializer.id, state)
            | some sourceType, some initializer => do
                let type ← resolveSourceType context sourceType
                let (initializer, state) ← inferExprFuel fuel context initializer
                  (some type) state
                pure (initializer.type, some initializer.id, state)
          let locals :=
            state.binderEnvironment.apply state.inference.substitution
          let valueType := state.resolve valueType
          let generalized :=
            generalizeBinding initializer state locals requirementStart valueType name.value
          let (binder, state) := ({ state with locals }).allocateBinder
            name.value generalized.scheme (some name.span)
            (schemeRequirements := generalized.requirements)
          let state := state.recordNode (.statement {
            id
            span := statement.span
            type := .unit
            form := .letDecl binder initializerId
          })
          pure {
            id
            type := .unit
            hasValue := false
            sawReturn := false
            state
          }
      | .returnStmt value => do
          let (valueId, state) ← match value with
            | none => pure (none, ← unify state .unit expectedReturn)
            | some value => do
                let (value, state) ← inferExprFuel fuel context value
                  (some expectedReturn) state
                pure (some value.id, state)
          let type := state.resolve expectedReturn
          let state := state.recordNode (.statement {
            id
            span := statement.span
            type
            form := .returnStmt valueId
          })
          pure {
            id
            type
            hasValue := true
            sawReturn := true
            state
          }
      | .expression expression trailingSemicolon => do
          let (expression, state) ←
            inferExprFuel fuel context expression none state
          let type := if trailingSemicolon then .unit else expression.type
          let state := state.recordNode (.statement {
            id
            span := statement.span
            type
            form := .expression expression.id trailingSemicolon
          })
          pure {
            id
            type
            hasValue := !trailingSemicolon
            sawReturn := false
            state
          }
      | .ifThen condition thenBody elseBody => do
          let (condition, state) ← inferExprFuel fuel context condition
            (some .bool) state
          let outerScope := state.lexicalScope
          let thenResult ← inferStatementsFuel fuel context thenBody.value
            expectedReturn state
          let afterThen := thenResult.state.restoreLexicalScope outerScope
          match elseBody with
          | none =>
              let type := Ty.unit
              let state := afterThen.recordNode (.statement {
                id
                span := statement.span
                type
                form := .ifThen condition.id thenResult.statements none
              })
              pure {
                id
                type
                hasValue := false
                sawReturn := false
                state
              }
          | some elseBody => do
              let elseResult ← inferStatementsFuel fuel context elseBody.value
                expectedReturn afterThen
              let type := if thenResult.sawReturn && elseResult.sawReturn then
                  elseResult.state.resolve expectedReturn
                else
                  .unit
              let hasValue := thenResult.sawReturn && elseResult.sawReturn
              let state := elseResult.state.restoreLexicalScope outerScope
                |>.recordNode (.statement {
                  id
                  span := statement.span
                  type
                  form := .ifThen condition.id thenResult.statements
                    (some elseResult.statements)
                })
              pure {
                id
                type
                hasValue
                sawReturn := hasValue
                state
              }
      | .block body => do
          let outerScope := state.lexicalScope
          let result ← inferStatementsFuel fuel context body expectedReturn state
          let state := result.state.restoreLexicalScope outerScope
            |>.recordNode (.statement {
              id
              span := statement.span
              type := result.type
              form := .block result.statements
            })
          pure {
            id
            type := result.type
            hasValue := result.sawReturn
            sawReturn := result.sawReturn
            state
          }
      | .assignValue target operator value => do
          let (assignment, value, state) ← inferAssignedValueFuel fuel context
            target operator.value value state
          let state := state.recordNode (.statement {
            id
            span := statement.span
            type := .unit
            form := .assignValue assignment operator.value value.id
          })
          pure {
            id
            type := .unit
            hasValue := false
            sawReturn := false
            state
          }
      | .assignBitNot target _ => do
          let (target, state) ← inferPlaceFuel fuel context target state
          let state ← unify state target.type (bitNotTargetType (state.resolve target.type))
          let state := state.recordNode (.statement {
            id
            span := statement.span
            type := .unit
            form := .assignBitNot {
              target := { target with type := state.resolve target.type }
            }
          })
          pure {
            id
            type := .unit
            hasValue := false
            sawReturn := false
            state
          }
      | .matchWith scrutinees arms => do
          let sources := scrutinees.elements.toList
          let (scrutinee, state) ← match sources with
            | [source] => inferExprFuel fuel context source none state
            | sources => do
                let (elements, state) ← inferExprsFuel fuel context sources state
                let (tupleId, state) := state.allocateExpressionId
                let type := Ty.productMany (elements.map (·.type))
                let state := state.recordNode (.expression {
                  id := tupleId
                  span := statement.span
                  type
                  form := .tuple (elements.map (·.id))
                })
                pure ({ id := tupleId, type }, state)
          let (hiddenScrutinee, state) := state.allocateHiddenLocal
          let outerScope := state.lexicalScope
          let checked ← inferMatchCasesFuel fuel context scrutinee.type
            expectedReturn outerScope arms.value.cases state
          let (defaultBody, state) ← match arms.value.defaultBody with
            | none => pure (none, checked.state)
            | some body => do
                let inferred ← inferStatementsFuel fuel context body.value
                  expectedReturn checked.state
                pure (some (inferred.statements, inferred.sawReturn),
                  inferred.state.restoreLexicalScope outerScope)
          let exhaustive := checked.hasWildcard || defaultBody.isSome ||
            (exhaustsNominalConstructors context state scrutinee.type checked.cases ||
              coversMatchCases context state scrutinee.type checked.cases)
          if !exhaustive then
            throw (.nonExhaustiveMatch statement.span)
          else
            let requirements := checked.cases.flatMap fun arm =>
              arm.pattern.requirements
            let defaultStatements := defaultBody.map (·.1)
            let defaultReturns := defaultBody.map (·.2) |>.getD true
            let sawReturn := checked.allReturn && defaultReturns
            let type := if sawReturn then state.resolve expectedReturn else .unit
            let state := state.recordNode (.statement {
              id
              span := statement.span
              type
              form := .matchWith {
                scrutinee := scrutinee.id
                hiddenScrutinee
                cases := checked.cases
                defaultBody := defaultStatements
                requirements
                parts := matchScrutineeParts statement scrutinee.id state.nodes
              }
            })
            pure {
              id
              type
              hasValue := sawReturn
              sawReturn
              state
            }
      | .forLoop _ initializer condition post body => do
          let outerScope := state.lexicalScope
          let initializer ← inferForItemsFuel fuel context initializer state
          let loopScope := initializer.state.lexicalScope
          let (condition, state) ← inferExprFuel fuel context condition
            (some .bool) initializer.state
          let loopContext := {
            context with loopDepth := context.loopDepth + 1
          }
          let bodyResult ← inferStatementsFuel fuel loopContext body.value
            expectedReturn state
          let afterBody := bodyResult.state.restoreLexicalScope loopScope
          let postResult ← inferForItemsFuel fuel loopContext post afterBody
          let state := postResult.state.restoreLexicalScope outerScope
            |>.recordNode (.statement {
              id
              span := statement.span
              type := .unit
              form := .forLoop initializer.items condition.id postResult.items
                bodyResult.statements
            })
          pure {
            id
            type := .unit
            hasValue := false
            sawReturn := false
            state
          }
      | .whileLoop condition body => do
          let (condition, state) ← inferExprFuel fuel context condition
            (some .bool) state
          let outerScope := state.lexicalScope
          let loopContext := {
            context with loopDepth := context.loopDepth + 1
          }
          let bodyResult ← inferStatementsFuel fuel loopContext body.value
            expectedReturn state
          let state := bodyResult.state.restoreLexicalScope outerScope
            |>.recordNode (.statement {
              id
              span := statement.span
              type := .unit
              form := .whileLoop condition.id bodyResult.statements
            })
          pure {
            id
            type := .unit
            hasValue := false
            sawReturn := false
            state
          }
      | .assembly ss => inferAssembly fuel id statement.span ss state
      | .breakStmt =>
          if context.loopDepth = 0 then
            throw (.controlOutsideLoop "break")
          else
            let state := state.recordNode (.statement {
              id
              span := statement.span
              type := .unit
              form := .breakStmt
            })
            pure {
              id
              type := .unit
              hasValue := false
              sawReturn := false
              state
            }
      | .continueStmt =>
          if context.loopDepth = 0 then
            throw (.controlOutsideLoop "continue")
          else
            let state := state.recordNode (.statement {
              id
              span := statement.span
              type := .unit
              form := .continueStmt
            })
            pure {
              id
              type := .unit
              hasValue := false
              sawReturn := false
              state
            }
      | .error => .error (.unsupportedStatement "parser recovery")

  def inferStatementsFuel [profile : StatementInferenceProfile] (fuel : Nat) (context : Context) :
      List Syntax.Statement → Ty → State → Except Error BlockResult
    | statements, expectedReturn, state =>
      match fuel with
      | 0 => .error .nestingLimit
      | fuel + 1 =>
        match statements with
        | [] => .ok {
            statements := []
            type := .unit
            sawReturn := false
            state
          }
        | statement :: rest => do
            let head ← inferStatementFuel fuel context statement
              expectedReturn state
            match rest with
            | [] => pure {
                statements := [head.id]
                type := if head.sawReturn || head.hasValue then head.type
                  else .unit
                sawReturn := head.sawReturn
                state := head.state
              }
            | _ => do
                let tail ← inferStatementsFuel fuel context rest
                  expectedReturn head.state
                pure {
                  statements := head.id :: tail.statements
                  type := if tail.sawReturn then tail.type
                    else if head.sawReturn then head.type
                    else tail.type
                  sawReturn := head.sawReturn || tail.sawReturn
                  state := tail.state
                }

end

/-- How a field read that names no constructor and no qualified value records itself, after its
base: as the struct field `structFieldOf?` finds on the base's resolved type, or, with none, as
the length of a memory array or slice. -/
inductive FieldReadRecord (context : Context) (state : State) (base : InferredExpression)
    (name : String) : Ty → ExpressionForm → Prop where
  | member {index : Nat} {member : Ty}
      (found : structFieldOf? context (state.resolve base.type) name = some (index, member)) :
      FieldReadRecord context state base name member (.member base.id name index)
  | length {element : Ty}
      (noField : structFieldOf? context (state.resolve base.type) name = none)
      (lengthName : name = "length")
      (array : (state.resolve base.type).viewElement? = some element) :
      FieldReadRecord context state base name (.fixed .uint256) (.arrayLength base.id)

/-- A field place's parts are those of the target's `e.f`. -/
theorem fieldPlaceParts_ok {target base : Syntax.Expr} {name : Syntax.Identifier}
    (parts : fieldPlaceParts target = .ok (base, name)) :
    ∃ dot, target.value = .field base dot name := by
  unfold fieldPlaceParts at parts
  split at parts
  · next fieldBase dot fieldName targetEq =>
      cases parts
      exact ⟨dot, targetEq⟩
  · cases parts

/-- A successful place that is no local, group or index is a field place, the one form the
place inference's last arm takes. -/
theorem inferPlaceFuel_success_field_target {fuel : Nat} {context : Context}
    {target : Syntax.Expr} {initial : State} {result : PlaceResolution × State}
    (notIdentifier : ∀ name, ¬target.value = .identifier name)
    (notGroup : ∀ inner, ¬target.value = .group inner)
    (notIndex : ∀ base brackets key, ¬target.value = .index base brackets key)
    (success : inferPlaceFuel (fuel + 1) context target initial = .ok result) :
    ∃ base dot name, target.value = .field base dot name := by
  unfold inferPlaceFuel at success
  split at success
  · next name targetEq => exact absurd targetEq (notIdentifier name)
  · next inner targetEq => exact absurd targetEq (notGroup inner)
  · next base brackets key targetEq => exact absurd targetEq (notIndex base brackets key)
  · cases parts : fieldPlaceParts target with
    | error error => simp [parts, bind, Except.bind] at success
    | ok pair =>
        obtain ⟨dot, targetEq⟩ := fieldPlaceParts_ok parts
        exact ⟨pair.1, dot, pair.2, targetEq⟩

/-- Invert a successful field place, `e.f`: the base place at the same state, and the field
`structFieldOf?` finds on the base's resolved type appended at its type. -/
theorem inferPlaceFuel_success_field_facts {fuel : Nat} {context : Context}
    {target base : Syntax.Expr} {dot : Syntax.SourceSpan} {name : Syntax.Identifier}
    {initial final : State} {place : PlaceResolution}
    (targetEq : target.value = .field base dot name)
    (success : inferPlaceFuel (fuel + 1) context target initial = .ok (place, final)) :
    ∃ basePlace index member,
      inferPlaceFuel fuel context base initial = .ok (basePlace, final) ∧
        structFieldOf? context (final.resolve basePlace.type) name.value = some (index, member) ∧
        place = { basePlace with
          projections := basePlace.projections ++ [.member name.value index]
          type := member } := by
  unfold inferPlaceFuel at success
  simp only [targetEq, fieldPlaceParts, bind, Except.bind] at success
  cases baseResult : inferPlaceFuel fuel context base initial with
  | error error => simp [baseResult] at success
  | ok pair =>
      rcases pair with ⟨basePlace, baseState⟩
      simp only [baseResult] at success
      cases found : structFieldOf? context (baseState.resolve basePlace.type) name.value with
      | none => simp [fieldPlaceStep, found] at success
      | some selected =>
          rcases selected with ⟨index, member⟩
          simp only [fieldPlaceStep, found, pure, Pure.pure, Except.pure] at success
          injection success with resultEq
          injection resultEq with placeEq finalEq
          subst finalEq
          exact ⟨basePlace, index, member, rfl, found, placeEq.symm⟩

/-- Invert a successful field read, a field that names no constructor and no qualified value
(`qualifiedValueReference?`): the base, inferred with no expected type, and the read's record, a
struct's field or an array's length (`FieldReadRecord`). -/
theorem inferExprFuel_success_fieldRead_facts
    {fuel : Nat} {context : Context} {expression base : Syntax.Expr}
    {dot : Syntax.SourceSpan} {name : Syntax.Identifier}
    {expected : Option Ty} {initial allocated : State}
    {id : ExpressionId} {result : InferredExpression × State}
    (expressionEq : expression.value = .field base dot name)
    (allocationEq : initial.allocateExpressionId = (id, allocated))
    (nonconstructor : constructorCalleeCandidates context allocated expression = .ok [])
    (notBuiltin : qualifiedValueReference? context allocated expression = none)
    (success : inferExprFuel (fuel + 1) context expression expected initial =
      .ok result) :
    ∃ baseResult baseState type form,
      inferExprFuel fuel context base none allocated = .ok (baseResult, baseState) ∧
        FieldReadRecord context baseState baseResult name.value type form ∧
        recordExpressionWithExpected context expression id type form [] expected baseState =
          .ok result := by
  unfold inferExprFuel at success
  simp only [allocationEq, expressionEq, nonconstructor, bind, Except.bind] at success
  cases missing : missingExplicitConstructor? context allocated expression with
  | error error => simp [missing] at success
  | ok missingResult =>
      cases missingResult with
      | some pair =>
          rcases pair with ⟨qualifiers, missingName⟩
          simp [missing] at success
      | none =>
          simp only [missing, notBuiltin] at success
          by_cases reads : fieldReadsBase name base allocated = true
          · simp only [reads, ↓reduceIte] at success
            cases baseRun : inferExprFuel fuel context base none allocated with
            | error error => simp [baseRun] at success
            | ok basePair =>
                rcases basePair with ⟨baseResult, baseState⟩
                simp only [baseRun] at success
                cases field : structFieldOf? context (baseState.resolve baseResult.type)
                    name.value with
                | some found =>
                    rcases found with ⟨index, member⟩
                    simp only [field] at success
                    exact ⟨baseResult, baseState, member, _, rfl, .member field, success⟩
                | none =>
                    simp only [field] at success
                    by_cases lengthName : (name.value == "length") = true
                    · simp only [lengthName, ↓reduceIte, compiler_collectionLength, bind, Except.bind] at success
                      cases checked : arrayLengthOf baseResult baseState with
                      | error error => simp [checked] at success
                      | ok _ =>
                          simp only [checked] at success
                          obtain ⟨element, resolved⟩ := arrayLengthOf_ok checked
                          exact ⟨baseResult, baseState, _, _, rfl,
                            .length field (by simpa using lengthName) resolved, success⟩
                    · simp [lengthName] at success
          · simp [reads] at success

/-- Invert successful inference of a qualified `std.opcodes` builtin named as a
value, a field that names no constructor: the builtin's reference, recorded at
its type under the name it is written as. -/
theorem inferExprFuel_success_fieldBuiltin_facts
    {fuel : Nat} {context : Context} {expression base : Syntax.Expr}
    {dot : Syntax.SourceSpan} {name : Syntax.Identifier}
    {expected : Option Ty} {initial allocated : State}
    {id : ExpressionId} {result : InferredExpression × State}
    {reference : String} {function : BuiltinFunctionId}
    (expressionEq : expression.value = .field base dot name)
    (allocationEq : initial.allocateExpressionId = (id, allocated))
    (nonconstructor : constructorCalleeCandidates context allocated expression = .ok [])
    (builtin : qualifiedValueReference? context allocated expression =
      some (reference, .builtin function))
    (success : inferExprFuel (fuel + 1) context expression expected initial =
      .ok result) :
    recordExpressionWithExpected context expression id function.type
      (.reference reference (.builtinFunction function)) [] expected allocated =
        .ok result := by
  unfold inferExprFuel at success
  simp only [allocationEq, expressionEq, nonconstructor, bind, Except.bind] at success
  cases missing : missingExplicitConstructor? context allocated expression with
  | error error => simp [missing] at success
  | ok missingResult =>
      cases missingResult with
      | some pair =>
          rcases pair with ⟨qualifiers, missingName⟩
          simp [missing] at success
      | none =>
          simp only [missing, builtin] at success
          exact success

/-- Invert successful inference of a function named qualified as a value, a field
that names no constructor: the reference its unqualified name gives, through
canonical scheme instantiation and predicate allocation, recorded under the name
it is written as. -/
theorem inferExprFuel_success_fieldDeclaration_record
    {fuel : Nat} {context : Context} {expression base : Syntax.Expr}
    {dot : Syntax.SourceSpan} {name : Syntax.Identifier}
    {expected : Option Ty} {initial allocated : State}
    {id : ExpressionId} {result : InferredExpression × State}
    {reference : String} {signature : ProgramFunctionSignature}
    (expressionEq : expression.value = .field base dot name)
    (allocationEq : initial.allocateExpressionId = (id, allocated))
    (nonconstructor : constructorCalleeCandidates context allocated expression = .ok [])
    (declaration : qualifiedValueReference? context allocated expression =
      some (reference, .declaration signature))
    (success : inferExprFuel (fuel + 1) context expression expected initial =
      .ok result) :
    (let instantiated :=
       signature.scheme.instantiate allocated.inference.next
     let inference := {
       allocated.inference with next := instantiated.next
     }
     let (requirements, recorded) :=
       ({ allocated with inference }).addRequirementsWithIds
         instantiated.predicates
     recordExpressionWithExpected context expression id instantiated.body
       (.reference reference (.declaration
         (DeclarationInstantiation.ofInstantiated signature instantiated)))
       requirements expected recorded = .ok result) := by
  unfold inferExprFuel at success
  simp only [allocationEq, expressionEq, nonconstructor, bind, Except.bind] at success
  cases missing : missingExplicitConstructor? context allocated expression with
  | error error => simp [missing] at success
  | ok missingResult =>
      cases missingResult with
      | some pair =>
          rcases pair with ⟨qualifiers, missingName⟩
          simp [missing] at success
      | none =>
          simp only [missing, declaration] at success
          simpa only using success

end Solcore.Frontend.SourceInference.Detail
end

section
-- leanmerge: from Solcore.Frontend.SourceInference.ShiftOperatorInference
/-! The shift branch of binary-operator inference: a shift leaves the state as
it is, adds no requirement, and has its value's type; finalization checks the
value's and the amount's types. -/

set_option autoImplicit false

namespace Solcore.Frontend.SourceInference.Detail

open TypeSystem

theorem inferBinaryOperator_shift_result {context : Context}
    {operator : Syntax.BinaryOp} {left right : Ty} {expected : Option Ty}
    {integerLiterals : List IntegerLiteralOrigin} {state : State}
    {result : OperatorInferenceResult}
    (shift : isShiftOperator operator = true)
    (success : inferBinaryOperator context operator left right expected
      integerLiterals state = .ok result) :
    result.requirements = [] ∧ result.type = state.resolve left ∧ result.state = state := by
  unfold inferBinaryOperator at success
  rw [if_pos shift] at success
  simp only [pure, Except.pure, Except.ok.injEq] at success
  subst success
  exact ⟨rfl, rfl, rfl⟩

/-- A shift preserves every projection of the inference state. -/
theorem inferBinaryOperator_shift_projection {α : Type} {context : Context}
    {operator : Syntax.BinaryOp} {left right : Ty} {expected : Option Ty}
    {integerLiterals : List IntegerLiteralOrigin} {state : State}
    {result : OperatorInferenceResult} (projection : State → α)
    (shift : isShiftOperator operator = true)
    (success : inferBinaryOperator context operator left right expected
      integerLiterals state = .ok result) :
    projection result.state = projection state := by
  rw [(inferBinaryOperator_shift_result shift success).2.2]

end Solcore.Frontend.SourceInference.Detail
end

section
-- leanmerge: from Solcore.Frontend.SourceInference.UncheckedOperatorInference
/-! The unchecked branch of binary-operator inference: the operands' types
unify, an open literal operand then becomes a Word, and the operator's meaning
is selected as for a checked operator whose operands are not open literals. -/

set_option autoImplicit false

namespace Solcore.Frontend.SourceInference.Detail

open TypeSystem

theorem isShiftOperator_of_unchecked {operator : Syntax.BinaryOp}
    (unchecked : isUncheckedOperator operator = true) : isShiftOperator operator = false := by
  cases operator <;> simp_all [isUncheckedOperator, isShiftOperator]

theorem inferBinaryOperator_unchecked_result {context : Context}
    {operator : Syntax.BinaryOp} {left right : Ty} {expected : Option Ty}
    {integerLiterals : List IntegerLiteralOrigin} {state : State}
    {result : OperatorInferenceResult}
    (unchecked : isUncheckedOperator operator = true)
    (success : inferBinaryOperator context operator left right expected
      integerLiterals state = .ok result) :
    ∃ unified prepared, unify state left right = .ok unified ∧
      (prepared = unified ∨ ∃ expectedType, expected = some expectedType ∧
        unify unified (unified.resolve left) expectedType = .ok prepared) ∧
      binaryOperatorTail context operator left
        (binaryDefers operator
          (isOpenIntegerLiteralTarget state integerLiterals left ||
            isOpenIntegerLiteralTarget state integerLiterals right)
          prepared (prepared.resolve left)) prepared = .ok result := by
  unfold inferBinaryOperator at success
  rw [if_neg (by simp [isShiftOperator_of_unchecked unchecked])] at success
  cases unifyResult : unify state left right with
  | error error => simp [unifyResult, bind, Except.bind] at success
  | ok unified =>
      simp only [unifyResult, bind, Except.bind] at success
      cases expected with
      | none =>
          exact ⟨unified, unified, rfl, .inl rfl, by simpa [pure, Except.pure] using success⟩
      | some expectedType =>
          simp only [pure, Except.pure] at success
          split at success
          · exact ⟨unified, unified, rfl, .inl rfl, success⟩
          · cases second : unify unified (unified.resolve left) expectedType with
            | error error => simp [second] at success
            | ok prepared =>
                exact ⟨unified, prepared, rfl, .inr ⟨expectedType, rfl, second⟩, by
                  simpa [second] using success⟩

/-- A projection of the inference state that unification and the operator
tail without open literals preserve is also preserved by an unchecked
operator. -/
theorem inferBinaryOperator_unchecked_projection {α : Type} {context : Context}
    {operator : Syntax.BinaryOp} {left right : Ty} {expected : Option Ty}
    {integerLiterals : List IntegerLiteralOrigin} {state : State}
    {result : OperatorInferenceResult} (projection : State → α)
    (unified : ∀ {before after : State} {first second : Ty},
      unify before first second = .ok after → projection after = projection before)
    (tail : ∀ {defers : Bool} {before : State} {finished : OperatorInferenceResult},
      binaryOperatorTail context operator left defers before = .ok finished →
        projection finished.state = projection before)
    (unchecked : isUncheckedOperator operator = true)
    (success : inferBinaryOperator context operator left right expected
      integerLiterals state = .ok result) :
    projection result.state = projection state := by
  obtain ⟨middle, prepared, unifyResult, prepare, tailResult⟩ :=
    inferBinaryOperator_unchecked_result unchecked success
  rw [tail tailResult]
  rcases prepare with rfl | ⟨_, _, expectedResult⟩
  · exact unified unifyResult
  · rw [unified expectedResult, unified unifyResult]

end Solcore.Frontend.SourceInference.Detail
end
