import Solcore.SourceSemantics.CoreLowering.Internal.Callable.CoercionSourceSelection
import Solcore.SourceSemantics.Internal.Checking.TypingCertificates

/-!
# The builtin `Int`'s selected method

A literal at a program's type calls the `fromInteger` of its type's implementation of the builtin
`Int` (`SourceCompilationPlan.checkedFromIntegerMethod`, over
`ExecutableImplMethods.checkBuiltinIntMethod`). No trait signature declares the builtin, so its
selection has a certificate of its own beside a declared trait's
(`CallableCoercionBodyProvenance.Selection`): the body is checked under the method's own signature
(`functionSignatureOfMethod`), as the program checker checks it (`ImplementationMethodBodyChecked`'s
`builtinInt` branch).
-/

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

namespace Solcore.SourceSemantics.CoreLowering.CallableBuiltinIntSelection
open Frontend SourceInference TypeSystem

private theorem bind_ok {α β ε : Type} {action : Except ε α} {next : α → Except ε β} {value : β}
    (accepted : action >>= next = .ok value) :
    ∃ item, action = .ok item ∧ next item = .ok value := by
  cases action with
  | error error => cases accepted
  | ok item => exact ⟨item, rfl, accepted⟩

private theorem mapError_ok {α ε δ : Type} {action : Except ε α} {f : ε → δ} {value : α}
    (accepted : action.mapError f = .ok value) : action = .ok value := by
  cases action <;> cases accepted <;> rfl

private theorem require_ok {α ε : Type} {condition : Prop} [Decidable condition]
    {action : Except ε α} {error : ε} {value : α}
    (accepted : (if condition then action else .error error) = .ok value) :
    condition ∧ action = .ok value := by
  split at accepted
  · exact ⟨‹condition›, accepted⟩
  · cases accepted

/-- Static selection and recheck receipts of an implementation's `fromInteger`, before the
retained checker result is identified. -/
structure Selection (program : CheckedProgram) (method : ExecutableImplMethods.CheckedMethod) where
  implementation : ProgramImplementationSignature
  declaration : ProgramImplMethodSignature
  generic : CheckedFunction
  supplied : ParameterSubstitution
  implementationMember : implementation ∈ program.signatures.implementations
  methodMember : declaration ∈ implementation.methods
  methodName : declaration.name = "fromInteger"
  traitLookup : program.signatures.trait? declaration.traitMethod.trait = none
  builtinHead : implementation.head.trait = .builtin .int
  methodId : method.id = declaration.id
  methodOwner : declaration.id.implementation = implementation.id
  bodyChecked : checkFunctionBody program.environment program.signatures
    (implementation.functionSignatureOfMethod declaration) 1024 = .ok generic
  specialized : SourceSpecialization.specializeFunction
    (implementation.functionSignatureOfMethod declaration) generic supplied = .ok method.specialized
  checkedEq : method.checked = method.specialized.function
  typeParametersNil : declaration.typeParameters = []

/-- Recover the selectors, the guards and the same-fuel checker invocation from a successful
selection of the builtin `Int`'s method. -/
theorem of_accepted {program : CheckedProgram} {evidence : TypedTraitResolution.Evidence}
    {method : ExecutableImplMethods.CheckedMethod}
    (accepted : ExecutableImplMethods.checkBuiltinIntMethod program evidence = .ok method) :
    Nonempty (Selection program method) := by
  cases evidence with
  | byAssumption goal =>
    simp only [ExecutableImplMethods.checkBuiltinIntMethod] at accepted
    cases accepted
  | byImpl goal implementationId premises =>
    simp only [ExecutableImplMethods.checkBuiltinIntMethod] at accepted
    split at accepted <;> try contradiction
    try simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
      at accepted
    obtain ⟨_, accepted⟩ := require_ok accepted
    obtain ⟨_, accepted⟩ := require_ok accepted
    obtain ⟨implementation, implementationSelected, accepted⟩ := bind_ok accepted
    split at accepted <;> try contradiction
    split at accepted <;> try contradiction
    rename_i headMatch headMatched
    obtain ⟨builtinHead, accepted⟩ := require_ok accepted
    obtain ⟨_, _, accepted⟩ := bind_ok accepted
    obtain ⟨_, _, accepted⟩ := bind_ok accepted
    obtain ⟨_, _, accepted⟩ := bind_ok accepted
    obtain ⟨_, _, accepted⟩ := bind_ok accepted
    obtain ⟨declaration, methodSelected, accepted⟩ := bind_ok accepted
    obtain ⟨methodOwner, accepted⟩ := require_ok accepted
    obtain ⟨_, accepted⟩ := require_ok accepted
    split at accepted <;> try contradiction
    rename_i traitLookup
    obtain ⟨typeParametersEmpty, accepted⟩ := require_ok accepted
    obtain ⟨_, _, accepted⟩ := bind_ok accepted
    obtain ⟨_, _, accepted⟩ := bind_ok accepted
    obtain ⟨generic, genericChecked, accepted⟩ := bind_ok accepted
    obtain ⟨specialized, specializedChecked, accepted⟩ := bind_ok accepted
    obtain ⟨_, accepted⟩ := require_ok accepted
    cases accepted
    have implementationMember : implementation ∈ program.signatures.implementations := by
      change ((match program.signatures.implementations.filter _ with
        | [] => .error _ | [value] => .ok value | values => .error _) :
          Except ExecutableImplMethods.Error ProgramImplementationSignature) = .ok implementation
        at implementationSelected
      split at implementationSelected <;> try contradiction
      cases implementationSelected
      rename_i selected
      have member : implementation ∈ [implementation] := List.mem_cons_self
      rw [← selected] at member
      exact (List.mem_filter.mp member).1
    have methodMember :
        declaration ∈ implementation.methods ∧ declaration.name = "fromInteger" := by
      change ((match implementation.methods.filter _ with
        | [] => .error _ | [value] => .ok value | values => .error _) :
          Except ExecutableImplMethods.Error ProgramImplMethodSignature) = .ok declaration
        at methodSelected
      split at methodSelected <;> try contradiction
      cases methodSelected
      rename_i selected
      have member : declaration ∈ [declaration] := List.mem_cons_self
      rw [← selected] at member
      have filtered := List.mem_filter.mp member
      exact ⟨filtered.1, beq_iff_eq.mp filtered.2⟩
    exact ⟨⟨implementation, declaration, generic, headMatch.parameterSubstitution,
      implementationMember, methodMember.1, methodMember.2, traitLookup, builtinHead, rfl,
      methodOwner, mapError_ok genericChecked, mapError_ok specializedChecked, rfl,
      List.isEmpty_iff.mp typeParametersEmpty⟩⟩

/-- The literal's selection (`checkedFromIntegerMethod`) is the builtin `Int`'s selection from the
literal's evidence. -/
theorem of_fromInteger {program : CheckedProgram}
    {caller : SourceSpecialization.SpecializedFunction}
    {node : ExpressionNode} {available : SourceTypedRuntime.RuntimeEvidenceEnvironment}
    {selection : SourceCompilationPlan.CheckedRuntimeOperatorMethod}
    (accepted : SourceCompilationPlan.checkedFromIntegerMethod program caller node available =
      .ok selection) :
    Nonempty (Selection program selection.method) := by
  simp only [SourceCompilationPlan.checkedFromIntegerMethod] at accepted
  split at accepted <;> try contradiction
  try simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
    at accepted
  split at accepted <;> try contradiction
  try simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
    at accepted
  obtain ⟨_, accepted⟩ := require_ok accepted
  obtain ⟨primary, _, accepted⟩ := bind_ok accepted
  obtain ⟨method, checked, accepted⟩ := bind_ok accepted
  obtain ⟨_, accepted⟩ := require_ok accepted
  obtain ⟨_, accepted⟩ := require_ok accepted
  obtain ⟨_, accepted⟩ := require_ok accepted
  cases accepted
  exact of_accepted (mapError_ok checked)

private theorem retained_of_target {environment : ProgramEnvironment}
    {signatures : ProgramSignatures}
    {fuel : Nat} {targets : List ImplementationMethodCheckTarget}
    {methods : List CheckedImplementationMethod}
    (checked : ImplementationMethodBodiesChecked environment signatures fuel targets methods)
    {target : ImplementationMethodCheckTarget} (member : target ∈ targets) :
    ∃ retained, retained ∈ methods ∧
      ImplementationMethodBodyChecked environment signatures fuel target retained := by
  induction checked with
  | nil => cases member
  | @cons head rest checkedMethod checkedMethods headChecked tailChecked ih =>
    rcases List.mem_cons.mp member with same | tail
    · subst target; exact ⟨checkedMethod, List.mem_cons_self, headChecked⟩
    · obtain ⟨retained, member, provenance⟩ := ih tail
      exact ⟨retained, List.mem_cons_of_mem _ member, provenance⟩

namespace Selection
variable {program : CheckedProgram} {method : ExecutableImplMethods.CheckedMethod}

/-- The same method check identifies the entire retained checker carrier: the program checker
took the builtin `Int`'s branch for this method, as no trait answers it. -/
theorem retained (loadedAccepted : CallableMethodBodyCoherence.Checked program)
    (selected : Selection program method) :
    ∃ retained, retained ∈ program.methods ∧ retained.id = method.id ∧
      selected.generic = retained.checked := by
  have member :
      (⟨selected.implementation, selected.declaration⟩ : ImplementationMethodCheckTarget) ∈
        implementationMethodCheckTargets program.signatures := by
    apply List.mem_flatMap.mpr
    exact ⟨_, selected.implementationMember, List.mem_map.mpr ⟨_, selected.methodMember, rfl⟩⟩
  obtain ⟨checkingFuel, checkedBodies⟩ := loadedAccepted
  obtain ⟨retained, member, provenance⟩ := retained_of_target checkedBodies member
  cases provenance with
  | intro _ traitLookup _ => cases traitLookup.symm.trans selected.traitLookup
  | builtinInt idEq _ _ checked =>
    have same := checkFunctionBody_success_unique_fuel selected.bodyChecked checked
    exact ⟨retained, member, idEq.trans selected.methodId.symm, same⟩

/-- The checked method body uses its implementation declaration as owner. -/
theorem owner (selected : Selection program method) :
    method.specialized.function.typedBody.owner = selected.implementation.id := by
  rw [(CallableCoercionBodyProvenance.specialization_fields selected.specialized).1]
  change selected.generic.typedBody.owner = selected.implementation.id
  exact checkFunctionBody_success_typedBody_owner selected.bodyChecked

/-- An implementation is no function of the catalog. -/
theorem function_ne (selected : Selection program method)
    (catalog : SignatureCatalogWellFormed program.signatures)
    {signature : ProgramFunctionSignature} (member : signature ∈ program.signatures.functions) :
    selected.implementation.id ≠ signature.id := by
  have ids := catalog.declaration_ids
  simp only [signatureDeclarationIds] at ids
  have separated := (List.nodup_append.mp (List.nodup_append.mp ids).1).2.2
  have functionId : signature.id ∈
      program.signatures.functions.map (fun entry => entry.id) ++
        program.signatures.dataTypes.map (fun entry => entry.id) ++
        program.signatures.traits.map (fun entry => entry.id) :=
    List.mem_append_left _
      (List.mem_append_left _ (List.mem_map.mpr ⟨signature, member, rfl⟩))
  have implementationId : selected.implementation.id ∈
      program.signatures.implementations.map (fun entry => entry.id) :=
    List.mem_map.mpr ⟨selected.implementation, selected.implementationMember, rfl⟩
  exact Ne.symm (separated signature.id functionId selected.implementation.id implementationId)

/-- The selected method cannot be the row of a cataloged function's owner. -/
theorem owner_ne_function (selected : Selection program method)
    (catalog : SignatureCatalogWellFormed program.signatures)
    {signature : ProgramFunctionSignature} (member : signature ∈ program.signatures.functions) :
    method.specialized.function.typedBody.owner ≠ signature.id := by
  rw [selected.owner]
  exact selected.function_ne catalog member

end Selection

section Typing
open Solcore.SourceSemantics.Dynamic

/-- A valid builtin `Int` method body has its instance typing certificate at an exact substitution
of its implementation's type parameters, as `TraitMethodInstantiates.certificate_of_valid` gives a
declared trait's method: `MethodDefinition.Valid` takes its `builtinInt` branch, as no trait answers
the method. The steps are those of `FromIntegerMethodSelected.certificate`'s `builtinInt` branch. -/
theorem certificate_of_valid {program : SourceSemantics.Program}
    {implementation : ProgramImplementationSignature} {method : ProgramImplMethodSignature}
    {definition : SourceSemantics.MethodDefinition} {substitution : ParameterSubstitution}
    {bodyInstance : BodyInstance}
    (catalog : SourceSemantics.SignatureCatalogWellFormed program.signatures)
    (valid : SourceSemantics.MethodDefinition.Valid program.signatures definition)
    (implementationMem : implementation ∈ program.signatures.implementations)
    (methodMem : method ∈ implementation.methods)
    (traitLookup : program.signatures.trait? method.traitMethod.trait = none)
    (definitionId : definition.id = method.id)
    (ownerEq : definition.body.owner = implementation.id)
    (substitutionExact : SourceSemantics.ParameterSubstitution.Exact substitution
      implementation.parameters)
    (substitutionRange : SourceSemantics.ParameterSubstitution.RangeWellFormed
      (SourceSemantics.Context.ofSignatures program.signatures) substitution)
    (sourceEq : bodyInstance.source =
      StructuralSubstitution.applyTypedSource substitution definition.body.source)
    (resultEq : bodyInstance.resultType = substitution.apply definition.body.resultType)
    (contextEq : bodyInstance.context =
      SourceSemantics.declarationContext program.signatures definition.body.owner []
        ((implementation.wherePredicates ++ method.wherePredicates).map
          (ProgramPredicate.applyParameters substitution))
        (definition.body.solvedRequirements.map
          (StructuralSubstitution.applySolvedRequirement substitution))) :
    ∃ inputTypes lexicalContext facts,
      TraitMethodInstanceTypingCertificate program method substitution definition bodyInstance
        inputTypes lexicalContext facts := by
  have methodCatalogMem : method ∈ program.signatures.implementations.flatMap
      (fun candidate => candidate.methods) :=
    List.mem_flatMap.mpr ⟨implementation, implementationMem, methodMem⟩
  have methodIdsNodup : ((program.signatures.implementations.flatMap
      (fun candidate => candidate.methods)).map (fun candidate => candidate.id)).Nodup := by
    simpa [List.map_flatMap, Function.comp_def] using catalog.implementation_method_ids
  cases valid with
  | @intro typedImplementation typedMethod typedTrait typedTraitMethod facts
      typedImplementationMem typedMethodMem methodIdEq methodOwner
      typedTraitMem traitMethodMem traitMethodIdEq typedTraitOwner typedOwner bodyValid =>
    exfalso
    have typedMethodEq : typedMethod = method :=
      StructuralSubstitution.eq_of_mem_of_mapped_nodup methodIdsNodup
        (List.mem_flatMap.mpr ⟨typedImplementation, typedImplementationMem, typedMethodMem⟩)
        methodCatalogMem (by rw [← methodIdEq, definitionId])
    subst typedMethod
    have lookup := traitLookup
    unfold ProgramSignatures.trait? at lookup
    apply List.find?_eq_none.mp lookup typedTrait typedTraitMem
    apply decide_eq_true
    rw [traitMethodIdEq]
    exact typedTraitOwner.symm
  | @builtinInt typedImplementation typedMethod facts typedImplementationMem
      typedMethodMem methodIdEq methodOwner typedBuiltin typedOwner bodyValid =>
    have typedMethodEq : typedMethod = method :=
      StructuralSubstitution.eq_of_mem_of_mapped_nodup methodIdsNodup
        (List.mem_flatMap.mpr ⟨typedImplementation, typedImplementationMem, typedMethodMem⟩)
        methodCatalogMem (by rw [← methodIdEq, definitionId])
    subst typedMethod
    have typedImplementationEq : typedImplementation = implementation :=
      StructuralSubstitution.eq_of_mem_of_mapped_nodup catalog.implementation_ids
        typedImplementationMem implementationMem (by rw [← typedOwner, ownerEq])
    subst typedImplementation
    have rangeAfter :=
      StructuralSubstitution.ParameterSubstitution.RangeWellFormed.atApplyContextOfBase
        (context := SourceSemantics.declarationContext program.signatures
          definition.body.owner implementation.parameters
          (implementation.wherePredicates ++ method.wherePredicates)
          definition.body.solvedRequirements)
        substitutionRange
    obtain ⟨lexicalContext, inputsExtend, bodyTyped⟩ :=
      StructuralSubstitution.BodyDefinitionHasType.instantiate
        substitution catalog substitutionExact rangeAfter bodyValid
    refine ⟨method.parameterTypes.map substitution.apply, lexicalContext,
      StructuralSubstitution.applyBodyFacts substitution facts, ?_⟩
    refine {
      typing := {
        inputs_extend := ?_
        body_typed := ?_
      }
      graph_closed := ?_
      local_identity_ownership := ?_
      requirement_ledger := ?_
      requirement_ownership := ?_
      owner := ?_
      locals_empty := ?_
      type_parameters_empty := ?_
      type_variables_empty := ?_
      residual_type_variables_open := ?_
      signatures_eq := ?_
      input_types_eq := ?_
      result_type_eq := ?_
      callable_type := ?_
    }
    · simpa [sourceEq, contextEq, StructuralSubstitution.applyTypedSource] using inputsExtend
    · simpa [sourceEq, resultEq] using bodyTyped
    · simpa [sourceEq] using
        (StructuralSubstitution.OccurrenceGraphClosed.applyParameters substitution
          (StructuralSubstitution.BodyDefinitionHasType.graphClosed bodyValid))
    · simpa [sourceEq] using
        (StructuralSubstitution.LocalIdentityOwnership.applyParameters substitution
          (StructuralSubstitution.BodyDefinitionHasType.localIdentityOwnership bodyValid))
    · simpa [sourceEq, contextEq] using
        (StructuralSubstitution.ScopedRequirementLedgerWellFormed.applyParameters substitution
          (StructuralSubstitution.BodyDefinitionHasType.requirementLedger bodyValid))
    · simpa [sourceEq, contextEq] using
        (StructuralSubstitution.RequirementOwnership.applyParameters substitution
          (StructuralSubstitution.BodyDefinitionHasType.requirementOwnership bodyValid))
    · simpa [sourceEq, contextEq, StructuralSubstitution.applyTypedSource,
        SourceSemantics.declarationContext, SourceSemantics.Context.ofSignatures,
        SourceSemantics.Context.forDeclaration, SourceSemantics.Context.withAssumptions,
        SourceSemantics.Context.withSolvedRequirements,
        SourceSemantics.Context.withResidualTypeVariables] using
        congrArg some (StructuralSubstitution.BodyDefinitionHasType.sourceOwner bodyValid).symm
    · simp [contextEq, SourceSemantics.declarationContext, SourceSemantics.Context.ofSignatures,
        SourceSemantics.Context.forDeclaration, SourceSemantics.Context.withAssumptions,
        SourceSemantics.Context.withSolvedRequirements,
        SourceSemantics.Context.withResidualTypeVariables]
    · simp [contextEq, SourceSemantics.declarationContext, SourceSemantics.Context.ofSignatures,
        SourceSemantics.Context.forDeclaration, SourceSemantics.Context.withAssumptions,
        SourceSemantics.Context.withSolvedRequirements,
        SourceSemantics.Context.withResidualTypeVariables]
    · simp [contextEq, SourceSemantics.declarationContext, SourceSemantics.Context.ofSignatures,
        SourceSemantics.Context.forDeclaration, SourceSemantics.Context.withAssumptions,
        SourceSemantics.Context.withSolvedRequirements,
        SourceSemantics.Context.withResidualTypeVariables]
    · simp [contextEq, SourceSemantics.declarationContext,
        SourceSemantics.Context.withResidualTypeVariables]
    · simp [contextEq, SourceSemantics.declarationContext, SourceSemantics.Context.ofSignatures,
        SourceSemantics.Context.forDeclaration, SourceSemantics.Context.withAssumptions,
        SourceSemantics.Context.withSolvedRequirements,
        SourceSemantics.Context.withResidualTypeVariables]
    · rfl
    · simpa [StructuralSubstitution.BodyDefinitionHasType.resultTypeEq bodyValid] using resultEq
    · rw [StructuralSubstitution.BodyDefinitionHasType.callableTypeEq bodyValid]
      simp [StructuralSubstitution.apply_productMany, resultEq,
        StructuralSubstitution.BodyDefinitionHasType.resultTypeEq bodyValid]

/-- The selected `fromInteger`'s specialized body, as the prepared callables read it
(`CallableCoercionMethodInstantiation.bodyInstance`), has the instance typing certificate of its
valid retained definition. -/
theorem Selection.typing {program : CheckedProgram} {method : ExecutableImplMethods.CheckedMethod}
    (selected : Selection program method)
    (catalog : SourceSemantics.SignatureCatalogWellFormed program.signatures)
    {retained : CheckedImplementationMethod}
    (identity : retained.id = method.id) (original : selected.generic = retained.checked)
    (valid : SourceSemantics.MethodDefinition.Valid program.signatures
      (SourceSemantics.MethodDefinition.ofChecked retained))
    (parameters : selected.implementation.parameters.Nodup)
    (range : SourceSemantics.ParameterSubstitution.RangeWellFormed
      (SourceSemantics.Context.ofSignatures program.signatures)
      method.specialized.parameterSubstitution) :
    ∃ types lexical facts, BodyInstanceTypingCertificate (SourceSemantics.Program.ofChecked program)
      (CallableCoercionMethodInstantiation.bodyInstance program method) types lexical facts := by
  have fields := CallableCoercionBodyProvenance.specialization_fields selected.specialized
  have applied : method.specialized.function = SourceSpecialization.applyCheckedFunction
      method.specialized.parameterSubstitution retained.checked := by
    rw [← original]
    exact fields.1
  have owner : retained.checked.declaration = selected.implementation.id := by
    rw [← original]
    exact checkFunctionBody_success_declaration selected.bodyChecked
  have domain : method.specialized.parameterSubstitution.map Prod.fst =
      selected.implementation.parameters ++ selected.declaration.typeParameters :=
    SourceSpecialization.specializeFunction_parameterDomain selected.specialized
  rw [selected.typeParametersNil, List.append_nil] at domain
  have exactSubstitution : SourceSemantics.ParameterSubstitution.Exact
      method.specialized.parameterSubstitution selected.implementation.parameters :=
    ⟨parameters, by rw [SourceSemantics.ParameterSubstitution.domain, domain]⟩
  have sourceEq : method.specialized.function.typedBody = StructuralSubstitution.applyTypedSource
      method.specialized.parameterSubstitution retained.checked.typedBody := by
    rw [applied, StructuralSubstitution.applyTypedSource_frontend_eq]
    rfl
  have resultEq : method.specialized.function.inferredBodyType =
      method.specialized.parameterSubstitution.apply retained.checked.inferredBodyType := by
    rw [applied]
    rfl
  have ledger : method.specialized.function.solvedRequirements =
      retained.checked.solvedRequirements.map
        (StructuralSubstitution.applySolvedRequirement
          method.specialized.parameterSubstitution) := by
    rw [applied]
    simp only [SourceSpecialization.applyCheckedFunction]
    congr 1
    funext requirement
    exact (StructuralSubstitution.applySolvedRequirement_frontend_eq _ _).symm
  obtain ⟨types, lexical, facts, certificate⟩ := certificate_of_valid
    (program := SourceSemantics.Program.ofChecked program)
    (definition := SourceSemantics.MethodDefinition.ofChecked retained)
    (bodyInstance := CallableCoercionMethodInstantiation.bodyInstance program method)
    catalog valid selected.implementationMember selected.methodMember selected.traitLookup
    (identity.trans selected.methodId) owner exactSubstitution range sourceEq resultEq
    (by
      change SourceSemantics.declarationContext program.signatures
          method.specialized.function.typedBody.owner [] method.specialized.assumptions
          method.specialized.function.solvedRequirements = _
      rw [selected.owner, fields.2, ledger]
      change SourceSemantics.declarationContext program.signatures selected.implementation.id []
          _ _ =
        SourceSemantics.declarationContext program.signatures retained.checked.declaration [] _ _
      rw [owner]
      rfl)
  exact ⟨types, lexical, facts, certificate.toBodyInstanceTypingCertificate⟩

end Typing

end Solcore.SourceSemantics.CoreLowering.CallableBuiltinIntSelection
