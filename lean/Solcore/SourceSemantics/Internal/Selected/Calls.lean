import Solcore.SourceSemantics.Internal.Selected.Children
import Solcore.SourceSemantics.Internal.Selected.Operators
import Solcore.SourceSemantics.Internal.Selected.OperatorMetadata
import Solcore.SourceSemantics.Internal.Selected.State
import Solcore.SourceSemantics.Internal.Selected.Candidates
import Solcore.SourceSemantics.Internal.Inference.FieldReads

/-!
# Selected calls and constructors

Named, indirect and constructor calls keep their typing through the actual selected trace.
-/

section
-- leanmerge: from Solcore.SourceSemantics.SourceInferenceSelectedConstructorApplication
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000
namespace Solcore.SourceSemantics.SourceInferenceSoundness
open Frontend Frontend.SourceInference TypeSystem

theorem actualConstructorApplication_typing {fuel : Nat}
    (recursive : ActualInferExprFuelRetainedSoundness fuel) :
  ∀ {wholeContext inferenceContext : Frontend.SourceInference.Context}
    {wholeReturn : Ty} {source : Syntax.Expr} {id : ExpressionId}
    {arguments : List Syntax.Expr} {instantiation : DataConstructorInstantiation} {expected : Option Ty}
    {initial resultState evidenceState : State} {inferred : InferredExpression}
    {roots : List NodeId} {finalized : Frontend.SourceInference.Result}
    {semanticSource : TypedSource} {frames : List InitializedLetBinding} {semanticContext : SourceSemantics.Context},
    Detail.inferConstructorApplicationFuel fuel inferenceContext source id instantiation arguments expected initial = .ok (inferred, resultState) →
    FinalInferenceResources wholeContext wholeReturn evidenceState roots finalized →
    ExecutableCoercionInterfaces.SourceInterfaces wholeContext.signatures finalized.solvedRequirements finalized.typedSource →
    finalized.substitution.SemanticallyExtends resultState.inference.substitution →
    inferenceContext.signatures = wholeContext.signatures →
    inferenceContext.scope.genericOwner = wholeContext.scope.genericOwner →
    inferenceContext.typeParameters = wholeContext.typeParameters →
    inferenceContext.assumptions = wholeContext.assumptions →
    ProgramSignatureFormationValidated inferenceContext.signatures →
    (∀ candidate ∈ inferenceContext.signatures.functions,
      candidate.scheme.body = .function (Ty.productMany candidate.parameterTypes) (Ty.productMany candidate.returnTypes)) →
    SignatureCatalogWellFormed inferenceContext.signatures →
    SignatureParametersWellFormed inferenceContext.scope.genericOwner inferenceContext.typeParameters →
    RecursiveExpressionInvariant wholeContext finalized initial semanticContext →
    ActualContext wholeContext finalized frames semanticContext →
    ActualStateInvariant initial (evidenceState.toTypedSource roots) →
    (∀ type ∈ instantiation.payloadTypes, type.VariablesBelow initial.inference.next) →
    instantiation.resultType.VariablesBelow initial.inference.next →
    (∀ type ∈ expected, type.VariablesBelow initial.inference.next) →
    SourceSemantics.DataConstructorInstantiation.Admissible semanticContext
      (instantiation.applySubstitution finalized.substitution) →
    ProperDescendantsPreserved finalized.substitution (resultState.toTypedSource roots)
      semanticSource (.expression inferred.id) →
    ProperDescendantsPreserved finalized.substitution (resultState.toTypedSource roots)
      finalized.typedSource (.expression inferred.id) →
    RawProperDescendantsPreserved (resultState.toTypedSource roots)
      (evidenceState.toTypedSource roots) (.expression inferred.id) →
    resultState.integerPatterns ⊆ evidenceState.integerPatterns →
    resultState.integerLiterals ⊆ evidenceState.integerLiterals →
    resultState.requirements ⊆ evidenceState.requirements →
    ExpressionRequirementsRetainedAt (resultState.toTypedSource roots) finalized.typedSource inferred.id →
    ExpressionCoercionPrimariesRetainedAt (resultState.toTypedSource roots) finalized.typedSource inferred.id →
    ExpressionDirectChildrenRetainedAt (resultState.toTypedSource roots) finalized.typedSource inferred.id →
    TemplateScopeCovered finalized.typedSource semanticContext (.expression inferred.id) →
    ActualContext.Covers finalized frames (.expression inferred.id) →
    ExpressionTypingBase (resultState.toTypedSource roots) semanticSource semanticContext finalized.substitution inferred := by
  intro wholeContext inferenceContext wholeReturn source id arguments instantiation expected initial resultState evidenceState
    inferred roots finalized semanticSource frames semanticContext success resources interfaces extension signaturesEq ownerEq
    typeParametersEq assumptionsEq formation functions catalog canonical invariant actual operational payloadBelow resultBelow
    expectedBelow instantiationValid semantic final raw patterns literals requirements retained coercionsRetained childrenRetained
    covered actualCovered
  have activeCatalog : SignatureCatalogWellFormed semanticContext.signatures := by
    rw [invariant.signatures_eq_whole, ← signaturesEq]; exact catalog
  have binders := invariant.typeParameterBinders (by simpa only [ownerEq, typeParametersEq] using canonical)
  have finish {argumentInitial argumentsState : State} {inferredArguments : List InferredExpression}
      (argumentInvariant : RecursiveExpressionInvariant wholeContext finalized argumentInitial semanticContext)
      (argumentOperational : ActualStateInvariant argumentInitial (evidenceState.toTypedSource roots))
      (payloadAt : ∀ type ∈ instantiation.payloadTypes, type.VariablesBelow argumentInitial.inference.next)
      (resultAt : instantiation.resultType.VariablesBelow argumentInitial.inference.next)
      (expectedAt : ∀ type ∈ expected, type.VariablesBelow argumentInitial.inference.next)
      (argumentsSuccess : Detail.inferConstructorArgumentsFuel fuel inferenceContext arguments instantiation.payloadTypes
        argumentInitial = .ok (inferredArguments, argumentsState))
      (recorded : Detail.recordExpressionWithExpected inferenceContext source id
        (argumentsState.resolve instantiation.resultType) (.constructor instantiation (inferredArguments.map (·.id))) []
        expected argumentsState = .ok (inferred, resultState)) :
      ExpressionTypingBase (resultState.toTypedSource roots) semanticSource semanticContext finalized.substitution inferred := by
    have properties := Detail.inferConstructorArgumentsFuel_inferenceProperties argumentInvariant.ready formation functions
      payloadAt argumentsSuccess
    have recording := Detail.recordExpressionWithExpected_inferenceProperties properties.2.1
      (properties.2.1.solved.variablesBelow_apply (resultAt.weaken properties.1.next_le))
      (fun type member => (expectedAt type member).weaken properties.1.next_le) recorded
    have argumentExtension := extension.trans recording.1.substitution_extends
    have argumentToParent : TypingSourceExtends (argumentsState.toTypedSource roots) (resultState.toTypedSource roots) := by
      constructor
      · obtain ⟨fitted, fittedSuccess, _, stateEq⟩ := Detail.recordExpressionWithExpected_success_record recorded
        change resultState.owner = argumentsState.owner
        dsimp only at stateEq
        rw [stateEq]
        exact congrArg State.Header.owner (Detail.SelectedMetadata.withExpected_state_header fittedSuccess)
      · exact recordExpressionWithExpected_success_nodesPrefix recorded
    obtain ⟨coercions, contains⟩ := recordExpressionWithExpected_success_containsExpression recorded roots
    have edge : ∀ argument ∈ inferredArguments, DirectChild (resultState.toTypedSource roots)
        (.expression inferred.id) (.expression argument.id) := by
      intro argument member
      refine ⟨.expression _, ⟨contains.1, rfl⟩, ?_⟩
      simp only [nodeChildIds, Node.references, ExpressionForm.references]
      exact List.mem_map.mpr ⟨argument.id, List.mem_map.mpr ⟨argument, member, rfl⟩, rfl⟩
    have payloadAdmissible : ∀ type ∈ instantiation.payloadTypes,
        TypeAdmissible semanticContext (finalized.substitution.apply type) := by
      intro type member
      apply SourceSemantics.DataConstructorInstantiation.Admissible.payload_type_admissible
        activeCatalog binders instantiationValid
      exact List.mem_map.mpr ⟨type, member, rfl⟩
    have typed := actualInferConstructorArgumentsFuelTypes recursive argumentsSuccess resources interfaces argumentExtension
      signaturesEq ownerEq typeParametersEq assumptionsEq formation functions catalog canonical argumentInvariant actual
      argumentOperational payloadAt payloadAdmissible
      (fun argument member => (semantic.childSubtree (edge argument member)).monoBefore argumentToParent)
      (fun argument member => (final.childSubtree (edge argument member)).monoBefore argumentToParent)
      (fun argument member => ((raw.childSubtree (edge argument member)).monoBefore argumentToParent).proper)
      (by rw [← recordExpressionWithExpected_integerPatterns_eq recorded]; exact patterns)
      (by rw [← Detail.recordExpressionWithExpected_integerLiterals_eq recorded]; exact literals)
      ((Detail.recordExpressionWithExpected_requirements_subset recorded).trans requirements)
      (fun argument member => covered.expressionChild resources.graph_closed (childrenRetained (edge argument member)))
      (fun argument member => actualCovered.directChild (childrenRetained (edge argument member)))
    have rawEq : finalized.substitution.apply (argumentsState.resolve instantiation.resultType) =
        finalized.substitution.apply instantiation.resultType := by
      simpa only [State.resolve, InferState.resolve] using argumentExtension instantiation.resultType
    have rawAdmissible : TypeAdmissible semanticContext
        (finalized.substitution.apply (argumentsState.resolve instantiation.resultType)) := by
      rw [rawEq]
      exact SourceSemantics.DataConstructorInstantiation.Admissible.result_type_admissible
        binders instantiationValid
    have formType : ExpressionFormHasRawType semanticSource semanticContext
        ((.constructor instantiation (inferredArguments.map (·.id)) : ExpressionForm).applySubstitution finalized.substitution)
        (finalized.substitution.apply (argumentsState.resolve instantiation.resultType)) (.ordinary []) := by
      rw [rawEq]
      exact .constructor instantiationValid typed
    exact recordExpressionWithExpected_success_expressionTypingBase_actual resources interfaces recorded extension
      requirements retained coercionsRetained catalog signaturesEq invariant formType rawAdmissible covered
  unfold Detail.inferConstructorApplicationFuel at success
  by_cases arity : arguments.length = instantiation.payloadTypes.length
  · simp only [arity] at success
    cases expected with
    | none =>
      simp only [pure, Pure.pure, Except.pure, bind, Except.bind] at success
      cases args : Detail.inferConstructorArgumentsFuel fuel inferenceContext arguments instantiation.payloadTypes initial with
      | error error => simp [args] at success
      | ok pair =>
        obtain ⟨inferredArguments, argumentsState⟩ := pair
        simp only [args] at success
        exact finish invariant operational payloadBelow resultBelow expectedBelow args success
    | some expectedType =>
      cases unified : Detail.unify initial instantiation.resultType expectedType with
      | error error => simp [unified, bind, Except.bind] at success
      | ok argumentInitial =>
        simp only [unified, bind, Except.bind] at success
        have expectedTypeBelow := expectedBelow expectedType (by simp)
        have progress := Detail.unify_inferenceProgress invariant.ready.solved resultBelow expectedTypeBelow unified
        cases args : Detail.inferConstructorArgumentsFuel fuel inferenceContext arguments instantiation.payloadTypes argumentInitial with
        | error error => simp [args] at success
        | ok pair =>
          obtain ⟨inferredArguments, argumentsState⟩ := pair
          simp only [args] at success
          have argumentReady := Detail.unify_preserves_inferenceReady invariant.ready resultBelow expectedTypeBelow unified
          have argsProperties := Detail.inferConstructorArgumentsFuel_inferenceProperties argumentReady formation functions
            (fun type member => (payloadBelow type member).weaken progress.next_le) args
          have recordProperties := Detail.recordExpressionWithExpected_inferenceProperties argsProperties.2.1
            (argsProperties.2.1.solved.variablesBelow_apply
              (resultBelow.weaken (Nat.le_trans progress.next_le argsProperties.1.next_le)))
            (fun type member => (expectedBelow type member).weaken (Nat.le_trans progress.next_le argsProperties.1.next_le)) success
          have argumentExtension := extension.trans (recordProperties.1.substitution_extends.trans argsProperties.1.substitution_extends)
          exact finish (invariant.unify resultBelow expectedTypeBelow argumentExtension unified)
            (operational.unify unified)
            (fun type member => (payloadBelow type member).weaken progress.next_le)
            (resultBelow.weaken progress.next_le)
            (fun type member => (expectedBelow type member).weaken progress.next_le) args success
  · simp [arity, bind, Except.bind] at success

end Solcore.SourceSemantics.SourceInferenceSoundness
end

section
-- leanmerge: from Solcore.SourceSemantics.SourceInferenceSelectedConstructorInstantiation
set_option autoImplicit false
set_option Elab.async false
namespace Solcore.SourceSemantics.SourceInferenceSoundness
open Frontend Frontend.SourceInference TypeSystem

theorem RecursiveExpressionInvariant.freshConstructor
    {wholeContext : Frontend.SourceInference.Context} {finalized : Frontend.SourceInference.Result}
    {state : State} {context : SourceSemantics.Context}
    (invariant : RecursiveExpressionInvariant wholeContext finalized state context)
    (dataType : ProgramDataSignature) (constructor : ProgramDataConstructorSignature) :
    RecursiveExpressionInvariant wholeContext finalized
      (Detail.freshDataConstructorInstantiation dataType constructor state).2 context := by
  let step : List Ty × State → TypeParameterId → List Ty × State :=
    fun result _ => (result.1 ++ [result.2.fresh.1], result.2.fresh.2)
  have foldPreserves (parameters : List TypeParameterId) (accumulator : List Ty × State)
      (valid : RecursiveExpressionInvariant wholeContext finalized accumulator.2 context) :
      RecursiveExpressionInvariant wholeContext finalized (parameters.foldl step accumulator).2 context := by
    induction parameters generalizing accumulator with
    | nil => exact valid
    | cons parameter parameters induction =>
      exact induction (step accumulator parameter) (valid.fresh valid.substitutionExtension)
  exact foldPreserves dataType.parameters ([], state) invariant

theorem ActualStateInvariant.freshConstructor
    {state : State} {source : TypedSource}
    (invariant : ActualStateInvariant state source)
    (dataType : ProgramDataSignature) (constructor : ProgramDataConstructorSignature) :
    ActualStateInvariant (Detail.freshDataConstructorInstantiation dataType constructor state).2 source := by
  let step : List Ty × State → TypeParameterId → List Ty × State :=
    fun result _ => (result.1 ++ [result.2.fresh.1], result.2.fresh.2)
  have foldPreserves (parameters : List TypeParameterId) (accumulator : List Ty × State)
      (valid : ActualStateInvariant accumulator.2 source) :
      ActualStateInvariant (parameters.foldl step accumulator).2 source := by
    induction parameters generalizing accumulator with
    | nil => exact valid
    | cons parameter parameters induction =>
      exact induction (step accumulator parameter) valid.fresh
  exact foldPreserves dataType.parameters ([], state) invariant

theorem freshConstructor_admissible_afterSubstitution
    {context : SourceSemantics.Context} {outer : Substitution}
    (catalog : SignatureCatalogWellFormed context.signatures)
    (binders : TypeParameterBindersWellFormed context)
    (residual : context.residualTypeVariables = true)
    (range : SubstitutionRangeAdmissible context outer)
    {dataType : ProgramDataSignature} {constructor : ProgramDataConstructorSignature}
    {state next : State} {instantiation : DataConstructorInstantiation}
    (dataType_mem : dataType ∈ context.signatures.dataTypes)
    (constructor_mem : constructor ∈ dataType.constructors)
    (fresh : Detail.freshDataConstructorInstantiation dataType constructor state = (instantiation, next)) :
    SourceSemantics.DataConstructorInstantiation.Admissible context (instantiation.applySubstitution outer) := by
  obtain ⟨arguments, argumentsLength, argumentsVariables, instantiationEq⟩ :=
    Detail.freshDataConstructorInstantiation_success_shape fresh
  subst instantiation
  have dataWellFormed := catalog.data_semantic dataType dataType_mem
  have innerExact : ParameterSubstitution.Exact
      (dataType.parameters.zip arguments) dataType.parameters :=
    ParameterSubstitution.exact_zip dataWellFormed.parameters_nodup
      argumentsLength
  refine .intro dataType constructor dataType_mem constructor_mem
    (dataWellFormed.constructor_owners constructor constructor_mem) rfl ?_ ?_
      ?_ ?_
  · change ParameterSubstitution.Exact
      (FlexibleSubstitution.ParameterSubstitution.mapRange outer
        (dataType.parameters.zip arguments)) dataType.parameters
    exact FlexibleSubstitution.ParameterSubstitution.Exact.mapRange outer
      innerExact
  · change ParameterSubstitution.RangeAdmissible context
      (FlexibleSubstitution.ParameterSubstitution.mapRange outer
        (dataType.parameters.zip arguments))
    intro parameter replacement member
    rcases List.mem_map.mp member with
      ⟨⟨sourceParameter, argument⟩, sourceMember, entryEq⟩
    cases entryEq
    obtain ⟨metavariable, rfl⟩ := argumentsVariables argument (List.of_mem_zip sourceMember).2
    cases found : outer.lookup? metavariable with
    | none =>
      simp only [Substitution.apply, found, Option.getD_none]
      exact TypeAdmissible.variableOfResidual binders residual metavariable
    | some type =>
      simp only [Substitution.apply, found, Option.getD_some]
      exact range metavariable type (Substitution.lookup?_eq_some_mem found)
  · change
      (constructor.payloadTypes.map
          (ParameterSubstitution.apply
            (dataType.parameters.zip arguments))).map outer.apply =
        constructor.payloadTypes.map
          (ParameterSubstitution.apply
            (FlexibleSubstitution.ParameterSubstitution.mapRange outer
              (dataType.parameters.zip arguments)))
    exact FlexibleSubstitution.TypesWellScoped.applyFlexible_composeParameters
      (context := signatureContext context.signatures dataType.id
        dataType.parameters)
      outer (dataType.parameters.zip arguments) innerExact
      (StructuralSubstitution.TypesWellFormed.toTypesWellScoped
        (dataWellFormed.constructor_payloads constructor constructor_mem))
  · change outer.apply (Ty.nominal dataType.id arguments) =
      Ty.nominal dataType.id
        (ParameterSubstitution.orderedArguments
          (FlexibleSubstitution.ParameterSubstitution.mapRange outer
            (dataType.parameters.zip arguments)) dataType.parameters)
    rw [StructuralSubstitution.applyFlexible_nominal,
      FlexibleSubstitution.ParameterSubstitution.orderedArguments_mapRange
        outer innerExact,
      ParameterSubstitution.orderedArguments_zip
        dataWellFormed.parameters_nodup argumentsLength]

end Solcore.SourceSemantics.SourceInferenceSoundness
end

section
-- leanmerge: from Solcore.SourceSemantics.SourceInferenceSelectedFreshConstructor
set_option autoImplicit false
set_option Elab.async false
namespace Solcore.SourceSemantics.SourceInferenceSoundness
open Frontend Frontend.SourceInference TypeSystem

theorem actualFreshConstructorApplication_typing {fuel : Nat}
    (recursive : ActualInferExprFuelRetainedSoundness fuel) :
  ∀ {wholeContext inferenceContext : Frontend.SourceInference.Context}
    {wholeReturn : Ty} {source : Syntax.Expr} {id : ExpressionId}
    {arguments : List Syntax.Expr} {instantiation : DataConstructorInstantiation} {expected : Option Ty}
    {initial constructorState resultState evidenceState : State}
    {dataType : ProgramDataSignature} {constructor : ProgramDataConstructorSignature} {inferred : InferredExpression}
    {roots : List NodeId} {finalized : Frontend.SourceInference.Result}
    {semanticSource : TypedSource} {frames : List InitializedLetBinding} {semanticContext : SourceSemantics.Context},
    dataType ∈ inferenceContext.signatures.dataTypes →
    constructor ∈ dataType.constructors →
    Detail.freshDataConstructorInstantiation dataType constructor initial = (instantiation, constructorState) →
    Detail.inferConstructorApplicationFuel fuel inferenceContext source id instantiation arguments expected constructorState = .ok (inferred, resultState) →
    FinalInferenceResources wholeContext wholeReturn evidenceState roots finalized →
    ExecutableCoercionInterfaces.SourceInterfaces wholeContext.signatures finalized.solvedRequirements finalized.typedSource →
    finalized.substitution.SemanticallyExtends resultState.inference.substitution →
    inferenceContext.signatures = wholeContext.signatures →
    inferenceContext.scope.genericOwner = wholeContext.scope.genericOwner →
    inferenceContext.typeParameters = wholeContext.typeParameters →
    inferenceContext.assumptions = wholeContext.assumptions →
    ProgramSignatureFormationValidated inferenceContext.signatures →
    (∀ candidate ∈ inferenceContext.signatures.functions,
      candidate.scheme.body = .function (Ty.productMany candidate.parameterTypes) (Ty.productMany candidate.returnTypes)) →
    SignatureCatalogWellFormed inferenceContext.signatures →
    SignatureParametersWellFormed inferenceContext.scope.genericOwner inferenceContext.typeParameters →
    RecursiveExpressionInvariant wholeContext finalized initial semanticContext →
    ActualContext wholeContext finalized frames semanticContext →
    ActualStateInvariant initial (evidenceState.toTypedSource roots) →
    (∀ type ∈ expected, type.VariablesBelow initial.inference.next) →
    ProperDescendantsPreserved finalized.substitution (resultState.toTypedSource roots)
      semanticSource (.expression inferred.id) →
    ProperDescendantsPreserved finalized.substitution (resultState.toTypedSource roots)
      finalized.typedSource (.expression inferred.id) →
    RawProperDescendantsPreserved (resultState.toTypedSource roots)
      (evidenceState.toTypedSource roots) (.expression inferred.id) →
    resultState.integerPatterns ⊆ evidenceState.integerPatterns →
    resultState.integerLiterals ⊆ evidenceState.integerLiterals →
    resultState.requirements ⊆ evidenceState.requirements →
    ExpressionRequirementsRetainedAt (resultState.toTypedSource roots) finalized.typedSource inferred.id →
    ExpressionCoercionPrimariesRetainedAt (resultState.toTypedSource roots) finalized.typedSource inferred.id →
    ExpressionDirectChildrenRetainedAt (resultState.toTypedSource roots) finalized.typedSource inferred.id →
    TemplateScopeCovered finalized.typedSource semanticContext (.expression inferred.id) →
    ActualContext.Covers finalized frames (.expression inferred.id) →
    ExpressionTypingBase (resultState.toTypedSource roots) semanticSource semanticContext finalized.substitution inferred := by
  intro wholeContext inferenceContext wholeReturn source id arguments instantiation expected initial constructorState resultState evidenceState
    dataType constructor inferred roots finalized semanticSource frames semanticContext dataMember constructorMember fresh
    success resources interfaces extension signaturesEq ownerEq typeParametersEq assumptionsEq formation functions catalog canonical
    invariant actual operational expectedBelow semantic final raw patterns literals requirements retained coercionsRetained
    childrenRetained covered actualCovered
  have freshInvariant := invariant.freshConstructor dataType constructor
  have freshOperational := operational.freshConstructor dataType constructor
  rw [fresh] at freshInvariant freshOperational
  have properties := Detail.freshDataConstructorInstantiation_inferenceProperties dataType constructor initial invariant.ready
    (formation.data_constructor_payloadTypes_variablesBelow dataMember constructorMember initial.inference.next)
  rw [fresh] at properties
  have binders := invariant.typeParameterBinders (by simpa only [ownerEq, typeParametersEq] using canonical)
  have activeCatalog : SignatureCatalogWellFormed semanticContext.signatures := by
    rw [invariant.signatures_eq_whole, ← signaturesEq]; exact catalog
  have activeData : dataType ∈ semanticContext.signatures.dataTypes := by
    rw [invariant.signatures_eq_whole, ← signaturesEq]; exact dataMember
  have range := resources.substitutionRangeAdmissible binders invariant.signatures_eq_whole invariant.typeParametersEq
    invariant.declarationEq invariant.residual
  have valid := freshConstructor_admissible_afterSubstitution activeCatalog binders invariant.residual range
    activeData constructorMember fresh
  exact actualConstructorApplication_typing recursive success resources interfaces extension signaturesEq ownerEq typeParametersEq
    assumptionsEq formation functions catalog canonical freshInvariant actual freshOperational properties.2.2.2.1
    properties.2.2.2.2 (fun type member => (expectedBelow type member).weaken properties.1.next_le) valid
    semantic final raw patterns literals requirements retained coercionsRetained childrenRetained covered actualCovered

end Solcore.SourceSemantics.SourceInferenceSoundness
end

section
-- leanmerge: from Solcore.SourceSemantics.SourceInferenceSelectedConstructorSoundness
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000
namespace Solcore.SourceSemantics.SourceInferenceSoundness
open Frontend Frontend.SourceInference TypeSystem

theorem actualInferExprFuelRetainedSoundness_call_constructor {fuel : Nat}
    (recursive : ActualInferExprFuelRetainedSoundness fuel) :
  ∀ {wholeContext inferenceContext : Frontend.SourceInference.Context}
    {wholeReturn : Ty} {dataType : ProgramDataSignature} {constructor : ProgramDataConstructorSignature} {expression callee : Syntax.Expr} {arguments : Syntax.DelimitedList Syntax.Expr} {expected : Option Ty}
    {initial resultState evidenceState : State}
    {inferred : InferredExpression} {roots : List NodeId}
    {finalized : Frontend.SourceInference.Result}
    {semanticSource : TypedSource}
    {frames : List InitializedLetBinding}
    {semanticContext : SourceSemantics.Context},
    expression.value = .call callee arguments →
    Detail.constructorCalleeCandidates inferenceContext initial.allocateExpressionId.2 callee = .ok [(dataType, constructor)] →
    Detail.inferExprFuel (fuel + 1) inferenceContext expression expected initial =
        .ok (inferred, resultState) →
    FinalInferenceResources wholeContext wholeReturn evidenceState roots
      finalized →
    ExecutableCoercionInterfaces.SourceInterfaces wholeContext.signatures
      finalized.solvedRequirements finalized.typedSource →
    finalized.substitution.SemanticallyExtends
      resultState.inference.substitution →
    inferenceContext.signatures = wholeContext.signatures →
    inferenceContext.scope.genericOwner = wholeContext.scope.genericOwner →
    inferenceContext.typeParameters = wholeContext.typeParameters →
    inferenceContext.assumptions = wholeContext.assumptions →
    ProgramSignatureFormationValidated inferenceContext.signatures →
    (∀ candidate ∈ inferenceContext.signatures.functions,
      candidate.scheme.body = .function
        (Ty.productMany candidate.parameterTypes)
        (Ty.productMany candidate.returnTypes)) →
    SignatureCatalogWellFormed inferenceContext.signatures →
    SignatureParametersWellFormed inferenceContext.scope.genericOwner
      inferenceContext.typeParameters →
    RecursiveExpressionInvariant wholeContext finalized initial
      semanticContext →
    ActualContext wholeContext finalized frames semanticContext →
    ActualStateInvariant initial (evidenceState.toTypedSource roots) →
    (∀ expectedType ∈ expected,
      expectedType.VariablesBelow initial.inference.next) →
    (∀ expectedType ∈ expected,
      TypeAdmissible semanticContext (finalized.substitution.apply expectedType)) →
    ProperDescendantsPreserved finalized.substitution
      (resultState.toTypedSource roots) finalized.typedSource
      (.expression inferred.id) →
    RawProperDescendantsPreserved (resultState.toTypedSource roots)
      (evidenceState.toTypedSource roots) (.expression inferred.id) →
    resultState.integerPatterns ⊆ evidenceState.integerPatterns →
    resultState.integerLiterals ⊆ evidenceState.integerLiterals →
    resultState.requirements ⊆ evidenceState.requirements →
    ExpressionRequirementsRetainedAt
      (resultState.toTypedSource roots) finalized.typedSource inferred.id →
    ExpressionCoercionPrimariesRetainedAt
      (resultState.toTypedSource roots) finalized.typedSource inferred.id →
    ExpressionOperatorSiteRetainedAt
      (resultState.toTypedSource roots) finalized.typedSource inferred.id →
    ExpressionDirectChildrenRetainedAt
      (resultState.toTypedSource roots) finalized.typedSource inferred.id →
    TemplateScopeCovered finalized.typedSource semanticContext
      (.expression inferred.id) →
    ProperDescendantsPreserved finalized.substitution (resultState.toTypedSource roots)
      semanticSource (.expression inferred.id) →
    ActualContext.Covers finalized frames (.expression inferred.id) →
    ExpressionTypingBase (resultState.toTypedSource roots) semanticSource
      semanticContext finalized.substitution inferred := by
  intro wholeContext inferenceContext wholeReturn dataType constructor expression callee arguments expected initial
    resultState evidenceState inferred roots finalized semanticSource frames semanticContext expressionEq discovery success
    resources interfaces extension signaturesEq ownerEq typeParametersEq assumptionsEq formation functions catalog canonical
    invariant actual operational expectedBelow _expectedAdmissible final raw patterns literals requirements retained
    coercionsRetained _operatorsRetained childrenRetained covered semantic actualCovered
  generalize allocationEq : initial.allocateExpressionId = allocatedPair
  obtain ⟨id, allocated⟩ := allocatedPair
  have allocatedInvariant := invariant.allocateExpressionId allocationEq
  have allocatedOperational := operational.allocateExpressionId allocationEq
  have allocatedExpected : ∀ type ∈ expected, type.VariablesBelow allocated.inference.next := by
    rw [allocateExpressionId_inferenceNext_eq allocationEq]; exact expectedBelow
  have found : Detail.constructorCalleeCandidates inferenceContext allocated callee = .ok [(dataType, constructor)] := by
    simpa only [allocationEq] using discovery
  have members := Detail.constructorCalleeCandidates_success_members found dataType constructor (by simp)
  unfold Detail.inferExprFuel at success
  simp only [allocationEq, expressionEq, found, bind, Except.bind] at success
  generalize fresh : Detail.freshDataConstructorInstantiation dataType constructor allocated = pair at success
  obtain ⟨instantiation, constructorState⟩ := pair
  exact actualFreshConstructorApplication_typing recursive members.1 members.2 fresh success resources interfaces
    extension signaturesEq ownerEq typeParametersEq assumptionsEq formation functions catalog canonical allocatedInvariant actual
    allocatedOperational allocatedExpected semantic final raw patterns literals requirements retained coercionsRetained
    childrenRetained covered actualCovered

theorem actualInferExprFuelRetainedSoundness_dotConstructor {fuel : Nat}
    (recursive : ActualInferExprFuelRetainedSoundness fuel) :
  ∀ {wholeContext inferenceContext : Frontend.SourceInference.Context}
    {wholeReturn : Ty} {expression : Syntax.Expr} {dot : Syntax.SourceSpan} {name : Syntax.Identifier}
    {arguments : Option (Syntax.DelimitedList Syntax.Expr)} {expected : Option Ty}
    {initial resultState evidenceState : State}
    {inferred : InferredExpression} {roots : List NodeId}
    {finalized : Frontend.SourceInference.Result}
    {semanticSource : TypedSource}
    {frames : List InitializedLetBinding}
    {semanticContext : SourceSemantics.Context},
    expression.value = .dotConstructor dot name arguments →
    Detail.inferExprFuel (fuel + 1) inferenceContext expression expected initial =
        .ok (inferred, resultState) →
    FinalInferenceResources wholeContext wholeReturn evidenceState roots
      finalized →
    ExecutableCoercionInterfaces.SourceInterfaces wholeContext.signatures
      finalized.solvedRequirements finalized.typedSource →
    finalized.substitution.SemanticallyExtends
      resultState.inference.substitution →
    inferenceContext.signatures = wholeContext.signatures →
    inferenceContext.scope.genericOwner = wholeContext.scope.genericOwner →
    inferenceContext.typeParameters = wholeContext.typeParameters →
    inferenceContext.assumptions = wholeContext.assumptions →
    ProgramSignatureFormationValidated inferenceContext.signatures →
    (∀ candidate ∈ inferenceContext.signatures.functions,
      candidate.scheme.body = .function
        (Ty.productMany candidate.parameterTypes)
        (Ty.productMany candidate.returnTypes)) →
    SignatureCatalogWellFormed inferenceContext.signatures →
    SignatureParametersWellFormed inferenceContext.scope.genericOwner
      inferenceContext.typeParameters →
    RecursiveExpressionInvariant wholeContext finalized initial
      semanticContext →
    ActualContext wholeContext finalized frames semanticContext →
    ActualStateInvariant initial (evidenceState.toTypedSource roots) →
    (∀ expectedType ∈ expected,
      expectedType.VariablesBelow initial.inference.next) →
    (∀ expectedType ∈ expected,
      TypeAdmissible semanticContext (finalized.substitution.apply expectedType)) →
    ProperDescendantsPreserved finalized.substitution
      (resultState.toTypedSource roots) finalized.typedSource
      (.expression inferred.id) →
    RawProperDescendantsPreserved (resultState.toTypedSource roots)
      (evidenceState.toTypedSource roots) (.expression inferred.id) →
    resultState.integerPatterns ⊆ evidenceState.integerPatterns →
    resultState.integerLiterals ⊆ evidenceState.integerLiterals →
    resultState.requirements ⊆ evidenceState.requirements →
    ExpressionRequirementsRetainedAt
      (resultState.toTypedSource roots) finalized.typedSource inferred.id →
    ExpressionCoercionPrimariesRetainedAt
      (resultState.toTypedSource roots) finalized.typedSource inferred.id →
    ExpressionOperatorSiteRetainedAt
      (resultState.toTypedSource roots) finalized.typedSource inferred.id →
    ExpressionDirectChildrenRetainedAt
      (resultState.toTypedSource roots) finalized.typedSource inferred.id →
    TemplateScopeCovered finalized.typedSource semanticContext
      (.expression inferred.id) →
    ProperDescendantsPreserved finalized.substitution (resultState.toTypedSource roots)
      semanticSource (.expression inferred.id) →
    ActualContext.Covers finalized frames (.expression inferred.id) →
    ExpressionTypingBase (resultState.toTypedSource roots) semanticSource
      semanticContext finalized.substitution inferred := by
  intro wholeContext inferenceContext wholeReturn expression dot name arguments expected initial
    resultState evidenceState inferred roots finalized semanticSource frames semanticContext expressionEq success
    resources interfaces extension signaturesEq ownerEq typeParametersEq assumptionsEq formation functions catalog canonical
    invariant actual operational expectedBelow expectedAdmissible final raw patterns literals requirements retained
    coercionsRetained _operatorsRetained childrenRetained covered semantic actualCovered
  generalize allocationEq : initial.allocateExpressionId = allocatedPair
  obtain ⟨id, allocated⟩ := allocatedPair
  have allocatedInvariant := invariant.allocateExpressionId allocationEq
  have allocatedOperational := operational.allocateExpressionId allocationEq
  have allocatedExpected : ∀ type ∈ expected, type.VariablesBelow allocated.inference.next := by
    rw [allocateExpressionId_inferenceNext_eq allocationEq]; exact expectedBelow
  cases booleanResult : Detail.leadingDotBoolean? allocated expected name.value arguments with
  | some value =>
    have canonicalWhole : SignatureParametersWellFormed wholeContext.scope.genericOwner
        wholeContext.typeParameters := by
      simpa [ownerEq, typeParametersEq] using canonical
    exact inferExprFuel_success_leadingDotBoolean_expressionTypingBase_selected
      resources interfaces expressionEq allocationEq booleanResult success extension
      requirements retained coercionsRetained catalog signaturesEq canonicalWhole invariant covered
  | none =>
  have success := Detail.inferExprFuel_success_dotConstructor_application expressionEq allocationEq
    booleanResult success
  simp only [bind, Except.bind] at success
  cases selected : Detail.contextualConstructorCandidate inferenceContext allocated expected name.value with
  | error error => simp [selected] at success
  | ok selectedPair =>
    obtain ⟨dataType, constructor, typeArguments⟩ := selectedPair
    simp only [selected] at success
    obtain ⟨dataMember, constructorMember, expectedType, expectedEq, nominalEq⟩ :=
      Detail.contextualConstructorCandidate_success_facts selected
    have bounded := Detail.contextualConstructorCandidate_success_instantiation_variablesBelow
      allocatedInvariant.ready allocatedExpected formation selected
    have activeCatalog : SignatureCatalogWellFormed semanticContext.signatures := by
      rw [invariant.signatures_eq_whole, ← signaturesEq]; exact catalog
    have activeData : dataType ∈ semanticContext.signatures.dataTypes := by
      rw [invariant.signatures_eq_whole, ← signaturesEq]; exact dataMember
    have resultAdmissible : TypeAdmissible semanticContext
        (finalized.substitution.apply (Detail.instantiateDataConstructor dataType constructor typeArguments).resultType) := by
      have expectedTyped := expectedAdmissible expectedType (by simp [expectedEq])
      have resolved : finalized.substitution.apply (allocated.resolve expectedType) =
          finalized.substitution.apply expectedType := by
        simpa only [State.resolve, InferState.resolve] using allocatedInvariant.substitutionExtension expectedType
      rw [← resolved, nominalEq] at expectedTyped
      exact expectedTyped
    have valid := SourceSemantics.DataConstructorInstantiation.Admissible.instantiateDataConstructor_applySubstitution
      activeCatalog activeData constructorMember finalized.substitution resultAdmissible
    exact actualConstructorApplication_typing recursive success resources interfaces extension signaturesEq ownerEq typeParametersEq
      assumptionsEq formation functions catalog canonical allocatedInvariant actual allocatedOperational bounded.1 bounded.2
      allocatedExpected valid semantic final raw patterns literals requirements retained coercionsRetained childrenRetained
      covered actualCovered

/-- A memory array's length, `.arrayLength` of the array at `uint256`, has its
raw type once the array, a memory array once resolved, is typed in the final
source: the one argument of `Length.length(a)` or the base of `a.length`. -/
theorem arrayLength_formType
    {semanticSource : TypedSource} {active : SourceSemantics.Context}
    {substitution : Substitution} {state : State} {array : InferredExpression}
    {element : Ty}
    (found : (state.resolve array.type).viewElement? = some element)
    (extension : substitution.SemanticallyExtends state.inference.substitution)
    (argumentsTyped : ExpressionsHaveTypes semanticSource active ([array].map (·.id))
      ([array].map fun argument => substitution.apply argument.type)) :
    ExpressionFormHasRawType semanticSource active
      ((ExpressionForm.arrayLength array.id).applySubstitution substitution)
      (substitution.apply (.fixed .uint256)) (.ordinary []) := by
  have view : ViewElement (substitution.apply array.type) (substitution.apply element) := by
    rw [← extension array.type]
    exact (ViewElement.of_viewElement? found).applySubstitution substitution
  cases argumentsTyped with
  | cons head _ => exact .arrayLength head view

/-- A slice's copy, `.toArray` of the slice at an array of its element, has its
raw type, which is admissible, once the slice, a slice once resolved, is typed
in the final source: the one argument of `toArray(s)`. -/
theorem toArray_formType
    {semanticSource : TypedSource} {active : SourceSemantics.Context}
    {substitution : Substitution} {state : State} {slice : InferredExpression}
    {base element : Ty}
    (resolved : state.resolve slice.type = Ty.arraySlice base)
    (found : base.viewElement? = some element)
    (extension : substitution.SemanticallyExtends state.inference.substitution)
    (argumentsTyped : ExpressionsHaveTypes semanticSource active ([slice].map (·.id))
      ([slice].map fun argument => substitution.apply argument.type)) :
    ExpressionFormHasRawType semanticSource active
        ((ExpressionForm.toArray element slice.id).applySubstitution substitution)
        (substitution.apply (Ty.array element)) (.ordinary []) ∧
      TypeAdmissible active (substitution.apply (Ty.array element)) := by
  have sliceTypeEq : substitution.apply slice.type =
      Ty.arraySlice (substitution.apply base) := by
    rw [← extension slice.type]
    change substitution.apply (state.resolve slice.type) = _
    rw [resolved]
    rfl
  have view : ViewElement (substitution.apply base) (substitution.apply element) :=
    (ViewElement.of_viewElement? found).applySubstitution substitution
  cases argumentsTyped with
  | cons head _ =>
    have sliceTyped : ExpressionHasType semanticSource active slice.id
        (Ty.arraySlice (substitution.apply base)) := by
      rw [← sliceTypeEq]
      exact head
    exact ⟨.toArray sliceTyped view,
      TypeAdmissible.array (sliceTyped.type_admissible.arraySlice_base.viewElement view)⟩

/-- A memref, `.elementRef` of the array and the index at the memref of the
array's element, has its raw type, which is admissible, once the array, a
memory array once resolved, and its index are typed in the final source, with
an index type that finalization admits: the two arguments of `lidx(a, i)`. -/
theorem elementRef_formType
    {semanticSource : TypedSource} {active : SourceSemantics.Context}
    {substitution : Substitution} {state : State} {array index : InferredExpression}
    {element : Ty}
    (resolved : state.resolve array.type = Ty.array element)
    (extension : substitution.SemanticallyExtends state.inference.substitution)
    (argumentsTyped : ExpressionsHaveTypes semanticSource active ([array, index].map (·.id))
      ([array, index].map fun argument => substitution.apply argument.type))
    (indexFits : Detail.arrayIndexFits (substitution.apply index.type) = true) :
    ExpressionFormHasRawType semanticSource active
        ((ExpressionForm.elementRef array.id index.id).applySubstitution substitution)
        (substitution.apply (Ty.memref element)) (.ordinary []) ∧
      TypeAdmissible active (substitution.apply (Ty.memref element)) := by
  have arrayTypeEq : substitution.apply array.type =
      Ty.array (substitution.apply element) := by
    rw [← extension array.type]
    change substitution.apply (state.resolve array.type) = _
    rw [resolved]
    rfl
  cases argumentsTyped with
  | cons arrayHead rest =>
    cases rest with
    | cons indexHead _ =>
      have arrayTyped : ExpressionHasType semanticSource active array.id
          (Ty.array (substitution.apply element)) := by
        rw [← arrayTypeEq]
        exact arrayHead
      exact ⟨.elementRef arrayTyped indexHead (arrayIndexType_of_fits indexFits),
        TypeAdmissible.memref arrayTyped.type_admissible.array_element⟩
/-- A trait method's call, `.methodCall` of its trait and method at its arguments, has its raw type,
the product of its method's result types at its trait's arguments, which is admissible, once its
arguments are typed at the method's parameter types there and its requirements prove the trait
there and the method's `where` predicates, all under the final substitution. -/
theorem traitMethodCall_formType
    {semanticSource : TypedSource} {active : SourceSemantics.Context}
    {substitution : Substitution}
    {signature : ProgramTraitSignature} {method : ProgramTraitMethodSignature}
    {traitArguments : List Ty} {predicates : List ProgramPredicate}
    {arguments : List InferredExpression} {requirements : List RequirementId}
    (catalog : SignatureCatalogWellFormed active.signatures)
    (binders : TypeParameterBindersWellFormed active)
    (residual : active.residualTypeVariables = true)
    (range : SubstitutionRangeAdmissible active substitution)
    (signatureMember : signature ∈ active.signatures.traits)
    (methodUnique : signature.methods.filter
      (fun candidate => candidate.name == method.name) = [method])
    (typeParametersNil : method.typeParameters = [])
    (lengthEq : traitArguments.length = signature.parameters.length)
    (variables : ∀ type ∈ traitArguments, ∃ metavariable, type = .variable metavariable)
    (predicatesEq : Detail.traitMethodCallPredicates signature method traitArguments =
      some predicates)
    (evidence : RequirementSequenceProves active requirements
      (predicates.map (TypedTraitResolution.applySubstitution substitution)))
    (argumentsTyped : ExpressionsHaveTypes semanticSource active (arguments.map (·.id))
      ((method.parameterTypes.map
        (ParameterSubstitution.apply (signature.parameters.zip traitArguments))).map
          substitution.apply)) :
    ExpressionFormHasRawType semanticSource active
        ((ExpressionForm.methodCall signature.id method.name []
          (arguments.map (·.id))).applySubstitution substitution)
        (substitution.apply (Ty.productMany (method.returnTypes.map
          (ParameterSubstitution.apply (signature.parameters.zip traitArguments)))))
        (.ordinary requirements) ∧
      TypeAdmissible active (substitution.apply (Ty.productMany (method.returnTypes.map
        (ParameterSubstitution.apply (signature.parameters.zip traitArguments))))) := by
  have signatureWellFormed := catalog.traits_semantic signature signatureMember
  have methodFiltered : method ∈
      signature.methods.filter (fun candidate => candidate.name == method.name) := by
    rw [methodUnique]
    simp
  have methodMem : method ∈ signature.methods := (List.mem_filter.mp methodFiltered).1
  have methodWellFormed := signatureWellFormed.methods method methodMem
  have methodReturnTypes := methodWellFormed.return_types
  rw [typeParametersNil, List.append_nil] at methodReturnTypes
  have innerExact : SourceSemantics.ParameterSubstitution.Exact
      (signature.parameters.zip traitArguments) signature.parameters :=
    StructuralSubstitution.ParameterSubstitution.exact_zip
      signatureWellFormed.parameters_nodup (Nat.le_of_eq lengthEq.symm)
  have returnCompose :=
    FlexibleSubstitution.TypesWellScoped.applyFlexible_composeParameters
      (context := signatureContext active.signatures signature.id signature.parameters
        (signature.wherePredicates ++ method.wherePredicates))
      substitution _ innerExact
      (StructuralSubstitution.TypesWellFormed.toTypesWellScoped methodReturnTypes)
  have rangeEq : FlexibleSubstitution.ParameterSubstitution.mapRange substitution
        (signature.parameters.zip traitArguments) =
      signature.parameters.zip (traitArguments.map substitution.apply) :=
    FlexibleSubstitution.ParameterSubstitution.mapRange_zip substitution _ _
  have resultEq : substitution.apply (Ty.productMany (method.returnTypes.map
        (ParameterSubstitution.apply (signature.parameters.zip traitArguments)))) =
      Ty.productMany ((method.returnTypes.map
        (ParameterSubstitution.apply (signature.parameters.zip traitArguments))).map
          substitution.apply) :=
    Substitution.apply_productMany _ _
  cases traitArguments with
  | nil => simp [Detail.traitMethodCallPredicates] at predicatesEq
  | cons subject rest =>
    simp only [Detail.traitMethodCallPredicates, Option.some.injEq] at predicatesEq
    subst predicatesEq
    have profile : MethodProfileInstantiates active signature.id method.name subject rest []
        (method.parameterTypes.map
          (ParameterSubstitution.apply (signature.parameters.zip (subject :: rest))))
        (method.returnTypes.map
          (ParameterSubstitution.apply (signature.parameters.zip (subject :: rest))))
        ({ trait := .declaration signature.id, subject, arguments := rest } ::
          method.wherePredicates.map
            (ProgramPredicate.applyParameters (signature.parameters.zip (subject :: rest)))) :=
      MethodProfileInstantiates.of_typeParameters_nil signatureMember rfl
        (by simpa using lengthEq.symm) methodUnique typeParametersNil
    have mapped := FlexibleSubstitution.MethodProfileInstantiates.applySubstitution_signatures
      (substitution := substitution) catalog rfl profile
    refine ⟨?_, ?_⟩
    · rw [resultEq]
      exact .methodCall mapped evidence argumentsTyped
    · -- The result is the method's result types at the trait's arguments after the substitution,
      -- each of them admissible.
      have composedEq : (method.returnTypes.map
            (ParameterSubstitution.apply (signature.parameters.zip (subject :: rest)))).map
              substitution.apply =
          method.returnTypes.map (ParameterSubstitution.apply
            (signature.parameters.zip ((subject :: rest).map substitution.apply))) := by
        rw [← rangeEq, ← returnCompose]
      have outerExact : SourceSemantics.ParameterSubstitution.Exact
          (signature.parameters.zip ((subject :: rest).map substitution.apply))
          signature.parameters :=
        StructuralSubstitution.ParameterSubstitution.exact_zip
          signatureWellFormed.parameters_nodup (by
            rw [List.length_map]
            exact Nat.le_of_eq lengthEq.symm)
      have outerRange : SourceSemantics.ParameterSubstitution.RangeAdmissible active
          (signature.parameters.zip ((subject :: rest).map substitution.apply)) := by
        intro parameter replacement entry
        have replacementMember := (List.of_mem_zip entry).2
        obtain ⟨original, originalMember, rfl⟩ := List.mem_map.mp replacementMember
        obtain ⟨metavariable, rfl⟩ := variables original originalMember
        cases found : substitution.lookup? metavariable with
        | none =>
          simp only [Substitution.apply, found, Option.getD_none]
          exact TypeAdmissible.variableOfResidual binders residual metavariable
        | some type =>
          simp only [Substitution.apply, found, Option.getD_some]
          exact range metavariable type (Substitution.lookup?_eq_some_mem found)
      have returnsScoped : TypeWellScoped
          (signatureContext active.signatures signature.id signature.parameters
            (signature.wherePredicates ++ method.wherePredicates)) []
          (Ty.productMany method.returnTypes) :=
        StructuralSubstitution.TypesWellScoped.productMany
          (StructuralSubstitution.TypesWellFormed.toTypesWellScoped methodReturnTypes)
      have admissible := StructuralSubstitution.TypeWellScoped.applyParametersAdmissibleTo
        (source := signatureContext active.signatures signature.id signature.parameters
          (signature.wherePredicates ++ method.wherePredicates)) (target := active)
        _ outerExact outerRange rfl binders returnsScoped
      rw [StructuralSubstitution.apply_productMany] at admissible
      rw [resultEq, composedEq]
      exact admissible


/-- A load, `.memrefLoad` of the memref at its element, has its raw type, which
is admissible, once the memref, a memref once resolved, is typed in the final
source: the one argument of `CanStore.load(r)`. -/
theorem memrefLoad_formType
    {semanticSource : TypedSource} {active : SourceSemantics.Context}
    {substitution : Substitution} {state : State} {reference : InferredExpression}
    {element : Ty}
    (resolved : state.resolve reference.type = Ty.memref element)
    (extension : substitution.SemanticallyExtends state.inference.substitution)
    (argumentsTyped : ExpressionsHaveTypes semanticSource active ([reference].map (·.id))
      ([reference].map fun argument => substitution.apply argument.type)) :
    ExpressionFormHasRawType semanticSource active
        ((ExpressionForm.memrefLoad reference.id).applySubstitution substitution)
        (substitution.apply element) (.ordinary []) ∧
      TypeAdmissible active (substitution.apply element) := by
  have referenceTypeEq : substitution.apply reference.type =
      Ty.memref (substitution.apply element) := by
    rw [← extension reference.type]
    change substitution.apply (state.resolve reference.type) = _
    rw [resolved]
    rfl
  cases argumentsTyped with
  | cons head _ =>
    have referenceTyped : ExpressionHasType semanticSource active reference.id
        (Ty.memref (substitution.apply element)) := by
      rw [← referenceTypeEq]
      exact head
    exact ⟨.memrefLoad referenceTyped, referenceTyped.type_admissible.memref_referenced⟩

/-- A store, `.memrefStore` of the memref and the value at `()`, has its raw
type, which is admissible, once the memref, a memref once resolved, and the
value are typed in the final source, the value's type unified with the memref's
element: the two arguments of `CanStore.store(r, v)`. -/
theorem memrefStore_formType
    {semanticSource : TypedSource} {active : SourceSemantics.Context}
    {substitution : Substitution} {state unified : State} {reference value : InferredExpression}
    {element : Ty}
    (resolved : state.resolve reference.type = Ty.memref element)
    (extension : substitution.SemanticallyExtends state.inference.substitution)
    (unification : Detail.unify state value.type element = .ok unified)
    (unifiedExtension : substitution.SemanticallyExtends unified.inference.substitution)
    (argumentsTyped : ExpressionsHaveTypes semanticSource active ([reference, value].map (·.id))
      ([reference, value].map fun argument => substitution.apply argument.type)) :
    ExpressionFormHasRawType semanticSource active
        ((ExpressionForm.memrefStore reference.id value.id).applySubstitution substitution)
        (substitution.apply Ty.unit) (.ordinary []) ∧
      TypeAdmissible active (substitution.apply Ty.unit) := by
  have referenceTypeEq : substitution.apply reference.type =
      Ty.memref (substitution.apply element) := by
    rw [← extension reference.type]
    change substitution.apply (state.resolve reference.type) = _
    rw [resolved]
    rfl
  have valueTypeEq : substitution.apply value.type = substitution.apply element := by
    have leftEq := unifiedExtension value.type
    have rightEq := unifiedExtension element
    rw [← leftEq, ← rightEq]
    exact congrArg substitution.apply (Detail.unify_resolve_eq unification)
  cases argumentsTyped with
  | cons referenceHead rest =>
    cases rest with
    | cons valueHead _ =>
      have referenceTyped : ExpressionHasType semanticSource active reference.id
          (Ty.memref (substitution.apply element)) := by
        rw [← referenceTypeEq]
        exact referenceHead
      have valueTyped : ExpressionHasType semanticSource active value.id
          (substitution.apply element) := by
        rw [← valueTypeEq]
        exact valueHead
      exact ⟨.memrefStore referenceTyped valueTyped,
        TypeAdmissible.builtin referenceTyped.type_admissible.binders .unit⟩

/-- A field read types its base, inferred with no expected type, from the base's own retained
subtree, and records the struct's field or the array's length (`FieldReadRecord`). -/
theorem actualFieldRead_typing {fuel : Nat}
    (recursive : ActualInferExprFuelRetainedSoundness fuel)
    {wholeContext inferenceContext : Frontend.SourceInference.Context}
    {wholeReturn : Ty} {expression base : Syntax.Expr} {dot : Syntax.SourceSpan}
    {name : Syntax.Identifier} {expected : Option Ty}
    {initial allocated resultState evidenceState : State} {id : ExpressionId}
    {inferred : InferredExpression} {roots : List NodeId}
    {finalized : Frontend.SourceInference.Result}
    {semanticSource : TypedSource}
    {frames : List InitializedLetBinding}
    {semanticContext : SourceSemantics.Context}
    (expressionEq : expression.value = .field base dot name)
    (allocationEq : initial.allocateExpressionId = (id, allocated))
    (nonconstructor : Detail.constructorCalleeCandidates inferenceContext allocated expression = .ok [])
    (notBuiltin : Detail.qualifiedValueReference? inferenceContext allocated expression = none)
    (success : Detail.inferExprFuel (fuel + 1) inferenceContext expression expected initial =
      .ok (inferred, resultState))
    (resources : FinalInferenceResources wholeContext wholeReturn evidenceState roots finalized)
    (interfaces : ExecutableCoercionInterfaces.SourceInterfaces wholeContext.signatures
      finalized.solvedRequirements finalized.typedSource)
    (resultSubstitutionExtension : finalized.substitution.SemanticallyExtends
      resultState.inference.substitution)
    (signaturesEq : inferenceContext.signatures = wholeContext.signatures)
    (ownerEq : inferenceContext.scope.genericOwner = wholeContext.scope.genericOwner)
    (typeParametersEq : inferenceContext.typeParameters = wholeContext.typeParameters)
    (assumptionsEq : inferenceContext.assumptions = wholeContext.assumptions)
    (signatureFormation : ProgramSignatureFormationValidated inferenceContext.signatures)
    (functionsCanonical : ∀ candidate ∈ inferenceContext.signatures.functions,
      candidate.scheme.body = .function
        (Ty.productMany candidate.parameterTypes)
        (Ty.productMany candidate.returnTypes))
    (catalog : SignatureCatalogWellFormed inferenceContext.signatures)
    (canonical : SignatureParametersWellFormed inferenceContext.scope.genericOwner
      inferenceContext.typeParameters)
    (invariant : RecursiveExpressionInvariant wholeContext finalized initial semanticContext)
    (actual : ActualContext wholeContext finalized frames semanticContext)
    (allocatedInvariant : RecursiveExpressionInvariant wholeContext finalized allocated semanticContext)
    (allocatedOperational : ActualStateInvariant allocated (evidenceState.toTypedSource roots))
    (allocatedExpected : ∀ type ∈ expected, type.VariablesBelow allocated.inference.next)
    (finalPreserved : ProperDescendantsPreserved finalized.substitution
      (resultState.toTypedSource roots) finalized.typedSource (.expression inferred.id))
    (rawProper : RawProperDescendantsPreserved (resultState.toTypedSource roots)
      (evidenceState.toTypedSource roots) (.expression inferred.id))
    (integerPatternsSubset : resultState.integerPatterns ⊆ evidenceState.integerPatterns)
    (integerLiteralsSubset : resultState.integerLiterals ⊆ evidenceState.integerLiterals)
    (requirementsSubset : resultState.requirements ⊆ evidenceState.requirements)
    (retained : ExpressionRequirementsRetainedAt
      (resultState.toTypedSource roots) finalized.typedSource inferred.id)
    (coercionsRetained : ExpressionCoercionPrimariesRetainedAt
      (resultState.toTypedSource roots) finalized.typedSource inferred.id)
    (childrenRetained : ExpressionDirectChildrenRetainedAt
      (resultState.toTypedSource roots) finalized.typedSource inferred.id)
    (covered : TemplateScopeCovered finalized.typedSource semanticContext (.expression inferred.id))
    (semanticPreserved : ProperDescendantsPreserved finalized.substitution
      (resultState.toTypedSource roots) semanticSource (.expression inferred.id))
    (actualCovered : ActualContext.Covers finalized frames (.expression inferred.id)) :
    ExpressionTypingBase (resultState.toTypedSource roots) semanticSource
      semanticContext finalized.substitution inferred := by
  obtain ⟨arrayResult, arrayState, recordedType, recordedForm, baseSuccess, read, recorded⟩ :=
    Detail.inferExprFuel_success_fieldRead_facts expressionEq allocationEq nonconstructor notBuiltin
      success
  have baseExpected : ∀ type ∈ (none : Option Ty), type.VariablesBelow allocated.inference.next := by
    intro _ member
    simp at member
  have properties := Detail.inferExprFuel_inferenceProperties allocatedInvariant.ready
    signatureFormation functionsCanonical baseExpected baseSuccess
  have expectedAtBase : ∀ type ∈ expected, type.VariablesBelow arrayState.inference.next :=
    fun type member => (allocatedExpected type member).weaken properties.1.next_le
  have recording := Detail.recordExpressionWithExpected_inferenceProperties
    properties.2.1 (read.type_variablesBelow properties.2.1 signatureFormation properties.2.2)
    expectedAtBase recorded
  have baseExtension := resultSubstitutionExtension.trans recording.1.substitution_extends
  have baseToParent : TypingSourceExtends (arrayState.toTypedSource roots)
      (resultState.toTypedSource roots) :=
    ⟨Detail.recordExpressionWithExpected_preserves_owner recorded,
      recordExpressionWithExpected_success_nodesPrefix recorded⟩
  obtain ⟨_, contains⟩ := recordExpressionWithExpected_success_containsExpression recorded roots
  have edge : DirectChild (resultState.toTypedSource roots)
      (.expression inferred.id) (.expression arrayResult.id) := by
    refine ⟨.expression _, ⟨contains.1, rfl⟩, ?_⟩
    simp [nodeChildIds, Node.references, read.references_eq]
  have finalEdge := childrenRetained edge
  have childFinal := (finalPreserved.childSubtree edge).monoBefore baseToParent
  have childSemantic := (semanticPreserved.childSubtree edge).monoBefore baseToParent
  have childPatterns : arrayState.integerPatterns ⊆ evidenceState.integerPatterns := by
    rw [← recordExpressionWithExpected_integerPatterns_eq recorded]
    exact integerPatternsSubset
  have childLiterals : arrayState.integerLiterals ⊆ evidenceState.integerLiterals := by
    rw [← Detail.recordExpressionWithExpected_integerLiterals_eq recorded]
    exact integerLiteralsSubset
  have childRequirements := List.Subset.trans
    (Detail.recordExpressionWithExpected_requirements_subset recorded) requirementsSubset
  have baseTyped := actualInferExprFuelFinalSubtreeSoundness_of_retainedSoundness recursive
    baseSuccess resources interfaces baseExtension signaturesEq ownerEq typeParametersEq
    assumptionsEq signatureFormation functionsCanonical catalog canonical allocatedInvariant actual
    allocatedOperational baseExpected (by intro _ member; simp at member)
    childSemantic childFinal
    ((rawProper.childSubtree edge).monoBefore baseToParent).proper childPatterns childLiterals
    childRequirements (covered.expressionChild resources.graph_closed finalEdge)
    (actualCovered.directChild finalEdge)
  cases read with
  | length _ _ resolved =>
      have formType := arrayLength_formType resolved baseExtension (.cons baseTyped (.nil _))
      have rawAdmissible : TypeAdmissible semanticContext
          (finalized.substitution.apply (.fixed .uint256)) :=
        TypeAdmissible.builtin
          (invariant.typeParameterBinders (by simpa only [ownerEq, typeParametersEq] using canonical))
          (.fixed .uint256)
      exact recordExpressionWithExpected_success_expressionTypingBase_actual resources interfaces
        recorded resultSubstitutionExtension requirementsSubset retained coercionsRetained
        catalog signaturesEq invariant formType rawAdmissible covered
  | member found =>
      have semanticSignaturesEq : semanticContext.signatures = inferenceContext.signatures :=
        invariant.signatures_eq_whole.trans signaturesEq.symm
      obtain ⟨formType, rawAdmissible⟩ := member_formType
        (by rw [semanticSignaturesEq]; exact catalog) semanticSignaturesEq.symm found baseExtension
        baseTyped
      exact recordExpressionWithExpected_success_expressionTypingBase_actual resources interfaces
        recorded resultSubstitutionExtension requirementsSubset retained coercionsRetained
        catalog signaturesEq invariant formType rawAdmissible covered

theorem actualInferExprFuelRetainedSoundness_field_constructor {fuel : Nat}
    (recursive : ActualInferExprFuelRetainedSoundness fuel) :
  ∀ {wholeContext inferenceContext : Frontend.SourceInference.Context}
    {wholeReturn : Ty} {expression base : Syntax.Expr} {dot : Syntax.SourceSpan} {name : Syntax.Identifier} {expected : Option Ty}
    {initial resultState evidenceState : State}
    {inferred : InferredExpression} {roots : List NodeId}
    {finalized : Frontend.SourceInference.Result}
    {semanticSource : TypedSource}
    {frames : List InitializedLetBinding}
    {semanticContext : SourceSemantics.Context},
    expression.value = .field base dot name →
    Detail.inferExprFuel (fuel + 1) inferenceContext expression expected initial =
        .ok (inferred, resultState) →
    FinalInferenceResources wholeContext wholeReturn evidenceState roots
      finalized →
    ExecutableCoercionInterfaces.SourceInterfaces wholeContext.signatures
      finalized.solvedRequirements finalized.typedSource →
    finalized.substitution.SemanticallyExtends
      resultState.inference.substitution →
    inferenceContext.signatures = wholeContext.signatures →
    inferenceContext.scope.genericOwner = wholeContext.scope.genericOwner →
    inferenceContext.typeParameters = wholeContext.typeParameters →
    inferenceContext.assumptions = wholeContext.assumptions →
    ProgramSignatureFormationValidated inferenceContext.signatures →
    (∀ candidate ∈ inferenceContext.signatures.functions,
      candidate.scheme.body = .function
        (Ty.productMany candidate.parameterTypes)
        (Ty.productMany candidate.returnTypes)) →
    SignatureCatalogWellFormed inferenceContext.signatures →
    SignatureParametersWellFormed inferenceContext.scope.genericOwner
      inferenceContext.typeParameters →
    RecursiveExpressionInvariant wholeContext finalized initial
      semanticContext →
    ActualContext wholeContext finalized frames semanticContext →
    ActualStateInvariant initial (evidenceState.toTypedSource roots) →
    (∀ expectedType ∈ expected,
      expectedType.VariablesBelow initial.inference.next) →
    (∀ expectedType ∈ expected,
      TypeAdmissible semanticContext (finalized.substitution.apply expectedType)) →
    ProperDescendantsPreserved finalized.substitution
      (resultState.toTypedSource roots) finalized.typedSource
      (.expression inferred.id) →
    RawProperDescendantsPreserved (resultState.toTypedSource roots)
      (evidenceState.toTypedSource roots) (.expression inferred.id) →
    resultState.integerPatterns ⊆ evidenceState.integerPatterns →
    resultState.integerLiterals ⊆ evidenceState.integerLiterals →
    resultState.requirements ⊆ evidenceState.requirements →
    ExpressionRequirementsRetainedAt
      (resultState.toTypedSource roots) finalized.typedSource inferred.id →
    ExpressionCoercionPrimariesRetainedAt
      (resultState.toTypedSource roots) finalized.typedSource inferred.id →
    ExpressionOperatorSiteRetainedAt
      (resultState.toTypedSource roots) finalized.typedSource inferred.id →
    ExpressionDirectChildrenRetainedAt
      (resultState.toTypedSource roots) finalized.typedSource inferred.id →
    TemplateScopeCovered finalized.typedSource semanticContext
      (.expression inferred.id) →
    ProperDescendantsPreserved finalized.substitution (resultState.toTypedSource roots)
      semanticSource (.expression inferred.id) →
    ActualContext.Covers finalized frames (.expression inferred.id) →
    ExpressionTypingBase (resultState.toTypedSource roots) semanticSource
      semanticContext finalized.substitution inferred := by
  intro wholeContext inferenceContext wholeReturn expression base dot name expected initial
    resultState evidenceState inferred roots finalized semanticSource frames semanticContext expressionEq success
    resources interfaces extension signaturesEq ownerEq typeParametersEq assumptionsEq formation functions catalog canonical
    invariant actual operational expectedBelow _expectedAdmissible final raw patterns literals requirements retained
    coercionsRetained _operatorsRetained childrenRetained covered semantic actualCovered
  generalize allocationEq : initial.allocateExpressionId = allocatedPair
  obtain ⟨id, allocated⟩ := allocatedPair
  have allocatedInvariant := invariant.allocateExpressionId allocationEq
  have allocatedOperational := operational.allocateExpressionId allocationEq
  have allocatedExpected : ∀ type ∈ expected, type.VariablesBelow allocated.inference.next := by
    rw [allocateExpressionId_inferenceNext_eq allocationEq]; exact expectedBelow
  have original := success
  unfold Detail.inferExprFuel at success
  simp only [allocationEq, expressionEq, bind, Except.bind] at success
  cases discovery : Detail.constructorCalleeCandidates inferenceContext allocated expression with
  | error error => simp [discovery] at success
  | ok candidates =>
    cases candidates with
    | nil =>
      cases builtinResult : Detail.qualifiedValueReference? inferenceContext allocated expression with
      | some found =>
        rcases found with ⟨reference, function | signature⟩
        · exact recordBuiltinFunctionReference_expressionTypingBase_selected resources interfaces
            (Detail.inferExprFuel_success_fieldBuiltin_facts expressionEq allocationEq discovery
              builtinResult original)
            extension requirements retained coercionsRetained catalog signaturesEq
            (by simpa only [ownerEq, typeParametersEq] using canonical) invariant covered
        · exact recordDeclarationReference_expressionTypingBase_actual resources interfaces
            (Detail.inferExprFuel_success_fieldDeclaration_record expressionEq allocationEq discovery
              builtinResult original)
            (Detail.qualifiedValueReference?_declaration_member builtinResult)
            extension requirements retained coercionsRetained catalog signaturesEq
            (by simpa only [ownerEq, typeParametersEq] using canonical) invariant covered
      | none =>
        exact actualFieldRead_typing recursive expressionEq allocationEq discovery builtinResult
          original resources interfaces extension signaturesEq ownerEq typeParametersEq assumptionsEq
          formation functions catalog canonical invariant actual allocatedInvariant
          allocatedOperational allocatedExpected final raw patterns literals requirements retained
          coercionsRetained childrenRetained covered semantic actualCovered
    | cons first rest =>
      obtain ⟨dataType, constructor⟩ := first
      cases rest with
      | cons second tail => simp [discovery] at success
      | nil =>
        simp only [discovery] at success
        have members := Detail.constructorCalleeCandidates_success_members discovery dataType constructor (by simp)
        generalize fresh : Detail.freshDataConstructorInstantiation dataType constructor allocated = pair at success
        obtain ⟨instantiation, constructorState⟩ := pair
        exact actualFreshConstructorApplication_typing recursive members.1 members.2 fresh success resources interfaces
          extension signaturesEq ownerEq typeParametersEq assumptionsEq formation functions catalog canonical allocatedInvariant actual
          allocatedOperational allocatedExpected semantic final raw patterns literals requirements retained coercionsRetained
          childrenRetained covered actualCovered

end Solcore.SourceSemantics.SourceInferenceSoundness
end

section
-- leanmerge: from Solcore.SourceSemantics.SourceInferenceSelectedIndirectCall
/-! The actual indirect-call trace preserves earlier arguments while inferring
its callee, then records both coercion paths on the call. Each child is typed
from its own retained subtree and the actual scope after argument inference. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 2400000
namespace Solcore.SourceSemantics.SourceInferenceSoundness
open Frontend Frontend.SourceInference TypeSystem

private def indirectMetadata (state : State) :=
  (state.owner, state.integerPatterns, state.integerLiterals)

private theorem unify_indirectMetadata {state next : State} {left right : Ty}
    (success : Detail.unify state left right = .ok next) :
    indirectMetadata next = indirectMetadata state := by
  unfold Detail.unify at success
  cases unified : state.inference.unify left right <;>
    simp [Detail.liftUnification, unified, bind, Except.bind] at success
  cases success
  rfl

private theorem withExpected_indirectMetadata
    {context : Frontend.SourceInference.Context} {state : State} {actual : InferredExpression}
    {expected : Option Ty} {result : Detail.ExpectationResult}
    (success : Detail.withExpected context state actual expected = .ok result) :
    indirectMetadata result.state = indirectMetadata state := by
  apply Prod.ext
  · exact congrArg State.Header.owner (Detail.SelectedMetadata.withExpected_state_header success)
  · exact Prod.ext (Detail.SelectedMetadata.withExpected_integerPatterns_eq success)
      (Detail.SelectedMetadata.withExpected_integerLiterals_eq success)

theorem applyFunctionType_metadata
    {context : Frontend.SourceInference.Context} {call : ExpressionId} {calleeType : Ty}
    {arguments : List InferredExpression} {expected : Option Ty}
    {state : State} {result : Detail.IndirectApplicationResult}
    (success : Detail.applyFunctionType context call calleeType arguments expected state = .ok result) :
    result.state.owner = state.owner ∧ result.state.integerPatterns = state.integerPatterns ∧
      result.state.integerLiterals = state.integerLiterals := by
  have metadata : indirectMetadata result.state = indirectMetadata state := by
    rcases Detail.applyFunctionType_success_facts success with known | fresh
    · obtain ⟨parameter, resultType, fittedArgument, fittedResult, _, argumentSuccess, outputSuccess, rfl⟩ := known
      exact (withExpected_indirectMetadata outputSuccess).trans (withExpected_indirectMetadata argumentSuccess)
    · obtain ⟨resultType, freshState, unifiedState, fittedResult, _, freshEq, unifySuccess, outputSuccess, rfl⟩ := fresh
      have freshMetadata : indirectMetadata freshState = indirectMetadata state := by
        have stateEq : state.fresh.2 = freshState := congrArg Prod.snd freshEq
        rw [← stateEq]
        rfl
      exact (withExpected_indirectMetadata outputSuccess).trans ((unify_indirectMetadata unifySuccess).trans freshMetadata)
  exact ⟨congrArg Prod.fst metadata, congrArg (fun row => row.2.1) metadata,
    congrArg (fun row => row.2.2) metadata⟩

theorem actualIndirectCall_typing {fuel : Nat}
    (recursive : ∀ smaller, smaller < fuel + 1 → ActualInferExprFuelRetainedSoundness smaller) :
  ∀ {hinted : Option (List Ty × State)} {wholeContext inferenceContext : Frontend.SourceInference.Context}
    {wholeReturn : Ty} {expression calleeSource : Syntax.Expr} {expected : Option Ty}
    {argumentSources : List Syntax.Expr} {arguments : List InferredExpression}
    {callee : InferredExpression} {call : ExpressionId}
    {application : Detail.IndirectApplicationResult}
    {initial argumentState calleeState resultState evidenceState : State}
    {inferred : InferredExpression} {roots : List NodeId}
    {finalized : Frontend.SourceInference.Result}
    {semanticSource : TypedSource}
    {frames : List InitializedLetBinding}
    {semanticContext : SourceSemantics.Context},
    HintedArgumentsReady fuel hinted initial argumentSources.length finalized semanticContext →
    Detail.argumentsWithHints hinted (Detail.inferExprsFuel fuel inferenceContext argumentSources initial)
      (fun hints start => Detail.inferConstructorArgumentsFuel fuel inferenceContext argumentSources
        hints start) = .ok (arguments, argumentState) →
    Detail.inferExprFuel fuel inferenceContext calleeSource none argumentState = .ok (callee, calleeState) →
    Detail.applyFunctionType inferenceContext call callee.type arguments expected calleeState = .ok application →
    Detail.recordIndirectCall expression callee arguments application = (inferred, resultState) →
    FinalInferenceResources wholeContext wholeReturn evidenceState roots
      finalized →
    ExecutableCoercionInterfaces.SourceInterfaces wholeContext.signatures
      finalized.solvedRequirements finalized.typedSource →
    finalized.substitution.SemanticallyExtends
      resultState.inference.substitution →
    inferenceContext.signatures = wholeContext.signatures →
    inferenceContext.scope.genericOwner = wholeContext.scope.genericOwner →
    inferenceContext.typeParameters = wholeContext.typeParameters →
    inferenceContext.assumptions = wholeContext.assumptions →
    ProgramSignatureFormationValidated inferenceContext.signatures →
    (∀ candidate ∈ inferenceContext.signatures.functions,
      candidate.scheme.body = .function
        (Ty.productMany candidate.parameterTypes)
        (Ty.productMany candidate.returnTypes)) →
    SignatureCatalogWellFormed inferenceContext.signatures →
    SignatureParametersWellFormed inferenceContext.scope.genericOwner
      inferenceContext.typeParameters →
    RecursiveExpressionInvariant wholeContext finalized initial
      semanticContext →
    ActualContext wholeContext finalized frames semanticContext →
    ActualStateInvariant initial (evidenceState.toTypedSource roots) →
    (∀ expectedType ∈ expected,
      expectedType.VariablesBelow initial.inference.next) →
    (∀ expectedType ∈ expected,
      TypeAdmissible semanticContext (finalized.substitution.apply expectedType)) →
    ProperDescendantsPreserved finalized.substitution
      (resultState.toTypedSource roots) finalized.typedSource
      (.expression inferred.id) →
    RawProperDescendantsPreserved (resultState.toTypedSource roots)
      (evidenceState.toTypedSource roots) (.expression inferred.id) →
    resultState.integerPatterns ⊆ evidenceState.integerPatterns →
    resultState.integerLiterals ⊆ evidenceState.integerLiterals →
    resultState.requirements ⊆ evidenceState.requirements →
    ExpressionRequirementsRetainedAt
      (resultState.toTypedSource roots) finalized.typedSource inferred.id →
    ExpressionCoercionPrimariesRetainedAt
      (resultState.toTypedSource roots) finalized.typedSource inferred.id →
    ExpressionOperatorSiteRetainedAt
      (resultState.toTypedSource roots) finalized.typedSource inferred.id →
    ExpressionDirectChildrenRetainedAt
      (resultState.toTypedSource roots) finalized.typedSource inferred.id →
    TemplateScopeCovered finalized.typedSource semanticContext
      (.expression inferred.id) →
    ProperDescendantsPreserved finalized.substitution (resultState.toTypedSource roots)
      semanticSource (.expression inferred.id) →
    ActualContext.Covers finalized frames (.expression inferred.id) →
    ExpressionTypingBase (resultState.toTypedSource roots) semanticSource
      semanticContext finalized.substitution inferred := by
  intro hinted wholeContext inferenceContext wholeReturn expression calleeSource expected argumentSources arguments
    callee call application initial argumentState calleeState resultState evidenceState
    inferred roots finalized semanticSource frames semanticContext hintsReady argumentsSuccess calleeSuccess applicationSuccess
    recording resources interfaces resultSubstitutionExtension signaturesEq ownerEq
    typeParametersEq assumptionsEq signatureFormation functionsCanonical catalog canonical invariant
    actual operational expectedBelow expectedAdmissible finalPreserved rawProper integerPatternsSubset
    integerLiteralsSubset requirementsSubset retained coercionsRetained _operatorsRetained childrenRetained covered
    semanticPreserved actualCovered
  have inferredEq : inferred = application.result := by
    have same := congrArg Prod.fst recording
    simpa only [Detail.recordIndirectCall_fst] using same.symm
  subst inferred
  have argumentProperties := hintsReady.inferenceProperties invariant.ready
    signatureFormation functionsCanonical argumentsSuccess
  have calleeProperties := Detail.inferExprFuel_inferenceProperties argumentProperties.2.1
    signatureFormation functionsCanonical (by simp) calleeSuccess
  have argumentsBelow : ∀ argument ∈ arguments, argument.type.VariablesBelow calleeState.inference.next :=
    fun argument member => (argumentProperties.2.2 argument member).weaken calleeProperties.1.next_le
  have expectedAtCallee : ∀ type ∈ expected, type.VariablesBelow calleeState.inference.next :=
    fun type member => (expectedBelow type member).weaken (argumentProperties.1.trans calleeProperties.1).next_le
  have applicationProperties := Detail.applyFunctionType_inferenceProperties
    calleeProperties.2.1 calleeProperties.2.2 argumentsBelow expectedAtCallee applicationSuccess
  have recordProperties := Detail.recordIndirectCall_inferenceProperties expression callee arguments application
    applicationProperties.2.1 applicationProperties.2.2
  rw [recording] at recordProperties
  have applicationExtension := resultSubstitutionExtension.trans recordProperties.1.substitution_extends
  have calleeExtension := applicationExtension.trans applicationProperties.1.substitution_extends
  have argumentExtension := calleeExtension.trans calleeProperties.1.substitution_extends
  have argumentInvariant := invariant.ofArguments signatureFormation functionsCanonical hintsReady.frame
    hintsReady.below argumentExtension argumentsSuccess
  have argumentOperational := operational.ofArguments hintsReady.frame argumentsSuccess
    argumentProperties.1.next_le
  have argumentToCallee := inferExprFuel_success_typingSourceExtends calleeSuccess argumentInvariant.nodesBelow roots
  have metadata := applyFunctionType_metadata applicationSuccess
  have calleeToApplication : TypingSourceExtends (calleeState.toTypedSource roots)
      (application.state.toTypedSource roots) := by
    refine ⟨metadata.1, ?_⟩
    change calleeState.nodes <+: application.state.nodes
    rw [(Detail.applyFunctionType_occurrenceState_eq applicationSuccess).1]
    exact List.prefix_rfl
  have applicationToParent : TypingSourceExtends (application.state.toTypedSource roots)
      (resultState.toTypedSource roots) := by
    have stateEq : (Detail.recordIndirectCall expression callee arguments application).2 = resultState := congrArg Prod.snd recording
    rw [← stateEq]
    refine ⟨rfl, ?_⟩
    change application.state.nodes <+: application.state.nodes ++ [_]
    exact List.prefix_append _ _
  have calleeToParent := calleeToApplication.trans applicationToParent
  have argumentToParent := argumentToCallee.trans calleeToParent
  let callMetadata : IndirectCallResolution := {
    argumentCount := arguments.length
    argumentTypeBeforeCoercion := Ty.productMany (arguments.map (·.type))
    argumentTypeAfterCoercion := application.argumentCoercions.foldl
      (fun _ step => step.target) (Ty.productMany (arguments.map (·.type)))
    argumentCoercions := application.argumentCoercions
  }
  let callNode : ExpressionNode := {
    id := application.result.id
    span := expression.span
    type := application.result.type
    form := .call callee.id (arguments.map (·.id)) (.indirect callMetadata)
    requirements := Detail.coercionRequirements application.argumentCoercions ++
      Detail.coercionRequirements application.callCoercions
    coercions := application.callCoercions
  }
  have callContains : ContainsExpression (resultState.toTypedSource roots) application.result.id callNode := by
    have stateEq : (Detail.recordIndirectCall expression callee arguments application).2 = resultState := congrArg Prod.snd recording
    rw [← stateEq]
    exact recordExpression_containsExpression expression application.result
      (.call callee.id (arguments.map (·.id)) (.indirect callMetadata))
      (Detail.coercionRequirements application.argumentCoercions ++ Detail.coercionRequirements application.callCoercions)
      application.callCoercions application.state roots
  have calleeEdge : DirectChild (resultState.toTypedSource roots) (.expression application.result.id) (.expression callee.id) := by
    refine ⟨.expression callNode, ⟨callContains.1, rfl⟩, ?_⟩
    simp [callNode, nodeChildIds, Node.references, ExpressionForm.references]
  have argumentEdge : ∀ argument ∈ arguments,
      DirectChild (resultState.toTypedSource roots) (.expression application.result.id) (.expression argument.id) := by
    intro argument member
    refine ⟨.expression callNode, ⟨callContains.1, rfl⟩, ?_⟩
    simp only [callNode, nodeChildIds, Node.references, ExpressionForm.references, List.mem_cons]
    exact Or.inr (List.mem_map.mpr ⟨argument.id, List.mem_map.mpr ⟨argument, member, rfl⟩, rfl⟩)
  have parentPatterns : resultState.integerPatterns = application.state.integerPatterns := by
    have stateEq : (Detail.recordIndirectCall expression callee arguments application).2 = resultState := congrArg Prod.snd recording
    rw [← stateEq]
    rfl
  have parentLiterals : resultState.integerLiterals = application.state.integerLiterals := by
    have stateEq : (Detail.recordIndirectCall expression callee arguments application).2 = resultState := congrArg Prod.snd recording
    rw [← stateEq]
    rfl
  have calleePatterns : calleeState.integerPatterns ⊆ evidenceState.integerPatterns := by
    rw [← metadata.2.1, ← parentPatterns]
    exact integerPatternsSubset
  have calleeLiterals : calleeState.integerLiterals ⊆ evidenceState.integerLiterals := by
    rw [← metadata.2.2, ← parentLiterals]
    exact integerLiteralsSubset
  have calleeRequirements : calleeState.requirements ⊆ evidenceState.requirements := by
    apply List.Subset.trans (Detail.applyFunctionType_requirements_subset applicationSuccess)
    have recorded := Detail.recordIndirectCall_requirements_subset expression callee arguments application
    rw [recording] at recorded
    exact recorded.trans requirementsSubset
  have argumentsTyped := actualArgumentsFinalSubtreeSoundness
    (fun smaller less => recursive smaller (Nat.lt_trans less (Nat.lt_succ_self fuel))) hintsReady
    argumentsSuccess resources interfaces argumentExtension signaturesEq ownerEq typeParametersEq assumptionsEq
    signatureFormation functionsCanonical catalog canonical invariant actual operational
    (fun argument member => (semanticPreserved.childSubtree (argumentEdge argument member)).monoBefore argumentToParent)
    (fun argument member => (finalPreserved.childSubtree (argumentEdge argument member)).monoBefore argumentToParent)
    (fun argument member => ((rawProper.childSubtree (argumentEdge argument member)).monoBefore argumentToParent).proper)
    ((Detail.inferExprFuel_integerPatterns_subset calleeSuccess).trans calleePatterns)
    ((Detail.inferExprFuel_integerLiterals_subset calleeSuccess).trans calleeLiterals)
    ((Detail.inferExprFuel_requirements_subset calleeSuccess).trans calleeRequirements)
    (fun argument member => covered.expressionChild resources.graph_closed (childrenRetained (argumentEdge argument member)))
    (fun argument member => actualCovered.directChild (childrenRetained (argumentEdge argument member)))
  have calleeTyped := actualInferExprFuelFinalSubtreeSoundness_of_retainedSoundness
    (recursive fuel (Nat.lt_succ_self fuel)) calleeSuccess resources interfaces calleeExtension
    signaturesEq ownerEq typeParametersEq assumptionsEq signatureFormation functionsCanonical catalog canonical
    argumentInvariant actual argumentOperational (by simp) (by simp)
    ((semanticPreserved.childSubtree calleeEdge).monoBefore calleeToParent)
    ((finalPreserved.childSubtree calleeEdge).monoBefore calleeToParent)
    ((rawProper.childSubtree calleeEdge).monoBefore calleeToParent).proper
    calleePatterns calleeLiterals calleeRequirements
    (covered.expressionChild resources.graph_closed (childrenRetained calleeEdge))
    (actualCovered.directChild (childrenRetained calleeEdge))
  have activeSignaturesEq := invariant.signatures_eq_whole.trans signaturesEq.symm
  have activeCatalog : SignatureCatalogWellFormed semanticContext.signatures := by
    rw [activeSignaturesEq]
    exact catalog
  have finalSubstitutionEq := resources.substitution_eq.symm
  have finalRequirements : resultState.requirements ⊆ resources.finalState.requirements := by
    rw [resources.requirements_eq]
    exact requirementsSubset
  simpa only [finalSubstitutionEq] using
    (applyFunctionType_recordIndirectCall_typing_from_interfaces
      (solverContext := wholeContext) (later := resources.finalState)
      (base := finalizedRequirementContext wholeContext finalized)
      applicationSuccess recording calleeProperties.2.1 calleeProperties.2.2 argumentsBelow expectedAtCallee
      (by simpa only [finalSubstitutionEq] using resultSubstitutionExtension)
      finalRequirements retained coercionsRetained (by simpa only [signaturesEq] using interfaces)
      (by simpa only [finalSubstitutionEq] using argumentsTyped)
      (by simpa only [finalSubstitutionEq] using calleeTyped)
      activeCatalog activeSignaturesEq resources.solve_success resources.solved_context_eq
      resources.ledger resources.ownership invariant.signaturesEq invariant.solvedRequirementsEq
      invariant.assumptionsMono covered)

end Solcore.SourceSemantics.SourceInferenceSoundness
end

section
-- leanmerge: from Solcore.SourceSemantics.SourceInferenceSelectedNamedCall
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 2400000
namespace Solcore.SourceSemantics.SourceInferenceSoundness
open Frontend Frontend.SourceInference TypeSystem

theorem actualSelectedCall_typing {fuel : Nat}
    (recursive : ∀ smaller, smaller < fuel → ActualInferExprFuelRetainedSoundness smaller) :
  ∀ {hinted : Option (List Ty × State)} {wholeContext inferenceContext : Frontend.SourceInference.Context}
    {wholeReturn : Ty} {expression callee : Syntax.Expr} {expected : Option Ty}
    {argumentSources : List Syntax.Expr} {arguments : List InferredExpression}
    {name : String} {candidates : List ProgramFunctionSignature}
    {integerLiteralOrigins : List IntegerLiteralOrigin} {call : ExpressionId}
    {attempt : Detail.CandidateAttemptResult}
    {initial argumentState resultState evidenceState : State}
    {inferred : InferredExpression} {roots : List NodeId}
    {finalized : Frontend.SourceInference.Result}
    {semanticSource : TypedSource}
    {frames : List InitializedLetBinding}
    {semanticContext : SourceSemantics.Context},
    HintedArgumentsReady fuel hinted initial argumentSources.length finalized semanticContext →
    Detail.argumentsWithHints hinted (Detail.inferExprsFuel fuel inferenceContext argumentSources initial)
      (fun hints start => Detail.inferConstructorArgumentsFuel fuel inferenceContext argumentSources
        hints start) = .ok (arguments, argumentState) →
    Detail.selectFunctionCandidateFrom inferenceContext name candidates arguments integerLiteralOrigins
      call expected argumentState = .ok attempt →
    Detail.recordSelectedCall expression callee name arguments attempt = (inferred, resultState) →
    candidates ⊆ inferenceContext.signatures.functions →
    FinalInferenceResources wholeContext wholeReturn evidenceState roots
      finalized →
    ExecutableCoercionInterfaces.SourceInterfaces wholeContext.signatures
      finalized.solvedRequirements finalized.typedSource →
    finalized.substitution.SemanticallyExtends
      resultState.inference.substitution →
    inferenceContext.signatures = wholeContext.signatures →
    inferenceContext.scope.genericOwner = wholeContext.scope.genericOwner →
    inferenceContext.typeParameters = wholeContext.typeParameters →
    inferenceContext.assumptions = wholeContext.assumptions →
    ProgramSignatureFormationValidated inferenceContext.signatures →
    (∀ candidate ∈ inferenceContext.signatures.functions,
      candidate.scheme.body = .function
        (Ty.productMany candidate.parameterTypes)
        (Ty.productMany candidate.returnTypes)) →
    SignatureCatalogWellFormed inferenceContext.signatures →
    SignatureParametersWellFormed inferenceContext.scope.genericOwner
      inferenceContext.typeParameters →
    RecursiveExpressionInvariant wholeContext finalized initial
      semanticContext →
    ActualContext wholeContext finalized frames semanticContext →
    ActualStateInvariant initial (evidenceState.toTypedSource roots) →
    (∀ expectedType ∈ expected,
      expectedType.VariablesBelow initial.inference.next) →
    (∀ expectedType ∈ expected,
      TypeAdmissible semanticContext (finalized.substitution.apply expectedType)) →
    ProperDescendantsPreserved finalized.substitution
      (resultState.toTypedSource roots) finalized.typedSource
      (.expression inferred.id) →
    RawProperDescendantsPreserved (resultState.toTypedSource roots)
      (evidenceState.toTypedSource roots) (.expression inferred.id) →
    resultState.integerPatterns ⊆ evidenceState.integerPatterns →
    resultState.integerLiterals ⊆ evidenceState.integerLiterals →
    resultState.requirements ⊆ evidenceState.requirements →
    ExpressionRequirementsRetainedAt
      (resultState.toTypedSource roots) finalized.typedSource inferred.id →
    ExpressionCoercionPrimariesRetainedAt
      (resultState.toTypedSource roots) finalized.typedSource inferred.id →
    ExpressionOperatorSiteRetainedAt
      (resultState.toTypedSource roots) finalized.typedSource inferred.id →
    ExpressionDirectChildrenRetainedAt
      (resultState.toTypedSource roots) finalized.typedSource inferred.id →
    TemplateScopeCovered finalized.typedSource semanticContext
      (.expression inferred.id) →
    ProperDescendantsPreserved finalized.substitution (resultState.toTypedSource roots)
      semanticSource (.expression inferred.id) →
    ActualContext.Covers finalized frames (.expression inferred.id) →
    ExpressionTypingBase (resultState.toTypedSource roots) semanticSource
      semanticContext finalized.substitution inferred := by
  intro hinted wholeContext inferenceContext wholeReturn expression callee expected argumentSources arguments
    name candidates integerLiteralOrigins call attempt initial argumentState resultState evidenceState
    inferred roots finalized semanticSource frames semanticContext hintsReady argumentsSuccess selectionSuccess
    recording candidatesSubset resources interfaces resultSubstitutionExtension signaturesEq ownerEq
    typeParametersEq assumptionsEq signatureFormation functionsCanonical catalog canonical invariant
    actual operational expectedBelow expectedAdmissible finalPreserved rawProper integerPatternsSubset
    integerLiteralsSubset requirementsSubset retained coercionsRetained _operatorsRetained childrenRetained covered
    semanticPreserved actualCovered
  have recordSuccess : Detail.recordSelectedCallResult expression callee name arguments attempt
      attempt.result [] attempt.state = (inferred, resultState) := by
    simpa only [Detail.recordSelectedCall] using recording
  have inferredEq : inferred = attempt.result := (Detail.recordSelectedCallResult_success_nodes recordSuccess).1
  subst inferred
  have activeSignaturesEq := invariant.signatures_eq_whole.trans signaturesEq.symm
  obtain ⟨signature, _, signatureMember, signatureCanonical, schemeBelow, candidateSuccess⟩ :=
    selectFunctionCandidateFrom_success_semanticCandidate signatureFormation functionsCanonical
      activeSignaturesEq candidatesSubset selectionSuccess
  have argumentProperties := hintsReady.inferenceProperties invariant.ready
    signatureFormation functionsCanonical argumentsSuccess
  have expectedAtArguments : ∀ type ∈ expected, type.VariablesBelow argumentState.inference.next :=
    fun type member => (expectedBelow type member).weaken argumentProperties.1.next_le
  have candidateProperties := Detail.tryFunctionCandidate_some_inferenceProperties
    argumentProperties.2.1 argumentProperties.2.2 schemeBelow expectedAtArguments candidateSuccess
  have recordProperties := Detail.recordSelectedCall_inferenceProperties expression callee name arguments
    attempt candidateProperties.2.1 candidateProperties.2.2
  rw [recording] at recordProperties
  have attemptExtension := resultSubstitutionExtension.trans recordProperties.1.substitution_extends
  have argumentExtension := attemptExtension.trans candidateProperties.1.substitution_extends
  have argumentIdsUnique := argumentsWithHints_success_ids_nodup argumentsSuccess
  have entryIds : attempt.argumentCoercions.map (·.expression) = arguments.map (·.id) :=
    Detail.tryFunctionCandidate_some_argumentCoercion_expression_ids signatureCanonical candidateSuccess
  have entryIdsUnique : (attempt.argumentCoercions.map (·.expression)).Nodup := by
    rw [entryIds]; exact argumentIdsUnique
  have argumentToAttempt : TypingSourceExtends (argumentState.toTypedSource roots)
      (attempt.state.toTypedSource roots) := by
    refine ⟨?_, ?_⟩
    · exact congrArg State.Header.owner (Detail.SelectedMetadata.tryFunctionCandidate_some_state_header candidateSuccess)
    · change argumentState.nodes <+: attempt.state.nodes
      rw [(Detail.tryFunctionCandidate_some_occurrenceState_eq candidateSuccess).1]
      exact List.prefix_rfl
  have attachedExtension := recordSelectedCallResult_success_attachedTypingSourceExtends recordSuccess roots
  have callContains := recordSelectedCallResult_success_containsExpression recordSuccess roots
  have argumentEdge : ∀ argument ∈ arguments,
      DirectChild (resultState.toTypedSource roots) (.expression attempt.result.id) (.expression argument.id) := by
    intro argument member
    refine ⟨.expression _, ⟨callContains.1, rfl⟩, ?_⟩
    simp only [nodeChildIds, Node.references, ExpressionForm.references, List.mem_cons]
    exact Or.inr (List.mem_map.mpr ⟨argument.id, List.mem_map.mpr ⟨argument, member, rfl⟩, rfl⟩)
  have entryEdge : ∀ entry ∈ attempt.argumentCoercions,
      DirectChild (resultState.toTypedSource roots) (.expression attempt.result.id) (.expression entry.expression) := by
    intro entry member
    have idMember : entry.expression ∈ arguments.map (·.id) := by
      rw [← entryIds]; exact List.mem_map.mpr ⟨entry, member, rfl⟩
    obtain ⟨argument, argumentMember, idEq⟩ := List.mem_map.mp idMember
    rw [← idEq]; exact argumentEdge argument argumentMember
  have argumentPreserved : ∀ argument ∈ arguments,
      AttachedChildPreserved finalized.substitution (argumentState.toTypedSource roots)
        semanticSource finalized.typedSource (evidenceState.toTypedSource roots) argument.id := by
    intro argument member
    have idMember : argument.id ∈ attempt.argumentCoercions.map (·.expression) := by
      rw [entryIds]; exact List.mem_map.mpr ⟨argument, member, rfl⟩
    obtain ⟨entry, entryMember, idEq⟩ := List.mem_map.mp idMember
    rw [← idEq]
    exact (AttachedChildPreserved.of_attachment attempt.state attempt.argumentCoercions roots
      attachedExtension entryIdsUnique entryEdge semanticPreserved finalPreserved rawProper
      childrenRetained resources.graph_closed entry entryMember).monoBefore argumentToAttempt
  have attemptRequirements := Detail.recordSelectedCall_requirements_subset expression callee name arguments attempt
  rw [recording] at attemptRequirements
  have argumentRequirements := (Detail.tryFunctionCandidate_requirements_subset candidateSuccess).trans
    (attemptRequirements.trans requirementsSubset)
  have argumentPatterns : argumentState.integerPatterns ⊆ evidenceState.integerPatterns := by
    have recordedPatterns := Detail.SelectedMetadata.recordSelectedCallResult_integerPatterns_eq
      expression callee name arguments attempt attempt.result [] attempt.state
    rw [recordSuccess, Detail.SelectedMetadata.tryFunctionCandidate_integerPatterns_eq candidateSuccess] at recordedPatterns
    rw [← recordedPatterns]
    exact integerPatternsSubset
  have argumentLiterals : argumentState.integerLiterals ⊆ evidenceState.integerLiterals := by
    have recordedLiterals := Detail.SelectedMetadata.recordSelectedCallResult_integerLiterals_eq
      expression callee name arguments attempt attempt.result [] attempt.state
    rw [recordSuccess, Detail.SelectedMetadata.tryFunctionCandidate_integerLiterals_eq candidateSuccess] at recordedLiterals
    rw [← recordedLiterals]
    exact integerLiteralsSubset
  have argumentBases := actualArgumentsRetainedBases recursive hintsReady argumentsSuccess resources interfaces
    argumentExtension signaturesEq ownerEq typeParametersEq assumptionsEq signatureFormation
    functionsCanonical catalog canonical invariant actual operational argumentPreserved
    argumentPatterns argumentLiterals argumentRequirements
    (fun argument member => covered.expressionChild resources.graph_closed (childrenRetained (argumentEdge argument member)))
    (fun argument member => actualCovered.directChild (childrenRetained (argumentEdge argument member)))
  have argumentSemantic : ExpressionNodesPreservedAt (arguments.map (·.id))
      (((Detail.attachExpressionCoercions attempt.state attempt.argumentCoercions).toTypedSource roots).applySubstitution finalized.substitution)
      semanticSource := by
    intro id node member contains
    obtain ⟨argument, argumentMember, rfl⟩ := List.mem_map.mp member
    exact ((semanticPreserved.childSubtree (argumentEdge argument argumentMember)).monoBefore attachedExtension).expressionNode
      (by simp) contains
  have argumentFinal : ExpressionNodesPreservedAt (arguments.map (·.id))
      (((Detail.attachExpressionCoercions attempt.state attempt.argumentCoercions).toTypedSource roots).applySubstitution finalized.substitution)
      finalized.typedSource := by
    intro id node member contains
    obtain ⟨argument, argumentMember, rfl⟩ := List.mem_map.mp member
    exact ((finalPreserved.childSubtree (argumentEdge argument argumentMember)).monoBefore attachedExtension).expressionNode
      (by simp) contains
  have calleeEdge : DirectChild (resultState.toTypedSource roots) (.expression attempt.result.id)
      (.expression (Detail.attachExpressionCoercions attempt.state attempt.argumentCoercions).allocateExpressionId.1) := by
    refine ⟨.expression _, ⟨callContains.1, rfl⟩, ?_⟩
    simp [nodeChildIds, Node.references, ExpressionForm.references]
  have calleeSemantic : ExpressionNodesPreservedAt
      [(Detail.attachExpressionCoercions attempt.state attempt.argumentCoercions).allocateExpressionId.1]
      ((resultState.toTypedSource roots).applySubstitution finalized.substitution) semanticSource :=
    (semanticPreserved.childSubtree calleeEdge).expressionNode
  have binders := invariant.typeParameterBinders (by simpa [ownerEq, typeParametersEq] using canonical)
  have range := resources.substitutionRangeAdmissible binders invariant.signatures_eq_whole
    invariant.typeParametersEq invariant.declarationEq invariant.residual
  have activeCatalog : SignatureCatalogWellFormed semanticContext.signatures := by
    rw [activeSignaturesEq]; exact catalog
  have finalSubstitutionEq := resources.substitution_eq.symm
  have finalExtension : resources.finalState.inference.substitution.SemanticallyExtends attempt.state.inference.substitution := by
    simpa only [finalSubstitutionEq] using attemptExtension
  have finalRequirements : attempt.state.requirements ⊆ resources.finalState.requirements := by
    rw [resources.requirements_eq]
    exact attemptRequirements.trans requirementsSubset
  simpa only [finalSubstitutionEq] using
    (tryFunctionCandidate_recordSelectedCallResult_typing_from_interfaces
      (solverContext := wholeContext) (later := resources.finalState)
      (base := finalizedRequirementContext wholeContext finalized)
      signatureCanonical candidateSuccess recordSuccess rfl rfl
      (by simpa only [finalSubstitutionEq] using argumentBases) argumentIdsUnique
      argumentProperties.2.1 argumentProperties.2.2 schemeBelow expectedAtArguments
      finalExtension finalExtension finalRequirements
      (by
        intro id node member found
        apply argumentSemantic member
        simpa only [finalSubstitutionEq] using found)
      (by
        intro id node member found
        apply calleeSemantic member
        simpa only [finalSubstitutionEq] using found)
      (by
        intro id node member found
        apply argumentFinal member
        simpa only [finalSubstitutionEq] using found)
      retained (by simpa only [signaturesEq] using interfaces) coercionsRetained
      (fun entry member => covered.expressionChild resources.graph_closed (childrenRetained (entryEdge entry member)))
      activeCatalog binders invariant.residual (by simpa only [finalSubstitutionEq] using range)
      signatureMember activeSignaturesEq resources.solve_success resources.solved_context_eq
      resources.ledger resources.ownership invariant.signaturesEq invariant.solvedRequirementsEq
      invariant.assumptionsMono covered (.nil _))

end Solcore.SourceSemantics.SourceInferenceSoundness
end

section
-- leanmerge: from Solcore.SourceSemantics.SourceInferenceSelectedNonConstructorCall
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000
namespace Solcore.SourceSemantics.SourceInferenceSoundness
open Frontend Frontend.SourceInference TypeSystem

theorem actualArrayLengthCall_typing {fuel : Nat}
    (recursive : ∀ smaller, smaller < fuel → ActualInferExprFuelRetainedSoundness smaller) :
  ∀ {hinted : Option (List Ty × State)} {wholeContext inferenceContext : Frontend.SourceInference.Context}
    {wholeReturn : Ty} {expression : Syntax.Expr} {expected : Option Ty}
    {argumentSources : List Syntax.Expr} {arguments : List InferredExpression}
    {array : InferredExpression} {call : ExpressionId}
    {initial argumentState resultState evidenceState : State}
    {inferred : InferredExpression} {roots : List NodeId}
    {finalized : Frontend.SourceInference.Result}
    {semanticSource : TypedSource}
    {frames : List InitializedLetBinding}
    {semanticContext : SourceSemantics.Context},
    HintedArgumentsReady fuel hinted initial argumentSources.length finalized semanticContext →
    Detail.argumentsWithHints hinted (Detail.inferExprsFuel fuel inferenceContext argumentSources initial)
      (fun hints start => Detail.inferConstructorArgumentsFuel fuel inferenceContext argumentSources
        hints start) = .ok (arguments, argumentState) →
    Detail.arrayLengthArgument arguments argumentState = .ok array →
    Detail.recordExpressionWithExpected inferenceContext expression call (.fixed .uint256)
      (.arrayLength array.id) [] expected argumentState = .ok (inferred, resultState) →
    FinalInferenceResources wholeContext wholeReturn evidenceState roots
      finalized →
    ExecutableCoercionInterfaces.SourceInterfaces wholeContext.signatures
      finalized.solvedRequirements finalized.typedSource →
    finalized.substitution.SemanticallyExtends
      resultState.inference.substitution →
    inferenceContext.signatures = wholeContext.signatures →
    inferenceContext.scope.genericOwner = wholeContext.scope.genericOwner →
    inferenceContext.typeParameters = wholeContext.typeParameters →
    inferenceContext.assumptions = wholeContext.assumptions →
    ProgramSignatureFormationValidated inferenceContext.signatures →
    (∀ candidate ∈ inferenceContext.signatures.functions,
      candidate.scheme.body = .function
        (Ty.productMany candidate.parameterTypes)
        (Ty.productMany candidate.returnTypes)) →
    SignatureCatalogWellFormed inferenceContext.signatures →
    SignatureParametersWellFormed inferenceContext.scope.genericOwner
      inferenceContext.typeParameters →
    RecursiveExpressionInvariant wholeContext finalized initial
      semanticContext →
    ActualContext wholeContext finalized frames semanticContext →
    ActualStateInvariant initial (evidenceState.toTypedSource roots) →
    (∀ expectedType ∈ expected,
      expectedType.VariablesBelow initial.inference.next) →
    (∀ expectedType ∈ expected,
      TypeAdmissible semanticContext (finalized.substitution.apply expectedType)) →
    ProperDescendantsPreserved finalized.substitution
      (resultState.toTypedSource roots) finalized.typedSource
      (.expression inferred.id) →
    RawProperDescendantsPreserved (resultState.toTypedSource roots)
      (evidenceState.toTypedSource roots) (.expression inferred.id) →
    resultState.integerPatterns ⊆ evidenceState.integerPatterns →
    resultState.integerLiterals ⊆ evidenceState.integerLiterals →
    resultState.requirements ⊆ evidenceState.requirements →
    ExpressionRequirementsRetainedAt
      (resultState.toTypedSource roots) finalized.typedSource inferred.id →
    ExpressionCoercionPrimariesRetainedAt
      (resultState.toTypedSource roots) finalized.typedSource inferred.id →
    ExpressionOperatorSiteRetainedAt
      (resultState.toTypedSource roots) finalized.typedSource inferred.id →
    ExpressionDirectChildrenRetainedAt
      (resultState.toTypedSource roots) finalized.typedSource inferred.id →
    TemplateScopeCovered finalized.typedSource semanticContext
      (.expression inferred.id) →
    ProperDescendantsPreserved finalized.substitution (resultState.toTypedSource roots)
      semanticSource (.expression inferred.id) →
    ActualContext.Covers finalized frames (.expression inferred.id) →
    ExpressionTypingBase (resultState.toTypedSource roots) semanticSource
      semanticContext finalized.substitution inferred := by
  intro hinted wholeContext inferenceContext wholeReturn expression expected argumentSources arguments
    array call initial argumentState resultState evidenceState
    inferred roots finalized semanticSource frames semanticContext hintsReady argumentsSuccess argument
    recording resources interfaces resultSubstitutionExtension signaturesEq ownerEq
    typeParametersEq assumptionsEq signatureFormation functionsCanonical catalog canonical invariant
    actual operational expectedBelow _expectedAdmissible finalPreserved rawProper integerPatternsSubset
    integerLiteralsSubset requirementsSubset retained coercionsRetained _operatorsRetained childrenRetained covered
    semanticPreserved actualCovered
  obtain ⟨argumentsEq, element, resolved⟩ := Detail.arrayLengthArgument_ok argument
  subst argumentsEq
  have argumentProperties := hintsReady.inferenceProperties invariant.ready
    signatureFormation functionsCanonical argumentsSuccess
  have expectedAtArguments : ∀ type ∈ expected, type.VariablesBelow argumentState.inference.next :=
    fun type member => (expectedBelow type member).weaken argumentProperties.1.next_le
  have recordProperties := Detail.recordExpressionWithExpected_inferenceProperties
    argumentProperties.2.1 (Ty.variablesBelow_constructor _ _) expectedAtArguments recording
  have argumentExtension := resultSubstitutionExtension.trans recordProperties.1.substitution_extends
  have argumentToParent : TypingSourceExtends (argumentState.toTypedSource roots)
      (resultState.toTypedSource roots) :=
    ⟨Detail.recordExpressionWithExpected_preserves_owner recording,
      recordExpressionWithExpected_success_nodesPrefix recording⟩
  obtain ⟨_, contains⟩ := recordExpressionWithExpected_success_containsExpression recording roots
  have argumentEdge : ∀ argument ∈ [array],
      DirectChild (resultState.toTypedSource roots) (.expression inferred.id) (.expression argument.id) := by
    intro argument member
    rw [List.mem_singleton.mp member]
    refine ⟨.expression _, ⟨contains.1, rfl⟩, ?_⟩
    simp [nodeChildIds, Node.references, ExpressionForm.references]
  have argumentPatterns : argumentState.integerPatterns ⊆ evidenceState.integerPatterns := by
    rw [← recordExpressionWithExpected_integerPatterns_eq recording]
    exact integerPatternsSubset
  have argumentLiterals : argumentState.integerLiterals ⊆ evidenceState.integerLiterals := by
    rw [← Detail.recordExpressionWithExpected_integerLiterals_eq recording]
    exact integerLiteralsSubset
  have argumentRequirements := List.Subset.trans
    (Detail.recordExpressionWithExpected_requirements_subset recording) requirementsSubset
  have argumentsTyped := actualArgumentsFinalSubtreeSoundness recursive hintsReady
    argumentsSuccess resources interfaces argumentExtension signaturesEq ownerEq typeParametersEq assumptionsEq
    signatureFormation functionsCanonical catalog canonical invariant actual operational
    (fun argument member => (semanticPreserved.childSubtree (argumentEdge argument member)).monoBefore argumentToParent)
    (fun argument member => (finalPreserved.childSubtree (argumentEdge argument member)).monoBefore argumentToParent)
    (fun argument member => ((rawProper.childSubtree (argumentEdge argument member)).monoBefore argumentToParent).proper)
    argumentPatterns argumentLiterals argumentRequirements
    (fun argument member => covered.expressionChild resources.graph_closed (childrenRetained (argumentEdge argument member)))
    (fun argument member => actualCovered.directChild (childrenRetained (argumentEdge argument member)))
  have formType := arrayLength_formType resolved argumentExtension argumentsTyped
  have rawAdmissible : TypeAdmissible semanticContext
      (finalized.substitution.apply (.fixed .uint256)) :=
    TypeAdmissible.builtin
      (invariant.typeParameterBinders (by simpa only [ownerEq, typeParametersEq] using canonical))
      (.fixed .uint256)
  exact recordExpressionWithExpected_success_expressionTypingBase_actual resources interfaces
    recording resultSubstitutionExtension requirementsSubset retained coercionsRetained
    catalog signaturesEq invariant formType rawAdmissible covered

/-- `toArray(s)` types its one argument, a slice, in the same final source and
records its copy at an array of the slice's element. -/
theorem actualToArrayCall_typing {fuel : Nat}
    (recursive : ∀ smaller, smaller < fuel → ActualInferExprFuelRetainedSoundness smaller) :
  ∀ {hinted : Option (List Ty × State)} {wholeContext inferenceContext : Frontend.SourceInference.Context}
    {wholeReturn : Ty} {expression : Syntax.Expr} {expected : Option Ty}
    {argumentSources : List Syntax.Expr} {arguments : List InferredExpression}
    {copied : InferredExpression × Ty} {call : ExpressionId}
    {initial argumentState resultState evidenceState : State}
    {inferred : InferredExpression} {roots : List NodeId}
    {finalized : Frontend.SourceInference.Result}
    {semanticSource : TypedSource}
    {frames : List InitializedLetBinding}
    {semanticContext : SourceSemantics.Context},
    HintedArgumentsReady fuel hinted initial argumentSources.length finalized semanticContext →
    Detail.argumentsWithHints hinted (Detail.inferExprsFuel fuel inferenceContext argumentSources initial)
      (fun hints start => Detail.inferConstructorArgumentsFuel fuel inferenceContext argumentSources
        hints start) = .ok (arguments, argumentState) →
    Detail.sliceCopyArgument arguments argumentState = .ok copied →
    Detail.recordExpressionWithExpected inferenceContext expression call (Ty.array copied.2)
      (.toArray copied.2 copied.1.id) [] expected argumentState = .ok (inferred, resultState) →
    FinalInferenceResources wholeContext wholeReturn evidenceState roots
      finalized →
    ExecutableCoercionInterfaces.SourceInterfaces wholeContext.signatures
      finalized.solvedRequirements finalized.typedSource →
    finalized.substitution.SemanticallyExtends
      resultState.inference.substitution →
    inferenceContext.signatures = wholeContext.signatures →
    inferenceContext.scope.genericOwner = wholeContext.scope.genericOwner →
    inferenceContext.typeParameters = wholeContext.typeParameters →
    inferenceContext.assumptions = wholeContext.assumptions →
    ProgramSignatureFormationValidated inferenceContext.signatures →
    (∀ candidate ∈ inferenceContext.signatures.functions,
      candidate.scheme.body = .function
        (Ty.productMany candidate.parameterTypes)
        (Ty.productMany candidate.returnTypes)) →
    SignatureCatalogWellFormed inferenceContext.signatures →
    SignatureParametersWellFormed inferenceContext.scope.genericOwner
      inferenceContext.typeParameters →
    RecursiveExpressionInvariant wholeContext finalized initial
      semanticContext →
    ActualContext wholeContext finalized frames semanticContext →
    ActualStateInvariant initial (evidenceState.toTypedSource roots) →
    (∀ expectedType ∈ expected,
      expectedType.VariablesBelow initial.inference.next) →
    (∀ expectedType ∈ expected,
      TypeAdmissible semanticContext (finalized.substitution.apply expectedType)) →
    ProperDescendantsPreserved finalized.substitution
      (resultState.toTypedSource roots) finalized.typedSource
      (.expression inferred.id) →
    RawProperDescendantsPreserved (resultState.toTypedSource roots)
      (evidenceState.toTypedSource roots) (.expression inferred.id) →
    resultState.integerPatterns ⊆ evidenceState.integerPatterns →
    resultState.integerLiterals ⊆ evidenceState.integerLiterals →
    resultState.requirements ⊆ evidenceState.requirements →
    ExpressionRequirementsRetainedAt
      (resultState.toTypedSource roots) finalized.typedSource inferred.id →
    ExpressionCoercionPrimariesRetainedAt
      (resultState.toTypedSource roots) finalized.typedSource inferred.id →
    ExpressionOperatorSiteRetainedAt
      (resultState.toTypedSource roots) finalized.typedSource inferred.id →
    ExpressionDirectChildrenRetainedAt
      (resultState.toTypedSource roots) finalized.typedSource inferred.id →
    TemplateScopeCovered finalized.typedSource semanticContext
      (.expression inferred.id) →
    ProperDescendantsPreserved finalized.substitution (resultState.toTypedSource roots)
      semanticSource (.expression inferred.id) →
    ActualContext.Covers finalized frames (.expression inferred.id) →
    ExpressionTypingBase (resultState.toTypedSource roots) semanticSource
      semanticContext finalized.substitution inferred := by
  intro hinted wholeContext inferenceContext wholeReturn expression expected argumentSources arguments
    copied call initial argumentState resultState evidenceState
    inferred roots finalized semanticSource frames semanticContext hintsReady argumentsSuccess argument
    recording resources interfaces resultSubstitutionExtension signaturesEq ownerEq
    typeParametersEq assumptionsEq signatureFormation functionsCanonical catalog canonical invariant
    actual operational expectedBelow _expectedAdmissible finalPreserved rawProper integerPatternsSubset
    integerLiteralsSubset requirementsSubset retained coercionsRetained _operatorsRetained childrenRetained covered
    semanticPreserved actualCovered
  obtain ⟨argumentsEq, base, resolved, view⟩ := Detail.sliceCopyArgument_ok argument
  subst argumentsEq
  have argumentProperties := hintsReady.inferenceProperties invariant.ready
    signatureFormation functionsCanonical argumentsSuccess
  have expectedAtArguments : ∀ type ∈ expected, type.VariablesBelow argumentState.inference.next :=
    fun type member => (expectedBelow type member).weaken argumentProperties.1.next_le
  have recordProperties := Detail.recordExpressionWithExpected_inferenceProperties
    argumentProperties.2.1
    (Detail.sliceCopy_type_variablesBelow argumentProperties.2.1 argumentProperties.2.2 argument)
    expectedAtArguments recording
  have argumentExtension := resultSubstitutionExtension.trans recordProperties.1.substitution_extends
  have argumentToParent : TypingSourceExtends (argumentState.toTypedSource roots)
      (resultState.toTypedSource roots) :=
    ⟨Detail.recordExpressionWithExpected_preserves_owner recording,
      recordExpressionWithExpected_success_nodesPrefix recording⟩
  obtain ⟨_, contains⟩ := recordExpressionWithExpected_success_containsExpression recording roots
  have argumentEdge : ∀ argument ∈ [copied.1],
      DirectChild (resultState.toTypedSource roots) (.expression inferred.id) (.expression argument.id) := by
    intro argument member
    rw [List.mem_singleton.mp member]
    refine ⟨.expression _, ⟨contains.1, rfl⟩, ?_⟩
    simp [nodeChildIds, Node.references, ExpressionForm.references]
  have argumentPatterns : argumentState.integerPatterns ⊆ evidenceState.integerPatterns := by
    rw [← recordExpressionWithExpected_integerPatterns_eq recording]
    exact integerPatternsSubset
  have argumentLiterals : argumentState.integerLiterals ⊆ evidenceState.integerLiterals := by
    rw [← Detail.recordExpressionWithExpected_integerLiterals_eq recording]
    exact integerLiteralsSubset
  have argumentRequirements := List.Subset.trans
    (Detail.recordExpressionWithExpected_requirements_subset recording) requirementsSubset
  have argumentsTyped := actualArgumentsFinalSubtreeSoundness recursive hintsReady
    argumentsSuccess resources interfaces argumentExtension signaturesEq ownerEq typeParametersEq assumptionsEq
    signatureFormation functionsCanonical catalog canonical invariant actual operational
    (fun argument member => (semanticPreserved.childSubtree (argumentEdge argument member)).monoBefore argumentToParent)
    (fun argument member => (finalPreserved.childSubtree (argumentEdge argument member)).monoBefore argumentToParent)
    (fun argument member => ((rawProper.childSubtree (argumentEdge argument member)).monoBefore argumentToParent).proper)
    argumentPatterns argumentLiterals argumentRequirements
    (fun argument member => covered.expressionChild resources.graph_closed (childrenRetained (argumentEdge argument member)))
    (fun argument member => actualCovered.directChild (childrenRetained (argumentEdge argument member)))
  have copyType := toArray_formType resolved view argumentExtension argumentsTyped
  exact recordExpressionWithExpected_success_expressionTypingBase_actual resources interfaces
    recording resultSubstitutionExtension requirementsSubset retained coercionsRetained
    catalog signaturesEq invariant copyType.1 copyType.2 covered

/-- `lidx(a, i)` types its two arguments, a memory array and its index, in the
same final source, and again in the finalized source, where finalization
checked the index's type, and records its memref at the memref of the array's
element. -/
theorem actualElementRefCall_typing {fuel : Nat}
    (recursive : ∀ smaller, smaller < fuel → ActualInferExprFuelRetainedSoundness smaller) :
  ∀ {hinted : Option (List Ty × State)} {wholeContext inferenceContext : Frontend.SourceInference.Context}
    {wholeReturn : Ty} {expression : Syntax.Expr} {expected : Option Ty}
    {argumentSources : List Syntax.Expr} {arguments : List InferredExpression}
    {reference : InferredExpression × InferredExpression × Ty} {call : ExpressionId}
    {initial argumentState resultState evidenceState : State}
    {inferred : InferredExpression} {roots : List NodeId}
    {finalized : Frontend.SourceInference.Result}
    {semanticSource : TypedSource}
    {frames : List InitializedLetBinding}
    {semanticContext : SourceSemantics.Context},
    HintedArgumentsReady fuel hinted initial argumentSources.length finalized semanticContext →
    Detail.argumentsWithHints hinted (Detail.inferExprsFuel fuel inferenceContext argumentSources initial)
      (fun hints start => Detail.inferConstructorArgumentsFuel fuel inferenceContext argumentSources
        hints start) = .ok (arguments, argumentState) →
    Detail.elementRefArguments arguments argumentState = .ok reference →
    Detail.recordExpressionWithExpected inferenceContext expression call (Ty.memref reference.2.2)
      (.elementRef reference.1.id reference.2.1.id) [] expected argumentState =
        .ok (inferred, resultState) →
    FinalInferenceResources wholeContext wholeReturn evidenceState roots
      finalized →
    ExecutableCoercionInterfaces.SourceInterfaces wholeContext.signatures
      finalized.solvedRequirements finalized.typedSource →
    finalized.substitution.SemanticallyExtends
      resultState.inference.substitution →
    inferenceContext.signatures = wholeContext.signatures →
    inferenceContext.scope.genericOwner = wholeContext.scope.genericOwner →
    inferenceContext.typeParameters = wholeContext.typeParameters →
    inferenceContext.assumptions = wholeContext.assumptions →
    ProgramSignatureFormationValidated inferenceContext.signatures →
    (∀ candidate ∈ inferenceContext.signatures.functions,
      candidate.scheme.body = .function
        (Ty.productMany candidate.parameterTypes)
        (Ty.productMany candidate.returnTypes)) →
    SignatureCatalogWellFormed inferenceContext.signatures →
    SignatureParametersWellFormed inferenceContext.scope.genericOwner
      inferenceContext.typeParameters →
    RecursiveExpressionInvariant wholeContext finalized initial
      semanticContext →
    ActualContext wholeContext finalized frames semanticContext →
    ActualStateInvariant initial (evidenceState.toTypedSource roots) →
    (∀ expectedType ∈ expected,
      expectedType.VariablesBelow initial.inference.next) →
    (∀ expectedType ∈ expected,
      TypeAdmissible semanticContext (finalized.substitution.apply expectedType)) →
    ProperDescendantsPreserved finalized.substitution
      (resultState.toTypedSource roots) finalized.typedSource
      (.expression inferred.id) →
    RawProperDescendantsPreserved (resultState.toTypedSource roots)
      (evidenceState.toTypedSource roots) (.expression inferred.id) →
    resultState.integerPatterns ⊆ evidenceState.integerPatterns →
    resultState.integerLiterals ⊆ evidenceState.integerLiterals →
    resultState.requirements ⊆ evidenceState.requirements →
    ExpressionRequirementsRetainedAt
      (resultState.toTypedSource roots) finalized.typedSource inferred.id →
    ExpressionCoercionPrimariesRetainedAt
      (resultState.toTypedSource roots) finalized.typedSource inferred.id →
    ExpressionOperatorSiteRetainedAt
      (resultState.toTypedSource roots) finalized.typedSource inferred.id →
    ExpressionDirectChildrenRetainedAt
      (resultState.toTypedSource roots) finalized.typedSource inferred.id →
    TemplateScopeCovered finalized.typedSource semanticContext
      (.expression inferred.id) →
    ProperDescendantsPreserved finalized.substitution (resultState.toTypedSource roots)
      semanticSource (.expression inferred.id) →
    ActualContext.Covers finalized frames (.expression inferred.id) →
    ExpressionTypingBase (resultState.toTypedSource roots) semanticSource
      semanticContext finalized.substitution inferred := by
  intro hinted wholeContext inferenceContext wholeReturn expression expected argumentSources arguments
    reference call initial argumentState resultState evidenceState
    inferred roots finalized semanticSource frames semanticContext hintsReady argumentsSuccess argument
    recording resources interfaces resultSubstitutionExtension signaturesEq ownerEq
    typeParametersEq assumptionsEq signatureFormation functionsCanonical catalog canonical invariant
    actual operational expectedBelow _expectedAdmissible finalPreserved rawProper integerPatternsSubset
    integerLiteralsSubset requirementsSubset retained coercionsRetained operatorsRetained childrenRetained covered
    semanticPreserved actualCovered
  obtain ⟨argumentsEq, resolved⟩ := Detail.elementRefArguments_ok argument
  subst argumentsEq
  have argumentProperties := hintsReady.inferenceProperties invariant.ready
    signatureFormation functionsCanonical argumentsSuccess
  have expectedAtArguments : ∀ type ∈ expected, type.VariablesBelow argumentState.inference.next :=
    fun type member => (expectedBelow type member).weaken argumentProperties.1.next_le
  have recordProperties := Detail.recordExpressionWithExpected_inferenceProperties
    argumentProperties.2.1
    (Detail.elementRef_type_variablesBelow argumentProperties.2.1 argumentProperties.2.2 argument)
    expectedAtArguments recording
  have argumentExtension := resultSubstitutionExtension.trans recordProperties.1.substitution_extends
  have argumentToParent : TypingSourceExtends (argumentState.toTypedSource roots)
      (resultState.toTypedSource roots) :=
    ⟨Detail.recordExpressionWithExpected_preserves_owner recording,
      recordExpressionWithExpected_success_nodesPrefix recording⟩
  obtain ⟨_, contains⟩ := recordExpressionWithExpected_success_containsExpression recording roots
  have argumentEdge : ∀ argument ∈ [reference.1, reference.2.1],
      DirectChild (resultState.toTypedSource roots) (.expression inferred.id) (.expression argument.id) := by
    intro argument member
    refine ⟨.expression _, ⟨contains.1, rfl⟩, ?_⟩
    simp at member
    rcases member with rfl | rfl <;> simp [nodeChildIds, Node.references, ExpressionForm.references]
  have argumentPatterns : argumentState.integerPatterns ⊆ evidenceState.integerPatterns := by
    rw [← recordExpressionWithExpected_integerPatterns_eq recording]
    exact integerPatternsSubset
  have argumentLiterals : argumentState.integerLiterals ⊆ evidenceState.integerLiterals := by
    rw [← Detail.recordExpressionWithExpected_integerLiterals_eq recording]
    exact integerLiteralsSubset
  have argumentRequirements := List.Subset.trans
    (Detail.recordExpressionWithExpected_requirements_subset recording) requirementsSubset
  have argumentsTyped := actualArgumentsFinalSubtreeSoundness recursive hintsReady
    argumentsSuccess resources interfaces argumentExtension signaturesEq ownerEq typeParametersEq assumptionsEq
    signatureFormation functionsCanonical catalog canonical invariant actual operational
    (fun argument member => (semanticPreserved.childSubtree (argumentEdge argument member)).monoBefore argumentToParent)
    (fun argument member => (finalPreserved.childSubtree (argumentEdge argument member)).monoBefore argumentToParent)
    (fun argument member => ((rawProper.childSubtree (argumentEdge argument member)).monoBefore argumentToParent).proper)
    argumentPatterns argumentLiterals argumentRequirements
    (fun argument member => covered.expressionChild resources.graph_closed (childrenRetained (argumentEdge argument member)))
    (fun argument member => actualCovered.directChild (childrenRetained (argumentEdge argument member)))
  -- The arguments' typing in the finalized source, where finalization checked the index's type.
  have argumentsFinal := actualArgumentsFinalSubtreeSoundness recursive hintsReady
    argumentsSuccess resources interfaces argumentExtension signaturesEq ownerEq typeParametersEq assumptionsEq
    signatureFormation functionsCanonical catalog canonical invariant actual operational
    (fun argument member => (finalPreserved.childSubtree (argumentEdge argument member)).monoBefore argumentToParent)
    (fun argument member => (finalPreserved.childSubtree (argumentEdge argument member)).monoBefore argumentToParent)
    (fun argument member => ((rawProper.childSubtree (argumentEdge argument member)).monoBefore argumentToParent).proper)
    argumentPatterns argumentLiterals argumentRequirements
    (fun argument member => covered.expressionChild resources.graph_closed (childrenRetained (argumentEdge argument member)))
    (fun argument member => actualCovered.directChild (childrenRetained (argumentEdge argument member)))
  have indexFits : Detail.arrayIndexFits (finalized.substitution.apply reference.2.1.type) = true := by
    cases argumentsFinal with
    | cons _ rest =>
      cases rest with
      | cons indexFinal _ =>
        obtain ⟨indexNode, indexContains, indexNodeType⟩ := indexFinal.stored_type
        have fits := SourceArrayIndexesFit.of_operatorSite
          (@FinalInferenceResources.array_indexes_fit _ _ _ _ _ resources) operatorsRetained contains
          (.inr rfl) (by simp) indexContains
        rw [indexNodeType] at fits
        exact fits
  have referenceType := elementRef_formType resolved argumentExtension argumentsTyped indexFits
  exact recordExpressionWithExpected_success_expressionTypingBase_actual resources interfaces
    recording resultSubstitutionExtension requirementsSubset retained coercionsRetained
    catalog signaturesEq invariant referenceType.1 referenceType.2 covered
/-- A trait method's call has its typing once its arguments are typed in the final source, from the
facts the call's recording gives them (`actualTraitMethodCall_typing` takes them from the call's
argument run, and an operator outside Lean's profile from its operands). -/
theorem actualTraitMethodCall_typing_core :
  ∀ {wholeContext inferenceContext : Frontend.SourceInference.Context}
    {wholeReturn : Ty} {expression : Syntax.Expr} {expected : Option Ty}
    {arguments : List InferredExpression}
    {signature : ProgramTraitSignature} {method : ProgramTraitMethodSignature}
    {call : ExpressionId}
    {initial argumentState resultState evidenceState : State}
    {inferred : InferredExpression} {roots : List NodeId}
    {finalized : Frontend.SourceInference.Result}
    {semanticSource : TypedSource}
    {frames : List InitializedLetBinding}
    {semanticContext : SourceSemantics.Context},
    argumentState.InferenceReady →
    (∀ argument ∈ arguments, argument.type.VariablesBelow argumentState.inference.next) →
    (∀ type ∈ expected, type.VariablesBelow argumentState.inference.next) →
    (TypingSourceExtends (argumentState.toTypedSource roots) (resultState.toTypedSource roots) →
      (∀ argument ∈ arguments, DirectChild (resultState.toTypedSource roots)
        (.expression inferred.id) (.expression argument.id)) →
      argumentState.integerPatterns ⊆ evidenceState.integerPatterns →
      argumentState.integerLiterals ⊆ evidenceState.integerLiterals →
      argumentState.requirements ⊆ evidenceState.requirements →
      finalized.substitution.SemanticallyExtends argumentState.inference.substitution →
      ExpressionsHaveTypes semanticSource semanticContext (arguments.map (·.id))
        (arguments.map fun argument => finalized.substitution.apply argument.type)) →
    signature ∈ inferenceContext.signatures.traits →
    (∃ name, signature.methods.filter (fun candidate => candidate.name == name) = [method]) →
    Detail.recordTraitMethodCall inferenceContext expression call signature method arguments
      expected argumentState = .ok (inferred, resultState) →
    FinalInferenceResources wholeContext wholeReturn evidenceState roots
      finalized →
    ExecutableCoercionInterfaces.SourceInterfaces wholeContext.signatures
      finalized.solvedRequirements finalized.typedSource →
    finalized.substitution.SemanticallyExtends
      resultState.inference.substitution →
    inferenceContext.signatures = wholeContext.signatures →
    inferenceContext.scope.genericOwner = wholeContext.scope.genericOwner →
    inferenceContext.typeParameters = wholeContext.typeParameters →
    inferenceContext.assumptions = wholeContext.assumptions →
    ProgramSignatureFormationValidated inferenceContext.signatures →
    (∀ candidate ∈ inferenceContext.signatures.functions,
      candidate.scheme.body = .function
        (Ty.productMany candidate.parameterTypes)
        (Ty.productMany candidate.returnTypes)) →
    SignatureCatalogWellFormed inferenceContext.signatures →
    SignatureParametersWellFormed inferenceContext.scope.genericOwner
      inferenceContext.typeParameters →
    RecursiveExpressionInvariant wholeContext finalized initial
      semanticContext →
    ActualContext wholeContext finalized frames semanticContext →
    ActualStateInvariant initial (evidenceState.toTypedSource roots) →
    (∀ expectedType ∈ expected,
      expectedType.VariablesBelow initial.inference.next) →
    (∀ expectedType ∈ expected,
      TypeAdmissible semanticContext (finalized.substitution.apply expectedType)) →
    ProperDescendantsPreserved finalized.substitution
      (resultState.toTypedSource roots) finalized.typedSource
      (.expression inferred.id) →
    RawProperDescendantsPreserved (resultState.toTypedSource roots)
      (evidenceState.toTypedSource roots) (.expression inferred.id) →
    resultState.integerPatterns ⊆ evidenceState.integerPatterns →
    resultState.integerLiterals ⊆ evidenceState.integerLiterals →
    resultState.requirements ⊆ evidenceState.requirements →
    ExpressionRequirementsRetainedAt
      (resultState.toTypedSource roots) finalized.typedSource inferred.id →
    ExpressionCoercionPrimariesRetainedAt
      (resultState.toTypedSource roots) finalized.typedSource inferred.id →
    ExpressionOperatorSiteRetainedAt
      (resultState.toTypedSource roots) finalized.typedSource inferred.id →
    ExpressionDirectChildrenRetainedAt
      (resultState.toTypedSource roots) finalized.typedSource inferred.id →
    TemplateScopeCovered finalized.typedSource semanticContext
      (.expression inferred.id) →
    ProperDescendantsPreserved finalized.substitution (resultState.toTypedSource roots)
      semanticSource (.expression inferred.id) →
    ActualContext.Covers finalized frames (.expression inferred.id) →
    ExpressionTypingBase (resultState.toTypedSource roots) semanticSource
      semanticContext finalized.substitution inferred := by
  intro _wholeContext inferenceContext _wholeReturn _expression _expected arguments
    signature method _call _initial argumentState resultState evidenceState
    inferred roots finalized semanticSource _frames semanticContext argumentReady argumentsBelow
    expectedAtArguments typeArguments
    signatureMember methodNamed recording resources interfaces resultSubstitutionExtension signaturesEq ownerEq
    typeParametersEq _assumptionsEq signatureFormation _functionsCanonical catalog canonical invariant
    _actual _operational _expectedBelow _expectedAdmissible _finalPreserved _rawProper integerPatternsSubset
    integerLiteralsSubset requirementsSubset retained coercionsRetained _operatorsRetained _childrenRetained covered
    _semanticPreserved _actualCovered
  obtain ⟨traitArguments, freshState, predicates, unifiedState, freshEq, lengthEq, predicatesEq,
    unified, recorded⟩ := Detail.recordTraitMethodCall_ok recording
  have frame : Detail.ArgumentHintsFrame argumentState signature.parameters.length traitArguments
      freshState := by
    have frame := Detail.freshTraitArguments_frame signature argumentState
    rw [freshEq] at frame
    exact frame
  have variables : ∀ type ∈ traitArguments, ∃ metavariable, type = .variable metavariable := by
    have variables := Detail.freshTraitArguments_variables signature argumentState
    rw [freshEq] at variables
    exact variables
  have methodUnique : signature.methods.filter
      (fun candidate => candidate.name == method.name) = [method] := by
    obtain ⟨name, filtered⟩ := methodNamed
    have member : method ∈ signature.methods.filter
        (fun candidate => candidate.name == name) := by
      rw [filtered]
      simp
    have nameEq : method.name = name := by simpa using (List.mem_filter.mp member).2
    rw [nameEq]
    exact filtered
  have methodMember : method ∈ signature.methods := by
    have member : method ∈ signature.methods.filter
        (fun candidate => candidate.name == method.name) := by
      rw [methodUnique]
      simp
    exact (List.mem_filter.mp member).1
  have steps := Detail.recordTraitMethodCall_steps_inferenceProperties argumentReady
    signatureFormation signatureMember methodMember argumentsBelow expectedAtArguments
    freshEq unified recorded
  have argumentExtension := resultSubstitutionExtension.trans
    (steps.1.trans steps.2.1).substitution_extends
  have unifiedExtension := resultSubstitutionExtension.trans steps.2.1.substitution_extends
  obtain ⟨_, _, before, nodesEq, _, recordedAt⟩ := Detail.recordTraitMethodCall_record recording
  have argumentToParent : TypingSourceExtends (argumentState.toTypedSource roots)
      (resultState.toTypedSource roots) := by
    refine ⟨Detail.recordTraitMethodCall_preserves_owner recording, ?_⟩
    change argumentState.nodes <+: resultState.nodes
    rw [← nodesEq]
    exact recordExpressionWithExpected_success_nodesPrefix recordedAt
  obtain ⟨coercions, contains⟩ := recordExpressionWithExpected_success_containsExpression recorded roots
  have argumentEdge : ∀ argument ∈ arguments,
      DirectChild (resultState.toTypedSource roots) (.expression inferred.id)
        (.expression argument.id) := by
    intro argument member
    refine ⟨.expression _, ⟨contains.1, rfl⟩, ?_⟩
    simp only [nodeChildIds, Node.references, ExpressionForm.references, List.map_map,
      Function.comp_def]
    exact List.mem_map.mpr ⟨argument, member, rfl⟩
  have argumentPatterns : argumentState.integerPatterns ⊆ evidenceState.integerPatterns := by
    rw [← Detail.recordTraitMethodCall_integerPatterns_eq recording]
    exact integerPatternsSubset
  have argumentLiterals : argumentState.integerLiterals ⊆ evidenceState.integerLiterals := by
    rw [← Detail.recordTraitMethodCall_integerLiterals_eq recording]
    exact integerLiteralsSubset
  have argumentRequirements := List.Subset.trans
    (Detail.recordTraitMethodCall_requirements_subset recording) requirementsSubset
  have argumentsTyped := typeArguments argumentToParent argumentEdge argumentPatterns argumentLiterals
    argumentRequirements argumentExtension
  -- The arguments' types are the method's parameter types at the trait's arguments.
  have argumentTypesEq := Detail.unifyBuiltinFunctionArgumentsEqual_apply_map_eq
    (by simpa using lengthEq) unified unifiedExtension
  have argumentsAtParameters : ExpressionsHaveTypes semanticSource semanticContext
      (arguments.map (·.id))
      ((method.parameterTypes.map
        (ParameterSubstitution.apply (signature.parameters.zip traitArguments))).map
          finalized.substitution.apply) := by
    rw [← argumentTypesEq]
    exact argumentsTyped
  -- Its requirements are proved by the solved ledger, as a function's reference's are.
  have finalSubstitutionEq := resources.substitution_eq.symm
  have finalRequirements : resultState.requirements ⊆ resources.finalState.requirements := by
    rw [resources.requirements_eq]
    exact requirementsSubset
  have allocationAtLater : (unifiedState.addRequirementsWithIds predicates).2.requirements ⊆
      resources.finalState.requirements :=
    List.Subset.trans (Detail.recordExpressionWithExpected_requirements_subset recorded)
      finalRequirements
  have allocationCorresponds : RequirementPredicatesCorrespond
      (unifiedState.addRequirementsWithIds predicates).2.requirements predicates
      (unifiedState.addRequirementsWithIds predicates).1 :=
    Frontend.SourceInference.State.addRequirementsWithIds_correspond unifiedState predicates
  have laterCorresponds := allocationCorresponds.mono allocationAtLater
  have occurs : ∀ requirement, requirement ∈ (unifiedState.addRequirementsWithIds predicates).1 →
      PrimaryRequirementOccursAt finalized.typedSource (.expression inferred.id) requirement := by
    intro requirement member
    apply retained contains
    exact List.mem_append_left _ member
  have sequence := solveRequirements_correspondingSequenceProvesAt laterCorresponds
    resources.solve_success resources.solved_context_eq resources.ledger resources.ownership
    invariant.signaturesEq invariant.solvedRequirementsEq invariant.assumptionsMono covered occurs
  have finalSequence : RequirementSequenceProves semanticContext
      (unifiedState.addRequirementsWithIds predicates).1
      (predicates.map (TypedTraitResolution.applySubstitution finalized.substitution)) := by
    have mapEq : predicates.map (Detail.applyPredicate resources.finalState) =
        predicates.map (TypedTraitResolution.applySubstitution
          resources.finalState.inference.substitution) :=
      List.map_congr_left (fun _ _ => rfl)
    rw [mapEq] at sequence
    simpa only [finalSubstitutionEq] using sequence
  have activeSignaturesEq : semanticContext.signatures = inferenceContext.signatures :=
    invariant.signatures_eq_whole.trans signaturesEq.symm
  have activeCatalog : SignatureCatalogWellFormed semanticContext.signatures := by
    rw [activeSignaturesEq]
    exact catalog
  have binders := invariant.typeParameterBinders
    (by simpa only [ownerEq, typeParametersEq] using canonical)
  have range := resources.substitutionRangeAdmissible binders
    invariant.signatures_eq_whole invariant.typeParametersEq invariant.declarationEq invariant.residual
  have formType := traitMethodCall_formType activeCatalog binders invariant.residual
    (by simpa only [finalSubstitutionEq] using range)
    (by rw [activeSignaturesEq]; exact signatureMember) methodUnique
    (Detail.recordTraitMethodCall_typeParameters recording) frame.length_eq variables
    predicatesEq finalSequence argumentsAtParameters
  exact recordExpressionWithExpected_success_expressionTypingBase_actual resources interfaces
    recorded resultSubstitutionExtension requirementsSubset retained coercionsRetained
    catalog signaturesEq invariant formType.1 formType.2 covered

/-- A trait method called by its name types its arguments in the same final source at its method's
parameter types, proves its requirements from the solved ledger, as a function's reference does,
and records `.methodCall` at the product of the method's result types. -/
theorem actualTraitMethodCall_typing {fuel : Nat}
    (recursive : ∀ smaller, smaller < fuel → ActualInferExprFuelRetainedSoundness smaller) :
  ∀ {hinted : Option (List Ty × State)} {wholeContext inferenceContext : Frontend.SourceInference.Context}
    {wholeReturn : Ty} {expression : Syntax.Expr} {expected : Option Ty}
    {argumentSources : List Syntax.Expr} {arguments : List InferredExpression}
    {signature : ProgramTraitSignature} {method : ProgramTraitMethodSignature}
    {call : ExpressionId}
    {initial argumentState resultState evidenceState : State}
    {inferred : InferredExpression} {roots : List NodeId}
    {finalized : Frontend.SourceInference.Result}
    {semanticSource : TypedSource}
    {frames : List InitializedLetBinding}
    {semanticContext : SourceSemantics.Context},
    HintedArgumentsReady fuel hinted initial argumentSources.length finalized semanticContext →
    Detail.argumentsWithHints hinted (Detail.inferExprsFuel fuel inferenceContext argumentSources initial)
      (fun hints start => Detail.inferConstructorArgumentsFuel fuel inferenceContext argumentSources
        hints start) = .ok (arguments, argumentState) →
    signature ∈ inferenceContext.signatures.traits →
    (∃ name, signature.methods.filter (fun candidate => candidate.name == name) = [method]) →
    Detail.recordTraitMethodCall inferenceContext expression call signature method arguments
      expected argumentState = .ok (inferred, resultState) →
    FinalInferenceResources wholeContext wholeReturn evidenceState roots
      finalized →
    ExecutableCoercionInterfaces.SourceInterfaces wholeContext.signatures
      finalized.solvedRequirements finalized.typedSource →
    finalized.substitution.SemanticallyExtends
      resultState.inference.substitution →
    inferenceContext.signatures = wholeContext.signatures →
    inferenceContext.scope.genericOwner = wholeContext.scope.genericOwner →
    inferenceContext.typeParameters = wholeContext.typeParameters →
    inferenceContext.assumptions = wholeContext.assumptions →
    ProgramSignatureFormationValidated inferenceContext.signatures →
    (∀ candidate ∈ inferenceContext.signatures.functions,
      candidate.scheme.body = .function
        (Ty.productMany candidate.parameterTypes)
        (Ty.productMany candidate.returnTypes)) →
    SignatureCatalogWellFormed inferenceContext.signatures →
    SignatureParametersWellFormed inferenceContext.scope.genericOwner
      inferenceContext.typeParameters →
    RecursiveExpressionInvariant wholeContext finalized initial
      semanticContext →
    ActualContext wholeContext finalized frames semanticContext →
    ActualStateInvariant initial (evidenceState.toTypedSource roots) →
    (∀ expectedType ∈ expected,
      expectedType.VariablesBelow initial.inference.next) →
    (∀ expectedType ∈ expected,
      TypeAdmissible semanticContext (finalized.substitution.apply expectedType)) →
    ProperDescendantsPreserved finalized.substitution
      (resultState.toTypedSource roots) finalized.typedSource
      (.expression inferred.id) →
    RawProperDescendantsPreserved (resultState.toTypedSource roots)
      (evidenceState.toTypedSource roots) (.expression inferred.id) →
    resultState.integerPatterns ⊆ evidenceState.integerPatterns →
    resultState.integerLiterals ⊆ evidenceState.integerLiterals →
    resultState.requirements ⊆ evidenceState.requirements →
    ExpressionRequirementsRetainedAt
      (resultState.toTypedSource roots) finalized.typedSource inferred.id →
    ExpressionCoercionPrimariesRetainedAt
      (resultState.toTypedSource roots) finalized.typedSource inferred.id →
    ExpressionOperatorSiteRetainedAt
      (resultState.toTypedSource roots) finalized.typedSource inferred.id →
    ExpressionDirectChildrenRetainedAt
      (resultState.toTypedSource roots) finalized.typedSource inferred.id →
    TemplateScopeCovered finalized.typedSource semanticContext
      (.expression inferred.id) →
    ProperDescendantsPreserved finalized.substitution (resultState.toTypedSource roots)
      semanticSource (.expression inferred.id) →
    ActualContext.Covers finalized frames (.expression inferred.id) →
    ExpressionTypingBase (resultState.toTypedSource roots) semanticSource
      semanticContext finalized.substitution inferred := by
  intro hinted wholeContext inferenceContext wholeReturn expression expected argumentSources arguments
    signature method call initial argumentState resultState evidenceState
    inferred roots finalized semanticSource frames semanticContext hintsReady argumentsSuccess
    signatureMember methodNamed recording resources interfaces resultSubstitutionExtension signaturesEq ownerEq
    typeParametersEq assumptionsEq signatureFormation functionsCanonical catalog canonical invariant
    actual operational expectedBelow expectedAdmissible finalPreserved rawProper integerPatternsSubset
    integerLiteralsSubset requirementsSubset retained coercionsRetained operatorsRetained childrenRetained covered
    semanticPreserved actualCovered
  have argumentProperties := hintsReady.inferenceProperties invariant.ready
    signatureFormation functionsCanonical argumentsSuccess
  exact actualTraitMethodCall_typing_core argumentProperties.2.1 argumentProperties.2.2
    (fun type member => (expectedBelow type member).weaken argumentProperties.1.next_le)
    (fun argumentToParent argumentEdge argumentPatterns argumentLiterals argumentRequirements
        argumentExtension =>
      actualArgumentsFinalSubtreeSoundness recursive hintsReady
        argumentsSuccess resources interfaces argumentExtension signaturesEq ownerEq typeParametersEq
        assumptionsEq signatureFormation functionsCanonical catalog canonical invariant actual operational
        (fun argument member =>
          (semanticPreserved.childSubtree (argumentEdge argument member)).monoBefore argumentToParent)
        (fun argument member =>
          (finalPreserved.childSubtree (argumentEdge argument member)).monoBefore argumentToParent)
        (fun argument member =>
          ((rawProper.childSubtree (argumentEdge argument member)).monoBefore argumentToParent).proper)
        argumentPatterns argumentLiterals argumentRequirements
        (fun argument member => covered.expressionChild resources.graph_closed
          (childrenRetained (argumentEdge argument member)))
        (fun argument member => actualCovered.directChild (childrenRetained (argumentEdge argument member))))
    signatureMember methodNamed recording resources interfaces resultSubstitutionExtension signaturesEq ownerEq
    typeParametersEq assumptionsEq signatureFormation functionsCanonical catalog canonical invariant
    actual operational expectedBelow expectedAdmissible finalPreserved rawProper integerPatternsSubset
    integerLiteralsSubset requirementsSubset retained coercionsRetained operatorsRetained childrenRetained covered
    semanticPreserved actualCovered

/-- `CanStore.load(r)` types its one argument, a memref, in the same final
source and records its load at the memref's element. -/
theorem actualMemrefLoadCall_typing {fuel : Nat}
    (recursive : ∀ smaller, smaller < fuel → ActualInferExprFuelRetainedSoundness smaller) :
  ∀ {hinted : Option (List Ty × State)} {wholeContext inferenceContext : Frontend.SourceInference.Context}
    {wholeReturn : Ty} {expression : Syntax.Expr} {expected : Option Ty}
    {argumentSources : List Syntax.Expr} {arguments : List InferredExpression}
    {loaded : InferredExpression × Ty} {call : ExpressionId}
    {initial argumentState resultState evidenceState : State}
    {inferred : InferredExpression} {roots : List NodeId}
    {finalized : Frontend.SourceInference.Result}
    {semanticSource : TypedSource}
    {frames : List InitializedLetBinding}
    {semanticContext : SourceSemantics.Context},
    HintedArgumentsReady fuel hinted initial argumentSources.length finalized semanticContext →
    Detail.argumentsWithHints hinted (Detail.inferExprsFuel fuel inferenceContext argumentSources initial)
      (fun hints start => Detail.inferConstructorArgumentsFuel fuel inferenceContext argumentSources
        hints start) = .ok (arguments, argumentState) →
    Detail.memrefLoadArgument arguments argumentState = .ok loaded →
    Detail.recordExpressionWithExpected inferenceContext expression call loaded.2
      (.memrefLoad loaded.1.id) [] expected argumentState = .ok (inferred, resultState) →
    FinalInferenceResources wholeContext wholeReturn evidenceState roots
      finalized →
    ExecutableCoercionInterfaces.SourceInterfaces wholeContext.signatures
      finalized.solvedRequirements finalized.typedSource →
    finalized.substitution.SemanticallyExtends
      resultState.inference.substitution →
    inferenceContext.signatures = wholeContext.signatures →
    inferenceContext.scope.genericOwner = wholeContext.scope.genericOwner →
    inferenceContext.typeParameters = wholeContext.typeParameters →
    inferenceContext.assumptions = wholeContext.assumptions →
    ProgramSignatureFormationValidated inferenceContext.signatures →
    (∀ candidate ∈ inferenceContext.signatures.functions,
      candidate.scheme.body = .function
        (Ty.productMany candidate.parameterTypes)
        (Ty.productMany candidate.returnTypes)) →
    SignatureCatalogWellFormed inferenceContext.signatures →
    SignatureParametersWellFormed inferenceContext.scope.genericOwner
      inferenceContext.typeParameters →
    RecursiveExpressionInvariant wholeContext finalized initial
      semanticContext →
    ActualContext wholeContext finalized frames semanticContext →
    ActualStateInvariant initial (evidenceState.toTypedSource roots) →
    (∀ expectedType ∈ expected,
      expectedType.VariablesBelow initial.inference.next) →
    (∀ expectedType ∈ expected,
      TypeAdmissible semanticContext (finalized.substitution.apply expectedType)) →
    ProperDescendantsPreserved finalized.substitution
      (resultState.toTypedSource roots) finalized.typedSource
      (.expression inferred.id) →
    RawProperDescendantsPreserved (resultState.toTypedSource roots)
      (evidenceState.toTypedSource roots) (.expression inferred.id) →
    resultState.integerPatterns ⊆ evidenceState.integerPatterns →
    resultState.integerLiterals ⊆ evidenceState.integerLiterals →
    resultState.requirements ⊆ evidenceState.requirements →
    ExpressionRequirementsRetainedAt
      (resultState.toTypedSource roots) finalized.typedSource inferred.id →
    ExpressionCoercionPrimariesRetainedAt
      (resultState.toTypedSource roots) finalized.typedSource inferred.id →
    ExpressionOperatorSiteRetainedAt
      (resultState.toTypedSource roots) finalized.typedSource inferred.id →
    ExpressionDirectChildrenRetainedAt
      (resultState.toTypedSource roots) finalized.typedSource inferred.id →
    TemplateScopeCovered finalized.typedSource semanticContext
      (.expression inferred.id) →
    ProperDescendantsPreserved finalized.substitution (resultState.toTypedSource roots)
      semanticSource (.expression inferred.id) →
    ActualContext.Covers finalized frames (.expression inferred.id) →
    ExpressionTypingBase (resultState.toTypedSource roots) semanticSource
      semanticContext finalized.substitution inferred := by
  intro hinted wholeContext inferenceContext wholeReturn expression expected argumentSources arguments
    loaded call initial argumentState resultState evidenceState
    inferred roots finalized semanticSource frames semanticContext hintsReady argumentsSuccess argument
    recording resources interfaces resultSubstitutionExtension signaturesEq ownerEq
    typeParametersEq assumptionsEq signatureFormation functionsCanonical catalog canonical invariant
    actual operational expectedBelow _expectedAdmissible finalPreserved rawProper integerPatternsSubset
    integerLiteralsSubset requirementsSubset retained coercionsRetained _operatorsRetained childrenRetained covered
    semanticPreserved actualCovered
  obtain ⟨argumentsEq, resolved⟩ := Detail.memrefLoadArgument_ok argument
  subst argumentsEq
  have argumentProperties := hintsReady.inferenceProperties invariant.ready
    signatureFormation functionsCanonical argumentsSuccess
  have expectedAtArguments : ∀ type ∈ expected, type.VariablesBelow argumentState.inference.next :=
    fun type member => (expectedBelow type member).weaken argumentProperties.1.next_le
  have recordProperties := Detail.recordExpressionWithExpected_inferenceProperties
    argumentProperties.2.1
    (Detail.memrefLoad_type_variablesBelow argumentProperties.2.1 argumentProperties.2.2 argument)
    expectedAtArguments recording
  have argumentExtension := resultSubstitutionExtension.trans recordProperties.1.substitution_extends
  have argumentToParent : TypingSourceExtends (argumentState.toTypedSource roots)
      (resultState.toTypedSource roots) :=
    ⟨Detail.recordExpressionWithExpected_preserves_owner recording,
      recordExpressionWithExpected_success_nodesPrefix recording⟩
  obtain ⟨_, contains⟩ := recordExpressionWithExpected_success_containsExpression recording roots
  have argumentEdge : ∀ argument ∈ [loaded.1],
      DirectChild (resultState.toTypedSource roots) (.expression inferred.id) (.expression argument.id) := by
    intro argument member
    rw [List.mem_singleton.mp member]
    refine ⟨.expression _, ⟨contains.1, rfl⟩, ?_⟩
    simp [nodeChildIds, Node.references, ExpressionForm.references]
  have argumentPatterns : argumentState.integerPatterns ⊆ evidenceState.integerPatterns := by
    rw [← recordExpressionWithExpected_integerPatterns_eq recording]
    exact integerPatternsSubset
  have argumentLiterals : argumentState.integerLiterals ⊆ evidenceState.integerLiterals := by
    rw [← Detail.recordExpressionWithExpected_integerLiterals_eq recording]
    exact integerLiteralsSubset
  have argumentRequirements := List.Subset.trans
    (Detail.recordExpressionWithExpected_requirements_subset recording) requirementsSubset
  have argumentsTyped := actualArgumentsFinalSubtreeSoundness recursive hintsReady
    argumentsSuccess resources interfaces argumentExtension signaturesEq ownerEq typeParametersEq assumptionsEq
    signatureFormation functionsCanonical catalog canonical invariant actual operational
    (fun argument member => (semanticPreserved.childSubtree (argumentEdge argument member)).monoBefore argumentToParent)
    (fun argument member => (finalPreserved.childSubtree (argumentEdge argument member)).monoBefore argumentToParent)
    (fun argument member => ((rawProper.childSubtree (argumentEdge argument member)).monoBefore argumentToParent).proper)
    argumentPatterns argumentLiterals argumentRequirements
    (fun argument member => covered.expressionChild resources.graph_closed (childrenRetained (argumentEdge argument member)))
    (fun argument member => actualCovered.directChild (childrenRetained (argumentEdge argument member)))
  have loadType := memrefLoad_formType resolved argumentExtension argumentsTyped
  exact recordExpressionWithExpected_success_expressionTypingBase_actual resources interfaces
    recording resultSubstitutionExtension requirementsSubset retained coercionsRetained
    catalog signaturesEq invariant loadType.1 loadType.2 covered

/-- `CanStore.store(r, v)` types its two arguments, a memref and a value, in the
same final source, the value at the memref's element once their types unify,
and records its store at `()`. -/
theorem actualMemrefStoreCall_typing {fuel : Nat}
    (recursive : ∀ smaller, smaller < fuel → ActualInferExprFuelRetainedSoundness smaller) :
  ∀ {hinted : Option (List Ty × State)} {wholeContext inferenceContext : Frontend.SourceInference.Context}
    {wholeReturn : Ty} {expression : Syntax.Expr} {expected : Option Ty}
    {argumentSources : List Syntax.Expr} {arguments : List InferredExpression}
    {stored : InferredExpression × InferredExpression × Ty} {call : ExpressionId}
    {initial argumentState unifiedState resultState evidenceState : State}
    {inferred : InferredExpression} {roots : List NodeId}
    {finalized : Frontend.SourceInference.Result}
    {semanticSource : TypedSource}
    {frames : List InitializedLetBinding}
    {semanticContext : SourceSemantics.Context},
    HintedArgumentsReady fuel hinted initial argumentSources.length finalized semanticContext →
    Detail.argumentsWithHints hinted (Detail.inferExprsFuel fuel inferenceContext argumentSources initial)
      (fun hints start => Detail.inferConstructorArgumentsFuel fuel inferenceContext argumentSources
        hints start) = .ok (arguments, argumentState) →
    Detail.memrefStoreArguments arguments argumentState = .ok stored →
    Detail.unify argumentState stored.2.1.type stored.2.2 = .ok unifiedState →
    Detail.recordExpressionWithExpected inferenceContext expression call Ty.unit
      (.memrefStore stored.1.id stored.2.1.id) [] expected unifiedState =
        .ok (inferred, resultState) →
    FinalInferenceResources wholeContext wholeReturn evidenceState roots
      finalized →
    ExecutableCoercionInterfaces.SourceInterfaces wholeContext.signatures
      finalized.solvedRequirements finalized.typedSource →
    finalized.substitution.SemanticallyExtends
      resultState.inference.substitution →
    inferenceContext.signatures = wholeContext.signatures →
    inferenceContext.scope.genericOwner = wholeContext.scope.genericOwner →
    inferenceContext.typeParameters = wholeContext.typeParameters →
    inferenceContext.assumptions = wholeContext.assumptions →
    ProgramSignatureFormationValidated inferenceContext.signatures →
    (∀ candidate ∈ inferenceContext.signatures.functions,
      candidate.scheme.body = .function
        (Ty.productMany candidate.parameterTypes)
        (Ty.productMany candidate.returnTypes)) →
    SignatureCatalogWellFormed inferenceContext.signatures →
    SignatureParametersWellFormed inferenceContext.scope.genericOwner
      inferenceContext.typeParameters →
    RecursiveExpressionInvariant wholeContext finalized initial
      semanticContext →
    ActualContext wholeContext finalized frames semanticContext →
    ActualStateInvariant initial (evidenceState.toTypedSource roots) →
    (∀ expectedType ∈ expected,
      expectedType.VariablesBelow initial.inference.next) →
    (∀ expectedType ∈ expected,
      TypeAdmissible semanticContext (finalized.substitution.apply expectedType)) →
    ProperDescendantsPreserved finalized.substitution
      (resultState.toTypedSource roots) finalized.typedSource
      (.expression inferred.id) →
    RawProperDescendantsPreserved (resultState.toTypedSource roots)
      (evidenceState.toTypedSource roots) (.expression inferred.id) →
    resultState.integerPatterns ⊆ evidenceState.integerPatterns →
    resultState.integerLiterals ⊆ evidenceState.integerLiterals →
    resultState.requirements ⊆ evidenceState.requirements →
    ExpressionRequirementsRetainedAt
      (resultState.toTypedSource roots) finalized.typedSource inferred.id →
    ExpressionCoercionPrimariesRetainedAt
      (resultState.toTypedSource roots) finalized.typedSource inferred.id →
    ExpressionOperatorSiteRetainedAt
      (resultState.toTypedSource roots) finalized.typedSource inferred.id →
    ExpressionDirectChildrenRetainedAt
      (resultState.toTypedSource roots) finalized.typedSource inferred.id →
    TemplateScopeCovered finalized.typedSource semanticContext
      (.expression inferred.id) →
    ProperDescendantsPreserved finalized.substitution (resultState.toTypedSource roots)
      semanticSource (.expression inferred.id) →
    ActualContext.Covers finalized frames (.expression inferred.id) →
    ExpressionTypingBase (resultState.toTypedSource roots) semanticSource
      semanticContext finalized.substitution inferred := by
  intro hinted wholeContext inferenceContext wholeReturn expression expected argumentSources arguments
    stored call initial argumentState unifiedState resultState evidenceState
    inferred roots finalized semanticSource frames semanticContext hintsReady argumentsSuccess argument
    unification recording resources interfaces resultSubstitutionExtension signaturesEq ownerEq
    typeParametersEq assumptionsEq signatureFormation functionsCanonical catalog canonical invariant
    actual operational expectedBelow _expectedAdmissible finalPreserved rawProper integerPatternsSubset
    integerLiteralsSubset requirementsSubset retained coercionsRetained _operatorsRetained childrenRetained covered
    semanticPreserved actualCovered
  obtain ⟨argumentsEq, resolved⟩ := Detail.memrefStoreArguments_ok argument
  subst argumentsEq
  have argumentProperties := hintsReady.inferenceProperties invariant.ready
    signatureFormation functionsCanonical argumentsSuccess
  have operands := Detail.memrefStore_operands_variablesBelow argumentProperties.2.1
    argumentProperties.2.2 argument
  have unifyProgress := Detail.unify_inferenceProgress argumentProperties.2.1.solved operands.1
    operands.2 unification
  have unifiedReady := Detail.unify_preserves_inferenceReady argumentProperties.2.1 operands.1
    operands.2 unification
  have unifiedExpected : ∀ type ∈ expected, type.VariablesBelow unifiedState.inference.next :=
    fun type member => (expectedBelow type member).weaken
      (argumentProperties.1.trans unifyProgress).next_le
  have recordProperties := Detail.recordExpressionWithExpected_inferenceProperties
    unifiedReady (Ty.variablesBelow_constructor _ _) unifiedExpected recording
  have unifiedExtension := resultSubstitutionExtension.trans recordProperties.1.substitution_extends
  have argumentExtension := unifiedExtension.trans unifyProgress.substitution_extends
  have unifiedToParent : TypingSourceExtends (unifiedState.toTypedSource roots)
      (resultState.toTypedSource roots) :=
    ⟨Detail.recordExpressionWithExpected_preserves_owner recording,
      recordExpressionWithExpected_success_nodesPrefix recording⟩
  have argumentToUnified : TypingSourceExtends (argumentState.toTypedSource roots)
      (unifiedState.toTypedSource roots) := by
    constructor
    · change unifiedState.owner = argumentState.owner
      have headerEq := Detail.unify_state_header unification
      simpa [Frontend.SourceInference.State.header] using
        congrArg Frontend.SourceInference.State.Header.owner headerEq
    · change argumentState.nodes <+: unifiedState.nodes
      rw [(Detail.unify_occurrenceState_eq unification).1]
      exact List.prefix_rfl
  have argumentToParent := TypingSourceExtends.trans argumentToUnified unifiedToParent
  obtain ⟨_, contains⟩ := recordExpressionWithExpected_success_containsExpression recording roots
  have argumentEdge : ∀ argument ∈ [stored.1, stored.2.1],
      DirectChild (resultState.toTypedSource roots) (.expression inferred.id) (.expression argument.id) := by
    intro argument member
    refine ⟨.expression _, ⟨contains.1, rfl⟩, ?_⟩
    simp at member
    rcases member with rfl | rfl <;> simp [nodeChildIds, Node.references, ExpressionForm.references]
  have argumentPatterns : argumentState.integerPatterns ⊆ evidenceState.integerPatterns := by
    intro origin member
    apply integerPatternsSubset
    rw [recordExpressionWithExpected_integerPatterns_eq recording,
      (Detail.unify_integerPatternMetadata_eq unification).1]
    exact member
  have argumentLiterals : argumentState.integerLiterals ⊆ evidenceState.integerLiterals := by
    intro origin member
    apply integerLiteralsSubset
    rw [Detail.recordExpressionWithExpected_integerLiterals_eq recording,
      Detail.unify_integerLiterals unification]
    exact member
  have argumentRequirements : argumentState.requirements ⊆ evidenceState.requirements := by
    intro requirement member
    apply requirementsSubset
    apply Detail.recordExpressionWithExpected_requirements_subset recording
    rw [Detail.unify_requirements_eq unification]
    exact member
  have argumentsTyped := actualArgumentsFinalSubtreeSoundness recursive hintsReady
    argumentsSuccess resources interfaces argumentExtension signaturesEq ownerEq typeParametersEq assumptionsEq
    signatureFormation functionsCanonical catalog canonical invariant actual operational
    (fun argument member => (semanticPreserved.childSubtree (argumentEdge argument member)).monoBefore argumentToParent)
    (fun argument member => (finalPreserved.childSubtree (argumentEdge argument member)).monoBefore argumentToParent)
    (fun argument member => ((rawProper.childSubtree (argumentEdge argument member)).monoBefore argumentToParent).proper)
    argumentPatterns argumentLiterals argumentRequirements
    (fun argument member => covered.expressionChild resources.graph_closed (childrenRetained (argumentEdge argument member)))
    (fun argument member => actualCovered.directChild (childrenRetained (argumentEdge argument member)))
  have storeType := memrefStore_formType resolved argumentExtension unification unifiedExtension
    argumentsTyped
  exact recordExpressionWithExpected_success_expressionTypingBase_actual resources interfaces
    recording resultSubstitutionExtension requirementsSubset retained coercionsRetained
    catalog signaturesEq invariant storeType.1 storeType.2 covered

/-- `a.length()`: the call is a group over its callee `a.length`, inferred after
its empty argument row, and has the callee's type. -/
theorem actualLengthMethodCall_typing {fuel : Nat}
    (recursive : ∀ smaller, smaller < fuel + 1 → ActualInferExprFuelRetainedSoundness smaller) :
  ∀ {hinted : Option (List Ty × State)} {wholeContext inferenceContext : Frontend.SourceInference.Context}
    {wholeReturn : Ty} {expression callee : Syntax.Expr} {expected : Option Ty}
    {argumentSources : List Syntax.Expr} {arguments : List InferredExpression}
    {call : ExpressionId}
    {initial argumentState calleeState resultState evidenceState : State}
    {inferredCallee inferred : InferredExpression} {roots : List NodeId}
    {finalized : Frontend.SourceInference.Result}
    {semanticSource : TypedSource}
    {frames : List InitializedLetBinding}
    {semanticContext : SourceSemantics.Context},
    HintedArgumentsReady fuel hinted initial argumentSources.length finalized semanticContext →
    Detail.argumentsWithHints hinted (Detail.inferExprsFuel fuel inferenceContext argumentSources initial)
      (fun hints start => Detail.inferConstructorArgumentsFuel fuel inferenceContext argumentSources
        hints start) = .ok (arguments, argumentState) →
    Detail.inferExprFuel fuel inferenceContext callee none argumentState = .ok (inferredCallee, calleeState) →
    Detail.recordExpressionWithExpected inferenceContext expression call inferredCallee.type
      (.group inferredCallee.id) [] expected calleeState = .ok (inferred, resultState) →
    FinalInferenceResources wholeContext wholeReturn evidenceState roots
      finalized →
    ExecutableCoercionInterfaces.SourceInterfaces wholeContext.signatures
      finalized.solvedRequirements finalized.typedSource →
    finalized.substitution.SemanticallyExtends
      resultState.inference.substitution →
    inferenceContext.signatures = wholeContext.signatures →
    inferenceContext.scope.genericOwner = wholeContext.scope.genericOwner →
    inferenceContext.typeParameters = wholeContext.typeParameters →
    inferenceContext.assumptions = wholeContext.assumptions →
    ProgramSignatureFormationValidated inferenceContext.signatures →
    (∀ candidate ∈ inferenceContext.signatures.functions,
      candidate.scheme.body = .function
        (Ty.productMany candidate.parameterTypes)
        (Ty.productMany candidate.returnTypes)) →
    SignatureCatalogWellFormed inferenceContext.signatures →
    SignatureParametersWellFormed inferenceContext.scope.genericOwner
      inferenceContext.typeParameters →
    RecursiveExpressionInvariant wholeContext finalized initial
      semanticContext →
    ActualContext wholeContext finalized frames semanticContext →
    ActualStateInvariant initial (evidenceState.toTypedSource roots) →
    (∀ expectedType ∈ expected,
      expectedType.VariablesBelow initial.inference.next) →
    (∀ expectedType ∈ expected,
      TypeAdmissible semanticContext (finalized.substitution.apply expectedType)) →
    ProperDescendantsPreserved finalized.substitution
      (resultState.toTypedSource roots) finalized.typedSource
      (.expression inferred.id) →
    RawProperDescendantsPreserved (resultState.toTypedSource roots)
      (evidenceState.toTypedSource roots) (.expression inferred.id) →
    resultState.integerPatterns ⊆ evidenceState.integerPatterns →
    resultState.integerLiterals ⊆ evidenceState.integerLiterals →
    resultState.requirements ⊆ evidenceState.requirements →
    ExpressionRequirementsRetainedAt
      (resultState.toTypedSource roots) finalized.typedSource inferred.id →
    ExpressionCoercionPrimariesRetainedAt
      (resultState.toTypedSource roots) finalized.typedSource inferred.id →
    ExpressionOperatorSiteRetainedAt
      (resultState.toTypedSource roots) finalized.typedSource inferred.id →
    ExpressionDirectChildrenRetainedAt
      (resultState.toTypedSource roots) finalized.typedSource inferred.id →
    TemplateScopeCovered finalized.typedSource semanticContext
      (.expression inferred.id) →
    ProperDescendantsPreserved finalized.substitution (resultState.toTypedSource roots)
      semanticSource (.expression inferred.id) →
    ActualContext.Covers finalized frames (.expression inferred.id) →
    ExpressionTypingBase (resultState.toTypedSource roots) semanticSource
      semanticContext finalized.substitution inferred := by
  intro hinted wholeContext inferenceContext wholeReturn expression callee expected argumentSources arguments
    call initial argumentState calleeState resultState evidenceState inferredCallee inferred roots
    finalized semanticSource frames semanticContext hintsReady argumentsSuccess calleeSuccess recording
    resources interfaces resultSubstitutionExtension signaturesEq ownerEq
    typeParametersEq assumptionsEq signatureFormation functionsCanonical catalog canonical invariant
    actual operational expectedBelow _expectedAdmissible finalPreserved rawProper integerPatternsSubset
    integerLiteralsSubset requirementsSubset retained coercionsRetained _operatorsRetained childrenRetained covered
    semanticPreserved actualCovered
  have argumentProperties := hintsReady.inferenceProperties invariant.ready
    signatureFormation functionsCanonical argumentsSuccess
  have calleeProperties := Detail.inferExprFuel_inferenceProperties argumentProperties.2.1
    signatureFormation functionsCanonical (by simp) calleeSuccess
  have expectedAtCallee : ∀ type ∈ expected, type.VariablesBelow calleeState.inference.next :=
    fun type member => (expectedBelow type member).weaken (argumentProperties.1.trans calleeProperties.1).next_le
  have recordProperties := Detail.recordExpressionWithExpected_inferenceProperties
    calleeProperties.2.1 calleeProperties.2.2 expectedAtCallee recording
  have calleeExtension := resultSubstitutionExtension.trans recordProperties.1.substitution_extends
  have argumentExtension := calleeExtension.trans calleeProperties.1.substitution_extends
  have argumentInvariant := invariant.ofArguments signatureFormation functionsCanonical hintsReady.frame
    hintsReady.below argumentExtension argumentsSuccess
  have argumentOperational := operational.ofArguments hintsReady.frame argumentsSuccess
    argumentProperties.1.next_le
  have calleeToParent : TypingSourceExtends (calleeState.toTypedSource roots)
      (resultState.toTypedSource roots) :=
    ⟨Detail.recordExpressionWithExpected_preserves_owner recording,
      recordExpressionWithExpected_success_nodesPrefix recording⟩
  obtain ⟨_, contains⟩ := recordExpressionWithExpected_success_containsExpression recording roots
  have edge : DirectChild (resultState.toTypedSource roots)
      (.expression inferred.id) (.expression inferredCallee.id) := by
    refine ⟨.expression _, ⟨contains.1, rfl⟩, ?_⟩
    simp [nodeChildIds, Node.references, ExpressionForm.references]
  have finalEdge := childrenRetained edge
  have childPatterns : calleeState.integerPatterns ⊆ evidenceState.integerPatterns := by
    rw [← recordExpressionWithExpected_integerPatterns_eq recording]
    exact integerPatternsSubset
  have childLiterals : calleeState.integerLiterals ⊆ evidenceState.integerLiterals := by
    rw [← Detail.recordExpressionWithExpected_integerLiterals_eq recording]
    exact integerLiteralsSubset
  have childRequirements := List.Subset.trans
    (Detail.recordExpressionWithExpected_requirements_subset recording) requirementsSubset
  have typed := actualInferExprFuelFinalSubtreeSoundness_of_retainedSoundness
    (recursive fuel (Nat.lt_succ_self _))
    calleeSuccess resources interfaces calleeExtension signaturesEq ownerEq typeParametersEq
    assumptionsEq signatureFormation functionsCanonical catalog canonical argumentInvariant actual
    argumentOperational (by simp) (by simp)
    ((semanticPreserved.childSubtree edge).monoBefore calleeToParent)
    ((finalPreserved.childSubtree edge).monoBefore calleeToParent)
    ((rawProper.childSubtree edge).monoBefore calleeToParent).proper childPatterns childLiterals
    childRequirements (covered.expressionChild resources.graph_closed finalEdge)
    (actualCovered.directChild finalEdge)
  have formType : ExpressionFormHasRawType semanticSource semanticContext
      ((ExpressionForm.group inferredCallee.id).applySubstitution finalized.substitution)
      (finalized.substitution.apply inferredCallee.type) (.ordinary []) := by
    simpa [ExpressionForm.applySubstitution] using ExpressionFormHasRawType.group typed
  exact recordExpressionWithExpected_success_expressionTypingBase_actual resources interfaces
    recording resultSubstitutionExtension requirementsSubset retained coercionsRetained
    catalog signaturesEq invariant formType typed.type_admissible covered

/-- A trait method's parameter types at type variables for its trait's parameters are admissible
under a substitution whose range is admissible: the substitution takes each variable to an
admissible type, and the method's types are well scoped in its trait's parameters. -/
theorem traitMethodParameters_finalAdmissible
    {active : SourceSemantics.Context} {substitution : Substitution}
    {signature : ProgramTraitSignature} {method : ProgramTraitMethodSignature}
    {traitArguments : List Ty}
    (catalog : SignatureCatalogWellFormed active.signatures)
    (binders : TypeParameterBindersWellFormed active)
    (residual : active.residualTypeVariables = true)
    (range : SubstitutionRangeAdmissible active substitution)
    (signatureMember : signature ∈ active.signatures.traits)
    (methodMember : method ∈ signature.methods)
    (typeParametersNil : method.typeParameters = [])
    (lengthEq : traitArguments.length = signature.parameters.length)
    (variables : ∀ type ∈ traitArguments, ∃ metavariable, type = .variable metavariable) :
    ∀ type ∈ method.parameterTypes.map
        (ParameterSubstitution.apply (signature.parameters.zip traitArguments)),
      TypeAdmissible active (substitution.apply type) := by
  have signatureWellFormed := catalog.traits_semantic signature signatureMember
  have methodWellFormed := signatureWellFormed.methods method methodMember
  have methodParameterTypes := methodWellFormed.parameter_types
  rw [typeParametersNil, List.append_nil] at methodParameterTypes
  have innerExact : SourceSemantics.ParameterSubstitution.Exact
      (signature.parameters.zip traitArguments) signature.parameters :=
    StructuralSubstitution.ParameterSubstitution.exact_zip
      signatureWellFormed.parameters_nodup (Nat.le_of_eq lengthEq.symm)
  have rangeEq : FlexibleSubstitution.ParameterSubstitution.mapRange substitution
        (signature.parameters.zip traitArguments) =
      signature.parameters.zip (traitArguments.map substitution.apply) :=
    FlexibleSubstitution.ParameterSubstitution.mapRange_zip substitution _ _
  have outerExact : SourceSemantics.ParameterSubstitution.Exact
      (signature.parameters.zip (traitArguments.map substitution.apply))
      signature.parameters :=
    StructuralSubstitution.ParameterSubstitution.exact_zip
      signatureWellFormed.parameters_nodup (by
        rw [List.length_map]
        exact Nat.le_of_eq lengthEq.symm)
  have outerRange : SourceSemantics.ParameterSubstitution.RangeAdmissible active
      (signature.parameters.zip (traitArguments.map substitution.apply)) := by
    intro parameter replacement entry
    have replacementMember := (List.of_mem_zip entry).2
    obtain ⟨original, originalMember, rfl⟩ := List.mem_map.mp replacementMember
    obtain ⟨metavariable, rfl⟩ := variables original originalMember
    cases found : substitution.lookup? metavariable with
    | none =>
      simp only [Substitution.apply, found, Option.getD_none]
      exact TypeAdmissible.variableOfResidual binders residual metavariable
    | some type =>
      simp only [Substitution.apply, found, Option.getD_some]
      exact range metavariable type (Substitution.lookup?_eq_some_mem found)
  intro type member
  obtain ⟨original, originalMember, rfl⟩ := List.mem_map.mp member
  have parameterScoped :=
    (methodParameterTypes original originalMember).typeWellScoped
  rw [FlexibleSubstitution.TypeWellScoped.applyFlexible_composeParameters
      (context := signatureContext active.signatures signature.id signature.parameters
        (signature.wherePredicates ++ method.wherePredicates))
      substitution _ innerExact parameterScoped, rangeEq]
  exact StructuralSubstitution.TypeWellScoped.applyParametersAdmissibleTo
    (source := signatureContext active.signatures signature.id signature.parameters
      (signature.wherePredicates ++ method.wherePredicates)) (target := active)
    _ outerExact outerRange rfl binders parameterScoped

/-- The hints a call gives are admissible under a substitution whose range is admissible and which
extends the state they are given at: a function's are its parameter types, freshly instantiated,
a local's the parameters of its type, whose scheme is formed under the substitution, and a trait
method's its parameter types at its trait's fresh types. -/
theorem callArgumentHints_finalAdmissible
    {inferenceContext : Frontend.SourceInference.Context} {state start : State}
    {active : SourceSemantics.Context} {substitution : Substitution}
    {callee : Syntax.Expr} {arity : Nat} {hints : List Ty}
    (catalog : SignatureCatalogWellFormed active.signatures)
    (binders : TypeParameterBindersWellFormed active)
    (residual : active.residualTypeVariables = true)
    (range : SubstitutionRangeAdmissible active substitution)
    (signaturesEq : active.signatures = inferenceContext.signatures)
    (schemes : ∀ binder ∈ state.localBinders,
      SchemeWellFormed active (binder.applySubstitution substitution).scheme)
    (extension : substitution.SemanticallyExtends state.inference.substitution)
    (hinted : Detail.callArgumentHints inferenceContext callee arity state = some (hints, start)) :
    ∀ hint ∈ hints, TypeAdmissible active (substitution.apply hint) := by
  rcases Detail.callArgumentHints_cases hinted with ⟨signature, member, functionHinted⟩ |
      ⟨_, binder, found, localHinted⟩ | ⟨signature, member, method, methodMember, methodHinted⟩
  · obtain ⟨_, hintsEq, _⟩ := Detail.functionArgumentHints_some functionHinted
    subst hintsEq
    have activeMember : signature ∈ active.signatures.functions := by
      rw [signaturesEq]
      exact member
    have application := declarationApplication_afterSubstitution catalog binders residual range
      activeMember state.inference.next
    intro hint hintMember
    exact DeclarationApplicationValid.parameter_types_admissible catalog binders application _
      (List.mem_map.mpr ⟨hint, hintMember, rfl⟩)
  · obtain ⟨monomorphic, parameter, result, parts, components, _⟩ :=
      Detail.localArgumentHints_some localHinted
    have schemeFormed := schemes binder (State.lookupBinder?_eq_some_facts found).1
    have bodyAdmissible : TypeAdmissible active (substitution.apply binder.scheme.body) := by
      refine ⟨schemeFormed.binders, ?_⟩
      simpa [TypedBinder.applySubstitution, TypeSystem.Scheme.apply, Substitution.without,
        monomorphic] using schemeFormed.body
    rw [← extension binder.scheme.body] at bodyAdmissible
    change TypeAdmissible active (substitution.apply (state.resolve binder.scheme.body))
      at bodyAdmissible
    rw [Detail.functionParts?_eq_some parts] at bodyAdmissible
    have functionAdmissible : TypeAdmissible active
        (.function (substitution.apply parameter) (substitution.apply result)) := by
      simpa [Substitution.apply] using bodyAdmissible
    exact parameterTypesForArity?_success_admissible
      (TypeAdmissible.function_parameter functionAdmissible) components
  · obtain ⟨_, hintsEq, _⟩ := Detail.traitMethodArgumentHints_some methodHinted
    subst hintsEq
    have activeMember : signature ∈ active.signatures.traits := by
      rw [signaturesEq]
      exact member
    exact traitMethodParameters_finalAdmissible catalog binders residual range activeMember
      methodMember (Detail.traitMethodArgumentHints_typeParameters methodHinted)
      (Detail.freshTraitArguments_frame signature state).length_eq
      (Detail.freshTraitArguments_variables signature state)

theorem actualInferExprFuelRetainedSoundness_call_nonConstructor {fuel : Nat}
    (recursive : ∀ smaller, smaller < fuel + 1 → ActualInferExprFuelRetainedSoundness smaller) :
  ∀ {wholeContext inferenceContext : Frontend.SourceInference.Context}
    {wholeReturn : Ty} {expression callee : Syntax.Expr} {arguments : Syntax.DelimitedList Syntax.Expr} {expected : Option Ty}
    {initial resultState evidenceState : State}
    {inferred : InferredExpression} {roots : List NodeId}
    {finalized : Frontend.SourceInference.Result}
    {semanticSource : TypedSource}
    {frames : List InitializedLetBinding}
    {semanticContext : SourceSemantics.Context},
    expression.value = .call callee arguments →
    Detail.constructorCalleeCandidates inferenceContext initial.allocateExpressionId.2 callee = .ok [] →
    Detail.inferExprFuel (fuel + 1) inferenceContext expression expected initial =
        .ok (inferred, resultState) →
    FinalInferenceResources wholeContext wholeReturn evidenceState roots
      finalized →
    ExecutableCoercionInterfaces.SourceInterfaces wholeContext.signatures
      finalized.solvedRequirements finalized.typedSource →
    finalized.substitution.SemanticallyExtends
      resultState.inference.substitution →
    inferenceContext.signatures = wholeContext.signatures →
    inferenceContext.scope.genericOwner = wholeContext.scope.genericOwner →
    inferenceContext.typeParameters = wholeContext.typeParameters →
    inferenceContext.assumptions = wholeContext.assumptions →
    ProgramSignatureFormationValidated inferenceContext.signatures →
    (∀ candidate ∈ inferenceContext.signatures.functions,
      candidate.scheme.body = .function
        (Ty.productMany candidate.parameterTypes)
        (Ty.productMany candidate.returnTypes)) →
    SignatureCatalogWellFormed inferenceContext.signatures →
    SignatureParametersWellFormed inferenceContext.scope.genericOwner
      inferenceContext.typeParameters →
    RecursiveExpressionInvariant wholeContext finalized initial
      semanticContext →
    ActualContext wholeContext finalized frames semanticContext →
    ActualStateInvariant initial (evidenceState.toTypedSource roots) →
    (∀ expectedType ∈ expected,
      expectedType.VariablesBelow initial.inference.next) →
    (∀ expectedType ∈ expected,
      TypeAdmissible semanticContext (finalized.substitution.apply expectedType)) →
    ProperDescendantsPreserved finalized.substitution
      (resultState.toTypedSource roots) finalized.typedSource
      (.expression inferred.id) →
    RawProperDescendantsPreserved (resultState.toTypedSource roots)
      (evidenceState.toTypedSource roots) (.expression inferred.id) →
    resultState.integerPatterns ⊆ evidenceState.integerPatterns →
    resultState.integerLiterals ⊆ evidenceState.integerLiterals →
    resultState.requirements ⊆ evidenceState.requirements →
    ExpressionRequirementsRetainedAt
      (resultState.toTypedSource roots) finalized.typedSource inferred.id →
    ExpressionCoercionPrimariesRetainedAt
      (resultState.toTypedSource roots) finalized.typedSource inferred.id →
    ExpressionOperatorSiteRetainedAt
      (resultState.toTypedSource roots) finalized.typedSource inferred.id →
    ExpressionDirectChildrenRetainedAt
      (resultState.toTypedSource roots) finalized.typedSource inferred.id →
    TemplateScopeCovered finalized.typedSource semanticContext
      (.expression inferred.id) →
    ProperDescendantsPreserved finalized.substitution (resultState.toTypedSource roots)
      semanticSource (.expression inferred.id) →
    ActualContext.Covers finalized frames (.expression inferred.id) →
    ExpressionTypingBase (resultState.toTypedSource roots) semanticSource
      semanticContext finalized.substitution inferred := by
  intro wholeContext inferenceContext wholeReturn expression callee arguments expected initial
    resultState evidenceState inferred roots finalized semanticSource
    frames semanticContext expressionEq nonConstructor success resources interfaces resultSubstitutionExtension signaturesEq
    ownerEq typeParametersEq assumptionsEq signatureFormation
    functionsCanonical catalog canonical invariant actual operational expectedBelow expectedAdmissible
    finalPreserved rawProper integerPatternsSubset integerLiteralsSubset requirementsSubset
    retained coercionsRetained _operatorsRetained childrenRetained covered semanticPreserved actualCovered
  generalize allocationEq : initial.allocateExpressionId = allocatedPair
  rcases allocatedPair with ⟨id, allocated⟩
  have allocatedInvariant := invariant.allocateExpressionId allocationEq
  have allocatedOperational := operational.allocateExpressionId allocationEq
  have allocatedExpected : ∀ type ∈ expected, type.VariablesBelow allocated.inference.next := by
    rw [allocateExpressionId_inferenceNext_eq allocationEq]
    exact expectedBelow
  have noConstructor : Detail.constructorCalleeCandidates inferenceContext allocated callee = .ok [] := by
    simpa only [allocationEq] using nonConstructor
  have hintBinders := invariant.typeParameterBinders
    (by simpa only [ownerEq, typeParametersEq] using canonical)
  have hintCatalog : SignatureCatalogWellFormed semanticContext.signatures := by
    rw [invariant.signatures_eq_whole, ← signaturesEq]; exact catalog
  have hintRange := resources.substitutionRangeAdmissible hintBinders invariant.signatures_eq_whole
    invariant.typeParametersEq invariant.declarationEq invariant.residual
  have hintsReady : HintedArgumentsReady fuel
      (Detail.callArgumentHints inferenceContext callee
        (Detail.callElements inferenceContext allocated callee arguments.elements).length allocated)
      allocated (Detail.callElements inferenceContext allocated callee arguments.elements).length
      finalized semanticContext :=
    ⟨fun _ _ hinted => Detail.callArgumentHints_frame hinted,
      fun _ _ hinted => Detail.callArgumentHints_variablesBelow allocatedInvariant.ready
        signatureFormation hinted,
      fun _ _ hinted => callArgumentHints_finalAdmissible hintCatalog hintBinders invariant.residual
        hintRange (invariant.signatures_eq_whole.trans signaturesEq.symm)
        allocatedInvariant.active.formation.schemes allocatedInvariant.substitutionExtension hinted,
      fun _ _ _ => recursive fuel (Nat.lt_succ_self fuel)⟩
  cases inferExprFuel_success_call_dispatch_facts expressionEq allocationEq success with
  | constructor discovery fresh application =>
    rw [noConstructor] at discovery
    cases discovery
  | selected argumentsSuccess origin selection recording =>
    exact actualSelectedCall_typing
      (fun smaller less => recursive smaller (Nat.lt_trans less (Nat.lt_succ_self fuel)))
      hintsReady argumentsSuccess selection recording origin.candidatesSubset
      resources interfaces resultSubstitutionExtension signaturesEq ownerEq typeParametersEq assumptionsEq
      signatureFormation functionsCanonical catalog canonical allocatedInvariant actual allocatedOperational
      allocatedExpected expectedAdmissible finalPreserved rawProper integerPatternsSubset integerLiteralsSubset
      requirementsSubset retained coercionsRetained _operatorsRetained childrenRetained covered semanticPreserved actualCovered
  | builtin argumentsSuccess recording =>
    exact actualBuiltinCall_typing
      (fun smaller less => recursive smaller (Nat.lt_trans less (Nat.lt_succ_self fuel)))
      hintsReady argumentsSuccess recording resources interfaces resultSubstitutionExtension
      signaturesEq ownerEq typeParametersEq assumptionsEq signatureFormation functionsCanonical catalog canonical
      allocatedInvariant actual allocatedOperational allocatedExpected expectedAdmissible finalPreserved rawProper
      integerPatternsSubset integerLiteralsSubset requirementsSubset retained coercionsRetained _operatorsRetained
      childrenRetained covered semanticPreserved actualCovered
  | arrayLength argumentsSuccess argument recording =>
    exact actualArrayLengthCall_typing
      (fun smaller less => recursive smaller (Nat.lt_trans less (Nat.lt_succ_self fuel)))
      hintsReady argumentsSuccess argument recording resources interfaces resultSubstitutionExtension
      signaturesEq ownerEq typeParametersEq assumptionsEq signatureFormation functionsCanonical catalog canonical
      allocatedInvariant actual allocatedOperational allocatedExpected expectedAdmissible finalPreserved rawProper
      integerPatternsSubset integerLiteralsSubset requirementsSubset retained coercionsRetained _operatorsRetained
      childrenRetained covered semanticPreserved actualCovered
  | toArray argumentsSuccess argument recording =>
    exact actualToArrayCall_typing
      (fun smaller less => recursive smaller (Nat.lt_trans less (Nat.lt_succ_self fuel)))
      hintsReady argumentsSuccess argument recording resources interfaces resultSubstitutionExtension
      signaturesEq ownerEq typeParametersEq assumptionsEq signatureFormation functionsCanonical catalog canonical
      allocatedInvariant actual allocatedOperational allocatedExpected expectedAdmissible finalPreserved rawProper
      integerPatternsSubset integerLiteralsSubset requirementsSubset retained coercionsRetained _operatorsRetained
      childrenRetained covered semanticPreserved actualCovered
  | memrefLoad argumentsSuccess argument recording =>
    exact actualMemrefLoadCall_typing
      (fun smaller less => recursive smaller (Nat.lt_trans less (Nat.lt_succ_self fuel)))
      hintsReady argumentsSuccess argument recording resources interfaces resultSubstitutionExtension
      signaturesEq ownerEq typeParametersEq assumptionsEq signatureFormation functionsCanonical catalog canonical
      allocatedInvariant actual allocatedOperational allocatedExpected expectedAdmissible finalPreserved rawProper
      integerPatternsSubset integerLiteralsSubset requirementsSubset retained coercionsRetained _operatorsRetained
      childrenRetained covered semanticPreserved actualCovered
  | memrefStore argumentsSuccess argument unification recording =>
    exact actualMemrefStoreCall_typing
      (fun smaller less => recursive smaller (Nat.lt_trans less (Nat.lt_succ_self fuel)))
      hintsReady argumentsSuccess argument unification recording resources interfaces resultSubstitutionExtension
      signaturesEq ownerEq typeParametersEq assumptionsEq signatureFormation functionsCanonical catalog canonical
      allocatedInvariant actual allocatedOperational allocatedExpected expectedAdmissible finalPreserved rawProper
      integerPatternsSubset integerLiteralsSubset requirementsSubset retained coercionsRetained _operatorsRetained
      childrenRetained covered semanticPreserved actualCovered
  | elementRef argumentsSuccess argument recording =>
    exact actualElementRefCall_typing
      (fun smaller less => recursive smaller (Nat.lt_trans less (Nat.lt_succ_self fuel)))
      hintsReady argumentsSuccess argument recording resources interfaces resultSubstitutionExtension
      signaturesEq ownerEq typeParametersEq assumptionsEq signatureFormation functionsCanonical catalog canonical
      allocatedInvariant actual allocatedOperational allocatedExpected expectedAdmissible finalPreserved rawProper
      integerPatternsSubset integerLiteralsSubset requirementsSubset retained coercionsRetained _operatorsRetained
      childrenRetained covered semanticPreserved actualCovered
  | traitMethod argumentsSuccess signatureMember methodUnique recording =>
    exact actualTraitMethodCall_typing
      (fun smaller less => recursive smaller (Nat.lt_trans less (Nat.lt_succ_self fuel)))
      hintsReady argumentsSuccess signatureMember methodUnique recording resources interfaces
      resultSubstitutionExtension
      signaturesEq ownerEq typeParametersEq assumptionsEq signatureFormation functionsCanonical catalog canonical
      allocatedInvariant actual allocatedOperational allocatedExpected expectedAdmissible finalPreserved rawProper
      integerPatternsSubset integerLiteralsSubset requirementsSubset retained coercionsRetained _operatorsRetained
      childrenRetained covered semanticPreserved actualCovered
  | lengthMethod argumentsSuccess calleeSuccess _ recording =>
    exact actualLengthMethodCall_typing recursive hintsReady argumentsSuccess calleeSuccess recording
      resources interfaces resultSubstitutionExtension signaturesEq ownerEq typeParametersEq assumptionsEq
      signatureFormation functionsCanonical catalog canonical allocatedInvariant actual allocatedOperational
      allocatedExpected expectedAdmissible finalPreserved rawProper integerPatternsSubset integerLiteralsSubset
      requirementsSubset retained coercionsRetained _operatorsRetained childrenRetained covered semanticPreserved actualCovered
  | indirect argumentsSuccess calleeSuccess applicationSuccess recording =>
    exact actualIndirectCall_typing recursive hintsReady argumentsSuccess calleeSuccess applicationSuccess recording
      resources interfaces resultSubstitutionExtension signaturesEq ownerEq typeParametersEq assumptionsEq
      signatureFormation functionsCanonical catalog canonical allocatedInvariant actual allocatedOperational
      allocatedExpected expectedAdmissible finalPreserved rawProper integerPatternsSubset integerLiteralsSubset
      requirementsSubset retained coercionsRetained _operatorsRetained childrenRetained covered semanticPreserved actualCovered

end Solcore.SourceSemantics.SourceInferenceSoundness
end
