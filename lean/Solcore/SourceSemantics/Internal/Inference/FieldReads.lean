import Solcore.SourceSemantics.Dynamic.Internal.PatternCompleteness
import Solcore.Frontend.SourceInference.Internal.ExpressionProperties

/-!
# Struct field reads

A read of a struct's field (`Detail.structFieldOf?`) selects one payload position of the struct's
one constructor, at the arguments of the nominal type it reads. These laws give the read the
Source's rule for `ExpressionForm.member`: the selected payload type is admissible, and the
projection is uniform (`UniformMemberProjection`). A field place appends the same projection to
its base place (`SourcePlaceHasType.snocMember`).
-/

set_option autoImplicit false

namespace Solcore.SourceSemantics

open Frontend Frontend.SourceInference TypeSystem

/-- Strip type arguments from the left of an application spine. -/
private def nominalHead : Ty → Ty
  | .application left _ => nominalHead left
  | type => type

private theorem nominalHead_foldl (head : Ty) (arguments : List Ty) :
    nominalHead (arguments.foldl Ty.application head) = nominalHead head := by
  induction arguments generalizing head with
  | nil => rfl
  | cons argument arguments induction =>
      simp only [List.foldl_cons]
      rw [induction]
      rfl

private theorem nominalHead_nominal (declaration : Resolved.DeclarationId) (arguments : List Ty) :
    nominalHead (Ty.nominal declaration arguments) = .constructor (.declaration declaration) := by
  unfold Ty.nominal Ty.applyMany
  rw [nominalHead_foldl]
  rfl

/-- A nominal type names one declaration. -/
private theorem nominal_declaration_eq
    {leftDeclaration rightDeclaration : Resolved.DeclarationId}
    {leftArguments rightArguments : List Ty}
    (equal : Ty.nominal leftDeclaration leftArguments =
      Ty.nominal rightDeclaration rightArguments) :
    leftDeclaration = rightDeclaration := by
  have heads := congrArg nominalHead equal
  rw [nominalHead_nominal, nominalHead_nominal] at heads
  cases heads
  rfl

/-- A struct read's projection: at an admissible nominal type of a cataloged struct, whose one
constructor has the payload type `member` at `index` at the type's arguments, the projection is
uniform and its type admissible. -/
theorem uniformMemberProjection_structField {context : Context}
    (catalog : SignatureCatalogWellFormed context.signatures)
    {dataType : ProgramDataSignature} {constructor : ProgramDataConstructorSignature}
    {arguments : List Ty} {index : Nat} {member : Ty}
    (dataMem : dataType ∈ context.signatures.dataTypes)
    (constructorsEq : dataType.constructors = [constructor])
    (baseAdmissible : TypeAdmissible context (Ty.nominal dataType.id arguments))
    (payload : (Detail.instantiateDataConstructor dataType constructor arguments).payloadTypes[index]? =
      some member) :
    UniformMemberProjection context (Ty.nominal dataType.id arguments) index member ∧
      TypeAdmissible context member := by
  have dataWellFormed := catalog.data_semantic dataType dataMem
  have constructorMem : constructor ∈ dataType.constructors := by
    rw [constructorsEq]
    exact List.mem_singleton_self _
  obtain ⟨arity, argumentsAdmissible⟩ := TypeAdmissible.nominal_data_arguments catalog dataMem
    baseAdmissible
  have exact : ParameterSubstitution.Exact (dataType.parameters.zip arguments)
      dataType.parameters :=
    ParameterSubstitution.exact_zip dataWellFormed.parameters_nodup arity
  have ordered : ParameterSubstitution.orderedArguments (dataType.parameters.zip arguments)
      dataType.parameters = arguments :=
    ParameterSubstitution.orderedArguments_zip dataWellFormed.parameters_nodup arity
  have instantiationAdmissible : DataConstructorInstantiation.Admissible context
      (Detail.instantiateDataConstructor dataType constructor arguments) := by
    refine .intro dataType constructor dataMem constructorMem
      (dataWellFormed.constructor_owners constructor constructorMem) rfl exact ?_ rfl ?_
    · intro parameter replacement entry
      exact argumentsAdmissible replacement (List.of_mem_zip entry).2
    · change Ty.nominal dataType.id arguments = Ty.nominal dataType.id
        (ParameterSubstitution.orderedArguments (dataType.parameters.zip arguments)
          dataType.parameters)
      rw [ordered]
  have memberAdmissible : TypeAdmissible context member :=
    DataConstructorInstantiation.Admissible.payload_type_admissible catalog baseAdmissible.binders
      instantiationAdmissible (List.mem_of_getElem? payload)
  refine ⟨.intro dataMem exact (by rw [ordered]) baseAdmissible memberAdmissible
    (by rw [constructorsEq]; simp) ?_ ?_, memberAdmissible⟩
  · intro candidate candidateMem
    rw [constructorsEq] at candidateMem
    rw [List.mem_singleton.mp candidateMem]
    exact payload
  · intro instantiation admissible resultEq
    have constructorEq : instantiation.constructor = constructor.id := by
      cases admissible with
      | intro instanceData instanceConstructor instanceDataMem instanceConstructorMem _
          instanceConstructorEq _ _ _ instanceResultEq =>
          have ids := nominal_declaration_eq (instanceResultEq.symm.trans resultEq)
          have dataEq : instanceData = dataType :=
            StructuralSubstitution.eq_of_mem_of_mapped_nodup catalog.data_ids instanceDataMem
              dataMem ids
          subst dataEq
          rw [constructorsEq] at instanceConstructorMem
          rw [instanceConstructorEq, List.mem_singleton.mp instanceConstructorMem]
    have payloads := Dynamic.DataConstructorInstantiation.Admissible.payloadTypes_eq_of_resultType_eq
      catalog admissible dataMem constructorMem exact constructorEq (by rw [ordered]; exact resultEq)
    rw [payloads]
    exact payload

/-- A struct field's projection at the final substitution, wherever the base's final type is
admissible: the base's final type is the struct's nominal type at the final arguments, and the
field is the constructor's payload type there. -/
theorem structField_projection
    {active : SourceSemantics.Context} {inference : SourceInference.Context}
    {substitution : Substitution} {state : State} {baseType : Ty}
    {name : String} {index : Nat} {member : Ty}
    (catalog : SignatureCatalogWellFormed active.signatures)
    (signaturesEq : inference.signatures = active.signatures)
    (found : Detail.structFieldOf? inference (state.resolve baseType) name = some (index, member))
    (extension : substitution.SemanticallyExtends state.inference.substitution)
    (baseAdmissible : TypeAdmissible active (substitution.apply baseType)) :
    UniformMemberProjection active (substitution.apply baseType) index
        (substitution.apply member) ∧
      TypeAdmissible active (substitution.apply member) := by
  obtain ⟨dataType, constructor, arguments, resolvedEq, dataMem, constructorsEq, payloadEq⟩ :=
    Detail.structFieldOf?_some found
  rw [signaturesEq] at dataMem
  have baseTypeEq : substitution.apply baseType =
      Ty.nominal dataType.id (arguments.map substitution.apply) := by
    rw [← extension baseType]
    change substitution.apply (state.resolve baseType) = _
    rw [resolvedEq, StructuralSubstitution.applyFlexible_nominal]
  rw [baseTypeEq] at baseAdmissible ⊢
  have dataWellFormed := catalog.data_semantic dataType dataMem
  have constructorMem : constructor ∈ dataType.constructors := by
    rw [constructorsEq]
    exact List.mem_singleton_self _
  have arity : arguments.length = dataType.parameters.length := by
    simpa using (TypeAdmissible.nominal_data_arguments catalog dataMem baseAdmissible).1
  have compose := FlexibleSubstitution.TypesWellScoped.applyFlexible_composeParameters
    (context := signatureContext active.signatures dataType.id dataType.parameters)
    substitution (dataType.parameters.zip arguments)
    (ParameterSubstitution.exact_zip dataWellFormed.parameters_nodup arity)
    (StructuralSubstitution.TypesWellFormed.toTypesWellScoped
      (dataWellFormed.constructor_payloads constructor constructorMem))
  have payloadMapped : (Detail.instantiateDataConstructor dataType constructor
      (arguments.map substitution.apply)).payloadTypes[index]? =
        some (substitution.apply member) := by
    change (constructor.payloadTypes.map (TypeSystem.ParameterSubstitution.apply
      (dataType.parameters.zip (arguments.map substitution.apply))))[index]? = _
    rw [← FlexibleSubstitution.ParameterSubstitution.mapRange_zip, ← compose, List.getElem?_map]
    change ((Detail.instantiateDataConstructor dataType constructor arguments).payloadTypes[index]?).map
      substitution.apply = _
    rw [payloadEq]
    rfl
  exact uniformMemberProjection_structField catalog dataMem constructorsEq baseAdmissible
    payloadMapped

/-- A struct field read's form has its raw type, which is admissible, once its base is typed in
the final source. -/
theorem member_formType
    {semanticSource : TypedSource} {active : SourceSemantics.Context}
    {inference : SourceInference.Context}
    {substitution : Substitution} {state : State} {base : InferredExpression}
    {name : String} {index : Nat} {member : Ty}
    (catalog : SignatureCatalogWellFormed active.signatures)
    (signaturesEq : inference.signatures = active.signatures)
    (found : Detail.structFieldOf? inference (state.resolve base.type) name = some (index, member))
    (extension : substitution.SemanticallyExtends state.inference.substitution)
    (baseTyped : ExpressionHasType semanticSource active base.id (substitution.apply base.type)) :
    ExpressionFormHasRawType semanticSource active
        ((ExpressionForm.member base.id name index).applySubstitution substitution)
        (substitution.apply member) (.ordinary []) ∧
      TypeAdmissible active (substitution.apply member) := by
  obtain ⟨projection, memberAdmissible⟩ := structField_projection catalog signaturesEq found
    extension baseTyped.type_admissible
  exact ⟨.member baseTyped projection, memberAdmissible⟩

/-- A typed place's type is admissible: its root's is, and each projection keeps admissibility (a
mapping's value, a member's selected type, an array's element). -/
theorem SourceInferenceSoundness.sourcePlace_type_admissible {source : TypedSource}
    {context : SourceSemantics.Context} {place : PlaceResolution} {type : Ty}
    (typed : SourcePlaceHasType source context place type) :
    TypeAdmissible context type := by
  have projections {before after : Ty} {projections : List PlaceProjection}
      (typed : SourceProjectionsHaveType source context before projections after)
      (valid : TypeAdmissible context before) : TypeAdmissible context after := by
    induction projections generalizing before after with
    | nil => cases typed; exact valid
    | cons projection rest induction =>
      cases typed with
      | index key tail => exact induction tail (TypeAdmissible.mapping_value valid)
      | member selected tail => exact induction tail selected.member_type_admissible
      | element _ tail => exact induction tail (TypeAdmissible.array_element valid)
  cases typed with
  | intro root rest _ => exact projections rest root.type_admissible

/-- Appending one uniform member projection to a typed place gives a place at the member's
type. -/
theorem SourcePlaceHasType.snocMember
    {source : TypedSource} {context : SourceSemantics.Context}
    {place : PlaceResolution} {name : String} {index : Nat}
    {baseType memberType : Ty}
    (baseTyped : SourcePlaceHasType source context place baseType)
    (selected : UniformMemberProjection context baseType index memberType) :
    SourcePlaceHasType source context {
      place with
      projections := place.projections ++ [PlaceProjection.member name index]
      type := memberType
    } memberType := by
  cases baseTyped with
  | intro rootType projectionsType _ =>
      exact .intro rootType
        (SourceProjectionsHaveType.append projectionsType (.member selected (.nil _))) rfl

/-- A field place is typed in the final source wherever its base place is: the place appends the
uniform member projection of the base's final struct type. -/
theorem inferPlaceFuel_field_sound_of_typed_base
    {source : TypedSource} {outer : Substitution} {target : SourceSemantics.Context}
    {inference : SourceInference.Context} {state : State}
    {basePlace : PlaceResolution} {name : String} {index : Nat} {member : Ty}
    (catalog : SignatureCatalogWellFormed target.signatures)
    (signaturesEq : inference.signatures = target.signatures)
    (found : Detail.structFieldOf? inference (state.resolve basePlace.type) name =
      some (index, member))
    (outerBase : outer.SemanticallyExtends state.inference.substitution)
    (baseTyped : SourcePlaceHasType (source.applySubstitution outer) target
      (basePlace.applySubstitution outer) (outer.apply basePlace.type)) :
    SourcePlaceHasType (source.applySubstitution outer) target
      ({ basePlace with
          projections := basePlace.projections ++ [PlaceProjection.member name index]
          type := member }.applySubstitution outer)
      (outer.apply member) := by
  obtain ⟨projection, _⟩ := structField_projection catalog signaturesEq found outerBase
    (SourceInferenceSoundness.sourcePlace_type_admissible baseTyped)
  exact SourcePlaceHasType.snocMember baseTyped projection

end Solcore.SourceSemantics
