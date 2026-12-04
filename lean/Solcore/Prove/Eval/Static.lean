import Solcore.SourceSemantics.StaticValidation
import Solcore.SourceSemantics.Dynamic.Evaluation

/-!
# Static premises, tested

The premises of an expression rule that depend on the context and the node alone. Main
declarations: `ownedRequirements?` (the requirement layout of a node),
`declarationInstantiationValid` and `constructorInstantiationValid`. Each is a function of
closed data once a program is fixed, so a proof about a program evaluates it once.
-/

set_option autoImplicit false

namespace Solcore.Prove.Eval

open Solcore.Frontend
open Solcore.Frontend.SourceInference
open Solcore.SourceSemantics
open Solcore.SourceSemantics.Dynamic

/-! ## The requirement layout of a node -/

/-- The requirements that a node's form owns: the node's requirements without those of its
coercions, which come last. -/
def ownedRequirements? (requirements : List RequirementId) (coercions : List CoercionStep) :
    Option (List RequirementId) :=
  let owned := requirements.take (requirements.length - (coercionRequirementIds coercions).length)
  if requirements = owned ++ coercionRequirementIds coercions then some owned else none

theorem ownedRequirements?_sound {requirements : List RequirementId}
    {coercions : List CoercionStep} {owned : List RequirementId}
    (found : ownedRequirements? requirements coercions = some owned) :
    OrdinaryRequirementLayout requirements coercions owned := by
  unfold ownedRequirements? at found
  simp only at found
  split at found
  · next layout =>
      cases found
      exact layout
  · cases found

/-! ## Well-formed types -/

/-- Whether a type is closed and meaningful in the context, by the validators of the
semantics. -/
def typeWellFormed (context : SourceSemantics.Context) (type : TypeSystem.Ty) : Bool :=
  (match validateTypeParameterBinders context with
    | .ok _ => true
    | .error _ => false) &&
  (match validateTypeWellScoped context [] type with
    | .ok _ => true
    | .error _ => false)

theorem typeWellFormed_sound {context : SourceSemantics.Context} {type : TypeSystem.Ty}
    (accepted : typeWellFormed context type = true) : TypeWellFormed context type := by
  unfold typeWellFormed at accepted
  simp only [Bool.and_eq_true] at accepted
  obtain ⟨binders, wellScoped⟩ := accepted
  refine ⟨?_, ?_⟩
  · split at binders
    · next success => exact validateTypeParameterBinders_success success
    · cases binders
  · split at wellScoped
    · next success => exact validateTypeWellScoped_success success
    · cases wellScoped

/-- Whether every replacement of a rigid-parameter substitution is well formed. -/
def rangeWellFormed (context : SourceSemantics.Context)
    (substitution : TypeSystem.ParameterSubstitution) : Bool :=
  substitution.all fun entry => typeWellFormed context entry.2

theorem rangeWellFormed_sound {context : SourceSemantics.Context}
    {substitution : TypeSystem.ParameterSubstitution}
    (accepted : rangeWellFormed context substitution = true) :
    SourceSemantics.ParameterSubstitution.RangeWellFormed context substitution := by
  intro parameter replacement member
  exact typeWellFormed_sound (List.all_eq_true.mp accepted (parameter, replacement) member)

instance (substitution : TypeSystem.ParameterSubstitution)
    (parameters : List TypeSystem.TypeParameterId) :
    Decidable (SourceSemantics.ParameterSubstitution.Exact substitution parameters) :=
  decidable_of_iff
    (parameters.Nodup ∧
      (SourceSemantics.ParameterSubstitution.domain substitution).Perm parameters)
    ⟨fun ⟨nodup, permutation⟩ => ⟨nodup, permutation⟩,
      fun exact => ⟨exact.parameters_nodup, exact.domain_permutation⟩⟩

/-! ## Instantiations -/

/-- Whether a reference's instantiation is an instance of this signature. -/
def declarationInstantiationMatches (context : SourceSemantics.Context)
    (instantiation : DeclarationInstantiation) (signature : ProgramFunctionSignature) : Bool :=
  decide (SourceSemantics.ParameterSubstitution.Exact instantiation.parameterSubstitution
    signature.scheme.parameters) &&
  rangeWellFormed context instantiation.parameterSubstitution &&
  decide (instantiation.type =
    TypeSystem.ParameterSubstitution.apply instantiation.parameterSubstitution
      signature.scheme.body) &&
  decide (instantiation.predicates = signature.scheme.predicates.map
    (ProgramPredicate.applyParameters instantiation.parameterSubstitution)) &&
  decide (instantiation.parameterComptime = signature.parameterComptime) &&
  decide (instantiation.returnComptime = signature.returnComptime)

/-- Whether a reference's instantiation is valid: tested against the first function
signature with its declaration. -/
def declarationInstantiationValid (context : SourceSemantics.Context)
    (instantiation : DeclarationInstantiation) : Bool :=
  match context.signatures.functions.find?
      (fun signature => signature.id = instantiation.declaration) with
  | none => false
  | some signature => declarationInstantiationMatches context instantiation signature

theorem declarationInstantiationValid_sound {context : SourceSemantics.Context}
    {instantiation : DeclarationInstantiation}
    (accepted : declarationInstantiationValid context instantiation = true) :
    SourceSemantics.DeclarationInstantiation.Valid context instantiation := by
  unfold declarationInstantiationValid at accepted
  split at accepted
  · cases accepted
  · next signature found =>
      have identity : signature.id = instantiation.declaration := by
        simpa using List.find?_some found
      unfold declarationInstantiationMatches at accepted
      simp only [Bool.and_eq_true, decide_eq_true_eq] at accepted
      obtain ⟨⟨⟨⟨⟨exact, range⟩, type⟩, predicates⟩, parameterComptime⟩, returnComptime⟩ :=
        accepted
      exact .intro signature (List.mem_of_find?_eq_some found) identity.symm exact
        (rangeWellFormed_sound range) type predicates parameterComptime returnComptime

/-- Whether a constructor's instantiation is an instance of this constructor of this data
type. -/
def constructorInstantiationMatches (context : SourceSemantics.Context)
    (instantiation : DataConstructorInstantiation) (dataType : ProgramDataSignature)
    (signature : ProgramDataConstructorSignature) : Bool :=
  decide (signature.id.dataType = dataType.id) &&
  decide (SourceSemantics.ParameterSubstitution.Exact instantiation.parameterSubstitution
    dataType.parameters) &&
  rangeWellFormed context instantiation.parameterSubstitution &&
  decide (instantiation.payloadTypes = signature.payloadTypes.map
    (TypeSystem.ParameterSubstitution.apply instantiation.parameterSubstitution)) &&
  decide (instantiation.resultType = TypeSystem.Ty.nominal dataType.id
    (SourceSemantics.ParameterSubstitution.orderedArguments
      instantiation.parameterSubstitution dataType.parameters))

/-- Whether a constructor's instantiation is valid: tested against the first data type of the
constructor's and that type's first constructor with its identity. -/
def constructorInstantiationValid (context : SourceSemantics.Context)
    (instantiation : DataConstructorInstantiation) : Bool :=
  match context.signatures.dataTypes.find?
      (fun dataType => dataType.id = instantiation.constructor.dataType) with
  | none => false
  | some dataType =>
      match dataType.constructors.find?
          (fun signature => signature.id = instantiation.constructor) with
      | none => false
      | some signature =>
          constructorInstantiationMatches context instantiation dataType signature

theorem constructorInstantiationValid_sound {context : SourceSemantics.Context}
    {instantiation : DataConstructorInstantiation}
    (accepted : constructorInstantiationValid context instantiation = true) :
    SourceSemantics.DataConstructorInstantiation.Valid context instantiation := by
  unfold constructorInstantiationValid at accepted
  split at accepted
  · cases accepted
  · next dataType dataFound =>
      split at accepted
      · cases accepted
      · next signature found =>
          have identity : signature.id = instantiation.constructor := by
            simpa using List.find?_some found
          unfold constructorInstantiationMatches at accepted
          simp only [Bool.and_eq_true, decide_eq_true_eq] at accepted
          obtain ⟨⟨⟨⟨owner, exact⟩, range⟩, payloadTypes⟩, resultType⟩ := accepted
          exact .intro dataType signature (List.mem_of_find?_eq_some dataFound)
            (List.mem_of_find?_eq_some found) owner identity.symm exact
            (rangeWellFormed_sound range) payloadTypes resultType

end Solcore.Prove.Eval
