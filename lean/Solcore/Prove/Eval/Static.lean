import Solcore.SourceSemantics.StaticValidation
import Solcore.SourceSemantics.Dynamic.Evaluation

/-!
# Static premises, tested

The premises of a rule that depend on the program, the context and the node alone. Main
declarations: `ownedRequirements?` (the requirement layout of a node),
`declarationInstantiationValid`, `constructorInstantiationValid`, `extendBinder?` and
`extendBinders?` (the context with new binders), `statementRoots?`, `functionBodyInstance` and
`functionInstance?` (the instance of a function's body). Each is a function of closed data
once a program is fixed, so a proof about a program evaluates it once.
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

/-! ## Binders -/

/-- Whether a scheme's body is meaningful in the context, by the validators of the
semantics. -/
def schemeWellScoped (context : SourceSemantics.Context) (scheme : TypeSystem.Scheme) : Bool :=
  (match validateTypeParameterBinders context with
    | .ok _ => true
    | .error _ => false) &&
  (match validateTypeWellScoped context
      (admissibleTypeVariables context scheme.body ++ scheme.quantified) scheme.body with
    | .ok _ => true
    | .error _ => false)

theorem schemeWellScoped_sound {context : SourceSemantics.Context} {scheme : TypeSystem.Scheme}
    (monomorphic : scheme.quantified = [])
    (accepted : schemeWellScoped context scheme = true) : SchemeWellFormed context scheme := by
  unfold schemeWellScoped at accepted
  simp only [Bool.and_eq_true] at accepted
  obtain ⟨binders, wellScoped⟩ := accepted
  refine ⟨?_, ?_, ?_⟩
  · split at binders
    · next success => exact validateTypeParameterBinders_success success
    · cases binders
  · rw [monomorphic]
    exact List.nodup_nil
  · split at wellScoped
    · next success => exact validateTypeWellScoped_success success
    · cases wellScoped

theorem scheme_eq_mono {scheme : TypeSystem.Scheme} (monomorphic : scheme.quantified = []) :
    scheme = .mono scheme.body := by
  obtain ⟨quantified, body⟩ := scheme
  cases monomorphic
  rfl

/-- The context with one more binder: a monomorphic binder of `owner` whose type is meaningful
in the context and whose identity is new there. Generalized binders are not covered. -/
def extendBinder? (owner : Resolved.DeclarationId) (context : SourceSemantics.Context)
    (binder : TypedBinder) : Option SourceSemantics.Context :=
  if binder.id.owner = owner ∧ binder.scheme.quantified = [] ∧
      binder.schemeRequirements.isEmpty = true ∧ schemeWellScoped context binder.scheme = true ∧
      binder.id ∉ context.locals.map Prod.fst ∧
      binder.id ∉ context.localSchemeRequirements.map Prod.fst
  then some (context.withLocal binder.id binder.scheme binder.schemeRequirements)
  else none

theorem extendBinder?_sound {owner : Resolved.DeclarationId}
    {context extended : SourceSemantics.Context} {binder : TypedBinder}
    (found : extendBinder? owner context binder = some extended) :
    binder.scheme.quantified = [] ∧ BinderExtends owner context binder extended := by
  unfold extendBinder? at found
  split at found
  · next accepted =>
      cases found
      obtain ⟨owned, monomorphic, noRequirements, wellScoped, freshLocal, freshRequirements⟩ :=
        accepted
      refine ⟨monomorphic, .intro ⟨owned, schemeWellScoped_sound monomorphic wellScoped, ?_, ?_⟩
        (And.intro freshLocal freshRequirements)⟩
      · intro metavariable member
        rw [monomorphic] at member
        cases member
      · intro _
        exact List.isEmpty_iff.mp noRequirements
  · cases found

/-- The context with a list of binders, in order. -/
def extendBinders? (owner : Resolved.DeclarationId) :
    SourceSemantics.Context → List TypedBinder → Option SourceSemantics.Context
  | context, [] => some context
  | context, binder :: binders =>
      match extendBinder? owner context binder with
      | some extended => extendBinders? owner extended binders
      | none => none

theorem extendBinders?_sound {owner : Resolved.DeclarationId} :
    ∀ {context final : SourceSemantics.Context} {binders : List TypedBinder},
      extendBinders? owner context binders = some final →
        BindersExtend owner context binders final
  | context, _, [], found => by
      cases found
      exact .nil context
  | _, _, binder :: binders, found => by
      rw [extendBinders?] at found
      split at found
      · next extended head => exact .cons (extendBinder?_sound head).2 (extendBinders?_sound found)
      · cases found

/-- `extendBinders?` for parameters: each binder is monomorphic at its scheme's body. -/
theorem extendBinders?_mono {owner : Resolved.DeclarationId} :
    ∀ {context final : SourceSemantics.Context} {binders : List TypedBinder},
      extendBinders? owner context binders = some final →
        MonoBindersExtend owner context binders
          (binders.map fun binder => binder.scheme.body) final
  | context, _, [], found => by
      cases found
      exact .nil context
  | _, _, binder :: binders, found => by
      rw [extendBinders?] at found
      split at found
      · next extended head =>
          exact .cons (scheme_eq_mono (extendBinder?_sound head).1) (extendBinder?_sound head).2
            (extendBinders?_mono found)
      · cases found

/-! ## Bodies -/

/-- The statements that a body's roots name. An expression root is not covered. -/
def statementRoots? : List NodeId → Option (List StatementId)
  | [] => some []
  | .statement id :: rest =>
      match statementRoots? rest with
      | some statements => some (id :: statements)
      | none => none
  | .expression _ :: _ => none

theorem statementRoots?_sound :
    ∀ {roots : List NodeId} {statements : List StatementId},
      statementRoots? roots = some statements → StatementRoots roots statements
  | [], _, found => by
      cases found
      exact .nil
  | .statement id :: rest, _, found => by
      rw [statementRoots?] at found
      split at found
      · next tail =>
          cases found
          exact .cons (statementRoots?_sound tail)
      · cases found
  | .expression _ :: _, _, found => by cases found

/-- The instance of a top-level function's body at an instantiation: the definition's
context, source and result type under the instantiation's substitution, as
`FunctionInstantiates` has them. A proof about one instantiation names this once. -/
def functionBodyInstance (program : SourceSemantics.Program) (definition : FunctionDefinition)
    (instantiation : DeclarationInstantiation) : BodyInstance where
  context :=
    declarationContext program.signatures definition.body.owner [] instantiation.predicates
      (definition.body.solvedRequirements.map
        (StructuralSubstitution.applySolvedRequirement instantiation.parameterSubstitution))
  source :=
    StructuralSubstitution.applyTypedSource instantiation.parameterSubstitution
      definition.body.source
  resultType := instantiation.parameterSubstitution.apply definition.body.resultType

theorem functionBodyInstance_instantiates {program : SourceSemantics.Program}
    {definition : FunctionDefinition} {instantiation : DeclarationInstantiation}
    {signature : ProgramFunctionSignature}
    (signatureMember : signature ∈ program.signatures.functions)
    (definitionMember : definition ∈ program.functions)
    (declaration : instantiation.declaration = signature.id)
    (owner : definition.body.owner = signature.id)
    (valid : SourceSemantics.DeclarationInstantiation.Valid
      (Context.ofSignatures program.signatures) instantiation) :
    FunctionInstantiates program instantiation
      (functionBodyInstance program definition instantiation) :=
  .intro signatureMember definitionMember declaration owner valid rfl rfl rfl

/-- The definition of the function that an instantiation names: the first signature of the
declaration's identity, and the first definition whose body that signature owns. -/
def functionDefinition? (program : SourceSemantics.Program)
    (instantiation : DeclarationInstantiation) : Option FunctionDefinition :=
  match program.signatures.functions.find?
      (fun signature => signature.id = instantiation.declaration) with
  | some signature =>
      program.functions.find? (fun definition => definition.body.owner = signature.id)
  | none => none

/-- The instance of the body of the function that an instantiation names, where the
instantiation is valid for the program's catalog. -/
def functionInstance? (program : SourceSemantics.Program)
    (instantiation : DeclarationInstantiation) : Option BodyInstance :=
  match functionDefinition? program instantiation with
  | some definition =>
      if declarationInstantiationValid (Context.ofSignatures program.signatures) instantiation
        = true
      then some (functionBodyInstance program definition instantiation)
      else none
  | none => none

theorem functionInstance?_sound {program : SourceSemantics.Program}
    {instantiation : DeclarationInstantiation} {bodyInstance : BodyInstance}
    (found : functionInstance? program instantiation = some bodyInstance) :
    FunctionInstantiates program instantiation bodyInstance := by
  unfold functionInstance? functionDefinition? at found
  split at found
  · next definition definitionFound =>
      split at definitionFound
      · next signature signatureFound =>
          split at found
          · next valid =>
              cases found
              have identity := List.find?_some signatureFound
              have owner := List.find?_some definitionFound
              simp only [decide_eq_true_eq] at identity owner
              exact functionBodyInstance_instantiates
                (List.mem_of_find?_eq_some signatureFound)
                (List.mem_of_find?_eq_some definitionFound) identity.symm owner
                (declarationInstantiationValid_sound valid)
          · cases found
      · cases definitionFound
  · cases found

/-! ## Lookups in the source of an instance -/

/-- A node of a source under a substitution is the source's node under it: the substitution
changes types and keeps identities. -/
theorem lookupNode?_applyTypedSource (substitution : TypeSystem.ParameterSubstitution)
    (source : TypedSource) (id : OccurrenceId) :
    (StructuralSubstitution.applyTypedSource substitution source).lookupNode? id =
      (source.lookupNode? id).map (StructuralSubstitution.applyNode substitution) := by
  have same : ((fun node : Node => decide (node.occurrenceId = id)) ∘
      StructuralSubstitution.applyNode substitution) =
      fun node : Node => decide (node.occurrenceId = id) := by
    funext node
    cases node <;> rfl
  simp only [TypedSource.lookupNode?, StructuralSubstitution.applyTypedSource, List.find?_map,
    same]

/-- The expression node of an occurrence in the source of an instance, from the node of the
definition's source. -/
theorem lookupExpression?_applyTypedSource {source : TypedSource} {id : ExpressionId}
    {node : ExpressionNode} (found : source.lookupExpression? id = some node)
    (substitution : TypeSystem.ParameterSubstitution) :
    (StructuralSubstitution.applyTypedSource substitution source).lookupExpression? id =
      some (StructuralSubstitution.applyExpressionNode substitution node) := by
  unfold TypedSource.lookupExpression? at found ⊢
  rw [lookupNode?_applyTypedSource]
  split at found
  · next kept nodeFound =>
      cases found
      rw [nodeFound]
      rfl
  · cases found

/-- The statement node of an occurrence in the source of an instance. -/
theorem lookupStatement?_applyTypedSource {source : TypedSource} {id : StatementId}
    {node : StatementNode} (found : source.lookupStatement? id = some node)
    (substitution : TypeSystem.ParameterSubstitution) :
    (StructuralSubstitution.applyTypedSource substitution source).lookupStatement? id =
      some (StructuralSubstitution.applyStatementNode substitution node) := by
  unfold TypedSource.lookupStatement? at found ⊢
  rw [lookupNode?_applyTypedSource]
  split at found
  · next kept nodeFound =>
      cases found
      rw [nodeFound]
      rfl
  · cases found

/-! ## Constants -/

mutual
  /-- Whether a literal's constant has a type: as `ValueHasType` types the value it stands for. -/
  def constantHasType (context : SourceSemantics.Context) :
      ConstantValue → TypeSystem.Ty → Bool
    | .unit, type => decide (type = .unit)
    | .bool _, type => decide (type = .bool)
    | .word value, type =>
        decide (type = .word) ||
          (match type.fixedInteger? with
            | some fixed => fixed.canonical value.val
            | none => false)
    | .integer _, type => decide (type = .integer)
    | .product left right, .product leftType rightType =>
        constantHasType context left leftType && constantHasType context right rightType
    | .product _ _, _ => false
    | .constructed instantiation arguments, type =>
        decide (type = instantiation.resultType) &&
          constructorInstantiationValid context instantiation &&
          constantsHaveTypes context arguments instantiation.payloadTypes

  /-- Whether constant arguments have types, in order. -/
  def constantsHaveTypes (context : SourceSemantics.Context) :
      ConstantValues → List TypeSystem.Ty → Bool
    | .nil, [] => true
    | .cons head tail, type :: types =>
        constantHasType context head type && constantsHaveTypes context tail types
    | _, _ => false
end

mutual
  theorem constantHasType_sound {context : SourceSemantics.Context} {heap : Heap} :
      (constant : ConstantValue) → (type : TypeSystem.Ty) →
        constantHasType context constant type = true →
          ValueHasType context heap constant.toValue type
    | .unit, type, typed => by
        simp only [constantHasType, decide_eq_true_eq] at typed
        subst typed; exact .unit
    | .bool value, type, typed => by
        simp only [constantHasType, decide_eq_true_eq] at typed
        subst typed; exact .bool value
    | .word value, type, typed => by
        simp only [constantHasType, Bool.or_eq_true, decide_eq_true_eq] at typed
        rcases typed with rfl | fixed
        · exact .word value
        · split at fixed
          · next fixedType found =>
              have : type = .fixed fixedType := by
                unfold TypeSystem.Ty.fixedInteger? at found
                split at found <;> first | (cases found; rfl) | cases found
              subst this
              exact .fixed value fixed
          · cases fixed
    | .integer value, type, typed => by
        simp only [constantHasType, decide_eq_true_eq] at typed
        subst typed; exact .integer value
    | .product left right, .product leftType rightType, typed => by
        simp only [constantHasType, Bool.and_eq_true] at typed
        exact .product (constantHasType_sound left leftType typed.1)
          (constantHasType_sound right rightType typed.2)
    | .constructed instantiation arguments, type, typed => by
        simp only [constantHasType, Bool.and_eq_true, decide_eq_true_eq] at typed
        obtain ⟨⟨rfl, valid⟩, arguments_typed⟩ := typed
        exact .constructed (constructorInstantiationValid_sound valid)
          (constantsHaveTypes_sound arguments instantiation.payloadTypes arguments_typed)

  theorem constantsHaveTypes_sound {context : SourceSemantics.Context} {heap : Heap} :
      (constants : ConstantValues) → (types : List TypeSystem.Ty) →
        constantsHaveTypes context constants types = true →
          ValuesHaveTypes context heap constants.toValues types
    | .nil, [], _ => .nil
    | .cons head tail, type :: types, typed => by
        simp only [constantsHaveTypes, Bool.and_eq_true] at typed
        exact .cons (constantHasType_sound head type typed.1)
          (constantsHaveTypes_sound tail types typed.2)
end

end Solcore.Prove.Eval
