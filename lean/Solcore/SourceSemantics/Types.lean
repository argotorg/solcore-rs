import Solcore.SourceSemantics.Context

/-!
# Well-formed types and schemes

Scoping and formation of source types, predicates and schemes. Main declarations: `TypeWellScoped`,
`TypeWellFormed`, `TypeAdmissible`, `SchemeWellFormed`, `PredicateWellFormed`.
-/

/-!
Algorithm-independent well-formedness for source types.

The judgment treats flexible inference variables and rigid declaration
parameters as distinct binders.  Nominal applications are accepted only as a
complete application of a cataloged data or contract declaration; the two
catalogs remain distinct so contract types cannot acquire data-constructor
semantics.  Arbitrary type-level application and recovery types are
deliberately absent from the rules.
-/

set_option autoImplicit false

namespace Solcore.SourceSemantics

/-- The rigid binder list has no duplicates and every binder belongs to the
declaration selected by the context.  The empty list is valid outside a
declaration. -/
def TypeParameterBindersWellFormed (context : Context) : Prop :=
  context.typeParameters.Nodup ∧
    ∀ parameter ∈ context.typeParameters,
      context.currentDeclaration = some parameter.owner

mutual

/-- A source type mentions only the supplied flexible variables and the rigid
parameters of the current declaration. -/
inductive TypeWellScoped (context : Context)
    (flexibleVariables : List TypeSystem.TypeVarId) :
    TypeSystem.Ty → Prop where
  | variable
      {metavariable : TypeSystem.TypeVarId}
      (bound : metavariable ∈ flexibleVariables) :
      TypeWellScoped context flexibleVariables (.variable metavariable)
  | parameter
      {parameter : TypeSystem.TypeParameterId}
      (bound : parameter ∈ context.typeParameters)
      (owned : context.currentDeclaration = some parameter.owner) :
      TypeWellScoped context flexibleVariables (.parameter parameter)
  | builtin (builtin : TypeSystem.BuiltinType) :
      TypeWellScoped context flexibleVariables (.constructor (.builtin builtin))
  | nominal
      (dataType : Frontend.ProgramDataSignature)
      (arguments : List TypeSystem.Ty)
      (cataloged : dataType ∈ context.signatures.dataTypes)
      (arity : arguments.length = dataType.parameters.length)
      (argumentsWellScoped :
        TypesWellScoped context flexibleVariables arguments) :
      TypeWellScoped context flexibleVariables
        (TypeSystem.Ty.nominal dataType.id arguments)
  | contractNominal
      (contract : Frontend.ProgramContractSignature)
      (arguments : List TypeSystem.Ty)
      (cataloged : contract ∈ context.signatures.contracts)
      (arity : arguments.length = contract.parameters.length)
      (argumentsWellScoped :
        TypesWellScoped context flexibleVariables arguments) :
      TypeWellScoped context flexibleVariables
        (TypeSystem.Ty.nominal contract.id arguments)
  | function
      {parameter result : TypeSystem.Ty}
      (parameterWellScoped :
        TypeWellScoped context flexibleVariables parameter)
      (resultWellScoped : TypeWellScoped context flexibleVariables result) :
      TypeWellScoped context flexibleVariables (.function parameter result)
  | product
      {left right : TypeSystem.Ty}
      (leftWellScoped : TypeWellScoped context flexibleVariables left)
      (rightWellScoped : TypeWellScoped context flexibleVariables right) :
      TypeWellScoped context flexibleVariables (.product left right)
  | mapping
      {key value : TypeSystem.Ty}
      (keyWellScoped : TypeWellScoped context flexibleVariables key)
      (valueWellScoped : TypeWellScoped context flexibleVariables value) :
      TypeWellScoped context flexibleVariables (.mapping key value)
  | proxy
      {inner : TypeSystem.Ty}
      (innerWellScoped : TypeWellScoped context flexibleVariables inner) :
      TypeWellScoped context flexibleVariables (.proxy inner)
  | comptime
      {inner : TypeSystem.Ty}
      (innerWellScoped : TypeWellScoped context flexibleVariables inner) :
      TypeWellScoped context flexibleVariables (.comptime inner)
  /-- `T[]`, a memory array of a well-scoped element. -/
  | array
      {element : TypeSystem.Ty}
      (elementWellScoped : TypeWellScoped context flexibleVariables element) :
      TypeWellScoped context flexibleVariables (TypeSystem.Ty.array element)
  /-- `arraySlice<B>`, a slice of a well-scoped base. -/
  | arraySlice
      {base : TypeSystem.Ty}
      (baseWellScoped : TypeWellScoped context flexibleVariables base) :
      TypeWellScoped context flexibleVariables (TypeSystem.Ty.arraySlice base)
  /-- `memref<T>`, a reference to an element of a well-scoped type. -/
  | memref
      {referenced : TypeSystem.Ty}
      (referencedWellScoped : TypeWellScoped context flexibleVariables referenced) :
      TypeWellScoped context flexibleVariables (TypeSystem.Ty.memref referenced)

/-- Pointwise well-scopedness for nominal type arguments. -/
inductive TypesWellScoped (context : Context)
    (flexibleVariables : List TypeSystem.TypeVarId) :
    List TypeSystem.Ty → Prop where
  | nil : TypesWellScoped context flexibleVariables []
  | cons
      {head : TypeSystem.Ty} {tail : List TypeSystem.Ty}
      (headWellScoped : TypeWellScoped context flexibleVariables head)
      (tailWellScoped : TypesWellScoped context flexibleVariables tail) :
      TypesWellScoped context flexibleVariables (head :: tail)

end

/-- A closed source type has no free inference variables.  Rigid parameters
may occur only when they are bound by the current declaration. -/
structure TypeWellFormed (context : Context) (type : TypeSystem.Ty) : Prop where
  binders : TypeParameterBindersWellFormed context
  typeWellScoped : TypeWellScoped context [] type

/-- Flexible-variable scope for one retained occurrence.  Lexical variables
come from enclosing generalized initializers.  When the resolved body admits
residual inference variables, the occurrence's own free-variable ledger is
existentially scoped as well. -/
def admissibleTypeVariables (context : Context) (type : TypeSystem.Ty) :
    List TypeSystem.TypeVarId :=
  context.typeVariables ++
    if context.residualTypeVariables then type.freeVariables else []

/-- A retained occurrence type may refer to lexical generalized variables and
to body-wide residual inference metavariables. -/
structure TypeAdmissible (context : Context) (type : TypeSystem.Ty) : Prop where
  binders : TypeParameterBindersWellFormed context
  typeWellScoped : TypeWellScoped context
    (admissibleTypeVariables context type) type

/-- A rank-1 scheme has duplicate-free quantified binders and a body scoped by
those binders plus the context's admissible flexible variables.  Exact local
generalization is the separate `SchemeGeneralizes` judgment. -/
structure SchemeWellFormed (context : Context)
    (scheme : TypeSystem.Scheme) : Prop where
  binders : TypeParameterBindersWellFormed context
  quantified_nodup : scheme.quantified.Nodup
  body : TypeWellScoped context
    (admissibleTypeVariables context scheme.body ++ scheme.quantified)
    scheme.body

/-- Flexible variables which remain blocked after removing a set of
requirement rows abstracted into the qualified scheme currently being formed.
The exemption is local to that one binder: once the binder has been installed,
its template rows again participate in the ordinary barrier for later lets. -/
def GeneralizationBlockedVariablesExcept (context : Context)
    (exemptRequirements : List Frontend.SourceInference.RequirementId) :
    List TypeSystem.TypeVarId :=
  context.typeVariables ++
    context.locals.flatMap (fun entry => entry.2.freeVariables) ++
    (context.solvedRequirements.filter fun requirement =>
      !exemptRequirements.contains requirement.id).flatMap fun requirement =>
        Frontend.TypedTraitResolution.predicateVariables requirement.predicate

/-- Flexible variables which cannot be generalized at the current lexical
point.  This is the no-exemption instance of the qualified generalization
barrier. -/
def GeneralizationBlockedVariables (context : Context) :
    List TypeSystem.TypeVarId :=
  GeneralizationBlockedVariablesExcept context []

/-- Qualified rank-1 generalization ignores precisely the proof-only
requirement templates abstracted by this binder. -/
def SchemeGeneralizesExcept (context : Context)
    (exemptRequirements : List Frontend.SourceInference.RequirementId)
    (scheme : TypeSystem.Scheme) : Prop :=
  scheme.quantified = scheme.body.freeVariables.filter fun metavariable =>
    !(GeneralizationBlockedVariablesExcept context exemptRequirements).contains
      metavariable

/-- A retained local scheme with no abstracted predicates quantifies exactly
the flexible variables allowed by the ordinary rank-1 barrier. -/
def SchemeGeneralizes (context : Context)
    (scheme : TypeSystem.Scheme) : Prop :=
  SchemeGeneralizesExcept context [] scheme

theorem GeneralizationBlockedVariablesExcept_nil (context : Context) :
    GeneralizationBlockedVariablesExcept context [] =
      GeneralizationBlockedVariables context := by
  rfl

theorem SchemeGeneralizesExcept_nil (context : Context)
    (scheme : TypeSystem.Scheme) :
    SchemeGeneralizesExcept context [] scheme ↔
      SchemeGeneralizes context scheme := by
  rfl

/-- Syntactic occurrence of one rigid declaration parameter in a type.  This
is intentionally independent of substitution lookup and is used to rule out
phantom implementation parameters. -/
abbrev TypeParameterOccurs (parameter : TypeSystem.TypeParameterId) :
    TypeSystem.Ty → Prop :=
  TypeSystem.TypeParameterOccurs parameter

/-- One rigid parameter occurs in the subject or an argument of a trait
predicate. -/
def TypeParameterOccursInPredicate
    (parameter : TypeSystem.TypeParameterId)
    (predicate : Frontend.ProgramPredicate) : Prop :=
  TypeParameterOccurs parameter predicate.subject ∨
    ∃ argument, argument ∈ predicate.arguments ∧
      TypeParameterOccurs parameter argument

/-- A trait predicate names a cataloged trait at its exact arity and all of
its type arguments are meaningful in the surrounding declaration scope.  The
distinguished subject occupies the first trait-parameter position. -/
structure PredicateWellFormed (context : Context)
    (predicate : Frontend.ProgramPredicate) : Prop where
  subject : TypeWellFormed context predicate.subject
  arguments : ∀ argument, argument ∈ predicate.arguments →
    TypeWellFormed context argument
  trait : match predicate.trait with
    | .builtin .int => predicate.arguments = []
    | .declaration id =>
        ∃ signature ∈ context.signatures.traits,
          signature.id = id ∧
          predicate.arguments.length + 1 = signature.parameters.length

/-- Occurrence-level predicate formation.  Unlike `PredicateWellFormed`, the
component types may mention the lexical generalized-initializer variables or
body-wide residual metavariables admitted by the context. -/
structure PredicateAdmissible (context : Context)
    (predicate : Frontend.ProgramPredicate) : Prop where
  subject : TypeAdmissible context predicate.subject
  arguments : ∀ argument, argument ∈ predicate.arguments →
    TypeAdmissible context argument
  trait : match predicate.trait with
    | .builtin .int => predicate.arguments = []
    | .declaration id =>
        ∃ signature ∈ context.signatures.traits,
          signature.id = id ∧
          predicate.arguments.length + 1 = signature.parameters.length

/-- Pointwise well-formedness of a source-ordered predicate list. -/
def PredicatesWellFormed (context : Context)
    (predicates : List Frontend.ProgramPredicate) : Prop :=
  ∀ predicate, predicate ∈ predicates → PredicateWellFormed context predicate

namespace TypeParameterBindersWellFormed

/-- Extending only the lexical scope cannot change the validity of the rigid
declaration binders. -/
theorem withLocal
    {context : Context} (wellFormed : TypeParameterBindersWellFormed context)
    (id : Resolved.LocalId) (scheme : TypeSystem.Scheme)
    (requirements : List Frontend.SourceInference.LocalSchemeRequirement := []) :
    TypeParameterBindersWellFormed
      (context.withLocal id scheme requirements) := by
  simpa [Context.withLocal, TypeParameterBindersWellFormed] using wellFormed

/-- Installing flexible initializer variables does not affect rigid
declaration binders. -/
theorem withTypeVariables
    {context : Context} (wellFormed : TypeParameterBindersWellFormed context)
    (variables : List TypeSystem.TypeVarId) :
    TypeParameterBindersWellFormed (context.withTypeVariables variables) := by
  simpa [Context.withTypeVariables, TypeParameterBindersWellFormed] using
    wellFormed

/-- Opening the residual flexible-variable scope does not affect rigid
declaration binders. -/
theorem withResidualTypeVariables
    {context : Context} (wellFormed : TypeParameterBindersWellFormed context) :
    TypeParameterBindersWellFormed context.withResidualTypeVariables := by
  simpa [Context.withResidualTypeVariables, TypeParameterBindersWellFormed]
    using wellFormed

theorem ofSignatures (signatures : Frontend.ProgramSignatures) :
    TypeParameterBindersWellFormed (.ofSignatures signatures) := by
  constructor
  · simp [Context.ofSignatures]
  · intro parameter member
    simp [Context.ofSignatures] at member

theorem forDeclaration
    (context : Context)
    (declaration : Resolved.DeclarationId)
    (parameters : List TypeSystem.TypeParameterId)
    (nodup : parameters.Nodup)
    (owned : ∀ parameter ∈ parameters, parameter.owner = declaration) :
    TypeParameterBindersWellFormed
      (context.forDeclaration declaration parameters) := by
  constructor
  · simpa [Context.forDeclaration] using nodup
  · intro parameter member
    have owner_eq := owned parameter (by
      simpa [Context.forDeclaration] using member)
    simp [Context.forDeclaration, owner_eq]

theorem withoutDeclaration (context : Context) :
    TypeParameterBindersWellFormed context.withoutDeclaration := by
  constructor
  · simp [Context.withoutDeclaration]
  · intro parameter member
    simp [Context.withoutDeclaration] at member

end TypeParameterBindersWellFormed

namespace TypesWellScoped

theorem member {context : Context}
    {flexibleVariables : List TypeSystem.TypeVarId}
    {types : List TypeSystem.Ty}
    (wellScoped : TypesWellScoped context flexibleVariables types)
    {type : TypeSystem.Ty} (type_mem : type ∈ types) :
    TypeWellScoped context flexibleVariables type :=
  match wellScoped with
  | .nil => by simp at type_mem
  | .cons headWellScoped tailWellScoped => by
      simp only [List.mem_cons] at type_mem
      rcases type_mem with head_eq | tail_mem
      · simpa [head_eq] using headWellScoped
      · exact member tailWellScoped tail_mem

end TypesWellScoped

namespace TypeWellScoped

/-- Enlarge the flexible-variable scope of a well-scoped type. -/
theorem weakenTo
    {context : Context} {smaller larger : List TypeSystem.TypeVarId}
    {type : TypeSystem.Ty}
    (included : ∀ metavariable, metavariable ∈ smaller →
      metavariable ∈ larger)
    (wellScoped : TypeWellScoped context smaller type) :
    TypeWellScoped context larger type := by
  refine TypeWellScoped.rec
    (motive_1 := fun type _ => TypeWellScoped context larger type)
    (motive_2 := fun types _ => TypesWellScoped context larger types)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ wellScoped
  · intro metavariable bound
    exact .variable (included metavariable bound)
  · intro parameter bound owned
    exact .parameter bound owned
  · intro builtin
    exact .builtin builtin
  · intro dataType arguments cataloged arity _ argumentsInduction
    exact .nominal dataType arguments cataloged arity argumentsInduction
  · intro contract arguments cataloged arity _ argumentsInduction
    exact .contractNominal contract arguments cataloged arity argumentsInduction
  · intro parameter result _ _ parameterInduction resultInduction
    exact .function parameterInduction resultInduction
  · intro left right _ _ leftInduction rightInduction
    exact .product leftInduction rightInduction
  · intro key value _ _ keyInduction valueInduction
    exact .mapping keyInduction valueInduction
  · intro inner _ innerInduction
    exact .proxy innerInduction
  · intro inner _ innerInduction
    exact .comptime innerInduction
  · intro element _ elementInduction
    exact .array elementInduction
  · intro base _ baseInduction
    exact .arraySlice baseInduction
  · intro referenced _ referencedInduction
    exact .memref referencedInduction
  · exact .nil
  · intro head tail _ _ headInduction tailInduction
    exact .cons headInduction tailInduction

/-- Extending only the lexical local table preserves type scoping. -/
theorem withLocal
    {context : Context} {flexibleVariables : List TypeSystem.TypeVarId}
    {type : TypeSystem.Ty}
    (wellScoped : TypeWellScoped context flexibleVariables type)
    (id : Resolved.LocalId) (scheme : TypeSystem.Scheme)
    (requirements : List Frontend.SourceInference.LocalSchemeRequirement := []) :
    TypeWellScoped (context.withLocal id scheme requirements)
      flexibleVariables type := by
  refine TypeWellScoped.rec
    (motive_1 := fun type _ => TypeWellScoped
      (context.withLocal id scheme requirements) flexibleVariables type)
    (motive_2 := fun types _ => TypesWellScoped
      (context.withLocal id scheme requirements) flexibleVariables types)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ wellScoped
  · intro metavariable bound
    exact .variable bound
  · intro parameter bound owned
    exact .parameter (by simpa [Context.withLocal] using bound)
      (by simpa [Context.withLocal] using owned)
  · intro builtin
    exact .builtin builtin
  · intro dataType arguments cataloged arity _ argumentsInduction
    exact .nominal dataType arguments
      (by simpa [Context.withLocal] using cataloged) arity argumentsInduction
  · intro contract arguments cataloged arity _ argumentsInduction
    exact .contractNominal contract arguments
      (by simpa [Context.withLocal] using cataloged) arity argumentsInduction
  · intro parameter result _ _ parameterInduction resultInduction
    exact .function parameterInduction resultInduction
  · intro left right _ _ leftInduction rightInduction
    exact .product leftInduction rightInduction
  · intro key value _ _ keyInduction valueInduction
    exact .mapping keyInduction valueInduction
  · intro inner _ innerInduction
    exact .proxy innerInduction
  · intro inner _ innerInduction
    exact .comptime innerInduction
  · intro element _ elementInduction
    exact .array elementInduction
  · intro base _ baseInduction
    exact .arraySlice baseInduction
  · intro referenced _ referencedInduction
    exact .memref referencedInduction
  · exact .nil
  · intro head tail _ _ headInduction tailInduction
    exact .cons headInduction tailInduction

/-- Strip type arguments from the left of an application spine. -/
private def applicationHead : TypeSystem.Ty → TypeSystem.Ty
  | .application left _ => applicationHead left
  | type => type

private theorem applicationHead_foldl
    (head : TypeSystem.Ty) (arguments : List TypeSystem.Ty) :
    applicationHead (arguments.foldl TypeSystem.Ty.application head) =
      applicationHead head := by
  induction arguments generalizing head with
  | nil => rfl
  | cons argument arguments induction =>
      simp only [List.foldl_cons]
      rw [induction]
      rfl

private theorem applicationHead_nominal
    (declaration : Resolved.DeclarationId)
    (arguments : List TypeSystem.Ty) :
    applicationHead (TypeSystem.Ty.nominal declaration arguments) =
      .constructor (.declaration declaration) := by
  unfold TypeSystem.Ty.nominal TypeSystem.Ty.applyMany
  rw [applicationHead_foldl]
  rfl

private theorem nominal_ne_variable
    (declaration : Resolved.DeclarationId)
    (arguments : List TypeSystem.Ty)
    (metavariable : TypeSystem.TypeVarId) :
    TypeSystem.Ty.nominal declaration arguments ≠ .variable metavariable := by
  intro equal
  have heads := congrArg applicationHead equal
  rw [applicationHead_nominal] at heads
  cases heads

private theorem nominal_ne_parameter
    (declaration : Resolved.DeclarationId)
    (arguments : List TypeSystem.Ty)
    (parameter : TypeSystem.TypeParameterId) :
    TypeSystem.Ty.nominal declaration arguments ≠ .parameter parameter := by
  intro equal
  have heads := congrArg applicationHead equal
  rw [applicationHead_nominal] at heads
  cases heads

private theorem nominal_ne_error
    (declaration : Resolved.DeclarationId)
    (arguments : List TypeSystem.Ty) :
    TypeSystem.Ty.nominal declaration arguments ≠ .error := by
  intro equal
  have heads := congrArg applicationHead equal
  rw [applicationHead_nominal] at heads
  cases heads

private theorem nominal_ne_function
    (declaration : Resolved.DeclarationId)
    (arguments : List TypeSystem.Ty)
    (parameter result : TypeSystem.Ty) :
    TypeSystem.Ty.nominal declaration arguments ≠
      .function parameter result := by
  intro equal
  have heads := congrArg applicationHead equal
  rw [applicationHead_nominal] at heads
  cases heads

private theorem nominal_ne_product
    (declaration : Resolved.DeclarationId)
    (arguments : List TypeSystem.Ty)
    (left right : TypeSystem.Ty) :
    TypeSystem.Ty.nominal declaration arguments ≠ .product left right := by
  intro equal
  have heads := congrArg applicationHead equal
  rw [applicationHead_nominal] at heads
  cases heads

private theorem nominal_ne_mapping
    (declaration : Resolved.DeclarationId)
    (arguments : List TypeSystem.Ty)
    (key value : TypeSystem.Ty) :
    TypeSystem.Ty.nominal declaration arguments ≠ .mapping key value := by
  intro equal
  have heads := congrArg applicationHead equal
  rw [applicationHead_nominal] at heads
  cases heads

private theorem nominal_ne_array
    (declaration : Resolved.DeclarationId)
    (arguments : List TypeSystem.Ty) (element : TypeSystem.Ty) :
    TypeSystem.Ty.nominal declaration arguments ≠ TypeSystem.Ty.array element := by
  intro equal
  have heads := congrArg applicationHead equal
  rw [applicationHead_nominal] at heads
  cases heads

private theorem nominal_ne_arraySlice
    (declaration : Resolved.DeclarationId)
    (arguments : List TypeSystem.Ty) (base : TypeSystem.Ty) :
    TypeSystem.Ty.nominal declaration arguments ≠ TypeSystem.Ty.arraySlice base := by
  intro equal
  have heads := congrArg applicationHead equal
  rw [applicationHead_nominal] at heads
  cases heads

private theorem nominal_ne_memref
    (declaration : Resolved.DeclarationId)
    (arguments : List TypeSystem.Ty) (referenced : TypeSystem.Ty) :
    TypeSystem.Ty.nominal declaration arguments ≠ TypeSystem.Ty.memref referenced := by
  intro equal
  have heads := congrArg applicationHead equal
  rw [applicationHead_nominal] at heads
  cases heads

/-- Inversion for flexible variables: every occurrence is explicitly bound by
the flexible-variable list of the judgment. -/
theorem variable_mem {context : Context}
    {flexibleVariables : List TypeSystem.TypeVarId}
    {type : TypeSystem.Ty}
    (wellScoped : TypeWellScoped context flexibleVariables type) :
    ∀ metavariable, type = .variable metavariable →
      metavariable ∈ flexibleVariables :=
  match wellScoped with
  | .variable bound => by
      intro metavariable equal
      cases equal
      exact bound
  | .parameter _ _ => by intro _ equal; cases equal
  | .builtin _ => by intro _ equal; cases equal
  | .nominal dataType arguments _ _ _ => by
      intro metavariable equal
      exact False.elim (nominal_ne_variable dataType.id arguments metavariable equal)
  | .contractNominal contract arguments _ _ _ => by
      intro metavariable equal
      exact False.elim
        (nominal_ne_variable contract.id arguments metavariable equal)
  | .function _ _ => by intro _ equal; cases equal
  | .product _ _ => by intro _ equal; cases equal
  | .mapping _ _ => by intro _ equal; cases equal
  | .proxy _ => by intro _ equal; cases equal
  | .comptime _ => by intro _ equal; cases equal
  | .array _ => by intro _ equal; cases equal
  | .arraySlice _ => by intro _ equal; cases equal
  | .memref _ => by intro _ equal; cases equal

/-- Inversion for rigid parameters records both binder membership and
declaration ownership. -/
theorem parameter_scope {context : Context}
    {flexibleVariables : List TypeSystem.TypeVarId}
    {type : TypeSystem.Ty}
    (wellScoped : TypeWellScoped context flexibleVariables type) :
    ∀ parameter, type = .parameter parameter →
      parameter ∈ context.typeParameters ∧
        context.currentDeclaration = some parameter.owner :=
  match wellScoped with
  | .variable _ => by intro _ equal; cases equal
  | .parameter bound owned => by
      intro parameter equal
      cases equal
      exact ⟨bound, owned⟩
  | .builtin _ => by intro _ equal; cases equal
  | .nominal dataType arguments _ _ _ => by
      intro parameter equal
      exact False.elim (nominal_ne_parameter dataType.id arguments parameter equal)
  | .contractNominal contract arguments _ _ _ => by
      intro parameter equal
      exact False.elim
        (nominal_ne_parameter contract.id arguments parameter equal)
  | .function _ _ => by intro _ equal; cases equal
  | .product _ _ => by intro _ equal; cases equal
  | .mapping _ _ => by intro _ equal; cases equal
  | .proxy _ => by intro _ equal; cases equal
  | .comptime _ => by intro _ equal; cases equal
  | .array _ => by intro _ equal; cases equal
  | .arraySlice _ => by intro _ equal; cases equal
  | .memref _ => by intro _ equal; cases equal

/-- Recovery types never occur in a well-scoped source type. -/
theorem ne_error {context : Context}
    {flexibleVariables : List TypeSystem.TypeVarId}
    {type : TypeSystem.Ty}
    (wellScoped : TypeWellScoped context flexibleVariables type) :
    type ≠ .error :=
  match wellScoped with
  | .variable _ => by intro equal; cases equal
  | .parameter _ _ => by intro equal; cases equal
  | .builtin _ => by intro equal; cases equal
  | .nominal dataType arguments _ _ _ =>
      nominal_ne_error dataType.id arguments
  | .contractNominal contract arguments _ _ _ =>
      nominal_ne_error contract.id arguments
  | .function _ _ => by intro equal; cases equal
  | .product _ _ => by intro equal; cases equal
  | .mapping _ _ => by intro equal; cases equal
  | .proxy _ => by intro equal; cases equal
  | .comptime _ => by intro equal; cases equal
  | .array _ => by intro equal; cases equal
  | .arraySlice _ => by intro equal; cases equal
  | .memref _ => by intro equal; cases equal

/-- Inversion for function types exposes both structurally scoped
components. -/
theorem function_components
    {context : Context} {flexibleVariables : List TypeSystem.TypeVarId}
    {type : TypeSystem.Ty}
    (wellScoped : TypeWellScoped context flexibleVariables type) :
    ∀ parameter result, type = .function parameter result →
      TypeWellScoped context flexibleVariables parameter ∧
        TypeWellScoped context flexibleVariables result :=
  match wellScoped with
  | .variable _ => by intro _ _ equal; cases equal
  | .parameter _ _ => by intro _ _ equal; cases equal
  | .builtin _ => by intro _ _ equal; cases equal
  | .nominal dataType arguments _ _ _ => by
      intro parameter result equal
      exact False.elim
        (nominal_ne_function dataType.id arguments parameter result equal)
  | .contractNominal contract arguments _ _ _ => by
      intro parameter result equal
      exact False.elim
        (nominal_ne_function contract.id arguments parameter result equal)
  | .function parameterScoped resultScoped => by
      intro _ _ equal
      cases equal
      exact ⟨parameterScoped, resultScoped⟩
  | .product _ _ => by intro _ _ equal; cases equal
  | .mapping _ _ => by intro _ _ equal; cases equal
  | .proxy _ => by intro _ _ equal; cases equal
  | .comptime _ => by intro _ _ equal; cases equal
  | .array _ => by intro _ _ equal; cases equal
  | .arraySlice _ => by intro _ _ equal; cases equal
  | .memref _ => by intro _ _ equal; cases equal

/-- Inversion for product types exposes both structurally scoped
components. -/
theorem product_components
    {context : Context} {flexibleVariables : List TypeSystem.TypeVarId}
    {type : TypeSystem.Ty}
    (wellScoped : TypeWellScoped context flexibleVariables type) :
    ∀ left right, type = .product left right →
      TypeWellScoped context flexibleVariables left ∧
        TypeWellScoped context flexibleVariables right :=
  match wellScoped with
  | .variable _ => by intro _ _ equal; cases equal
  | .parameter _ _ => by intro _ _ equal; cases equal
  | .builtin _ => by intro _ _ equal; cases equal
  | .nominal dataType arguments _ _ _ => by
      intro left right equal
      exact False.elim
        (nominal_ne_product dataType.id arguments left right equal)
  | .contractNominal contract arguments _ _ _ => by
      intro left right equal
      exact False.elim
        (nominal_ne_product contract.id arguments left right equal)
  | .function _ _ => by intro _ _ equal; cases equal
  | .product leftScoped rightScoped => by
      intro _ _ equal
      cases equal
      exact ⟨leftScoped, rightScoped⟩
  | .mapping _ _ => by intro _ _ equal; cases equal
  | .proxy _ => by intro _ _ equal; cases equal
  | .comptime _ => by intro _ _ equal; cases equal
  | .array _ => by intro _ _ equal; cases equal
  | .arraySlice _ => by intro _ _ equal; cases equal
  | .memref _ => by intro _ _ equal; cases equal

/-- Inversion for mapping types exposes both structurally scoped
components. -/
theorem mapping_components
    {context : Context} {flexibleVariables : List TypeSystem.TypeVarId}
    {type : TypeSystem.Ty}
    (wellScoped : TypeWellScoped context flexibleVariables type) :
    ∀ key value, type = .mapping key value →
      TypeWellScoped context flexibleVariables key ∧
        TypeWellScoped context flexibleVariables value :=
  match wellScoped with
  | .variable _ => by intro _ _ equal; cases equal
  | .parameter _ _ => by intro _ _ equal; cases equal
  | .builtin _ => by intro _ _ equal; cases equal
  | .nominal dataType arguments _ _ _ => by
      intro key value equal
      exact False.elim
        (nominal_ne_mapping dataType.id arguments key value equal)
  | .contractNominal contract arguments _ _ _ => by
      intro key value equal
      exact False.elim
        (nominal_ne_mapping contract.id arguments key value equal)
  | .function _ _ => by intro _ _ equal; cases equal
  | .product _ _ => by intro _ _ equal; cases equal
  | .mapping keyScoped valueScoped => by
      intro _ _ equal
      cases equal
      exact ⟨keyScoped, valueScoped⟩
  | .proxy _ => by intro _ _ equal; cases equal
  | .comptime _ => by intro _ _ equal; cases equal
  | .array _ => by intro _ _ equal; cases equal
  | .arraySlice _ => by intro _ _ equal; cases equal
  | .memref _ => by intro _ _ equal; cases equal

/-- Inversion for memory array types exposes the scoped element. -/
theorem array_element
    {context : Context} {flexibleVariables : List TypeSystem.TypeVarId}
    {type : TypeSystem.Ty}
    (wellScoped : TypeWellScoped context flexibleVariables type) :
    ∀ element, type = TypeSystem.Ty.array element →
      TypeWellScoped context flexibleVariables element :=
  match wellScoped with
  | .variable _ => by intro _ equal; cases equal
  | .parameter _ _ => by intro _ equal; cases equal
  | .builtin _ => by intro _ equal; cases equal
  | .nominal dataType arguments _ _ _ => by
      intro element equal
      exact False.elim (nominal_ne_array dataType.id arguments element equal)
  | .contractNominal contract arguments _ _ _ => by
      intro element equal
      exact False.elim (nominal_ne_array contract.id arguments element equal)
  | .function _ _ => by intro _ equal; cases equal
  | .product _ _ => by intro _ equal; cases equal
  | .mapping _ _ => by intro _ equal; cases equal
  | .proxy _ => by intro _ equal; cases equal
  | .comptime _ => by intro _ equal; cases equal
  | .array elementScoped => by
      intro _ equal
      cases equal
      exact elementScoped
  | .arraySlice _ => by intro _ equal; cases equal
  | .memref _ => by intro _ equal; cases equal

/-- Inversion for slice types exposes the scoped base. -/
theorem arraySlice_base
    {context : Context} {flexibleVariables : List TypeSystem.TypeVarId}
    {type : TypeSystem.Ty}
    (wellScoped : TypeWellScoped context flexibleVariables type) :
    ∀ base, type = TypeSystem.Ty.arraySlice base →
      TypeWellScoped context flexibleVariables base :=
  match wellScoped with
  | .variable _ => by intro _ equal; cases equal
  | .parameter _ _ => by intro _ equal; cases equal
  | .builtin _ => by intro _ equal; cases equal
  | .nominal dataType arguments _ _ _ => by
      intro base equal
      exact False.elim (nominal_ne_arraySlice dataType.id arguments base equal)
  | .contractNominal contract arguments _ _ _ => by
      intro base equal
      exact False.elim (nominal_ne_arraySlice contract.id arguments base equal)
  | .function _ _ => by intro _ equal; cases equal
  | .product _ _ => by intro _ equal; cases equal
  | .mapping _ _ => by intro _ equal; cases equal
  | .proxy _ => by intro _ equal; cases equal
  | .comptime _ => by intro _ equal; cases equal
  | .array _ => by intro _ equal; cases equal
  | .arraySlice baseScoped => by
      intro _ equal
      cases equal
      exact baseScoped
  | .memref _ => by intro _ equal; cases equal

/-- Inversion for memref types exposes the scoped element. -/
theorem memref_referenced
    {context : Context} {flexibleVariables : List TypeSystem.TypeVarId}
    {type : TypeSystem.Ty}
    (wellScoped : TypeWellScoped context flexibleVariables type) :
    ∀ referenced, type = TypeSystem.Ty.memref referenced →
      TypeWellScoped context flexibleVariables referenced :=
  match wellScoped with
  | .variable _ => by intro _ equal; cases equal
  | .parameter _ _ => by intro _ equal; cases equal
  | .builtin _ => by intro _ equal; cases equal
  | .nominal dataType arguments _ _ _ => by
      intro referenced equal
      exact False.elim (nominal_ne_memref dataType.id arguments referenced equal)
  | .contractNominal contract arguments _ _ _ => by
      intro referenced equal
      exact False.elim (nominal_ne_memref contract.id arguments referenced equal)
  | .function _ _ => by intro _ equal; cases equal
  | .product _ _ => by intro _ equal; cases equal
  | .mapping _ _ => by intro _ equal; cases equal
  | .proxy _ => by intro _ equal; cases equal
  | .comptime _ => by intro _ equal; cases equal
  | .array _ => by intro _ equal; cases equal
  | .arraySlice _ => by intro _ equal; cases equal
  | .memref referencedScoped => by
      intro _ equal
      cases equal
      exact referencedScoped

theorem variable_iff {context : Context}
    {flexibleVariables : List TypeSystem.TypeVarId}
    {metavariable : TypeSystem.TypeVarId} :
    TypeWellScoped context flexibleVariables (.variable metavariable) ↔
      metavariable ∈ flexibleVariables := by
  constructor
  · intro wellScoped
    exact wellScoped.variable_mem metavariable rfl
  · exact TypeWellScoped.variable

end TypeWellScoped

namespace TypeWellFormed

/-- Closed type formation is insensitive to lexical local extension. -/
theorem withLocal
    {context : Context} {type : TypeSystem.Ty}
    (wellFormed : TypeWellFormed context type)
    (id : Resolved.LocalId) (scheme : TypeSystem.Scheme)
    (requirements : List Frontend.SourceInference.LocalSchemeRequirement := []) :
    TypeWellFormed (context.withLocal id scheme requirements) type := {
  binders := wellFormed.binders.withLocal id scheme requirements
  typeWellScoped := wellFormed.typeWellScoped.withLocal id scheme requirements
}

theorem ne_error {context : Context} {type : TypeSystem.Ty}
    (wellFormed : TypeWellFormed context type) :
    type ≠ .error :=
  wellFormed.typeWellScoped.ne_error

theorem variable_impossible {context : Context}
    (metavariable : TypeSystem.TypeVarId) :
    ¬ TypeWellFormed context (.variable metavariable) := by
  intro wellFormed
  have member := wellFormed.typeWellScoped.variable_mem metavariable rfl
  simp at member

end TypeWellFormed

namespace TypeAdmissible

/-- Re-scope one admissible component under an enclosing type which contains
all of that component's flexible variables.  This is the common operation
behind admissibility of compound expression types. -/
theorem typeWellScopedWithin
    {context : Context} {inner outer : TypeSystem.Ty}
    (included : ∀ metavariable, metavariable ∈ inner.freeVariables →
      metavariable ∈ outer.freeVariables)
    (admissible : TypeAdmissible context inner) :
    TypeWellScoped context (admissibleTypeVariables context outer) inner := by
  apply TypeWellScoped.weakenTo ?_ admissible.typeWellScoped
  intro metavariable member
  cases residual : context.residualTypeVariables with
  | false =>
      simpa [admissibleTypeVariables, residual] using member
  | true =>
      simp only [admissibleTypeVariables, residual, ite_true] at member ⊢
      rcases List.mem_append.mp member with contextMember | occurrence
      · exact List.mem_append.mpr (Or.inl contextMember)
      · exact List.mem_append.mpr (Or.inr
          (included metavariable occurrence))

/-- A flexible variable already admitted by the occurrence scope is an
admissible type. -/
theorem variableType
    {context : Context} {metavariable : TypeSystem.TypeVarId}
    (binders : TypeParameterBindersWellFormed context)
    (bound : metavariable ∈
      admissibleTypeVariables context (.variable metavariable)) :
    TypeAdmissible context (.variable metavariable) := {
  binders
  typeWellScoped := .variable bound
}

/-- Ambient lexical inference variables are admissible at every occurrence. -/
theorem variableOfContext
    {context : Context} {metavariable : TypeSystem.TypeVarId}
    (binders : TypeParameterBindersWellFormed context)
    (bound : metavariable ∈ context.typeVariables) :
    TypeAdmissible context (.variable metavariable) := by
  apply variableType binders
  simp [admissibleTypeVariables, bound]

/-- In a residually open body, a freshly allocated inference variable is
admissible at its own occurrence. -/
theorem variableOfResidual
    {context : Context} (binders : TypeParameterBindersWellFormed context)
    (residual : context.residualTypeVariables = true)
    (metavariable : TypeSystem.TypeVarId) :
    TypeAdmissible context (.variable metavariable) := by
  apply variableType binders
  simp [admissibleTypeVariables, residual, TypeSystem.Ty.freeVariables]

/-- Every builtin type is admissible once the surrounding rigid binders are
well formed. -/
theorem builtin
    {context : Context} (binders : TypeParameterBindersWellFormed context)
    (builtin : TypeSystem.BuiltinType) :
    TypeAdmissible context (.constructor (.builtin builtin)) := {
  binders
  typeWellScoped := .builtin builtin
}

theorem unit
    {context : Context} (binders : TypeParameterBindersWellFormed context) :
    TypeAdmissible context .unit := by
  simpa [TypeSystem.Ty.unit] using builtin binders .unit

theorem bool
    {context : Context} (binders : TypeParameterBindersWellFormed context) :
    TypeAdmissible context .bool := by
  simpa [TypeSystem.Ty.bool] using builtin binders .bool

theorem word
    {context : Context} (binders : TypeParameterBindersWellFormed context) :
    TypeAdmissible context .word := by
  simpa [TypeSystem.Ty.word] using builtin binders .word

theorem integer
    {context : Context} (binders : TypeParameterBindersWellFormed context) :
    TypeAdmissible context .integer := by
  simpa [TypeSystem.Ty.integer] using builtin binders .integer

theorem fixed
    {context : Context} (binders : TypeParameterBindersWellFormed context)
    (type : TypeSystem.FixedInteger) :
    TypeAdmissible context (.fixed type) := by
  simpa [TypeSystem.Ty.fixed] using builtin binders (.fixed type)

/-- Admissibility is compositional for function types. -/
theorem function
    {context : Context} {parameter result : TypeSystem.Ty}
    (parameterAdmissible : TypeAdmissible context parameter)
    (resultAdmissible : TypeAdmissible context result) :
    TypeAdmissible context (.function parameter result) := {
  binders := parameterAdmissible.binders
  typeWellScoped := .function
    (parameterAdmissible.typeWellScopedWithin fun metavariable member =>
      (TypeSystem.Ty.mem_freeVariables_function_iff metavariable
        parameter result).mpr (Or.inl member))
    (resultAdmissible.typeWellScopedWithin fun metavariable member =>
      (TypeSystem.Ty.mem_freeVariables_function_iff metavariable
        parameter result).mpr (Or.inr member))
}

/-- Admissibility is compositional for product types. -/
theorem product
    {context : Context} {left right : TypeSystem.Ty}
    (leftAdmissible : TypeAdmissible context left)
    (rightAdmissible : TypeAdmissible context right) :
    TypeAdmissible context (.product left right) := {
  binders := leftAdmissible.binders
  typeWellScoped := .product
    (leftAdmissible.typeWellScopedWithin fun metavariable member =>
      (TypeSystem.Ty.mem_freeVariables_product_iff metavariable left right).mpr
        (Or.inl member))
    (rightAdmissible.typeWellScopedWithin fun metavariable member =>
      (TypeSystem.Ty.mem_freeVariables_product_iff metavariable left right).mpr
        (Or.inr member))
}

/-- Admissibility is compositional for mapping types. -/
theorem mapping
    {context : Context} {key value : TypeSystem.Ty}
    (keyAdmissible : TypeAdmissible context key)
    (valueAdmissible : TypeAdmissible context value) :
    TypeAdmissible context (.mapping key value) := {
  binders := keyAdmissible.binders
  typeWellScoped := .mapping
    (keyAdmissible.typeWellScopedWithin fun metavariable member =>
      (TypeSystem.Ty.mem_freeVariables_mapping_iff metavariable key value).mpr
        (Or.inl member))
    (valueAdmissible.typeWellScopedWithin fun metavariable member =>
      (TypeSystem.Ty.mem_freeVariables_mapping_iff metavariable key value).mpr
        (Or.inr member))
}

/-- Admissibility is compositional for proxy types. -/
theorem proxy
    {context : Context} {inner : TypeSystem.Ty}
    (innerAdmissible : TypeAdmissible context inner) :
    TypeAdmissible context (.proxy inner) := {
  binders := innerAdmissible.binders
  typeWellScoped := .proxy
    (innerAdmissible.typeWellScopedWithin fun _ member => member)
}

/-- Admissibility is compositional for compile-time wrappers. -/
theorem comptime
    {context : Context} {inner : TypeSystem.Ty}
    (innerAdmissible : TypeAdmissible context inner) :
    TypeAdmissible context (.comptime inner) := {
  binders := innerAdmissible.binders
  typeWellScoped := .comptime
    (innerAdmissible.typeWellScopedWithin fun _ member => member)
}

/-- Admissibility is compositional for memory arrays. -/
theorem array
    {context : Context} {element : TypeSystem.Ty}
    (elementAdmissible : TypeAdmissible context element) :
    TypeAdmissible context (TypeSystem.Ty.array element) := {
  binders := elementAdmissible.binders
  typeWellScoped := .array
    (elementAdmissible.typeWellScopedWithin fun metavariable member =>
      (TypeSystem.Ty.mem_freeVariables_array_iff metavariable element).mpr member)
}

/-- Admissibility is compositional for slices. -/
theorem arraySlice
    {context : Context} {base : TypeSystem.Ty}
    (baseAdmissible : TypeAdmissible context base) :
    TypeAdmissible context (TypeSystem.Ty.arraySlice base) := {
  binders := baseAdmissible.binders
  typeWellScoped := .arraySlice
    (baseAdmissible.typeWellScopedWithin fun metavariable member =>
      (TypeSystem.Ty.mem_freeVariables_arraySlice_iff metavariable base).mpr member)
}

/-- Admissibility is compositional for memrefs. -/
theorem memref
    {context : Context} {referenced : TypeSystem.Ty}
    (referencedAdmissible : TypeAdmissible context referenced) :
    TypeAdmissible context (TypeSystem.Ty.memref referenced) := {
  binders := referencedAdmissible.binders
  typeWellScoped := .memref
    (referencedAdmissible.typeWellScopedWithin fun metavariable member =>
      (TypeSystem.Ty.mem_freeVariables_memref_iff metavariable referenced).mpr member)
}

/-- A source-ordered row of admissible element types has an admissible
right-associated product. -/
theorem productMany
    {context : Context} (binders : TypeParameterBindersWellFormed context)
    {types : List TypeSystem.Ty}
    (each : ∀ type, type ∈ types → TypeAdmissible context type) :
    TypeAdmissible context (TypeSystem.Ty.productMany types) := by
  induction types with
  | nil => simpa [TypeSystem.Ty.productMany] using unit binders
  | cons head tail induction =>
      cases tail with
      | nil => simpa [TypeSystem.Ty.productMany] using each head (by simp)
      | cons next rest =>
          exact product (each head (by simp))
            (induction fun type member => each type (by simp [member]))

/-- Every fixed parameter type of a compiler-provided builtin function is
admissible in any context with well-formed rigid binders. -/
theorem builtinFunctionParameter
    {context : Context} (binders : TypeParameterBindersWellFormed context)
    (function : Frontend.BuiltinFunctionId) {type : TypeSystem.Ty}
    (member : type ∈ function.parameterTypes) :
    TypeAdmissible context type := by
  cases function <;>
    simp [Frontend.BuiltinFunctionId.parameterTypes] at member
  all_goals first | obtain ⟨_, rfl⟩ := member | subst type
  all_goals first | exact integer binders | exact word binders | exact fixed binders _

/-- Every fixed result type of a compiler-provided builtin function is
admissible. -/
theorem builtinFunctionResult
    {context : Context} (binders : TypeParameterBindersWellFormed context)
    (function : Frontend.BuiltinFunctionId) :
    TypeAdmissible context function.returnType := by
  cases function <;>
    simp [Frontend.BuiltinFunctionId.returnType] <;>
    first
      | exact integer binders
      | exact word binders
      | exact bool binders
      | exact fixed binders _
      | exact unit binders

/-- The complete monomorphic type advertised by every compiler-provided
function is admissible. -/
theorem builtinFunction
    {context : Context} (binders : TypeParameterBindersWellFormed context)
    (builtinFunction : Frontend.BuiltinFunctionId) :
    TypeAdmissible context builtinFunction.type := by
  unfold Frontend.BuiltinFunctionId.type
  exact function
    (productMany binders fun type member =>
      builtinFunctionParameter binders builtinFunction member)
    (builtinFunctionResult binders builtinFunction)

theorem ofWellFormed {context : Context} {type : TypeSystem.Ty}
    (wellFormed : TypeWellFormed context type) :
    TypeAdmissible context type := {
  binders := wellFormed.binders
  typeWellScoped := TypeWellScoped.weakenTo
    (fun metavariable member => by
      simp at member)
    wellFormed.typeWellScoped
}

/-- When both flexible scopes are closed, occurrence admissibility recovers
ordinary closed type well-formedness. -/
theorem toWellFormed {context : Context} {type : TypeSystem.Ty}
    (admissible : TypeAdmissible context type)
    (typeVariables_eq : context.typeVariables = [])
    (residualTypeVariables_eq : context.residualTypeVariables = false) :
    TypeWellFormed context type := {
  binders := admissible.binders
  typeWellScoped := by
    simpa [admissibleTypeVariables, typeVariables_eq,
      residualTypeVariables_eq] using admissible.typeWellScoped
}

end TypeAdmissible

/-- A well-formed memory array has a well-formed element. -/
theorem TypeWellFormed.array_element {context : Context} {element : TypeSystem.Ty}
    (wellFormed : TypeWellFormed context (TypeSystem.Ty.array element)) :
    TypeWellFormed context element :=
  ⟨wellFormed.binders, wellFormed.typeWellScoped.array_element element rfl⟩

/-- A well-formed slice has a well-formed base. -/
theorem TypeWellFormed.arraySlice_base {context : Context} {base : TypeSystem.Ty}
    (wellFormed : TypeWellFormed context (TypeSystem.Ty.arraySlice base)) :
    TypeWellFormed context base :=
  ⟨wellFormed.binders, wellFormed.typeWellScoped.arraySlice_base base rfl⟩

/-- A well-formed memref has a well-formed element. -/
theorem TypeWellFormed.memref_referenced {context : Context} {referenced : TypeSystem.Ty}
    (wellFormed : TypeWellFormed context (TypeSystem.Ty.memref referenced)) :
    TypeWellFormed context referenced :=
  ⟨wellFormed.binders, wellFormed.typeWellScoped.memref_referenced referenced rfl⟩

namespace SchemeWellFormed

/-- A monomorphic scheme may retain the ambient flexible variables of a
generalized initializer. -/
theorem monoAdmissible {context : Context} {type : TypeSystem.Ty}
    (admissible : TypeAdmissible context type) :
    SchemeWellFormed context (.mono type) := by
  exact {
    binders := admissible.binders
    quantified_nodup := by simp [TypeSystem.Scheme.mono]
    body := by
      simpa [TypeSystem.Scheme.mono] using admissible.typeWellScoped
  }

theorem mono {context : Context} {type : TypeSystem.Ty}
    (wellFormed : TypeWellFormed context type) :
    SchemeWellFormed context (.mono type) :=
  monoAdmissible (TypeAdmissible.ofWellFormed wellFormed)

end SchemeWellFormed

end Solcore.SourceSemantics
