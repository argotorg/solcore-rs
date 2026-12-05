import Solcore.Frontend.ProgramChecking
import Solcore.Frontend.SourceSpecialization

/-!
# Executable implementation methods

Checked source bodies of implementation methods, between checking and specialization. Main
declaration: `ExecutableImplMethods.CheckedMethod`.
-/

/-!
Checked source bodies for the first executable implementation-method profile.

This boundary accepts explicitly sized implementation evidence together with
ordered, caller-owned evidence for method predicates.  A generic implementation
is admitted only when its closed evidence goal determines every declaration
parameter. Closed implementation-level predicates must correspond exactly to
the primary evidence premises, while trait- and method-level predicates are
instantiated at the closed evidence goal. All three become static assumptions
of the synthetic method. The boundary validates the retained method catalog
defensively, checks the generic method as an ordinary synthetic function, and
closes it through the existing source specializer before exposing it to runtime
lowering.
-/

set_option autoImplicit false

namespace Solcore.Frontend.ExecutableImplMethods

open TypeSystem

/-- A cataloged implementation method whose source body has passed the ordinary
source checker under its synthetic callable signature. -/
structure CheckedMethod where
  id : ProgramImplMethodId
  traitMethod : ProgramTraitMethodSignature
  traitPredicates : List ProgramPredicate
  implementationPredicates : List ProgramPredicate
  implementationPremises : List TypedTraitResolution.Evidence
  /-- The trait method's closed predicates, which the caller proves, and the
  caller's evidence for them. -/
  methodPredicates : List ProgramPredicate
  methodPremises : List TypedTraitResolution.Evidence
  /-- The implementation method's own closed predicates, which its body
  assumes, and their evidence, selected from the caller's evidence and the
  implementation's premises. -/
  declaredPredicates : List ProgramPredicate
  declaredPremises : List TypedTraitResolution.Evidence
  synthetic : ProgramFunctionSignature
  checked : SourceInference.CheckedFunction
  specialized : SourceSpecialization.SpecializedFunction
  deriving Repr

/-- The first reason that a purportedly closed evidence goal still contains a
non-runtime type. -/
inductive NonClosedType where
  | flexible (id : TypeVarId)
  | rigid (id : TypeParameterId)
  | error
  deriving Repr, DecidableEq

/-- Explicit rejections at the deliberately narrow executable-method boundary. -/
inductive Error where
  | evidencePremisesPresent
      (implementation : Resolved.DeclarationId) (count : Nat)
  | evidencePremiseCountMismatch
      (implementation : Resolved.DeclarationId) (expected actual : Nat)
  | evidencePremiseGoalMismatch
      (implementation : Resolved.DeclarationId) (index : Nat)
      (expected actual : ProgramPredicate)
  | evidenceGoalArityMismatch
      (trait : ProgramTraitId) (expected actual : Nat)
  | evidenceGoalNotClosed
      (goal : ProgramPredicate) (reason : NonClosedType)
  | evidenceResolutionNoSolution (goal : ProgramPredicate)
  | evidenceResolutionInconclusive
      (reason : TraitResolution.InconclusiveReason
        ProgramTraitId Ty ProgramImplId)
  | builtinImplementationNotExecutable (implementation : BuiltinImplId)
  /-- Primary evidence that is a caller's given rather than an implementation. -/
  | assumptionNotExecutable (goal : ProgramPredicate)
  | evidenceNotSelected
      (implementation : Resolved.DeclarationId) (goal : ProgramPredicate)
  | missingImplementation (implementation : Resolved.DeclarationId)
  | duplicateImplementations
      (implementation : Resolved.DeclarationId) (count : Nat)
  /-- Retained for source compatibility with the original monomorphic gate.
  Determined generic parameters now specialize instead. -/
  | implementationParametersPresent
      (implementation : Resolved.DeclarationId)
      (parameters : List TypeParameterId)
  | implementationParameterNotDetermined
      (implementation : Resolved.DeclarationId)
      (parameter : TypeParameterId) (reason : NonClosedType)
  | implementationHeadMismatch
      (implementation : Resolved.DeclarationId)
      (evidence catalog : ProgramPredicate)
  | implementationPredicatesPresent
      (implementation : Resolved.DeclarationId)
      (predicates : List ProgramPredicate)
  | implementationPredicateNotClosed
      (implementation : Resolved.DeclarationId) (predicate : ProgramPredicate)
      (reason : NonClosedType)
  | missingTrait (trait : Resolved.DeclarationId)
  | builtinTraitNotExecutable (trait : BuiltinTraitId)
  | duplicateTraits (trait : Resolved.DeclarationId) (count : Nat)
  | traitArityMismatch
      (trait : Resolved.DeclarationId) (expected actual : Nat)
  /-- Retained for source compatibility with the former all-predicates gate.
  The current profile instantiates closed trait predicates instead. -/
  | traitPredicatesPresent
      (trait : Resolved.DeclarationId) (predicates : List ProgramPredicate)
  | traitPredicateNotClosed
      (trait : Resolved.DeclarationId) (predicate : ProgramPredicate)
      (reason : NonClosedType)
  | missingImplementationMethod
      (implementation : Resolved.DeclarationId) (expectedName : String)
  /-- Number of implementation methods with the requested name. -/
  | multipleImplementationMethods
      (implementation : Resolved.DeclarationId) (count : Nat)
  | missingTraitMethod
      (trait : Resolved.DeclarationId) (expectedName : String)
  /-- Number of trait methods with the requested name. -/
  | multipleTraitMethods (trait : Resolved.DeclarationId) (count : Nat)
  /-- Retained for compatibility with the former sole-method selector. -/
  | implementationMethodNameMismatch
      (method : ProgramImplMethodId) (expected actual : String)
  /-- Retained for compatibility with the former sole-method selector. -/
  | traitMethodNameMismatch
      (method : ProgramTraitMethodId) (expected actual : String)
  | implementationMethodPredicatesPresent
      (method : ProgramImplMethodId) (predicates : List ProgramPredicate)
  | traitMethodPredicatesPresent
      (method : ProgramTraitMethodId) (predicates : List ProgramPredicate)
  | methodPredicateUndeclared
      (method : ProgramImplMethodId) (traitMethod : ProgramTraitMethodId)
      (predicate : ProgramPredicate)
  | declaredMethodPredicateUnprovided
      (method : ProgramImplMethodId) (predicate : ProgramPredicate)
  | closedMethodPredicateMismatch
      (method : ProgramImplMethodId) (traitMethod : ProgramTraitMethodId)
      (expected actual : List ProgramPredicate)
  | methodPredicateNotClosed
      (method : ProgramImplMethodId) (predicate : ProgramPredicate)
      (reason : NonClosedType)
  | methodEvidenceCountMismatch
      (method : ProgramImplMethodId) (expected actual : Nat)
  | methodEvidenceGoalMismatch
      (method : ProgramImplMethodId) (index : Nat)
      (expected actual : ProgramPredicate)
  | methodEvidenceResolutionNoSolution
      (method : ProgramImplMethodId) (index : Nat) (goal : ProgramPredicate)
  | methodEvidenceResolutionInconclusive
      (method : ProgramImplMethodId) (index : Nat)
      (reason : TraitResolution.InconclusiveReason
        ProgramTraitId Ty ProgramImplId)
  | methodEvidenceNotSelected
      (method : ProgramImplMethodId) (index : Nat) (goal : ProgramPredicate)
  | implementationMethodOwnerMismatch
      (method : ProgramImplMethodId)
      (expected actual : Resolved.DeclarationId)
  | traitMethodOwnerMismatch
      (method : ProgramTraitMethodId)
      (expected actual : Resolved.DeclarationId)
  | methodAssociationMismatch
      (method : ProgramImplMethodId)
      (expected actual : ProgramTraitMethodId)
  /-- An implementation method with type parameters of its own, which this
  boundary does not instantiate yet. -/
  | methodTypeParametersNotExecutable (method : ProgramImplMethodId)
  | methodComptimeMismatch
      (method : ProgramImplMethodId) (traitMethod : ProgramTraitMethodId)
      (expectedParameters actualParameters : List Bool)
      (expectedReturn actualReturn : Bool)
  | sourceInference (error : SourceInference.Error)
  | specialization (error : SourceSpecialization.Error)
  | specializedAssumptionsMismatch
      (implementation : Resolved.DeclarationId)
      (expected actual : List ProgramPredicate)
  /-- Evidence given for the builtin `Int`'s method (`checkBuiltinIntMethod`)
  whose goal is another trait's. -/
  | notBuiltinIntGoal (goal : ProgramPredicate)
  /-- A program trait whose identity is the builtin `Int` method's
  (`builtinIntMethodId`), which the program checker's catalog never has. -/
  | builtinIntMethodTraitDeclared (method : ProgramImplMethodId)
      (trait : Resolved.DeclarationId)
  deriving Repr, DecidableEq

private def exactImplementation
    (program : CheckedProgram) (id : Resolved.DeclarationId) :
    Except Error ProgramImplementationSignature :=
  match program.signatures.implementations.filter fun implementation =>
      decide (implementation.id = id) with
  | [] => .error (.missingImplementation id)
  | [implementation] => .ok implementation
  | implementations =>
      .error (.duplicateImplementations id implementations.length)

private def exactTrait
    (program : CheckedProgram) (id : Resolved.DeclarationId) :
    Except Error ProgramTraitSignature :=
  match program.signatures.traits.filter fun trait => decide (trait.id = id) with
  | [] => .error (.missingTrait id)
  | [trait] => .ok trait
  | traits => .error (.duplicateTraits id traits.length)

private def exactImplementationMethod
    (implementation : ProgramImplementationSignature) (expectedName : String) :
    Except Error ProgramImplMethodSignature :=
  match implementation.methods.filter fun method =>
      method.name == expectedName with
  | [] => .error (.missingImplementationMethod implementation.id expectedName)
  | [method] => .ok method
  | methods =>
      .error (.multipleImplementationMethods implementation.id methods.length)

private def exactTraitMethod
    (trait : ProgramTraitSignature) (expectedName : String) :
    Except Error ProgramTraitMethodSignature :=
  match trait.methods.filter fun method => method.name == expectedName with
  | [] => .error (.missingTraitMethod trait.id expectedName)
  | [method] => .ok method
  | methods => .error (.multipleTraitMethods trait.id methods.length)

private def firstNonClosedType : Ty → Option NonClosedType
  | .variable id => some (.flexible id)
  | .parameter id => some (.rigid id)
  | .constructor _ => none
  | .application left right
  | .function left right
  | .product left right
  | .mapping left right =>
      (firstNonClosedType left).orElse fun _ => firstNonClosedType right
  | .proxy inner
  | .comptime inner => firstNonClosedType inner
  | .error => some .error

private def firstNonClosedGoalType (goal : ProgramPredicate) :
    Option NonClosedType :=
  (firstNonClosedType goal.subject).orElse fun _ =>
    goal.arguments.findSome? firstNonClosedType

private def validateEvidencePremiseGoals
    (implementation : Resolved.DeclarationId) :
    Nat → List ProgramPredicate → List TypedTraitResolution.Evidence →
      Except Error Unit
  | _, [], [] => pure ()
  | index, predicate :: predicates, evidence :: rest => do
      let actual := evidence.goal
      unless actual = predicate do
        throw (.evidencePremiseGoalMismatch implementation index predicate actual)
      validateEvidencePremiseGoals implementation (index + 1) predicates rest
  | _, _, _ => pure ()

private def validateEvidencePremises
    (implementation : Resolved.DeclarationId)
    (predicates : List ProgramPredicate)
    (evidence : List TypedTraitResolution.Evidence) : Except Error Unit := do
  unless predicates.length = evidence.length do
    throw (.evidencePremiseCountMismatch implementation predicates.length
      evidence.length)
  validateEvidencePremiseGoals implementation 0 predicates evidence

/-- The child-goal guard checks both the length and every position. -/
theorem validateEvidencePremises_goals {implementation : Resolved.DeclarationId}
    {goals : List ProgramPredicate} {trees : List TypedTraitResolution.Evidence}
    (ok : validateEvidencePremises implementation goals trees = .ok ()) :
    trees.map (·.goal) = goals := by
  by_cases lengths : goals.length = trees.length
  · simp only [validateEvidencePremises, lengths, if_true, bind, Except.bind] at ok
    generalize (0 : Nat) = index at ok
    induction goals generalizing trees index with
    | nil => cases trees <;> simp_all
    | cons g gs ih =>
      cases trees with
      | nil => simp at lengths
      | cons t ts =>
        by_cases same : t.goal = g
        · simp only [validateEvidencePremiseGoals, same, if_true, bind, Except.bind] at ok
          rw [List.map_cons, same, ih (by simpa using lengths) (index + 1) ok]
        · simp [validateEvidencePremiseGoals, same, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at ok
  · simp [validateEvidencePremises, lengths, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at ok

private def validateSelectedEvidence (program : CheckedProgram)
    (implementation : Resolved.DeclarationId) (goal : ProgramPredicate)
    (evidence : TypedTraitResolution.Evidence) : Except Error Unit :=
  match (TypedTraitResolution.resolve program.signatures.resolutionRules 32
      goal).outcome with
  | .noSolution => .error (.evidenceResolutionNoSolution goal)
  | .inconclusive reason => .error (.evidenceResolutionInconclusive reason)
  | .success selected =>
      if selected == evidence then
        .ok ()
      else
        .error (.evidenceNotSelected implementation goal)

private def validateMethodEvidenceGoals (program : CheckedProgram)
    (method : ProgramImplMethodId) :
    Nat → List ProgramPredicate → List TypedTraitResolution.Evidence →
      Except Error Unit
  | _, [], [] => pure ()
  | index, predicate :: predicates, evidence :: rest => do
      let actual := evidence.goal
      unless actual = predicate do
        throw (.methodEvidenceGoalMismatch method index predicate actual)
      match (TypedTraitResolution.resolve program.signatures.resolutionRules 32
          predicate).outcome with
      | .noSolution =>
          throw (.methodEvidenceResolutionNoSolution method index predicate)
      | .inconclusive reason =>
          throw (.methodEvidenceResolutionInconclusive method index reason)
      | .success selected =>
          unless selected == evidence do
            throw (.methodEvidenceNotSelected method index predicate)
      validateMethodEvidenceGoals program method (index + 1) predicates rest
  | _, _, _ => pure ()

private def validateMethodEvidence (program : CheckedProgram)
    (method : ProgramImplMethodId) (predicates : List ProgramPredicate)
    (evidence : List TypedTraitResolution.Evidence) : Except Error Unit := do
  unless predicates.length = evidence.length do
    throw (.methodEvidenceCountMismatch method predicates.length evidence.length)
  validateMethodEvidenceGoals program method 0 predicates evidence

/-- Each required value is provided, returning the caller's error for the
first one that is not.  It checks that each predicate of an implementation
method is its trait method's, instantiated at the head, or its implementation's
own, as the signature collector does (upstream's `SC0249`). -/
private def validateProvided {value : Type} [DecidableEq value]
    (missing : value → Error) (provided : List value) :
    List value → Except Error Unit
  | [] => pure ()
  | value :: rest =>
      if value ∈ provided then
        validateProvided missing provided rest
      else
        .error (missing value)

/-- The evidence for each closed predicate of an implementation method: the
first provided entry with the same goal, among the caller's evidence for the
trait method's predicates and then the implementation's premises. -/
def selectDeclaredPremises (method : ProgramImplMethodId)
    (provided : List (ProgramPredicate × TypedTraitResolution.Evidence)) :
    List ProgramPredicate → Except Error (List TypedTraitResolution.Evidence)
  | [] => pure []
  | predicate :: rest =>
      match provided.find? fun entry => decide (entry.1 = predicate) with
      | some entry => do
          let tail ← selectDeclaredPremises method provided rest
          pure (entry.2 :: tail)
      | none => .error (.declaredMethodPredicateUnprovided method predicate)

/-- Every selected premise is one of the provided entries. -/
theorem selectDeclaredPremises_mem {method : ProgramImplMethodId}
    {provided : List (ProgramPredicate × TypedTraitResolution.Evidence)}
    {predicates : List ProgramPredicate}
    {selected : List TypedTraitResolution.Evidence}
    (success : selectDeclaredPremises method provided predicates = .ok selected) :
    ∀ evidence, evidence ∈ selected →
      ∃ predicate, (predicate, evidence) ∈ provided := by
  induction predicates generalizing selected with
  | nil =>
      simp only [selectDeclaredPremises, pure, Except.pure, Except.ok.injEq] at success
      subst selected
      simp
  | cons predicate rest induction =>
      simp only [selectDeclaredPremises] at success
      cases found : provided.find? (fun entry => decide (entry.1 = predicate)) with
      | none => simp [found] at success
      | some entry =>
          simp only [found] at success
          cases tailEq : selectDeclaredPremises method provided rest with
          | error error => simp [tailEq, bind, Except.bind] at success
          | ok tail =>
              simp only [tailEq, bind, Except.bind, pure, Except.pure,
                Except.ok.injEq] at success
              subst selected
              intro evidence member
              simp only [List.mem_cons] at member
              rcases member with rfl | member
              · exact ⟨entry.1, by simpa using List.mem_of_find?_eq_some found⟩
              · exact induction tailEq evidence member

private def validateDeterminedParameters
    (implementation : Resolved.DeclarationId)
    (substitution : ParameterSubstitution) : Except Error Unit := do
  for (parameter, type) in substitution do
    match firstNonClosedType type with
    | some reason =>
        throw (.implementationParameterNotDetermined implementation parameter
          reason)
    | none => pure ()

private def closedSyntheticSignature
    (generic : ProgramFunctionSignature)
    (specialized : SourceSpecialization.SpecializedFunction) :
    ProgramFunctionSignature := {
  generic with
  parameters := generic.parameters.map fun parameter => {
    parameter with
    type := specialized.parameterSubstitution.apply parameter.type
  }
  returnTypes := generic.returnTypes.map
    specialized.parameterSubstitution.apply
  scheme := {
    parameters := []
    predicates := specialized.assumptions
    body := specialized.function.type
  }
}

/-- Select and check one named executable method justified by closed primary
trait evidence and ordered evidence for every method predicate. The primary
evidence goal must determine every implementation parameter. Trait declaration
predicates, exact closed implementation premises, and closed method predicates
become static method assumptions. Method evidence belongs to the caller rather
than the implementation rule, so it is supplied separately and is not nested
under the primary evidence. -/
def checkMethodWithEvidenceAndArity
    (program : CheckedProgram) (evidence : TypedTraitResolution.Evidence)
    (methodEvidence : List TypedTraitResolution.Evidence)
    (expectedTraitArity : Nat) (expectedName : String) :
    Except Error CheckedMethod := do
  let .byImpl goal implementationId premises := evidence
    | throw (.assumptionNotExecutable evidence.goal)
  let implementationId ← match implementationId with
    | .declaration id => pure id
    | .builtin id => throw (.builtinImplementationNotExecutable id)
  let traitId ← match goal.trait with
    | .declaration id => pure id
    | .builtin id => throw (.builtinTraitNotExecutable id)
  let goalArity := goal.arguments.length + 1
  unless goalArity = expectedTraitArity do
    throw (.evidenceGoalArityMismatch goal.trait expectedTraitArity goalArity)
  let implementation ← exactImplementation program implementationId
  match firstNonClosedGoalType goal with
  | some reason => throw (.evidenceGoalNotClosed goal reason)
  | none => pure ()
  let headMatch ← match TypedTraitResolution.matchImplHeadWithParameters?
      implementation.parameters implementation.implRule goal with
    | some headMatch => pure headMatch
    | none => throw (.implementationHeadMismatch implementation.id goal
        implementation.head)
  validateDeterminedParameters implementation.id
    headMatch.parameterSubstitution
  for predicate in headMatch.wherePredicates do
    match firstNonClosedGoalType predicate with
    | some reason => throw (.implementationPredicateNotClosed implementation.id
        predicate reason)
    | none => pure ()
  validateEvidencePremises implementation.id headMatch.wherePredicates premises
  validateSelectedEvidence program implementation.id goal evidence
  let trait ← exactTrait program traitId
  unless trait.parameters.length = expectedTraitArity do
    throw (.traitArityMismatch trait.id expectedTraitArity trait.parameters.length)
  let traitParameterSubstitution : ParameterSubstitution :=
    trait.parameters.zip (goal.subject :: goal.arguments)
  let traitPredicates := trait.wherePredicates.map
    (ProgramPredicate.applyParameters traitParameterSubstitution)
  for predicate in traitPredicates do
    match firstNonClosedGoalType predicate with
    | some reason => throw (.traitPredicateNotClosed trait.id predicate reason)
    | none => pure ()
  let genericTraitParameterSubstitution : ParameterSubstitution :=
    trait.parameters.zip
      (implementation.head.subject :: implementation.head.arguments)
  let genericTraitPredicates := trait.wherePredicates.map
    (ProgramPredicate.applyParameters genericTraitParameterSubstitution)
  let implementationMethod ←
    exactImplementationMethod implementation expectedName
  let traitMethod ← exactTraitMethod trait expectedName
  unless implementationMethod.id.implementation = implementation.id do
    throw (.implementationMethodOwnerMismatch implementationMethod.id
      implementation.id implementationMethod.id.implementation)
  unless traitMethod.id.trait = trait.id do
    throw (.traitMethodOwnerMismatch traitMethod.id trait.id
      traitMethod.id.trait)
  unless implementationMethod.traitMethod = traitMethod.id do
    throw (.methodAssociationMismatch implementationMethod.id traitMethod.id
      implementationMethod.traitMethod)
  unless implementationMethod.typeParameters.isEmpty do
    throw (.methodTypeParametersNotExecutable implementationMethod.id)
  unless traitMethod.parameterComptime =
        implementationMethod.parameterComptime &&
      traitMethod.returnComptime = implementationMethod.returnComptime do
    throw (.methodComptimeMismatch implementationMethod.id traitMethod.id
      traitMethod.parameterComptime implementationMethod.parameterComptime
      traitMethod.returnComptime implementationMethod.returnComptime)
  let genericMethodPredicates := traitMethod.wherePredicates.map
    (ProgramPredicate.applyParameters genericTraitParameterSubstitution)
  validateProvided
    (Error.methodPredicateUndeclared implementationMethod.id traitMethod.id)
    (genericMethodPredicates ++ implementation.wherePredicates)
    implementationMethod.wherePredicates
  let methodPredicates := traitMethod.wherePredicates.map
    (ProgramPredicate.applyParameters traitParameterSubstitution)
  for predicate in methodPredicates do
    match firstNonClosedGoalType predicate with
    | some reason => throw (.methodPredicateNotClosed implementationMethod.id
        predicate reason)
    | none => pure ()
  validateMethodEvidence program implementationMethod.id methodPredicates
    methodEvidence
  let declaredPredicates := implementationMethod.wherePredicates.map
    (ProgramPredicate.applyParameters headMatch.parameterSubstitution)
  let declaredPremises ← selectDeclaredPremises implementationMethod.id
    (methodPredicates.zip methodEvidence ++ headMatch.wherePredicates.zip premises)
    declaredPredicates
  let baseSynthetic :=
    implementation.functionSignatureOfMethod implementationMethod
  let genericSynthetic := {
    baseSynthetic with
    scheme := {
      baseSynthetic.scheme with
      predicates := genericTraitPredicates ++ baseSynthetic.scheme.predicates
    }
  }
  let genericChecked ← SourceInference.checkFunctionBody program.environment
    program.signatures genericSynthetic |>.mapError Error.sourceInference
  let specialized ← SourceSpecialization.specializeFunction genericSynthetic
    genericChecked headMatch.parameterSubstitution |>.mapError
      Error.specialization
  let expectedAssumptions := traitPredicates ++ headMatch.wherePredicates ++
    declaredPredicates
  unless specialized.assumptions = expectedAssumptions do
    throw (.specializedAssumptionsMismatch implementation.id
      expectedAssumptions specialized.assumptions)
  -- The caller's predicates are the trait method's, instantiated at the head
  -- and then by the specialization.
  let dispatchedPredicates := genericMethodPredicates.map
    (ProgramPredicate.applyParameters specialized.parameterSubstitution)
  unless methodPredicates = dispatchedPredicates do
    throw (.closedMethodPredicateMismatch implementationMethod.id traitMethod.id
      methodPredicates dispatchedPredicates)
  let synthetic := closedSyntheticSignature genericSynthetic specialized
  pure {
    id := implementationMethod.id
    traitMethod
    traitPredicates
    implementationPredicates := headMatch.wherePredicates
    implementationPremises := premises
    methodPredicates
    methodPremises := methodEvidence
    declaredPredicates
    declaredPremises
    synthetic
    checked := specialized.function
    specialized
  }

/-- Select and check an implementation's `fromInteger`, the builtin `Int`'s one
method, from closed evidence for `Int` at a program's type, as a literal's
requirement gives it. The steps are `checkMethodWithEvidenceAndArity`'s with no
trait: the builtin has no trait or method predicates and no trait signature, so
the method is checked under its own signature, as the program checker checks it
(`functionSignatureOfMethod`), and its trait method is the builtin's at the head
(`builtinIntTraitMethod`). It checks, as the program checker's catalog has it,
that the implementation's head is the builtin's and that no program trait
answers the method (`builtinIntMethodTraitDeclared`), which a proof of its
selection reads. `checkMethodWithEvidenceAndArity` keeps refusing a builtin
trait. -/
def checkBuiltinIntMethod (program : CheckedProgram)
    (evidence : TypedTraitResolution.Evidence) : Except Error CheckedMethod := do
  let .byImpl goal implementationId premises := evidence
    | throw (.assumptionNotExecutable evidence.goal)
  let implementationId ← match implementationId with
    | .declaration id => pure id
    | .builtin id => throw (.builtinImplementationNotExecutable id)
  unless goal.trait = .builtin .int do
    throw (.notBuiltinIntGoal goal)
  unless goal.arguments.isEmpty do
    throw (.evidenceGoalArityMismatch goal.trait 1 (goal.arguments.length + 1))
  let implementation ← exactImplementation program implementationId
  match firstNonClosedGoalType goal with
  | some reason => throw (.evidenceGoalNotClosed goal reason)
  | none => pure ()
  let headMatch ← match TypedTraitResolution.matchImplHeadWithParameters?
      implementation.parameters implementation.implRule goal with
    | some headMatch => pure headMatch
    | none => throw (.implementationHeadMismatch implementation.id goal
        implementation.head)
  unless implementation.head.trait = .builtin .int do
    throw (.implementationHeadMismatch implementation.id goal implementation.head)
  validateDeterminedParameters implementation.id
    headMatch.parameterSubstitution
  for predicate in headMatch.wherePredicates do
    match firstNonClosedGoalType predicate with
    | some reason => throw (.implementationPredicateNotClosed implementation.id
        predicate reason)
    | none => pure ()
  validateEvidencePremises implementation.id headMatch.wherePredicates premises
  validateSelectedEvidence program implementation.id goal evidence
  let implementationMethod ← exactImplementationMethod implementation "fromInteger"
  let traitMethod := implementation.builtinIntTraitMethod implementationMethod
  unless implementationMethod.id.implementation = implementation.id do
    throw (.implementationMethodOwnerMismatch implementationMethod.id
      implementation.id implementationMethod.id.implementation)
  unless implementationMethod.traitMethod = traitMethod.id do
    throw (.methodAssociationMismatch implementationMethod.id traitMethod.id
      implementationMethod.traitMethod)
  match program.signatures.trait? implementationMethod.traitMethod.trait with
  | some trait => throw (.builtinIntMethodTraitDeclared implementationMethod.id trait.id)
  | none => pure ()
  unless implementationMethod.typeParameters.isEmpty do
    throw (.methodTypeParametersNotExecutable implementationMethod.id)
  validateProvided
    (Error.methodPredicateUndeclared implementationMethod.id traitMethod.id)
    implementation.wherePredicates implementationMethod.wherePredicates
  let declaredPredicates := implementationMethod.wherePredicates.map
    (ProgramPredicate.applyParameters headMatch.parameterSubstitution)
  let declaredPremises ← selectDeclaredPremises implementationMethod.id
    (headMatch.wherePredicates.zip premises) declaredPredicates
  let genericSynthetic := implementation.functionSignatureOfMethod implementationMethod
  let genericChecked ← SourceInference.checkFunctionBody program.environment
    program.signatures genericSynthetic |>.mapError Error.sourceInference
  let specialized ← SourceSpecialization.specializeFunction genericSynthetic
    genericChecked headMatch.parameterSubstitution |>.mapError
      Error.specialization
  let expectedAssumptions := headMatch.wherePredicates ++ declaredPredicates
  unless specialized.assumptions = expectedAssumptions do
    throw (.specializedAssumptionsMismatch implementation.id
      expectedAssumptions specialized.assumptions)
  pure {
    id := implementationMethod.id
    traitMethod
    traitPredicates := []
    implementationPredicates := headMatch.wherePredicates
    implementationPremises := premises
    methodPredicates := []
    methodPremises := []
    declaredPredicates
    declaredPremises
    synthetic := closedSyntheticSignature genericSynthetic specialized
    checked := specialized.function
    specialized
  }

/-- Select a method that has no caller-owned predicate evidence. This remains
the compatibility entry for consumers whose selected method is unconstrained;
a constrained method is rejected by `methodEvidenceCountMismatch` instead of
being silently admitted without its caller obligations. -/
def checkMethodWithArity
    (program : CheckedProgram) (evidence : TypedTraitResolution.Evidence)
    (expectedTraitArity : Nat) (expectedName : String) :
    Except Error CheckedMethod :=
  checkMethodWithEvidenceAndArity program evidence [] expectedTraitArity
    expectedName

/-- Compatibility name retained from the monomorphic executable profile.
Generic implementations whose parameters are fully determined by a closed goal
now pass through the same entry. -/
def checkMonomorphicMethodWithArity
    (program : CheckedProgram) (evidence : TypedTraitResolution.Evidence)
    (expectedTraitArity : Nat) (expectedName : String) :
    Except Error CheckedMethod :=
  checkMethodWithArity program evidence expectedTraitArity expectedName

/-- Compatibility name retained from the original no-premise profile.  Closed
implementation predicates and their exact evidence premises, including those
of a ground-specializable generic implementation, are now accepted here. -/
def checkMonomorphicPremiseFreeMethodWithArity
    (program : CheckedProgram) (evidence : TypedTraitResolution.Evidence)
    (expectedTraitArity : Nat) (expectedName : String) :
    Except Error CheckedMethod :=
  checkMethodWithArity program evidence expectedTraitArity
    expectedName

/-- One-parameter entry with explicit, ordered caller-owned method evidence. -/
def checkMethodWithEvidence
    (program : CheckedProgram) (evidence : TypedTraitResolution.Evidence)
    (methodEvidence : List TypedTraitResolution.Evidence)
    (expectedName : String) : Except Error CheckedMethod :=
  checkMethodWithEvidenceAndArity program evidence methodEvidence 1 expectedName

/-- Canonical one-parameter entry for the current executable method profile. -/
def checkMethod
    (program : CheckedProgram) (evidence : TypedTraitResolution.Evidence)
    (expectedName : String) : Except Error CheckedMethod :=
  checkMethodWithArity program evidence 1 expectedName

/-- Compatibility name retained from the monomorphic executable profile. -/
def checkMonomorphicMethod
    (program : CheckedProgram) (evidence : TypedTraitResolution.Evidence)
    (expectedName : String) : Except Error CheckedMethod :=
  checkMethod program evidence expectedName

/-- Compatibility entry for the original one-parameter runtime trait profile.
Consumers of multi-parameter traits must opt into the explicit-arity entry. -/
def checkMonomorphicPremiseFreeMethod
    (program : CheckedProgram) (evidence : TypedTraitResolution.Evidence)
    (expectedName : String) : Except Error CheckedMethod :=
  checkMethod program evidence expectedName

end Solcore.Frontend.ExecutableImplMethods
