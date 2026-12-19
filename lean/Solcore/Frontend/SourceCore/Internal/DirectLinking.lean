import Solcore.Frontend.SourceCoreElaboration
import Solcore.Frontend.SourceCompilationPlan
import Solcore.Frontend.ExecutableImplMethods
import Solcore.Core.Machine
import Solcore.Core.Safety

/-!
# Direct linking

Closed direct-call linking of specialized source, and the raw execution pipeline that seeds it.
-/

section
-- leanmerge: from Solcore.Frontend.SourceCoreDirectLinking
/-!
Closed direct-call linking for specialized typed source.

The specialization worklist remains the authority for whole-program reachability
and direct-call metadata.  This layer defensively reconstructs that plan, then
elaborates every seed while replacing each direct call with a capture-free
`Resolved.Expr` expansion.  Argument expressions are evaluated from left to
right into fresh temporary identities before the callee's stable input
identities are aliased to those temporaries.

Direct-call signature predicates are proof-only in the current executable
fragment.  Each call must account positionally for its exact requirement IDs;
implementation evidence is threaded into the callee, while assumption evidence
must be discharged by a unique incoming witness with the same goal.  Evidence
never becomes a runtime Core value.  Deliberately narrow required-unary,
required-binary, and coercion profiles use closed `BitNot<T>`, arithmetic,
bitwise, `Eq<T>`, `Ord<T>` and `Coerce<From, To>` evidence to select, check, and
inline the uniquely named ground specialization of an implementation method;
unrelated methods in the same trait and implementation are ignored.  Operators
backed by ordinary prelude functions are represented as ordinary direct calls
before this layer.  Every other runtime-evidence shape remains an explicit
staged boundary.

The current Core has no recursive binding construct, so runtime specialization
cycles remain rejected.  Closed staged calls instead use concrete
evidence-and-value invocation frames plus a separate finite depth budget.
-/

set_option autoImplicit false

namespace Solcore.Frontend.SourceCoreDirectLinking

open SourceInference TypeSystem

abbrev SpecializationKey := SourceSpecialization.SpecializationKey
abbrev SpecializedFunction := SourceSpecialization.SpecializedFunction
abbrev WorklistError := SourceSpecializationWorklist.Error
abbrev CallEdge := SourceSpecializationWorklist.CallEdge
abbrev ReferenceEdge := SourceSpecializationWorklist.ReferenceEdge
abbrev Plan := SourceSpecializationWorklist.Plan

/-- Exact failures at the validated specialization-to-Core linking boundary. -/
inductive Error where
  | budgetExhausted
      (next : SpecializationKey) (pendingCount : Nat)
  | worklist (error : WorklistError)
  | malformedCall (error : WorklistError)
  | nonCanonicalSpecialization (key : SpecializationKey)
  | duplicateSpecialization (key : SpecializationKey)
  | missingSpecialization (key : SpecializationKey)
  | specializationOrderMismatch
      (expected actual : List SpecializationKey)
  | callEdgesMismatch
      (expected actual : List CallEdge)
  | referenceEdgesMismatch
      (expected actual : List ReferenceEdge)
  | unresolvedAssumptions
      (key : SpecializationKey) (assumptions : List ProgramPredicate)
  | assumptionEvidenceCountMismatch
      (key : SpecializationKey) (expected actual : Nat)
  | assumptionEvidenceGoalMismatch
      (key : SpecializationKey) (index : Nat)
      (expected actual : ProgramPredicate)
  | unresolvedAssumptionEvidence
      (key : SpecializationKey) (predicate : ProgramPredicate)
  | callRequirementCountMismatch
      (caller : SpecializationKey) (occurrence : ExpressionId)
      (expected actual : Nat)
  | duplicateCallRequirement
      (caller : SpecializationKey) (occurrence : ExpressionId)
      (requirement : RequirementId)
  | missingSolvedRequirement
      (caller : SpecializationKey) (occurrence : ExpressionId)
      (requirement : RequirementId)
  | duplicateSolvedRequirements
      (caller : SpecializationKey) (occurrence : ExpressionId)
      (requirement : RequirementId) (count : Nat)
  | callRequirementPredicateMismatch
      (caller : SpecializationKey) (occurrence : ExpressionId)
      (requirement : RequirementId)
      (expected actual : ProgramPredicate)
  | callRequirementEvidenceGoalMismatch
      (caller : SpecializationKey) (occurrence : ExpressionId)
      (requirement : RequirementId)
      (expected actual : ProgramPredicate)
  | unaryRequirementCountMismatch
      (caller : SpecializationKey) (occurrence : ExpressionId)
      (expected actual : Nat)
  | duplicateUnaryRequirement
      (caller : SpecializationKey) (occurrence : ExpressionId)
      (requirement : RequirementId)
  | unaryRequirementPredicateMismatch
      (caller : SpecializationKey) (occurrence : ExpressionId)
      (requirement : RequirementId)
      (expected actual : ProgramPredicate)
  | unaryRequirementEvidenceGoalMismatch
      (caller : SpecializationKey) (occurrence : ExpressionId)
      (requirement : RequirementId)
      (expected actual : ProgramPredicate)
  | unsupportedRuntimeUnary
      (caller : SpecializationKey) (occurrence : ExpressionId)
      (operator : Syntax.UnaryOp)
  | runtimeUnaryEvidenceUnresolved
      (caller : SpecializationKey) (occurrence : ExpressionId)
      (requirement : RequirementId) (predicate : ProgramPredicate)
  | runtimeUnaryTraitNameMismatch
      (caller : SpecializationKey) (occurrence : ExpressionId)
      (expected actual : String)
  | runtimeUnaryInputTypesMismatch
      (caller : SpecializationKey) (occurrence : ExpressionId)
      (expected actual : List Core.Ty)
  | runtimeUnaryResultTypeMismatch
      (caller : SpecializationKey) (occurrence : ExpressionId)
      (expected actual : Core.Ty)
  | binaryRequirementCountMismatch
      (caller : SpecializationKey) (occurrence : ExpressionId)
      (expected actual : Nat)
  | duplicateBinaryRequirement
      (caller : SpecializationKey) (occurrence : ExpressionId)
      (requirement : RequirementId)
  | binaryRequirementPredicateMismatch
      (caller : SpecializationKey) (occurrence : ExpressionId)
      (requirement : RequirementId)
      (expected actual : ProgramPredicate)
  | binaryRequirementEvidenceGoalMismatch
      (caller : SpecializationKey) (occurrence : ExpressionId)
      (requirement : RequirementId)
      (expected actual : ProgramPredicate)
  | unsupportedRuntimeBinary
      (caller : SpecializationKey) (occurrence : ExpressionId)
      (operator : Syntax.BinaryOp)
  | runtimeBinaryEvidenceUnresolved
      (caller : SpecializationKey) (occurrence : ExpressionId)
      (requirement : RequirementId) (predicate : ProgramPredicate)
  | executableImplMethod
      (caller : SpecializationKey) (occurrence : ExpressionId)
      (error : ExecutableImplMethods.Error)
  | runtimeBinaryTraitNameMismatch
      (caller : SpecializationKey) (occurrence : ExpressionId)
      (expected actual : String)
  | runtimeBinaryInputTypesMismatch
      (caller : SpecializationKey) (occurrence : ExpressionId)
      (expected actual : List Core.Ty)
  | runtimeBinaryResultTypeMismatch
      (caller : SpecializationKey) (occurrence : ExpressionId)
      (expected actual : Core.Ty)
  | methodCallRequirementCountMismatch
      (caller : SpecializationKey) (occurrence : ExpressionId)
      (expected actual : Nat)
  | duplicateMethodCallRequirement
      (caller : SpecializationKey) (occurrence : ExpressionId)
      (requirement : RequirementId)
  | methodCallRequirementPredicateMismatch
      (caller : SpecializationKey) (occurrence : ExpressionId)
      (requirement : RequirementId)
      (expected actual : ProgramPredicate)
  | methodCallRequirementEvidenceGoalMismatch
      (caller : SpecializationKey) (occurrence : ExpressionId)
      (requirement : RequirementId)
      (expected actual : ProgramPredicate)
  | runtimeMethodCallEvidenceUnresolved
      (caller : SpecializationKey) (occurrence : ExpressionId)
      (requirement : RequirementId) (predicate : ProgramPredicate)
  /-- The primary requirement of a trait method called by its name proves
  another trait than the call's. -/
  | runtimeMethodCallTraitMismatch
      (caller : SpecializationKey) (occurrence : ExpressionId)
      (expected actual : Resolved.DeclarationId)
  | runtimeMethodCallInputTypesMismatch
      (caller : SpecializationKey) (occurrence : ExpressionId)
      (expected actual : List Core.Ty)
  | runtimeMethodCallResultTypeMismatch
      (caller : SpecializationKey) (occurrence : ExpressionId)
      (expected actual : Core.Ty)
  | coercionRequirementEvidenceGoalMismatch
      (caller : SpecializationKey) (occurrence : ExpressionId)
      (requirement : RequirementId)
      (expected actual : ProgramPredicate)
  | coercionMethodRequirementCountMismatch
      (caller : SpecializationKey) (occurrence : ExpressionId)
      (primary : RequirementId) (expected actual : Nat)
  | coercionMethodRequirementPredicateMismatch
      (caller : SpecializationKey) (occurrence : ExpressionId)
      (requirement : RequirementId)
      (expected actual : ProgramPredicate)
  | runtimeCoercionEvidenceUnresolved
      (caller : SpecializationKey) (occurrence : ExpressionId)
      (requirement : RequirementId) (predicate : ProgramPredicate)
  | runtimeCoercionTraitNameMismatch
      (caller : SpecializationKey) (occurrence : ExpressionId)
      (requirement : RequirementId) (expected actual : String)
  | runtimeCoercionPredicateMismatch
      (caller : SpecializationKey) (occurrence : ExpressionId)
      (requirement : RequirementId)
      (expectedSource expectedTarget : TypeSystem.Ty)
      (actual : ProgramPredicate)
  | runtimeCoercionInputTypesMismatch
      (caller : SpecializationKey) (occurrence : ExpressionId)
      (requirement : RequirementId) (expected actual : List Core.Ty)
  | runtimeCoercionResultTypeMismatch
      (caller : SpecializationKey) (occurrence : ExpressionId)
      (requirement : RequirementId) (expected actual : Core.Ty)
  | stagedCoercionInputTypeMismatch
      (caller : SpecializationKey) (occurrence : ExpressionId)
      (requirement : RequirementId) (expected actual : Core.Ty)
  | stagedUnaryInputTypeMismatch
      (caller : SpecializationKey) (occurrence : ExpressionId)
      (requirement : RequirementId) (expected actual : Core.Ty)
  | stagedBinaryLeftInputTypeMismatch
      (caller : SpecializationKey) (occurrence : ExpressionId)
      (requirement : RequirementId) (expected actual : Core.Ty)
  | stagedBinaryRightInputTypeMismatch
      (caller : SpecializationKey) (occurrence : ExpressionId)
      (requirement : RequirementId) (expected actual : Core.Ty)
  | stagedEvidenceExecutionOutOfFuel
      (caller : SpecializationKey) (occurrence : ExpressionId)
      (requirement : RequirementId)
  | stagedEvidenceExecutionFault
      (caller : SpecializationKey) (occurrence : ExpressionId)
      (requirement : RequirementId) (fault : Core.MachineFault)
  | stagedEvidenceStoreChanged
      (caller : SpecializationKey) (occurrence : ExpressionId)
      (requirement : RequirementId) (store : Core.Store)
  | stagedEvidenceResultOutsideCarrier
      (caller : SpecializationKey) (occurrence : ExpressionId)
      (requirement : RequirementId) (value : Core.Value)
  | implMethodSourceCore
      (caller : SpecializationKey) (occurrence : ExpressionId)
      (method : ProgramImplMethodId)
      (error : SourceCoreElaboration.Error)
  | missingAssumptionEvidence
      (caller : SpecializationKey) (occurrence : ExpressionId)
      (requirement : RequirementId) (predicate : ProgramPredicate)
  | ambiguousAssumptionEvidence
      (caller : SpecializationKey) (occurrence : ExpressionId)
      (requirement : RequirementId) (predicate : ProgramPredicate)
      (count : Nat)
  | missingCallEdge
      (caller : SpecializationKey) (occurrence : ExpressionId)
  | duplicateCallEdges
      (caller : SpecializationKey) (occurrence : ExpressionId) (count : Nat)
  | callEdgeCalleeMismatch
      (caller : SpecializationKey) (occurrence : ExpressionId)
      (edgeCallee resolvedCallee : SpecializationKey)
  | stagedValueCallResultNotComptime
      (caller : SpecializationKey) (occurrence : ExpressionId)
      (callee : SpecializationKey)
  | runtimeRootComptimeParameter
      (key : SpecializationKey) (index : Nat) (binder : Resolved.LocalId)
  | runtimeRootComptimeResult (key : SpecializationKey)
  | runtimeArgumentToComptimeParameter
      (caller : SpecializationKey) (occurrence : ExpressionId)
      (parameterIndex : Nat) (argument : ExpressionId)
  | comptimeArgumentDeferred
      (caller : SpecializationKey) (occurrence : ExpressionId)
      (parameterIndex : Nat) (argument : ExpressionId)
  | missingArgumentStage
      (caller : SpecializationKey) (occurrence argument : ExpressionId)
  | runtimeCallComptimeResult
      (caller : SpecializationKey) (occurrence : ExpressionId)
      (callee : SpecializationKey)
  | detachedComptimeUnsupported
      (key : SpecializationKey)
      (parameterComptime : List Bool) (returnComptime : Bool)
  | indirectCall (occurrence : ExpressionId)
  | recursiveCallCycle (key : SpecializationKey)
  | linkDepthLimit (key : SpecializationKey)
  | stagedInvocationCycle (key : SpecializationKey)
  | stagedFuelExhausted (key : SpecializationKey)
  | argumentArityMismatch
      (occurrence : ExpressionId) (expected actual : Nat)
  | callResultTypeMismatch
      (occurrence : ExpressionId) (expected actual : Core.Ty)
  | sourceCore (error : SourceCoreElaboration.Error)
  deriving Repr, DecidableEq

/-- One seed specialization linked to an independently checked open Core body. -/
structure LinkedEntry where
  key : SpecializationKey
  elaborated : SourceCoreElaboration.ElaboratedFunction
  deriving Repr

/-- Linked entries preserve worklist seed order, including repeated roots. -/
structure LinkedProgram where
  entries : List LinkedEntry
  deriving Repr

/-- A structural execution bound for the closed resolved fragment emitted by
Source Core.  Both branches are counted for conditionals, so the selected
runtime path is bounded without depending on its value. -/
private def stagedResolvedExecutionFuel : Resolved.Expr → Nat
  | .unit | .bool _ | .word _ | .var _ => 1
  | .pair left right =>
      stagedResolvedExecutionFuel left + stagedResolvedExecutionFuel right + 3
  | .unary _ operand => stagedResolvedExecutionFuel operand + 2
  | .binary _ left right =>
      stagedResolvedExecutionFuel left + stagedResolvedExecutionFuel right + 3
  | .wordLt left right =>
      stagedResolvedExecutionFuel left + stagedResolvedExecutionFuel right + 9
  | .letE _ value body =>
      stagedResolvedExecutionFuel value + stagedResolvedExecutionFuel body + 2
  | .ifE condition thenBranch elseBranch =>
      stagedResolvedExecutionFuel condition +
        stagedResolvedExecutionFuel thenBranch +
        stagedResolvedExecutionFuel elseBranch + 2

/-- Run a linked entry only when the supplied runtime values have exactly the
source input types and order retained by elaboration. -/
def LinkedEntry.run? (entry : LinkedEntry) (inputs : List Core.Value)
    (fuel : Nat) (store : Core.Store := []) :
    Option Core.StatefulRunResult :=
  if inputs.map Core.Value.type = entry.elaborated.inputs.values then
    some (Core.runStateful fuel
      (Core.State.initial entry.elaborated.core inputs store))
  else
    none

/-- First seed entry with a given canonical key. -/
def LinkedProgram.findEntry? (program : LinkedProgram)
    (key : SpecializationKey) : Option LinkedEntry :=
  program.entries.find? fun entry => decide (entry.key = key)

private def lookupSpecialization? (plan : Plan)
    (key : SpecializationKey) : Option SpecializedFunction :=
  plan.specializations.find? fun specialized => decide (specialized.key = key)

private def exactSpecialization (plan : Plan)
    (key : SpecializationKey) : Except Error SpecializedFunction :=
  match lookupSpecialization? plan key with
  | none => .error (.missingSpecialization key)
  | some specialized => .ok specialized

/-- Preserve public linker diagnostics at the shared plan-validation boundary. -/
private def planValidationError : SourceCompilationPlan.Canonical.Error → Error
  | .worklist error => .worklist error
  | .malformedCall error => .malformedCall error
  | .indirectCall occurrence => .indirectCall occurrence
  | .nonCanonicalSpecialization key => .nonCanonicalSpecialization key
  | .duplicateSpecialization key => .duplicateSpecialization key
  | .missingSpecialization key => .missingSpecialization key
  | .specializationOrderMismatch expected actual =>
      .specializationOrderMismatch expected actual
  | .callEdgesMismatch expected actual => .callEdgesMismatch expected actual
  | .referenceEdgesMismatch expected actual =>
      .referenceEdgesMismatch expected actual

/-- Validate the complete source frontier before backend-specific lowering. -/
def validatePlan (program : CheckedProgram) (plan : Plan) : Except Error Unit :=
  (SourceCompilationPlan.Canonical.validatePlan program plan).mapError
    planValidationError

theorem validatePlan_completeReplay (program : CheckedProgram) (plan : Plan)
    (accepted : validatePlan program plan = .ok ()) :
    ∃ seeds expected,
      SourceSpecializationWorklist.run program seeds
          plan.specializations.length = .ok (.complete expected) ∧
        expected.seedKeys = plan.seedKeys ∧
        expected.specializationKeys = plan.specializationKeys ∧
        expected.callEdges = plan.callEdges ∧
        expected.referenceEdges = plan.referenceEdges  := by
  cases checked : SourceCompilationPlan.Canonical.validatePlan program plan with
  | error error => simp [validatePlan, checked, Except.mapError] at accepted
  | ok result =>
      cases result
      exact SourceCompilationPlan.Canonical.validatePlan_completeReplay program plan checked

theorem validatePlan_edgeKeys_mem (program : CheckedProgram) (plan : Plan)
    (accepted : validatePlan program plan = .ok ()) :
    (∀ edge ∈ plan.callEdges,
        edge.caller ∈ plan.specializationKeys ∧
          edge.callee ∈ plan.specializationKeys) ∧
      (∀ edge ∈ plan.referenceEdges,
        edge.caller ∈ plan.specializationKeys ∧
          edge.callee ∈ plan.specializationKeys)  := by
  cases checked : SourceCompilationPlan.Canonical.validatePlan program plan with
  | error error => simp [validatePlan, checked, Except.mapError] at accepted
  | ok result =>
      cases result
      exact SourceCompilationPlan.Canonical.validatePlan_edgeKeys_mem program plan checked

private def localIdsInExpressionForm : ExpressionForm → List Resolved.LocalId
  | .reference _ (.local binder) => [binder]
  | .lambda parameters _ _ => parameters.map (·.id)
  | _ => []

private def localIdsInMatchPatternInstruction :
    MatchPatternInstruction → List Resolved.LocalId
  | .binder binder => [binder.id]
  | _ => []

private def localIdsInMatchPatternResolution :
    MatchPatternResolution → List Resolved.LocalId
  | .binder binder => [binder.id]
  | .constructor _ arguments
  | .tuple arguments
  | .uint256Word arguments
  | .integerLiteralVia _ _ arguments => arguments.flatMap localIdsInMatchPatternInstruction
  | _ => []

private def localIdsInAssignment
    (assignment : AssignmentResolution) : List Resolved.LocalId :=
  [assignment.target.root]

private def localIdsInForItem : ForItemForm → List Resolved.LocalId
  | .letDecl binder _ => [binder.id]
  | .assignValue assignment _ _
  | .assignBitNot assignment => localIdsInAssignment assignment
  | .expression _ => []

private def localIdsInNode : Node → List Resolved.LocalId
  | .expression node => localIdsInExpressionForm node.form
  | .statement node =>
      match node.form with
      | .letDecl binder _ => [binder.id]
      | .matchWith resolution =>
          resolution.hiddenScrutinee :: resolution.cases.flatMap fun arm =>
            localIdsInMatchPatternResolution arm.pattern.resolution
      | .assignValue assignment _ _
      | .assignBitNot assignment => localIdsInAssignment assignment
      | .forLoop initializer _ post _ =>
          (initializer ++ post).flatMap localIdsInForItem
      | _ => []

private def sourceLocalIds (source : TypedSource) : List Resolved.LocalId :=
  source.inputs.map (·.id) ++ source.nodes.flatMap localIdsInNode

/-- First binder index strictly greater than every local identity retained or
referenced anywhere in the validated specialization plan.  Including malformed
unbound references keeps generated temporaries from repairing them by capture. -/
private def freshBase (plan : Plan) : Nat :=
  plan.specializations.foldl (fun next specialized =>
    (sourceLocalIds specialized.function.typedBody).foldl
      (fun candidate id => Nat.max candidate (id.binderIndex + 1)) next) 0

private def freshTemporaries (owner : Resolved.DeclarationId)
    (base count : Nat) : List Resolved.LocalId :=
  (List.range count).map fun offset => {
    owner
    binderIndex := base + offset
  }

private def bindValues
    (bindings : List (Resolved.LocalId × Resolved.Expr))
    (body : Resolved.Expr) : Resolved.Expr :=
  bindings.foldr (fun binding rest =>
    .letE binding.1 binding.2 rest) body

private def aliasInputs (inputs : Resolved.Context)
    (temporaries : List Resolved.LocalId) (body : Resolved.Expr) :
    Resolved.Expr :=
  (inputs.zip temporaries).foldr (fun binding rest =>
    .letE binding.1.1 (.var binding.2) rest) body

private def exactCallEdge (plan : Plan) (caller : SpecializationKey)
    (occurrence : ExpressionId) : Except Error CallEdge :=
  let candidates := plan.callEdges.filter fun edge =>
    decide (edge.caller = caller && edge.occurrence = occurrence)
  match candidates with
  | [] => .error (.missingCallEdge caller occurrence)
  | [edge] => .ok edge
  | edges => .error (.duplicateCallEdges caller occurrence edges.length)

/-- Recheck the staging bits carried by a call occurrence against the
canonical specialized callee.  The ordinary type and predicate checks do not
imply these equalities because staging metadata is intentionally kept outside
`Ty`. -/
private def validateCallComptimeMetadata (node : ExpressionNode)
    (instantiation : DeclarationInstantiation)
    (callee : SpecializedFunction) : Except Error Unit := do
  let canonicalParameters :=
    callee.function.typedBody.inputs.map (·.comptime)
  if instantiation.parameterComptime != canonicalParameters then
    throw (.malformedCall
      (.specializedCalleeParameterComptimeMismatch node.id
        instantiation.parameterComptime canonicalParameters))
  if instantiation.returnComptime != callee.function.returnComptime then
    throw (.malformedCall
      (.specializedCalleeReturnComptimeMismatch node.id
        instantiation.returnComptime callee.function.returnComptime))

private def validateRuntimeCallArguments (caller : SpecializedFunction)
    (node : ExpressionNode) : Nat → List TypedBinder → List ExpressionId →
      Except Error Unit
  | _, [], [] => pure ()
  | index, input :: inputs, argument :: arguments => do
      if input.comptime then
        let stage ← match caller.stageAnalysis.expressionStage? argument with
          | some stage => pure stage
          | none => throw (.missingArgumentStage caller.key node.id argument)
        match stage with
        | SourceStageAnalysis.Stage.comptime => pure ()
        | SourceStageAnalysis.Stage.runtime =>
          throw (.runtimeArgumentToComptimeParameter caller.key node.id index
            argument)
        | SourceStageAnalysis.Stage.deferred =>
          throw (.comptimeArgumentDeferred caller.key node.id index argument)
      validateRuntimeCallArguments caller node (index + 1) inputs arguments
  | _, inputs, arguments =>
      throw (.argumentArityMismatch node.id inputs.length arguments.length)

/-- A runtime call may consume an argument proved closed at a marked parameter,
but must reject runtime dependencies and deferred forms, and must not leak a
marked result back into ordinary Core lowering. -/
private def validateRuntimeCallBoundary (caller : SpecializedFunction)
    (node : ExpressionNode) (arguments : List ExpressionId)
    (callee : SpecializedFunction) : Except Error Unit := do
  validateRuntimeCallArguments caller node 0
    callee.function.typedBody.inputs arguments
  if callee.function.returnComptime then
    throw (.runtimeCallComptimeResult caller.key node.id callee.key)

/-- Read only explicitly marked arguments through Source Core's lexical staged
oracle.  Runtime positions never query the oracle, and unknown marked values
remain absent from the callee draft environment. -/
private def knownStagedInputsAt
    (oracle : SourceCoreElaboration.StagedValueArgumentOracle Error)
    (node : ExpressionNode) : List TypedBinder → List ExpressionId →
      Except Error SourceCoreElaboration.KnownStagedValueInputs
  | [], [] => pure []
  | input :: inputs, argument :: arguments => do
      let value ← if input.comptime then oracle argument else pure none
      pure (value :: (← knownStagedInputsAt oracle node inputs arguments))
  | inputs, arguments =>
      throw (.argumentArityMismatch node.id inputs.length arguments.length)

private def firstDuplicateRequirement :
    List RequirementId → Option RequirementId
  | [] => none
  | requirement :: rest =>
      if rest.contains requirement then some requirement
      else firstDuplicateRequirement rest

/-- Incoming witnesses correspond positionally to the specialized signature
assumptions.  A recursive call must receive actual implementation evidence;
forwarding another unresolved assumption would only move the proof hole. -/
private def validateAssumptionEvidenceGoals (key : SpecializationKey) :
    Nat → List ProgramPredicate → List PredicateEvidence →
      Except Error Unit
  | _, [], [] => pure ()
  | index, expected :: expectedRest, evidence :: evidenceRest => do
      let actual := evidence.goal
      if actual != expected then
        throw (.assumptionEvidenceGoalMismatch key index expected actual)
      match evidence with
      | .assumption predicate =>
          throw (.unresolvedAssumptionEvidence key predicate)
      | .implementation _ =>
          validateAssumptionEvidenceGoals key (index + 1) expectedRest
            evidenceRest
  | _, expected, evidence =>
      throw (.assumptionEvidenceCountMismatch key expected.length
        evidence.length)

private def validateAssumptionEvidence (key : SpecializationKey)
    (assumptions : List ProgramPredicate)
    (evidence : List PredicateEvidence) : Except Error Unit := do
  if assumptions.length != evidence.length then
    throw (.assumptionEvidenceCountMismatch key assumptions.length
      evidence.length)
  validateAssumptionEvidenceGoals key 0 assumptions evidence

private def exactSolvedRequirement (caller : SpecializedFunction)
    (occurrence : ExpressionId) (requirement : RequirementId) :
    Except Error SolvedRequirement :=
  let candidates := caller.function.solvedRequirements.filter fun solved =>
    decide (solved.id = requirement)
  match candidates with
  | [] => .error (.missingSolvedRequirement caller.key occurrence requirement)
  | [solved] => .ok solved
  | solved =>
      .error (.duplicateSolvedRequirements caller.key occurrence requirement
        solved.length)

/-- Replace a function-local assumption marker with the unique actual witness
supplied at this specialization invocation. -/
private def actualRequirementEvidence (caller : SpecializedFunction)
    (occurrence : ExpressionId) (requirement : RequirementId)
    (available : List PredicateEvidence) : PredicateEvidence →
      Except Error PredicateEvidence
  | evidence@(.implementation _) => pure evidence
  | .assumption predicate =>
      let candidates := available.filter fun evidence =>
        decide (evidence.goal = predicate)
      match candidates with
      | [] =>
          .error (.missingAssumptionEvidence caller.key occurrence requirement
            predicate)
      | [evidence] => .ok evidence
      | evidence =>
          .error (.ambiguousAssumptionEvidence caller.key occurrence
            requirement predicate evidence.length)

/-- Recover call evidence in the declaration instantiation's predicate order.
No operator, literal, or coercion requirement is accepted by this path. -/
private def callRequirementEvidence (caller : SpecializedFunction)
    (occurrence : ExpressionId) (available : List PredicateEvidence) :
    List RequirementId → List ProgramPredicate →
      Except Error (List PredicateEvidence)
  | [], [] => pure []
  | requirement :: requirements, predicate :: predicates => do
      let solved ← exactSolvedRequirement caller occurrence requirement
      if solved.predicate != predicate then
        throw (.callRequirementPredicateMismatch caller.key occurrence
          requirement predicate solved.predicate)
      let goal := solved.evidence.goal
      if goal != solved.predicate then
        throw (.callRequirementEvidenceGoalMismatch caller.key occurrence
          requirement solved.predicate goal)
      let evidence ← actualRequirementEvidence caller occurrence requirement
        available solved.evidence
      pure (evidence :: (← callRequirementEvidence caller occurrence
        available requirements predicates))
  | requirements, predicates =>
      throw (.callRequirementCountMismatch caller.key occurrence
        predicates.length requirements.length)

private def exactCallRequirementEvidence (caller : SpecializedFunction)
    (node : ExpressionNode) (available : List PredicateEvidence)
    (instantiation : DeclarationInstantiation) :
    Except Error (List PredicateEvidence) := do
  if node.requirements.length != instantiation.predicates.length then
    throw (.callRequirementCountMismatch caller.key node.id
      instantiation.predicates.length node.requirements.length)
  match firstDuplicateRequirement node.requirements with
  | some requirement =>
      throw (.duplicateCallRequirement caller.key node.id requirement)
  | none =>
      callRequirementEvidence caller node.id available node.requirements
        instantiation.predicates

private abbrev StagedIntegerCalleeEvaluator :=
  SpecializationKey → List PredicateEvidence → List Int → Except Error Int

private abbrev StagedValueCalleeEvaluator :=
  SpecializationKey → List PredicateEvidence →
    List SourceStagedValue.Value → Except Error SourceStagedValue.Value

/-- Validate one integer-valued direct call against the canonical plan before
Source Core evaluates any argument.  Proof-only call predicates are resolved
exactly and forwarded as concrete callee assumption evidence.  The returned
closure crosses the function boundary with values only: the callee reconciles
its own requirement ledger. -/
private def stagedIntegerCallPlan (program : CheckedProgram) (plan : Plan)
    (caller : SpecializedFunction) (available : List PredicateEvidence)
    (invokeCallee : StagedIntegerCalleeEvaluator)
    (node : ExpressionNode) (callee : ExpressionId)
    (instantiation : DeclarationInstantiation) :
    Except Error (SourceCoreElaboration.StagedIntegerCallPlan Error) := do
  let calleeEvidence ← exactCallRequirementEvidence caller node available
    instantiation
  let edge ← exactCallEdge plan caller.key node.id
  let resolvedCallee ←
    (SourceSpecializationWorklist.resolveRequest program {
      declaration := instantiation.declaration
      parameterSubstitution := instantiation.parameterSubstitution
    }).mapError (fun error => Error.malformedCall error)
  validateCallComptimeMetadata node instantiation resolvedCallee
  if edge.callee != resolvedCallee.key then
    throw (.callEdgeCalleeMismatch caller.key node.id edge.callee
      resolvedCallee.key)
  let plannedCallee ← exactSpecialization plan edge.callee
  if plannedCallee != resolvedCallee then
    throw (.nonCanonicalSpecialization edge.callee)
  let calleeNode ← match caller.function.typedBody.lookupExpression? callee with
    | some calleeNode => pure calleeNode
    | none => throw (.malformedCall (.missingCalleeNode node.id callee))
  unless calleeNode.requirements.isEmpty do
    throw (.sourceCore {
      site := .occurrence callee.occurrence
      reason := .requirementsPresent calleeNode.requirements
    })
  unless calleeNode.coercions.isEmpty do
    throw (.sourceCore {
      site := .occurrence callee.occurrence
      reason := .coercionsPresent calleeNode.coercions
    })
  match calleeNode.form with
  | .reference _ (.declaration _) => pure ()
  | _ => throw (.malformedCall (.calleeNotDeclarationReference node.id callee))
  pure {
    argumentTypes := resolvedCallee.function.typedBody.inputs.map fun binder =>
      binder.scheme.body
    consumedRequirements := node.requirements
    invoke := invokeCallee resolvedCallee.key calleeEvidence
  }

/-- Validate one Core-representable staged direct call against the canonical
specialization plan before Source Core evaluates any argument.  Proof-only call
predicates are resolved exactly and forwarded as concrete callee assumption
evidence.  The callee reconciles its own requirement ledger and crosses this
boundary with a value only. -/
private def stagedValueCallPlan (program : CheckedProgram) (plan : Plan)
    (caller : SpecializedFunction) (available : List PredicateEvidence)
    (invokeCallee : StagedValueCalleeEvaluator)
    (node : ExpressionNode) (callee : ExpressionId)
    (instantiation : DeclarationInstantiation) :
    Except Error (SourceCoreElaboration.StagedValueCallPlan Error) := do
  let calleeEvidence ← exactCallRequirementEvidence caller node available
    instantiation
  let edge ← exactCallEdge plan caller.key node.id
  let resolvedCallee ←
    (SourceSpecializationWorklist.resolveRequest program {
      declaration := instantiation.declaration
      parameterSubstitution := instantiation.parameterSubstitution
    }).mapError (fun error => Error.malformedCall error)
  validateCallComptimeMetadata node instantiation resolvedCallee
  unless resolvedCallee.function.returnComptime do
    throw (.stagedValueCallResultNotComptime caller.key node.id
      resolvedCallee.key)
  if edge.callee != resolvedCallee.key then
    throw (.callEdgeCalleeMismatch caller.key node.id edge.callee
      resolvedCallee.key)
  let plannedCallee ← exactSpecialization plan edge.callee
  if plannedCallee != resolvedCallee then
    throw (.nonCanonicalSpecialization edge.callee)
  let calleeNode ← match caller.function.typedBody.lookupExpression? callee with
    | some calleeNode => pure calleeNode
    | none => throw (.malformedCall (.missingCalleeNode node.id callee))
  unless calleeNode.requirements.isEmpty do
    throw (.sourceCore {
      site := .occurrence callee.occurrence
      reason := .requirementsPresent calleeNode.requirements
    })
  unless calleeNode.coercions.isEmpty do
    throw (.sourceCore {
      site := .occurrence callee.occurrence
      reason := .coercionsPresent calleeNode.coercions
    })
  match calleeNode.form with
  | .reference _ (.declaration _) => pure ()
  | _ => throw (.malformedCall (.calleeNotDeclarationReference node.id callee))
  pure {
    argumentTypes := resolvedCallee.function.typedBody.inputs.map fun binder =>
      binder.scheme.body
    resultType := resolvedCallee.function.inferredBodyType
    consumedRequirements := node.requirements
    invoke := invokeCallee resolvedCallee.key calleeEvidence
  }

private def exactRuntimeUnaryPrimaryEvidence (caller : SpecializedFunction)
    (node : ExpressionNode) (available : List PredicateEvidence) :
    Except Error (RequirementId × ProgramPredicate ×
      TypedTraitResolution.Evidence) := do
  let requirement ← match node.requirements with
    | requirement :: _ => pure requirement
    | [] => throw (.unaryRequirementCountMismatch caller.key node.id 1 0)
  let solved ← exactSolvedRequirement caller node.id requirement
  let goal := solved.evidence.goal
  if goal != solved.predicate then
    throw (.unaryRequirementEvidenceGoalMismatch caller.key node.id
      requirement solved.predicate goal)
  let evidence ← actualRequirementEvidence caller node.id requirement
    available solved.evidence
  match evidence with
  | .implementation implementation =>
      pure (requirement, solved.predicate, implementation)
  | .assumption predicate =>
      throw (.runtimeUnaryEvidenceUnresolved caller.key node.id requirement
        predicate)

private structure RuntimeUnaryProfile where
  traitName : String
  methodName : String

private def runtimeUnaryProfile? :
    Syntax.UnaryOp → Option RuntimeUnaryProfile
  | operator =>
      match SourceInference.Detail.unaryOperatorDispatch operator with
      | .traitMethod traitName methodName => some { traitName, methodName }
      | .function _ => none

private def runtimeUnaryResultType (operator : Syntax.UnaryOp)
    (operandType : Core.Ty) : Core.Ty :=
  if operator == .logicalNot then .bool else operandType

private def exactRuntimeBinaryPrimaryEvidence (caller : SpecializedFunction)
    (node : ExpressionNode) (available : List PredicateEvidence) :
    Except Error (RequirementId × ProgramPredicate ×
      TypedTraitResolution.Evidence) := do
  let requirement ← match node.requirements with
    | requirement :: _ => pure requirement
    | [] => throw (.binaryRequirementCountMismatch caller.key node.id 1 0)
  let solved ← exactSolvedRequirement caller node.id requirement
  let goal := solved.evidence.goal
  if goal != solved.predicate then
    throw (.binaryRequirementEvidenceGoalMismatch caller.key node.id
      requirement solved.predicate goal)
  let evidence ← actualRequirementEvidence caller node.id requirement
    available solved.evidence
  match evidence with
  | .implementation implementation =>
      pure (requirement, solved.predicate, implementation)
  | .assumption predicate =>
      throw (.runtimeBinaryEvidenceUnresolved caller.key node.id requirement
        predicate)

private def exactRuntimeMethodEvidenceRows
    (caller : SpecializedFunction) (node : ExpressionNode)
    (available : List PredicateEvidence)
    (countMismatch : Nat → Nat → Error)
    (predicateMismatch : RequirementId → ProgramPredicate →
      ProgramPredicate → Error)
    (goalMismatch : RequirementId → ProgramPredicate →
      ProgramPredicate → Error)
    (unresolved : RequirementId → ProgramPredicate → Error) :
    List RequirementId → List ProgramPredicate →
      Except Error (List TypedTraitResolution.Evidence)
  | [], [] => pure []
  | requirement :: requirements, predicate :: predicates => do
      let solved ← exactSolvedRequirement caller node.id requirement
      if solved.predicate != predicate then
        throw (predicateMismatch requirement predicate solved.predicate)
      let goal := solved.evidence.goal
      if goal != solved.predicate then
        throw (goalMismatch requirement solved.predicate goal)
      let evidence ← actualRequirementEvidence caller node.id requirement
        available solved.evidence
      let implementation ← match evidence with
        | .implementation implementation => pure implementation
        | .assumption actual => throw (unresolved requirement actual)
      pure (implementation :: (← exactRuntimeMethodEvidenceRows caller node
        available countMismatch predicateMismatch goalMismatch unresolved
        requirements predicates))
  | requirements, predicates =>
      throw (countMismatch predicates.length requirements.length)

private def exactRuntimeUnaryMethodEvidence (caller : SpecializedFunction)
    (node : ExpressionNode) (available : List PredicateEvidence)
    (predicates : List ProgramPredicate) :
    Except Error (List TypedTraitResolution.Evidence) := do
  let expectedCount := predicates.length + 1
  if node.requirements.length != expectedCount then
    throw (.unaryRequirementCountMismatch caller.key node.id expectedCount
      node.requirements.length)
  match firstDuplicateRequirement node.requirements with
  | some requirement =>
      throw (.duplicateUnaryRequirement caller.key node.id requirement)
  | none => pure ()
  exactRuntimeMethodEvidenceRows caller node available
    (fun expected actual =>
      .unaryRequirementCountMismatch caller.key node.id (expected + 1)
        (actual + 1))
    (fun requirement expected actual =>
      .unaryRequirementPredicateMismatch caller.key node.id requirement
        expected actual)
    (fun requirement expected actual =>
      .unaryRequirementEvidenceGoalMismatch caller.key node.id requirement
        expected actual)
    (fun requirement predicate =>
      .runtimeUnaryEvidenceUnresolved caller.key node.id requirement predicate)
    (node.requirements.drop 1) predicates

private def exactRuntimeBinaryMethodEvidence (caller : SpecializedFunction)
    (node : ExpressionNode) (available : List PredicateEvidence)
    (predicates : List ProgramPredicate) :
    Except Error (List TypedTraitResolution.Evidence) := do
  let expectedCount := predicates.length + 1
  if node.requirements.length != expectedCount then
    throw (.binaryRequirementCountMismatch caller.key node.id expectedCount
      node.requirements.length)
  match firstDuplicateRequirement node.requirements with
  | some requirement =>
      throw (.duplicateBinaryRequirement caller.key node.id requirement)
  | none => pure ()
  exactRuntimeMethodEvidenceRows caller node available
    (fun expected actual =>
      .binaryRequirementCountMismatch caller.key node.id (expected + 1)
        (actual + 1))
    (fun requirement expected actual =>
      .binaryRequirementPredicateMismatch caller.key node.id requirement
        expected actual)
    (fun requirement expected actual =>
      .binaryRequirementEvidenceGoalMismatch caller.key node.id requirement
        expected actual)
    (fun requirement predicate =>
      .runtimeBinaryEvidenceUnresolved caller.key node.id requirement predicate)
    (node.requirements.drop 1) predicates

private def exactRuntimeMethodCallPrimaryEvidence
    (caller : SpecializedFunction) (node : ExpressionNode)
    (available : List PredicateEvidence) :
    Except Error (RequirementId × ProgramPredicate ×
      TypedTraitResolution.Evidence) := do
  let requirement ← match node.requirements with
    | requirement :: _ => pure requirement
    | [] => throw (.methodCallRequirementCountMismatch caller.key node.id 1 0)
  let solved ← exactSolvedRequirement caller node.id requirement
  let goal := solved.evidence.goal
  if goal != solved.predicate then
    throw (.methodCallRequirementEvidenceGoalMismatch caller.key node.id
      requirement solved.predicate goal)
  let evidence ← actualRequirementEvidence caller node.id requirement
    available solved.evidence
  match evidence with
  | .implementation implementation =>
      pure (requirement, solved.predicate, implementation)
  | .assumption predicate =>
      throw (.runtimeMethodCallEvidenceUnresolved caller.key node.id
        requirement predicate)

private def exactRuntimeMethodCallMethodEvidence
    (caller : SpecializedFunction) (node : ExpressionNode)
    (available : List PredicateEvidence) (predicates : List ProgramPredicate) :
    Except Error (List TypedTraitResolution.Evidence) := do
  let expectedCount := predicates.length + 1
  if node.requirements.length != expectedCount then
    throw (.methodCallRequirementCountMismatch caller.key node.id expectedCount
      node.requirements.length)
  match firstDuplicateRequirement node.requirements with
  | some requirement =>
      throw (.duplicateMethodCallRequirement caller.key node.id requirement)
  | none => pure ()
  exactRuntimeMethodEvidenceRows caller node available
    (fun expected actual =>
      .methodCallRequirementCountMismatch caller.key node.id (expected + 1)
        (actual + 1))
    (fun requirement expected actual =>
      .methodCallRequirementPredicateMismatch caller.key node.id requirement
        expected actual)
    (fun requirement expected actual =>
      .methodCallRequirementEvidenceGoalMismatch caller.key node.id
        requirement expected actual)
    (fun requirement predicate =>
      .runtimeMethodCallEvidenceUnresolved caller.key node.id requirement
        predicate)
    (node.requirements.drop 1) predicates

private structure RuntimeBinaryProfile where
  traitName : String
  methodName : String

private def runtimeBinaryProfile? :
    Syntax.BinaryOp → Option RuntimeBinaryProfile
  | operator =>
      match SourceInference.Detail.binaryOperatorDispatch operator with
      | .traitMethod traitName methodName => some { traitName, methodName }
      | .function _ => none

private def runtimeBinaryResultType (operator : Syntax.BinaryOp)
    (operandType : Core.Ty) : Core.Ty :=
  if SourceInference.Detail.binaryResultIsBool operator then .bool
  else operandType

private def exactRuntimeCoercionPrimaryEvidence (caller : SpecializedFunction)
    (node : ExpressionNode) (step : CoercionStep)
    (available : List PredicateEvidence) :
    Except Error (ProgramPredicate × TypedTraitResolution.Evidence) := do
  let solved ← exactSolvedRequirement caller node.id step.requirement
  let goal := solved.evidence.goal
  if goal != solved.predicate then
    throw (.coercionRequirementEvidenceGoalMismatch caller.key node.id
      step.requirement solved.predicate goal)
  let evidence ← actualRequirementEvidence caller node.id step.requirement
    available solved.evidence
  match evidence with
  | .implementation implementation => pure (solved.predicate, implementation)
  | .assumption predicate =>
      throw (.runtimeCoercionEvidenceUnresolved caller.key node.id
        step.requirement predicate)

private def exactRuntimeCoercionMethodEvidence
    (caller : SpecializedFunction) (node : ExpressionNode)
    (step : CoercionStep) (available : List PredicateEvidence)
    (predicates : List ProgramPredicate) :
    Except Error (List TypedTraitResolution.Evidence) := do
  if step.methodRequirements.length != predicates.length then
    throw (.coercionMethodRequirementCountMismatch caller.key node.id
      step.requirement predicates.length step.methodRequirements.length)
  exactRuntimeMethodEvidenceRows caller node available
    (fun expected actual =>
      .coercionMethodRequirementCountMismatch caller.key node.id
        step.requirement expected actual)
    (fun requirement expected actual =>
      .coercionMethodRequirementPredicateMismatch caller.key node.id
        requirement expected actual)
    (fun requirement expected actual =>
      .coercionRequirementEvidenceGoalMismatch caller.key node.id requirement
        expected actual)
    (fun requirement predicate =>
      .runtimeCoercionEvidenceUnresolved caller.key node.id requirement predicate)
    step.methodRequirements predicates

private abbrev ExecutableMethodElaborator :=
  ExecutableImplMethods.CheckedMethod →
    Except Error SourceCoreElaboration.ElaboratedFunction

private def runtimeMethodPredicates (caller : SpecializedFunction)
    (node : ExpressionNode) (trait : ProgramTraitSignature)
    (goal : ProgramPredicate) (expectedTraitArity : Nat)
    (expectedName : String) : Except Error (List ProgramPredicate) := do
  let goalArity := goal.arguments.length + 1
  if goalArity != expectedTraitArity then
    throw (.executableImplMethod caller.key node.id
      (.evidenceGoalArityMismatch goal.trait expectedTraitArity goalArity))
  if trait.parameters.length != expectedTraitArity then
    throw (.executableImplMethod caller.key node.id
      (.traitArityMismatch trait.id expectedTraitArity
        trait.parameters.length))
  let method ← match trait.methods.filter fun method =>
      method.name == expectedName with
    | [] => throw (.executableImplMethod caller.key node.id
        (.missingTraitMethod trait.id expectedName))
    | [method] => pure method
    | methods => throw (.executableImplMethod caller.key node.id
        (.multipleTraitMethods trait.id methods.length))
  let substitution : ParameterSubstitution :=
    trait.parameters.zip (goal.subject :: goal.arguments)
  pure (method.wherePredicates.map
    (ProgramPredicate.applyParameters substitution))

/-- Turn one closed unary-operator witness into a checked, capture-free inline
plan.  The selected implementation method, rather than the operand's builtin
Core operation, is the runtime authority. -/
private def requiredUnaryPlan (program : CheckedProgram)
    (temporaryOwner : Resolved.DeclarationId) (temporaryBase : Nat)
    (elaborateMethod : ExecutableMethodElaborator)
    (caller : SpecializedFunction) (available : List PredicateEvidence)
    (node : ExpressionNode) (operator : Syntax.UnaryOp) :
    Except Error (SourceCoreElaboration.RequiredUnaryPlan Error) := do
  let profile ← match runtimeUnaryProfile? operator with
    | some profile => pure profile
    | none => throw (.unsupportedRuntimeUnary caller.key node.id operator)
  let (_, predicate, evidence) ←
    exactRuntimeUnaryPrimaryEvidence caller node available
  let traitId ← match predicate.trait with
    | .declaration id => pure id
    | .builtin id => throw (.executableImplMethod caller.key node.id
        (.builtinTraitNotExecutable id))
  let trait ← match program.signatures.trait? traitId with
    | some trait => pure trait
    | none => throw (.executableImplMethod caller.key node.id
        (.missingTrait traitId))
  if trait.name != profile.traitName then
    throw (.runtimeUnaryTraitNameMismatch caller.key node.id
      profile.traitName trait.name)
  let methodPredicates ← runtimeMethodPredicates caller node trait predicate
    1 profile.methodName
  let methodEvidence ← exactRuntimeUnaryMethodEvidence caller node available
    methodPredicates
  let method ←
    (ExecutableImplMethods.checkMethodWithEvidenceAndArity program evidence
      methodEvidence 1 profile.methodName).mapError fun error =>
        .executableImplMethod caller.key node.id error
  let elaborated ← elaborateMethod method
  let operandType ←
    (SourceCoreElaboration.lowerType (.occurrence node.id.occurrence)
      predicate.subject).mapError Error.sourceCore
  let expectedInputs := [operandType]
  if elaborated.inputs.values != expectedInputs then
    throw (.runtimeUnaryInputTypesMismatch caller.key node.id expectedInputs
      elaborated.inputs.values)
  let expectedResult := runtimeUnaryResultType operator operandType
  if elaborated.returnType != expectedResult then
    throw (.runtimeUnaryResultTypeMismatch caller.key node.id expectedResult
      elaborated.returnType)
  let nodeResult ←
    (SourceCoreElaboration.lowerType (.occurrence node.id.occurrence)
      node.type).mapError Error.sourceCore
  if elaborated.returnType != nodeResult then
    throw (.runtimeUnaryResultTypeMismatch caller.key node.id nodeResult
      elaborated.returnType)
  pure {
    operandType
    consumedRequirements := node.requirements
    build := fun operand =>
      let temporaries := freshTemporaries temporaryOwner temporaryBase 1
      let body := aliasInputs elaborated.inputs temporaries elaborated.resolved
      pure (bindValues (temporaries.zip [operand]) body)
  }

/-- Turn one closed operator witness into a checked, capture-free inline plan.
The implementation method body, not the specialized operand type, is the
runtime authority. -/
private def requiredBinaryPlan (program : CheckedProgram)
    (temporaryOwner : Resolved.DeclarationId) (temporaryBase : Nat)
    (elaborateMethod : ExecutableMethodElaborator)
    (caller : SpecializedFunction) (available : List PredicateEvidence)
    (node : ExpressionNode) (operator : Syntax.BinaryOp) :
    Except Error (SourceCoreElaboration.RequiredBinaryPlan Error) := do
  let profile ← match runtimeBinaryProfile? operator with
    | some profile => pure profile
    | none => throw (.unsupportedRuntimeBinary caller.key node.id operator)
  let (_, predicate, evidence) ←
    exactRuntimeBinaryPrimaryEvidence caller node available
  let traitId ← match predicate.trait with
    | .declaration id => pure id
    | .builtin id => throw (.executableImplMethod caller.key node.id
        (.builtinTraitNotExecutable id))
  let trait ← match program.signatures.trait? traitId with
    | some trait => pure trait
    | none => throw (.executableImplMethod caller.key node.id
        (.missingTrait traitId))
  if trait.name != profile.traitName then
    throw (.runtimeBinaryTraitNameMismatch caller.key node.id
      profile.traitName trait.name)
  let methodPredicates ← runtimeMethodPredicates caller node trait predicate
    1 profile.methodName
  let methodEvidence ← exactRuntimeBinaryMethodEvidence caller node available
    methodPredicates
  let method ←
    (ExecutableImplMethods.checkMethodWithEvidenceAndArity program evidence
      methodEvidence 1 profile.methodName).mapError fun error =>
        .executableImplMethod caller.key node.id error
  let elaborated ← elaborateMethod method
  let operandType ←
    (SourceCoreElaboration.lowerType (.occurrence node.id.occurrence)
      predicate.subject).mapError Error.sourceCore
  let expectedInputs := [operandType, operandType]
  if elaborated.inputs.values != expectedInputs then
    throw (.runtimeBinaryInputTypesMismatch caller.key node.id expectedInputs
      elaborated.inputs.values)
  let expectedResult := runtimeBinaryResultType operator operandType
  if elaborated.returnType != expectedResult then
    throw (.runtimeBinaryResultTypeMismatch caller.key node.id expectedResult
      elaborated.returnType)
  let nodeResult ←
    (SourceCoreElaboration.lowerType (.occurrence node.id.occurrence)
      node.type).mapError Error.sourceCore
  if elaborated.returnType != nodeResult then
    throw (.runtimeBinaryResultTypeMismatch caller.key node.id nodeResult
      elaborated.returnType)
  pure {
    leftType := operandType
    rightType := operandType
    consumedRequirements := node.requirements
    build := fun left right =>
      let temporaries := freshTemporaries temporaryOwner temporaryBase 2
      let body := aliasInputs elaborated.inputs temporaries elaborated.resolved
      pure (bindValues (temporaries.zip [left, right]) body)
  }

/-- Turn one closed witness of a trait method called by its name into a
checked, capture-free inline plan, for a trait of any number of parameters.
The implementation method body is the runtime authority; the trait method's
parameter and result types at the primary goal validate it. -/
private def requiredMethodCallPlan (program : CheckedProgram)
    (temporaryOwner : Resolved.DeclarationId) (temporaryBase : Nat)
    (elaborateMethod : ExecutableMethodElaborator)
    (caller : SpecializedFunction) (available : List PredicateEvidence)
    (node : ExpressionNode) (callTrait : Resolved.DeclarationId)
    (methodName : String) (arguments : List ExpressionId) :
    Except Error (SourceCoreElaboration.RequiredMethodCallPlan Error) := do
  let (_, predicate, evidence) ←
    exactRuntimeMethodCallPrimaryEvidence caller node available
  let traitId ← match predicate.trait with
    | .declaration id => pure id
    | .builtin id => throw (.executableImplMethod caller.key node.id
        (.builtinTraitNotExecutable id))
  if traitId != callTrait then
    throw (.runtimeMethodCallTraitMismatch caller.key node.id callTrait traitId)
  let trait ← match program.signatures.trait? traitId with
    | some trait => pure trait
    | none => throw (.executableImplMethod caller.key node.id
        (.missingTrait traitId))
  let arity := trait.parameters.length
  let methodPredicates ← runtimeMethodPredicates caller node trait predicate
    arity methodName
  let methodEvidence ← exactRuntimeMethodCallMethodEvidence caller node
    available methodPredicates
  let method ←
    (ExecutableImplMethods.checkMethodWithEvidenceAndArity program evidence
      methodEvidence arity methodName).mapError fun error =>
        .executableImplMethod caller.key node.id error
  let elaborated ← elaborateMethod method
  let substitution : ParameterSubstitution :=
    trait.parameters.zip (predicate.subject :: predicate.arguments)
  let expectedInputs ←
    (method.traitMethod.parameterTypes.map substitution.apply).mapM fun type =>
      (SourceCoreElaboration.lowerType (.occurrence node.id.occurrence)
        type).mapError Error.sourceCore
  if elaborated.inputs.values != expectedInputs then
    throw (.runtimeMethodCallInputTypesMismatch caller.key node.id
      expectedInputs elaborated.inputs.values)
  if expectedInputs.length != arguments.length then
    throw (.argumentArityMismatch node.id expectedInputs.length
      arguments.length)
  let expectedResult ←
    (SourceCoreElaboration.lowerType (.occurrence node.id.occurrence)
      (Ty.productMany (method.traitMethod.returnTypes.map
        substitution.apply))).mapError Error.sourceCore
  if elaborated.returnType != expectedResult then
    throw (.runtimeMethodCallResultTypeMismatch caller.key node.id
      expectedResult elaborated.returnType)
  let nodeResult ←
    (SourceCoreElaboration.lowerType (.occurrence node.id.occurrence)
      node.type).mapError Error.sourceCore
  if elaborated.returnType != nodeResult then
    throw (.runtimeMethodCallResultTypeMismatch caller.key node.id nodeResult
      elaborated.returnType)
  pure {
    argumentTypes := expectedInputs
    consumedRequirements := node.requirements
    build := fun loweredArguments => do
      if loweredArguments.length != expectedInputs.length then
        throw (.argumentArityMismatch node.id expectedInputs.length
          loweredArguments.length)
      let temporaries := freshTemporaries temporaryOwner temporaryBase
        loweredArguments.length
      let body := aliasInputs elaborated.inputs temporaries elaborated.resolved
      pure (bindValues (temporaries.zip loweredArguments) body)
  }

/-- Turn one closed `Coerce<From, To>` witness into a checked, capture-free
inline conversion.  Endpoint types validate the selected method; they never
invent the conversion's runtime behavior. -/
private def coercionPlan (program : CheckedProgram)
    (temporaryOwner : Resolved.DeclarationId) (temporaryBase : Nat)
    (elaborateMethod : ExecutableMethodElaborator)
    (caller : SpecializedFunction) (available : List PredicateEvidence)
    (node : ExpressionNode) (step : CoercionStep) :
    Except Error (SourceCoreElaboration.CoercionPlan Error) := do
  let (predicate, evidence) ←
    exactRuntimeCoercionPrimaryEvidence caller node step available
  let traitId ← match predicate.trait with
    | .declaration id => pure id
    | .builtin id => throw (.executableImplMethod caller.key node.id
        (.builtinTraitNotExecutable id))
  let trait ← match program.signatures.trait? traitId with
    | some trait => pure trait
    | none => throw (.executableImplMethod caller.key node.id
        (.missingTrait traitId))
  if trait.name != "Coerce" then
    throw (.runtimeCoercionTraitNameMismatch caller.key node.id
      step.requirement "Coerce" trait.name)
  if predicate.subject != step.source || predicate.arguments != [step.target] then
    throw (.runtimeCoercionPredicateMismatch caller.key node.id
      step.requirement step.source step.target predicate)
  let methodPredicates ← runtimeMethodPredicates caller node trait predicate
    2 "coerce"
  let methodEvidence ← exactRuntimeCoercionMethodEvidence caller node step
    available methodPredicates
  let method ←
    (ExecutableImplMethods.checkMethodWithEvidenceAndArity program evidence
      methodEvidence 2 "coerce").mapError fun error =>
        .executableImplMethod caller.key node.id error
  let elaborated ← elaborateMethod method
  let sourceType ←
    (SourceCoreElaboration.lowerType (.occurrence node.id.occurrence)
      step.source).mapError Error.sourceCore
  let targetType ←
    (SourceCoreElaboration.lowerType (.occurrence node.id.occurrence)
      step.target).mapError Error.sourceCore
  let expectedInputs := [sourceType]
  if elaborated.inputs.values != expectedInputs then
    throw (.runtimeCoercionInputTypesMismatch caller.key node.id
      step.requirement expectedInputs elaborated.inputs.values)
  if elaborated.returnType != targetType then
    throw (.runtimeCoercionResultTypeMismatch caller.key node.id
      step.requirement targetType elaborated.returnType)
  pure {
    sourceType
    targetType
    consumedRequirements := step.requirements
    build := fun value =>
      let temporaries := freshTemporaries temporaryOwner temporaryBase 1
      let body := aliasInputs elaborated.inputs temporaries elaborated.resolved
      pure (bindValues (temporaries.zip [value]) body)
  }

/-- Independently lower, type-check, and execute one closed resolved term
selected by evidence.  This is shared by staged coercions and the following
required-operation slices; it admits only the staged carrier and enforces an
empty final store. -/
private def executeClosedStagedValue (caller : SpecializedFunction)
    (node : ExpressionNode) (requirement : RequirementId)
    (expectedType : Core.Ty) (resolved : Resolved.Expr) :
    Except Error SourceStagedValue.Value := do
  let core ← match resolved.lower? [] with
    | some core => pure core
    | none => throw (.sourceCore {
        site := .occurrence node.id.occurrence
        reason := .resolvedLoweringFailed
      })
  let inferred ← match Core.infer? [] core with
    | some inferred => pure inferred
    | none => throw (.sourceCore {
        site := .occurrence node.id.occurrence
        reason := .coreInferenceFailed
      })
  if inferred != expectedType then
    throw (.sourceCore {
      site := .occurrence node.id.occurrence
      reason := .returnTypeMismatch expectedType inferred
    })
  match Core.runStateful (stagedResolvedExecutionFuel resolved)
      (Core.State.initial core) with
  | .outOfFuel _ =>
      throw (.stagedEvidenceExecutionOutOfFuel caller.key node.id requirement)
  | .fault fault _ =>
      throw (.stagedEvidenceExecutionFault caller.key node.id requirement fault)
  | .done result store =>
      unless store.isEmpty do
        throw (.stagedEvidenceStoreChanged caller.key node.id requirement store)
      match SourceStagedValue.ofCore? result with
      | some value => pure value
      | none => throw (.stagedEvidenceResultOutsideCarrier caller.key node.id
          requirement result)

/-- Adapt the ordinary checked unary implementation plan to the staged-value
domain.  Evidence selection, method checking, detached linking, and method
requirement accounting remain exactly the runtime plan's responsibility; only
closed value execution is added here. -/
private def stagedValueRequiredUnaryPlan (program : CheckedProgram)
    (temporaryOwner : Resolved.DeclarationId) (temporaryBase : Nat)
    (elaborateMethod : ExecutableMethodElaborator)
    (caller : SpecializedFunction) (available : List PredicateEvidence)
    (node : ExpressionNode) (operator : Syntax.UnaryOp) :
    Except Error (SourceCoreElaboration.StagedValueRequiredUnaryPlan Error) := do
  let runtimePlan ← requiredUnaryPlan program temporaryOwner temporaryBase
    elaborateMethod caller available node operator
  let requirement ← match node.requirements with
    | requirement :: _ => pure requirement
    | [] => throw (.unaryRequirementCountMismatch caller.key node.id 1 0)
  let resultType ←
    (SourceCoreElaboration.lowerType (.occurrence node.id.occurrence)
      node.type).mapError Error.sourceCore
  pure {
    operandType := runtimePlan.operandType
    resultType
    consumedRequirements := runtimePlan.consumedRequirements
    invoke := fun value => do
      let actualInput := SourceStagedValue.coreType value
      if actualInput != runtimePlan.operandType then
        throw (.stagedUnaryInputTypeMismatch caller.key node.id requirement
          runtimePlan.operandType actualInput)
      let resolved ← runtimePlan.build (SourceStagedValue.toResolved value)
      executeClosedStagedValue caller node requirement resultType resolved
  }

/-- Adapt the ordinary checked binary implementation plan to staged execution.
Operands remain left-to-right in Source Core; the runtime builder only receives
the two already evaluated closed values. -/
private def stagedValueRequiredBinaryPlan (program : CheckedProgram)
    (temporaryOwner : Resolved.DeclarationId) (temporaryBase : Nat)
    (elaborateMethod : ExecutableMethodElaborator)
    (caller : SpecializedFunction) (available : List PredicateEvidence)
    (node : ExpressionNode) (operator : Syntax.BinaryOp) :
    Except Error (SourceCoreElaboration.StagedValueRequiredBinaryPlan Error) := do
  let runtimePlan ← requiredBinaryPlan program temporaryOwner temporaryBase
    elaborateMethod caller available node operator
  let requirement ← match node.requirements with
    | requirement :: _ => pure requirement
    | [] => throw (.binaryRequirementCountMismatch caller.key node.id 1 0)
  let resultType ←
    (SourceCoreElaboration.lowerType (.occurrence node.id.occurrence)
      node.type).mapError Error.sourceCore
  pure {
    leftType := runtimePlan.leftType
    rightType := runtimePlan.rightType
    resultType
    consumedRequirements := runtimePlan.consumedRequirements
    invoke := fun left right => do
      let actualLeft := SourceStagedValue.coreType left
      if actualLeft != runtimePlan.leftType then
        throw (.stagedBinaryLeftInputTypeMismatch caller.key node.id requirement
          runtimePlan.leftType actualLeft)
      let actualRight := SourceStagedValue.coreType right
      if actualRight != runtimePlan.rightType then
        throw (.stagedBinaryRightInputTypeMismatch caller.key node.id requirement
          runtimePlan.rightType actualRight)
      let resolved ← runtimePlan.build
        (SourceStagedValue.toResolved left) (SourceStagedValue.toResolved right)
      executeClosedStagedValue caller node requirement resultType resolved
  }

/-- Reuse the ordinary checked coercion plan for staged values, then execute
the resulting closed local Core term.  Only the bounded staged carrier may
cross back out, and even an otherwise successful method is rejected if it
changes the Core store. -/
private def stagedValueCoercionPlan (program : CheckedProgram)
    (temporaryOwner : Resolved.DeclarationId) (temporaryBase : Nat)
    (elaborateMethod : ExecutableMethodElaborator)
    (caller : SpecializedFunction) (available : List PredicateEvidence)
    (node : ExpressionNode) (step : CoercionStep) :
    Except Error (SourceCoreElaboration.StagedValueCoercionPlan Error) := do
  let runtimePlan ← coercionPlan program temporaryOwner temporaryBase
    elaborateMethod caller available node step
  pure {
    sourceType := runtimePlan.sourceType
    targetType := runtimePlan.targetType
    consumedRequirements := runtimePlan.consumedRequirements
    invoke := fun value => do
      let actualInput := SourceStagedValue.coreType value
      if actualInput != runtimePlan.sourceType then
        throw (.stagedCoercionInputTypeMismatch caller.key node.id
          step.requirement runtimePlan.sourceType actualInput)
      let resolved ← runtimePlan.build (SourceStagedValue.toResolved value)
      executeClosedStagedValue caller node step.requirement
        runtimePlan.targetType resolved
  }

private def specializedExecutableMethod
    (method : ExecutableImplMethods.CheckedMethod) : SpecializedFunction :=
  method.specialized

/-- Resolve only those static method assumptions for which the whole-program
catalog has coherent closed evidence.  An unused unresolved trait-header
assumption remains harmless; attempting to consume it still fails through the
ordinary missing-assumption evidence gate.  Structurally identical witnesses
shared by trait-header and implementation predicates collapse to one candidate;
different witnesses for the same goal remain observably ambiguous. -/
private def resolvedMethodTraitEvidence (program : CheckedProgram) :
    List ProgramPredicate → List PredicateEvidence
  | [] => []
  | predicate :: rest =>
      let tail := resolvedMethodTraitEvidence program rest
      match (TypedTraitResolution.resolve program.signatures.resolutionRules 32
          predicate).outcome with
      | .success evidence@(.byImpl goal _ _) =>
          if goal = predicate then .implementation evidence :: tail else tail
      | .success (.byAssumption _)
      | .noSolution
      | .inconclusive _ => tail

private def deduplicateExactEvidence
    (evidence : List PredicateEvidence) : List PredicateEvidence :=
  evidence.foldl (fun unique candidate =>
    if unique.any fun existing => existing == candidate then
      unique
    else
      unique ++ [candidate]) []

private def availableMethodAssumptionEvidence (program : CheckedProgram)
    (method : ExecutableImplMethods.CheckedMethod) : List PredicateEvidence :=
  deduplicateExactEvidence (
    resolvedMethodTraitEvidence program method.traitPredicates ++
      method.implementationPremises.map PredicateEvidence.implementation ++
      method.methodPremises.map PredicateEvidence.implementation)

private def validateDetachedCallMetadata (program : CheckedProgram)
    (caller : SpecializedFunction) (node : ExpressionNode)
    (callee : ExpressionId) (instantiation : DeclarationInstantiation) :
    Except Error SpecializedFunction := do
  let (reference, calleeType) ←
    match caller.function.typedBody.lookupExpression? callee with
    | none => throw (.malformedCall (.missingCalleeNode node.id callee))
    | some { type, form := .reference _ (.declaration reference), .. } =>
        pure (reference, type)
    | some _ => throw (.malformedCall
        (.calleeNotDeclarationReference node.id callee))
  if instantiation.declaration != reference.declaration then
    throw (.malformedCall (.calleeInstantiationDeclarationMismatch node.id
      instantiation.declaration reference.declaration))
  if instantiation != reference then
    throw (.malformedCall (.calleeInstantiationMetadataMismatch node.id
      instantiation reference))
  if calleeType != instantiation.type then
    throw (.malformedCall (.calleeNodeTypeMismatch node.id calleeType
      instantiation.type))
  let specialized ←
    (SourceSpecializationWorklist.resolveRequest program {
      declaration := instantiation.declaration
      parameterSubstitution := instantiation.parameterSubstitution
    }).mapError Error.malformedCall
  if specialized.function.type != instantiation.type then
    throw (.malformedCall (.specializedCalleeTypeMismatch node.id
      instantiation.type specialized.function.type))
  if specialized.assumptions != instantiation.predicates then
    throw (.malformedCall (.specializedCalleeAssumptionsMismatch node.id
      instantiation.predicates specialized.assumptions))
  validateCallComptimeMetadata node instantiation specialized
  pure specialized

/-- Link a checked function reached from an implementation method without
requiring it to have appeared in the top-level specialization plan.  Direct
call metadata is reconstructed from the program catalog, and recursive method
or function expansion consumes the same finite fuel. -/
private def buildDetachedDraftFuel (program : CheckedProgram)
    (temporaryOwner : Resolved.DeclarationId) (temporaryBase : Nat)
    (visiting : List SpecializationKey)
    (assumptionEvidence : List PredicateEvidence)
    (allowComptimeContract validateIncoming : Bool) (fuel : Nat)
    (specialized : SpecializedFunction) :
    Except Error SourceCoreElaboration.BodyDraft :=
  let parameterComptime :=
    specialized.function.typedBody.inputs.map (·.comptime)
  if !allowComptimeContract &&
      ((parameterComptime.any fun marked => marked) ||
        specialized.function.returnComptime) then
    .error (.detachedComptimeUnsupported specialized.key parameterComptime
      specialized.function.returnComptime)
  else if visiting.contains specialized.key then
    .error (.recursiveCallCycle specialized.key)
  else
    match fuel with
    | 0 => .error (.linkDepthLimit specialized.key)
    | remaining + 1 => do
        if validateIncoming then
          validateAssumptionEvidence specialized.key specialized.assumptions
            assumptionEvidence
        else
          pure ()
        let elaborateMethodAt : ExpressionId → ExecutableMethodElaborator :=
          fun occurrence method => do
            let methodSpecialized := specializedExecutableMethod method
            let methodEvidence := availableMethodAssumptionEvidence program
              method
            let result : Except Error
                SourceCoreElaboration.ElaboratedFunction := do
              let draft ← buildDetachedDraftFuel program temporaryOwner
                temporaryBase (specialized.key :: visiting) methodEvidence false
                false remaining methodSpecialized
              draft.finalizeWith Error.sourceCore
            match result with
            | .ok elaborated => pure elaborated
            | .error (.sourceCore error) =>
                throw (.implMethodSourceCore specialized.key occurrence
                  method.id error)
            | .error error => throw error
        SourceCoreElaboration.lowerFunctionBodyWithRuntimePolicies
          Error.sourceCore
          (fun _ node callee arguments resolution => do
            let instantiation ← match resolution with
              | .indirect _ => throw (.indirectCall node.id)
              | .declaration instantiation => pure instantiation
              | .builtinFunction _ =>
                  throw (.sourceCore {
                    site := .occurrence node.id.occurrence
                    reason := .stagedIntegerExpressionNotClosed
                  })
            let calleeEvidence ← exactCallRequirementEvidence specialized node
              assumptionEvidence instantiation
            let resolvedCallee ← validateDetachedCallMetadata program specialized
              node callee instantiation
            validateRuntimeCallBoundary specialized node arguments
              resolvedCallee
            let calleeDraft ← buildDetachedDraftFuel program temporaryOwner
              temporaryBase (specialized.key :: visiting) calleeEvidence false
              true remaining resolvedCallee
            let loweredCallee ← calleeDraft.finalizeWith Error.sourceCore
            if loweredCallee.inputs.length != arguments.length then
              throw (.argumentArityMismatch node.id loweredCallee.inputs.length
                arguments.length)
            let callResult ← (SourceCoreElaboration.lowerType
              (.occurrence node.id.occurrence) node.type).mapError
                Error.sourceCore
            if callResult != loweredCallee.returnType then
              throw (.callResultTypeMismatch node.id loweredCallee.returnType
                callResult)
            pure {
              argumentTypes := loweredCallee.inputs.values
              consumedRequirements := node.requirements
              build := fun loweredArguments => do
                if loweredArguments.length != loweredCallee.inputs.length then
                  throw (.argumentArityMismatch node.id
                    loweredCallee.inputs.length loweredArguments.length)
                let temporaries := freshTemporaries temporaryOwner
                  temporaryBase loweredArguments.length
                let body := aliasInputs loweredCallee.inputs temporaries
                  loweredCallee.resolved
                pure (bindValues (temporaries.zip loweredArguments) body)
            })
          (fun _ node operator _ =>
            requiredUnaryPlan program temporaryOwner temporaryBase
              (elaborateMethodAt node.id) specialized assumptionEvidence node
              operator)
          (fun _ node _ operator _ =>
            requiredBinaryPlan program temporaryOwner temporaryBase
              (elaborateMethodAt node.id) specialized assumptionEvidence node
              operator)
          (fun _ node trait method arguments =>
            requiredMethodCallPlan program temporaryOwner temporaryBase
              (elaborateMethodAt node.id) specialized assumptionEvidence node
              trait method arguments)
          (fun _ node step =>
            coercionPlan program temporaryOwner temporaryBase
              (elaborateMethodAt node.id) specialized assumptionEvidence node
              step)
          specialized.function
termination_by fuel

private def elaborateDetachedMethodWithContract
    (allowComptimeContract : Bool) (program : CheckedProgram)
    (temporaryOwner : Resolved.DeclarationId) (temporaryBase : Nat)
    (caller : SpecializedFunction) (visiting : List SpecializationKey)
    (fuel : Nat) (occurrence : ExpressionId)
    (method : ExecutableImplMethods.CheckedMethod) :
    Except Error SourceCoreElaboration.ElaboratedFunction :=
  let specialized := specializedExecutableMethod method
  let available := availableMethodAssumptionEvidence program method
  let result : Except Error SourceCoreElaboration.ElaboratedFunction := do
    let draft ← buildDetachedDraftFuel program temporaryOwner temporaryBase
      (caller.key :: visiting) available allowComptimeContract false fuel
      specialized
    draft.finalizeWith Error.sourceCore
  match result with
  | .ok elaborated => pure elaborated
  | .error (.sourceCore error) =>
      .error (.implMethodSourceCore caller.key occurrence method.id error)
  | .error error => .error error

/-- Ordinary runtime evidence never treats a method's `comptime` contract as
erasable. -/
private def elaborateDetachedMethod :=
  elaborateDetachedMethodWithContract false

/-- Staged evidence may erase the selected method root's `comptime` contract
because its operands are already closed staged values and its result is checked
again at the staged carrier boundary.  Nested detached methods and function
calls retain the ordinary rejection boundary. -/
private def elaborateDetachedStagedMethod :=
  elaborateDetachedMethodWithContract true

private structure StagedIntegerInvocation where
  key : SpecializationKey
  evidence : List PredicateEvidence
  arguments : List Int
  deriving BEq

private structure StagedValueInvocation where
  key : SpecializationKey
  evidence : List PredicateEvidence
  arguments : List SourceStagedValue.Value
  deriving BEq

mutual

private def buildDraftFuel (program : CheckedProgram) (plan : Plan)
    (temporaryOwner : Resolved.DeclarationId) (temporaryBase : Nat)
    (visiting : List SpecializationKey)
    (assumptionEvidence : List PredicateEvidence)
    (knownInputs : SourceCoreElaboration.KnownStagedValueInputs)
    (stagedFuel fuel : Nat)
    (key : SpecializationKey) :
    Except Error SourceCoreElaboration.BodyDraft :=
  if visiting.contains key then
    .error (.recursiveCallCycle key)
  else
    match fuel with
    | 0 => .error (.linkDepthLimit key)
    | remaining + 1 => do
        let specialized ← exactSpecialization plan key
        validateAssumptionEvidence specialized.key specialized.assumptions
          assumptionEvidence
        SourceCoreElaboration.lowerSpecializedFunctionBodyWithKnownStagedInputsAndRuntimePolicies
          Error.sourceCore
          (fun stagedValueArgument _ node _ arguments resolution => do
            let instantiation ← match resolution with
              | .indirect _ => throw (.indirectCall node.id)
              | .declaration instantiation => pure instantiation
              | .builtinFunction _ =>
                  throw (.sourceCore {
                    site := .occurrence node.id.occurrence
                    reason := .stagedIntegerExpressionNotClosed
                  })
            let calleeEvidence ← exactCallRequirementEvidence specialized node
              assumptionEvidence instantiation
            let edge ← exactCallEdge plan key node.id
            let resolvedCallee ←
              (SourceSpecializationWorklist.resolveRequest program {
                declaration := instantiation.declaration
                parameterSubstitution := instantiation.parameterSubstitution
              }).mapError (fun error => Error.malformedCall error)
            validateCallComptimeMetadata node instantiation resolvedCallee
            validateRuntimeCallBoundary specialized node arguments
              resolvedCallee
            if edge.callee != resolvedCallee.key then
              throw (.callEdgeCalleeMismatch key node.id edge.callee
                resolvedCallee.key)
            let calleeKnownInputs ← knownStagedInputsAt stagedValueArgument
              node resolvedCallee.function.typedBody.inputs arguments
            let calleeDraft ← buildDraftFuel program plan temporaryOwner
              temporaryBase (key :: visiting) calleeEvidence
              calleeKnownInputs stagedFuel remaining edge.callee
            let callee ← calleeDraft.finalizeWith Error.sourceCore
            if callee.inputs.length != arguments.length then
              throw (.argumentArityMismatch node.id callee.inputs.length
                arguments.length)
            let callResult ← (SourceCoreElaboration.lowerType
              (.occurrence node.id.occurrence) node.type).mapError
                Error.sourceCore
            if callResult != callee.returnType then
              throw (.callResultTypeMismatch node.id callee.returnType
                callResult)
            pure {
              argumentTypes := callee.inputs.values
              consumedRequirements := node.requirements
              build := fun loweredArguments => do
                if loweredArguments.length != callee.inputs.length then
                  throw (.argumentArityMismatch node.id callee.inputs.length
                    loweredArguments.length)
                let temporaries := freshTemporaries temporaryOwner
                  temporaryBase loweredArguments.length
                let body := aliasInputs callee.inputs temporaries
                  callee.resolved
                pure (bindValues (temporaries.zip loweredArguments) body)
            })
          (fun node callee _ instantiation =>
            stagedIntegerCallPlan program plan specialized assumptionEvidence
              (fun calleeKey calleeEvidence arguments =>
                evaluateStagedIntegerFunctionFuel program plan
                  (key :: visiting) [] calleeEvidence stagedFuel calleeKey
                  arguments)
              node callee instantiation)
          {
            analysis := specialized.stageAnalysis
            onStagedValueCall := fun node callee _ instantiation =>
              stagedValueCallPlan program plan specialized assumptionEvidence
                (fun calleeKey calleeEvidence arguments =>
                  evaluateStagedValueFunctionFuel program plan temporaryOwner
                    temporaryBase (key :: visiting) [] calleeEvidence
                    stagedFuel calleeKey arguments)
                node callee instantiation
            onStagedValueCoercion := fun node step =>
              stagedValueCoercionPlan program temporaryOwner temporaryBase
                (elaborateDetachedStagedMethod program temporaryOwner
                  temporaryBase specialized visiting remaining node.id)
                specialized assumptionEvidence node step
            onStagedValueRequiredUnary := fun node operator _ =>
              stagedValueRequiredUnaryPlan program temporaryOwner temporaryBase
                (elaborateDetachedStagedMethod program temporaryOwner
                  temporaryBase specialized visiting remaining node.id)
                specialized assumptionEvidence node operator
            onStagedValueRequiredBinary := fun node _ operator _ =>
              stagedValueRequiredBinaryPlan program temporaryOwner temporaryBase
                (elaborateDetachedStagedMethod program temporaryOwner
                  temporaryBase specialized visiting remaining node.id)
                specialized assumptionEvidence node operator
          }
          (fun _ node operator _ =>
            requiredUnaryPlan program temporaryOwner temporaryBase
              (elaborateDetachedMethod program temporaryOwner temporaryBase
                specialized visiting remaining node.id)
              specialized assumptionEvidence node operator)
          (fun _ node _ operator _ =>
            requiredBinaryPlan program temporaryOwner temporaryBase
              (elaborateDetachedMethod program temporaryOwner temporaryBase
                specialized visiting remaining node.id)
              specialized assumptionEvidence node operator)
          (fun _ node trait method arguments =>
            requiredMethodCallPlan program temporaryOwner temporaryBase
              (elaborateDetachedMethod program temporaryOwner temporaryBase
                specialized visiting remaining node.id)
              specialized assumptionEvidence node trait method arguments)
          (fun _ node step =>
            coercionPlan program temporaryOwner temporaryBase
              (elaborateDetachedMethod program temporaryOwner temporaryBase
                specialized visiting remaining node.id)
              specialized assumptionEvidence node step)
          knownInputs specialized
termination_by fuel

private def evaluateStagedIntegerFunctionFuel (program : CheckedProgram)
    (plan : Plan) (visiting : List SpecializationKey)
    (active : List StagedIntegerInvocation)
    (assumptionEvidence : List PredicateEvidence) (fuel : Nat)
    (key : SpecializationKey) (arguments : List Int) : Except Error Int :=
  let invocation : StagedIntegerInvocation := {
    key, evidence := assumptionEvidence, arguments
  }
  if active.contains invocation then
    .error (.stagedInvocationCycle key)
  else
    match fuel with
    | 0 => .error (.stagedFuelExhausted key)
    | remaining + 1 => do
        let specialized ← exactSpecialization plan key
        validateAssumptionEvidence specialized.key specialized.assumptions
          assumptionEvidence
        SourceCoreElaboration.evaluateStagedIntegerFunctionWith
          Error.sourceCore
          (fun node callee _ instantiation =>
            stagedIntegerCallPlan program plan specialized assumptionEvidence
              (fun calleeKey calleeEvidence values =>
                evaluateStagedIntegerFunctionFuel program plan
                  (key :: visiting) (invocation :: active) calleeEvidence
                  remaining calleeKey values)
              node callee instantiation)
          specialized.function arguments
termination_by fuel

private def evaluateStagedValueFunctionFuel (program : CheckedProgram)
    (plan : Plan) (temporaryOwner : Resolved.DeclarationId)
    (temporaryBase : Nat) (visiting : List SpecializationKey)
    (active : List StagedValueInvocation)
    (assumptionEvidence : List PredicateEvidence) (fuel : Nat)
    (key : SpecializationKey) (arguments : List SourceStagedValue.Value) :
    Except Error SourceStagedValue.Value :=
  let invocation : StagedValueInvocation := {
    key, evidence := assumptionEvidence, arguments
  }
  if active.contains invocation then
    .error (.stagedInvocationCycle key)
  else
    match fuel with
    | 0 => .error (.stagedFuelExhausted key)
    | remaining + 1 => do
        let specialized ← exactSpecialization plan key
        validateAssumptionEvidence specialized.key specialized.assumptions
          assumptionEvidence
        SourceCoreElaboration.evaluateStagedValueFunctionWithPolicies
          Error.sourceCore
          (fun node callee _ instantiation =>
            stagedValueCallPlan program plan specialized assumptionEvidence
              (fun calleeKey calleeEvidence values =>
                evaluateStagedValueFunctionFuel program plan temporaryOwner
                  temporaryBase (key :: visiting) (invocation :: active)
                  calleeEvidence remaining calleeKey values)
              node callee instantiation)
          (fun node step =>
            stagedValueCoercionPlan program temporaryOwner temporaryBase
              (elaborateDetachedStagedMethod program temporaryOwner
                temporaryBase specialized visiting remaining node.id)
              specialized assumptionEvidence node step)
          (fun node operator _ =>
            stagedValueRequiredUnaryPlan program temporaryOwner temporaryBase
              (elaborateDetachedStagedMethod program temporaryOwner
                temporaryBase specialized visiting remaining node.id)
              specialized assumptionEvidence node operator)
          (fun node _ operator _ =>
            stagedValueRequiredBinaryPlan program temporaryOwner temporaryBase
              (elaborateDetachedStagedMethod program temporaryOwner
                temporaryBase specialized visiting remaining node.id)
              specialized assumptionEvidence node operator)
          specialized arguments
termination_by fuel

end

private def firstComptimeInput : Nat → List TypedBinder →
    Option (Nat × Resolved.LocalId)
  | _, [] => none
  | index, input :: inputs =>
      if input.comptime then some (index, input.id)
      else firstComptimeInput (index + 1) inputs

private def linkSeedUnchecked (program : CheckedProgram) (plan : Plan)
    (temporaryBase stagedFuel : Nat) (key : SpecializationKey) :
    Except Error LinkedEntry := do
  let specialized ← exactSpecialization plan key
  unless specialized.assumptions.isEmpty do
    throw (.unresolvedAssumptions key specialized.assumptions)
  match firstComptimeInput 0 specialized.function.typedBody.inputs with
  | some (index, binder) =>
      throw (.runtimeRootComptimeParameter key index binder)
  | none => pure ()
  if specialized.function.returnComptime then
    throw (.runtimeRootComptimeResult key)
  let expansionFuel := plan.specializations.length +
    program.functions.length +
    program.signatures.implementations.length + 1
  let knownInputs := specialized.function.typedBody.inputs.map fun _ => none
  let draft ← buildDraftFuel program plan key.declaration temporaryBase
    [] [] knownInputs stagedFuel expansionFuel key
  let elaborated ← draft.finalizeWith Error.sourceCore
  pure { key, elaborated }

private def linkSeed (program : CheckedProgram) (plan : Plan)
    (temporaryBase stagedFuel : Nat) (key : SpecializationKey) :
    Except Error LinkedEntry := do
  let entry ← linkSeedUnchecked program plan temporaryBase stagedFuel key
  let specialized ← exactSpecialization plan key
  let expected ← (SourceCoreElaboration.lowerType
    (.declaration specialized.function.declaration)
    specialized.function.inferredBodyType).mapError Error.sourceCore
  if entry.elaborated.returnType ≠ expected then
    throw (.sourceCore {
      site := .declaration specialized.function.declaration
      reason := .returnTypeMismatch expected entry.elaborated.returnType
    })
  pure entry

/-- A successful direct-Core seed carries exactly the Core lowering of its
source specialization's inferred result type.  This check remains at the
linker boundary even when a policy elaborator changes its implementation. -/
theorem linkSeed_resultType (program : CheckedProgram) (plan : Plan)
    (temporaryBase stagedFuel : Nat) (key : SpecializationKey)
    (entry : LinkedEntry)
    (accepted : linkSeed program plan temporaryBase stagedFuel key =
      .ok entry) :
    ∃ specialized : SpecializedFunction, ∃ expected : Core.Ty,
      SourceCoreElaboration.lowerType
        (.declaration specialized.function.declaration)
        specialized.function.inferredBodyType = .ok expected ∧
      entry.elaborated.returnType = expected ∧
      specialized.key = key := by
  unfold linkSeed at accepted
  cases unchecked : linkSeedUnchecked program plan temporaryBase stagedFuel key with
  | error error => simp [unchecked, bind, Except.bind] at accepted
  | ok candidate =>
      simp only [unchecked, bind, Except.bind] at accepted
      cases found : exactSpecialization plan key with
      | error error => simp [found] at accepted
      | ok specialized =>
          simp only [found] at accepted
          cases lowered : SourceCoreElaboration.lowerType
              (.declaration specialized.function.declaration)
              specialized.function.inferredBodyType with
          | error error => simp [lowered, Except.mapError] at accepted
          | ok expected =>
              simp only [lowered, Except.mapError] at accepted
              split at accepted
              · simp at accepted
              · simp only [pure, Pure.pure, Except.pure] at accepted
                injection accepted with same
                subst entry
                refine ⟨specialized, expected, lowered, ?_, ?_⟩
                · exact Classical.byContradiction
                    ‹¬candidate.elaborated.returnType ≠ expected›
                · unfold exactSpecialization at found
                  cases lookup : lookupSpecialization? plan key with
                  | none => simp [lookup] at found
                  | some actual =>
                      simp [lookup] at found
                      subst actual
                      unfold lookupSpecialization? at lookup
                      have accepted := List.find?_some lookup
                      exact of_decide_eq_true accepted

private def linkSeeds (program : CheckedProgram) (plan : Plan)
    (temporaryBase stagedFuel : Nat) : List SpecializationKey →
      Except Error (List LinkedEntry)
  | [] => pure []
  | key :: rest => do
      let entry ← linkSeed program plan temporaryBase stagedFuel key
      pure (entry ::
        (← linkSeeds program plan temporaryBase stagedFuel rest))

theorem linkSeeds_singleton_resultType (program : CheckedProgram)
    (plan : Plan) (temporaryBase stagedFuel : Nat)
    (key : SpecializationKey) (entry : LinkedEntry)
    (accepted : linkSeeds program plan temporaryBase stagedFuel [key] =
      .ok [entry]) :
    ∃ specialized : SpecializedFunction, ∃ expected : Core.Ty,
      SourceCoreElaboration.lowerType
        (.declaration specialized.function.declaration)
        specialized.function.inferredBodyType = .ok expected ∧
      entry.elaborated.returnType = expected ∧
      specialized.key = key := by
  simp only [linkSeeds] at accepted
  cases linked : linkSeed program plan temporaryBase stagedFuel key with
  | error error => simp [linked, bind, Except.bind] at accepted
  | ok candidate =>
      simp only [linked, bind, Except.bind, pure, Pure.pure, Except.pure]
        at accepted
      cases accepted
      exact linkSeed_resultType program plan temporaryBase stagedFuel key
        entry linked

/-- Link every seed with an explicit staged-call depth budget.  Runtime draft
expansion retains its independent catalog-derived bound. -/
def linkWithStagingFuel (program : CheckedProgram)
    (outcome : SourceSpecializationWorklist.Outcome) (stagedFuel : Nat) :
    Except Error LinkedProgram := do
  let plan ← match outcome with
    | .complete plan => pure plan
    | .budgetExhausted _ next pending =>
        throw (.budgetExhausted next pending.length)
  validatePlan program plan
  pure {
    entries := ← linkSeeds program plan (freshBase plan) stagedFuel
      plan.seedKeys
  }

/-- The public one-root direct-Core linker certifies that its result type is
the lowering of the checked specialization's inferred source result type. -/
theorem linkWithStagingFuel_singleton_resultType
    (program : CheckedProgram) (plan : Plan) (stagedFuel : Nat)
    (key : SpecializationKey) (entry : LinkedEntry)
    (seed : plan.seedKeys = [key])
    (linked : linkWithStagingFuel program (.complete plan) stagedFuel =
      .ok { entries := [entry] }) :
    ∃ specialized : SpecializedFunction, ∃ expected : Core.Ty,
      SourceCoreElaboration.lowerType
        (.declaration specialized.function.declaration)
        specialized.function.inferredBodyType = .ok expected ∧
      entry.elaborated.returnType = expected ∧
      specialized.key = key := by
  unfold linkWithStagingFuel at linked
  simp only [pure, Pure.pure, Except.pure, bind, Except.bind] at linked
  cases valid : validatePlan program plan with
  | error error => simp [valid] at linked
  | ok checked =>
      simp only [valid, seed] at linked
      cases seeds : linkSeeds program plan (freshBase plan) stagedFuel [key] with
      | error error => simp [seeds] at linked
      | ok entries =>
          simp only [seeds] at linked
          injection linked with equalEntries
          injection equalEntries with entriesEq
          subst entries
          exact linkSeeds_singleton_resultType program plan (freshBase plan)
            stagedFuel key entry seeds

/-- Compatibility linker with the default public staged-evaluation budget. -/
def link (program : CheckedProgram)
    (outcome : SourceSpecializationWorklist.Outcome) :
    Except Error LinkedProgram :=
  linkWithStagingFuel program outcome 1024

end Solcore.Frontend.SourceCoreDirectLinking

/-!
## Consolidated module: `Solcore.Frontend.SourceCoreDirectLinkingProperties`
-/

/-! Small checked laws for the specialized direct-call linking boundary. -/

set_option autoImplicit false

namespace Solcore.Frontend.SourceCoreDirectLinking

@[simp] theorem LinkedProgram.findEntry?_empty (key : SpecializationKey) :
    ({ entries := [] : LinkedProgram }).findEntry? key = none := by
  rfl

theorem LinkedEntry.run?_of_matching_types (entry : LinkedEntry)
    (inputs : List Core.Value) (fuel : Nat) (store : Core.Store)
    (typesEqual : inputs.map Core.Value.type = entry.elaborated.inputs.values) :
    entry.run? inputs fuel store = some (Core.runStateful fuel
      (Core.State.initial entry.elaborated.core inputs store)) := by
  simp [LinkedEntry.run?, typesEqual]

theorem LinkedEntry.run?_of_mismatched_types (entry : LinkedEntry)
    (inputs : List Core.Value) (fuel : Nat) (store : Core.Store)
    (mismatch : inputs.map Core.Value.type ≠
      entry.elaborated.inputs.values) :
    entry.run? inputs fuel store = none := by
  simp [LinkedEntry.run?, mismatch]

/-- A successful direct-Core entry preserves both its independently checked
result type and a well-typed store.  The runtime environment premise is
deliberately deep: the public tag check alone cannot justify closure or cell
contents supplied by a caller. -/
theorem LinkedEntry.run?_done_preserves_type
    (entry : LinkedEntry) (inputs : List Core.Value) (fuel : Nat)
    (store : Core.Store) {world : Core.StoreTyping}
    (environmentTyped : Core.RuntimeEnvironmentHasTypes world inputs
      entry.elaborated.inputs.values)
    (storeTyped : Core.StoreHasTypes world store)
    {value : Core.Value} {finalStore : Core.Store}
    (ran : entry.run? inputs fuel store = some (.done value finalStore)) :
    ∃ finalWorld,
      Core.RuntimeStoreHasTypes finalWorld finalStore ∧
      Core.RuntimeValueHasType finalWorld value
        entry.elaborated.returnType := by
  have typesEqual : inputs.map Core.Value.type =
      entry.elaborated.inputs.values :=
    environmentTyped.type_tags
  have coreRan : Core.runStateful fuel
      (Core.State.initial entry.elaborated.core inputs store) =
        .done value finalStore := by
    unfold LinkedEntry.run? at ran
    simp only [typesEqual, ↓reduceIte] at ran
    simpa using ran
  obtain ⟨finalWorld, _, finalTyped, valueTyped⟩ :=
    Core.evaluation_preserves_type (Core.runStateful_evaluation_sound coreRan)
      (Core.infer_sound entry.elaborated.coreTypeChecked) environmentTyped storeTyped.toRuntime
  exact ⟨finalWorld, finalTyped, valueTyped⟩

/-- Deeply typed caller values and store also exclude every Core machine fault
on the direct backend, at every finite fuel budget. -/
theorem LinkedEntry.run?_never_faults
    (entry : LinkedEntry) (inputs : List Core.Value) (fuel : Nat)
    (store : Core.Store) {world : Core.StoreTyping}
    (environmentTyped : Core.RuntimeEnvironmentHasTypes world inputs
      entry.elaborated.inputs.values)
    (storeTyped : Core.StoreHasTypes world store)
    (error : Core.MachineFault) (faultState : Core.State) :
    entry.run? inputs fuel store ≠ some (.fault error faultState) := by
  have typesEqual : inputs.map Core.Value.type =
      entry.elaborated.inputs.values :=
    environmentTyped.type_tags
  have initialTyped : Core.StateHasType
      (Core.State.initial entry.elaborated.core inputs store)
      entry.elaborated.returnType :=
    .eval storeTyped.toRuntime environmentTyped
      (Core.infer_sound entry.elaborated.coreTypeChecked) .nil
  intro faulted
  have coreFaulted : Core.runStateful fuel
      (Core.State.initial entry.elaborated.core inputs store) =
        .fault error faultState := by
    unfold LinkedEntry.run? at faulted
    simp only [typesEqual, ↓reduceIte] at faulted
    simpa using faulted
  exact Core.well_typed_runStateful_never_faults initialTyped coreFaulted

@[simp] theorem link_budgetExhausted (program : CheckedProgram) (plan : Plan)
    (next : SpecializationKey)
    (pending : List SourceSpecializationWorklist.Request) :
    link program (.budgetExhausted plan next pending) =
      .error (.budgetExhausted next pending.length) := by
  rfl

@[simp] theorem linkWithStagingFuel_budgetExhausted
    (program : CheckedProgram) (plan : Plan) (next : SpecializationKey)
    (pending : List SourceSpecializationWorklist.Request) (fuel : Nat) :
    linkWithStagingFuel program (.budgetExhausted plan next pending) fuel =
      .error (.budgetExhausted next pending.length) := by
  rfl

@[simp] theorem link_eq_linkWithStagingFuel_default
    (program : CheckedProgram)
    (outcome : SourceSpecializationWorklist.Outcome) :
    link program outcome = linkWithStagingFuel program outcome 1024 := by
  rfl

end Solcore.Frontend.SourceCoreDirectLinking
end

section
-- leanmerge: from Solcore.Frontend.SourceProgramExecution
/-!
The first public raw-source execution pipeline.

Entry selection is explicit.  A caller either supplies a stable declaration
identity or an exact module-local function name, together with ground generic
arguments in declaration order.  The workspace entry source is never searched
for a conventional function name.

The pipeline deliberately composes the existing checked boundaries: whole-
program checking, finite specialization discovery, evidence-aware direct-Core
linking, and the linked entry's runtime type guard.  Each failure retains the
stage that produced it.  Completion, fuel exhaustion, and runtime faults
remain ordinary runtime results rather than pipeline errors.
-/

set_option autoImplicit false

namespace Solcore.Frontend.SourceProgramExecution

open TypeSystem

/-- An explicit root selector.  Named roots are exact module-local catalog
lookups; overload resolution is not performed at this boundary. -/
inductive SeedTarget where
  | declaration (id : Resolved.DeclarationId)
  | named (moduleId : Workspace.ModuleId) (name : String)
  deriving Repr, DecidableEq

/-- One root specialization request.  `arguments` are ground generic type
arguments in the selected signature's declaration order, not runtime values. -/
structure Seed where
  target : SeedTarget
  arguments : List Ty := []
  deriving Repr, DecidableEq

namespace Seed

/-- Select a root by stable declaration identity. -/
def declaration (id : Resolved.DeclarationId)
    (arguments : List Ty := []) : Seed := {
  target := .declaration id
  arguments
}

/-- Select a root by an exact name in one explicit module. -/
def named (moduleId : Workspace.ModuleId) (name : String)
    (arguments : List Ty := []) : Seed := {
  target := .named moduleId name
  arguments
}

end Seed

/-- Independent finite bounds for checking, specialization, compile-time
evaluation, and runtime execution. -/
structure Limits where
  checkingFuel : Nat := 1024
  specializationBudget : Nat := 1024
  stagingFuel : Nat := 1024
  executionFuel : Nat := 1024
  deriving Repr, DecidableEq

/-- Exact failures while translating a public seed to the internal worklist
request representation. -/
inductive SeedError where
  | unknownDeclaration (declaration : Resolved.DeclarationId)
  | declarationNotFunction
      (declaration : Resolved.DeclarationId) (kind : ProgramDeclarationKind)
  | missingSignature (declaration : Resolved.DeclarationId)
  | duplicateSignatures
      (declaration : Resolved.DeclarationId) (count : Nat)
  | unknownModule (moduleId : Workspace.ModuleId)
  | unknownName (moduleId : Workspace.ModuleId) (name : String)
  | ambiguousName
      (moduleId : Workspace.ModuleId) (name : String)
      (candidates : List Resolved.DeclarationId)
  | typeArgumentArityMismatch
      (declaration : Resolved.DeclarationId) (expected actual : Nat)
  deriving Repr, DecidableEq

/-- Stage-preserving failures of the explicit source-program pipeline. -/
inductive Error where
  | checking (errors : List ProgramCheckError)
  | seed (error : SeedError)
  | worklist (error : SourceSpecializationWorklist.Error)
  | specializationBudgetExhausted
      (next : SourceSpecialization.SpecializationKey) (pendingCount : Nat)
  | linking (error : SourceCoreDirectLinking.Error)
  | linkedEntryCountMismatch (actual : Nat)
  | inputTypesMismatch (expected actual : List Core.Ty)
  deriving Repr

/-- One checked, specialized, and linked explicit root. -/
structure PreparedEntry where
  entry : SourceCoreDirectLinking.LinkedEntry
  deriving Repr

namespace PreparedEntry

/-- Canonical specialization identity of the prepared root. -/
def key (prepared : PreparedEntry) : SourceSpecialization.SpecializationKey :=
  prepared.entry.key

/-- Exact runtime input types retained by checked Core elaboration. -/
def inputTypes (prepared : PreparedEntry) : List Core.Ty :=
  prepared.entry.elaborated.inputs.values

/-- Execute only when the supplied runtime values have the checked input types. -/
def run? (prepared : PreparedEntry) (inputs : List Core.Value)
    (fuel : Nat) (store : Core.Store := []) :
    Option Core.StatefulRunResult :=
  prepared.entry.run? inputs fuel store

end PreparedEntry

private def moduleExists (program : CheckedProgram)
    (moduleId : Workspace.ModuleId) : Bool :=
  program.environment.modules.any fun module => decide (module.id = moduleId)

private def exactSignature (program : CheckedProgram)
    (declaration : Resolved.DeclarationId) :
    Except SeedError ProgramFunctionSignature :=
  let candidates := program.signatures.functions.filter fun signature =>
    decide (signature.id = declaration)
  match candidates with
  | [] => .error (.missingSignature declaration)
  | [signature] => .ok signature
  | signatures =>
      .error (.duplicateSignatures declaration signatures.length)

private def signatureForDeclaration (program : CheckedProgram)
    (declaration : Resolved.DeclarationId) :
    Except SeedError ProgramFunctionSignature := do
  let catalogEntry ← match program.environment.declaration? declaration with
    | none => throw (.unknownDeclaration declaration)
    | some catalogEntry => pure catalogEntry
  if catalogEntry.kind != .function then
    throw (.declarationNotFunction declaration catalogEntry.kind)
  exactSignature program declaration

private def signatureForName (program : CheckedProgram)
    (moduleId : Workspace.ModuleId) (name : String) :
    Except SeedError ProgramFunctionSignature := do
  unless moduleExists program moduleId do
    throw (.unknownModule moduleId)
  match program.signatures.localFunctionsNamed moduleId name with
  | [] => throw (.unknownName moduleId name)
  | [signature] => pure signature
  | signatures =>
      throw (.ambiguousName moduleId name (signatures.map (·.id)))

private def requestForSignature (signature : ProgramFunctionSignature)
    (arguments : List Ty) :
    Except SeedError SourceSpecializationWorklist.Request := do
  if signature.scheme.parameters.length != arguments.length then
    throw (.typeArgumentArityMismatch signature.id
      signature.scheme.parameters.length arguments.length)
  pure {
    declaration := signature.id
    parameterSubstitution := signature.scheme.parameters.zip arguments
  }

/-- Resolve an explicit public seed into the internal specialization request.
The selected function and generic arity are fixed before worklist discovery. -/
def resolveSeed (program : CheckedProgram) (seed : Seed) :
    Except SeedError SourceSpecializationWorklist.Request := do
  let signature ← match seed.target with
    | .declaration declaration =>
        signatureForDeclaration program declaration
    | .named moduleId name => signatureForName program moduleId name
  requestForSignature signature seed.arguments

/-- Check, specialize, and link one explicit source root. -/
def prepare (raw : Workspace.RawWorkspace) (seed : Seed)
    (limits : Limits := {}) : Except Error PreparedEntry := do
  let program ← (checkProgram raw limits.checkingFuel).mapError Error.checking
  let request ← (resolveSeed program seed).mapError Error.seed
  let outcome ← (SourceSpecializationWorklist.run program [request]
    limits.specializationBudget).mapError Error.worklist
  let plan ← match outcome with
    | .complete plan => pure plan
    | .budgetExhausted _ next pending =>
        throw (.specializationBudgetExhausted next pending.length)
  let complete : SourceSpecializationWorklist.Outcome := .complete plan
  let linked ← (SourceCoreDirectLinking.linkWithStagingFuel program
    complete limits.stagingFuel).mapError Error.linking
  match linked.entries with
  | [entry] => pure { entry }
  | entries => throw (.linkedEntryCountMismatch entries.length)

/-- Execute one explicit source root from a raw workspace.  Runtime input type
mismatches are explicit errors; all Core machine outcomes remain successful
pipeline results. -/
def run (raw : Workspace.RawWorkspace) (seed : Seed)
    (inputs : List Core.Value) (limits : Limits := {})
    (store : Core.Store := []) : Except Error Core.StatefulRunResult := do
  let prepared ← prepare raw seed limits
  match prepared.run? inputs limits.executionFuel store with
  | some result => pure result
  | none => throw (.inputTypesMismatch prepared.inputTypes
      (inputs.map Core.Value.type))

end Solcore.Frontend.SourceProgramExecution

/-!
## Consolidated module: `Solcore.Frontend.SourceProgramExecutionProperties`
-/

/-! Small checked laws for the public single-seed source execution pipeline. -/

set_option autoImplicit false

namespace Solcore.Frontend.SourceProgramExecution

@[simp] theorem PreparedEntry.key_eq_entry (prepared : PreparedEntry) :
    prepared.key = prepared.entry.key := by
  rfl

@[simp] theorem PreparedEntry.inputTypes_eq_entry (prepared : PreparedEntry) :
    prepared.inputTypes = prepared.entry.elaborated.inputs.values := by
  rfl

@[simp] theorem PreparedEntry.run?_eq_entry (prepared : PreparedEntry)
    (inputs : List Core.Value) (fuel : Nat) (store : Core.Store) :
    prepared.run? inputs fuel store = prepared.entry.run? inputs fuel store := by
  rfl

theorem PreparedEntry.run?_of_matching_types (prepared : PreparedEntry)
    (inputs : List Core.Value) (fuel : Nat) (store : Core.Store)
    (typesEqual : inputs.map Core.Value.type = prepared.inputTypes) :
    prepared.run? inputs fuel store = some (Core.runStateful fuel
      (Core.State.initial prepared.entry.elaborated.core inputs store)) := by
  simpa [PreparedEntry.run?, PreparedEntry.inputTypes] using
    prepared.entry.run?_of_matching_types inputs fuel store typesEqual

theorem PreparedEntry.run?_of_mismatched_types (prepared : PreparedEntry)
    (inputs : List Core.Value) (fuel : Nat) (store : Core.Store)
    (mismatch : inputs.map Core.Value.type ≠ prepared.inputTypes) :
    prepared.run? inputs fuel store = none := by
  change inputs.map Core.Value.type ≠
    prepared.entry.elaborated.inputs.values at mismatch
  exact prepared.entry.run?_of_mismatched_types inputs fuel store mismatch

theorem run_of_prepared (raw : Workspace.RawWorkspace) (seed : Seed)
    (inputs : List Core.Value) (limits : Limits) (store : Core.Store)
    (prepared : PreparedEntry)
    (preparedOk : prepare raw seed limits = .ok prepared) :
    run raw seed inputs limits store =
      match prepared.run? inputs limits.executionFuel store with
      | some result => .ok result
      | none => .error (.inputTypesMismatch prepared.inputTypes
          (inputs.map Core.Value.type)) := by
  unfold run
  rw [preparedOk]
  rfl

theorem run_of_prepared_matching_types (raw : Workspace.RawWorkspace)
    (seed : Seed) (inputs : List Core.Value) (limits : Limits)
    (store : Core.Store) (prepared : PreparedEntry)
    (preparedOk : prepare raw seed limits = .ok prepared)
    (typesEqual : inputs.map Core.Value.type = prepared.inputTypes) :
    run raw seed inputs limits store = .ok (Core.runStateful
      limits.executionFuel
      (Core.State.initial prepared.entry.elaborated.core inputs store)) := by
  rw [run_of_prepared raw seed inputs limits store prepared preparedOk]
  rw [PreparedEntry.run?_of_matching_types prepared inputs
    limits.executionFuel store typesEqual]

theorem run_of_prepared_mismatched_types (raw : Workspace.RawWorkspace)
    (seed : Seed) (inputs : List Core.Value) (limits : Limits)
    (store : Core.Store) (prepared : PreparedEntry)
    (preparedOk : prepare raw seed limits = .ok prepared)
    (mismatch : inputs.map Core.Value.type ≠ prepared.inputTypes) :
    run raw seed inputs limits store = .error (.inputTypesMismatch
      prepared.inputTypes (inputs.map Core.Value.type)) := by
  rw [run_of_prepared raw seed inputs limits store prepared preparedOk]
  rw [PreparedEntry.run?_of_mismatched_types prepared inputs
    limits.executionFuel store mismatch]

end Solcore.Frontend.SourceProgramExecution
end
