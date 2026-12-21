import Solcore.Frontend.SourceInference.Expression
import Solcore.Frontend.SourceInference.Internal.StateProperties
import Solcore.Frontend.SourceInference.Internal.NodeGraph
import Solcore.Frontend.SourceInference.Internal.ArgumentHints

/-!
# Occurrence allocation

Occurrence allocation is monotone through inference.
-/

/-!
Occurrence-allocation preservation for source inference.

This layer retains the monotone declaration-local occurrence bound and the
fact that every recorded node lies below it.  Exact node preservation is kept
separate because selected-call argument fitting may refine freshly recorded
expression roots with committed coercions.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace Solcore.Frontend.SourceInference.Detail

open TypeSystem

@[simp] private theorem except_pure_eq_ok {epsilon alpha : Type}
    (value result : alpha) :
    ((pure value : Except epsilon alpha) = .ok result) ↔ value = result := by
  change (Except.ok value = Except.ok result) ↔ value = result
  simp

/-- Successful unification leaves source nodes and occurrence allocation exact. -/
theorem unify_occurrenceState_eq
    {state next : State} {left right : Ty}
    (success : unify state left right = .ok next) :
    next.nodes = state.nodes ∧
      next.nextOccurrence = state.nextOccurrence := by
  unfold unify at success
  cases inferenceResult : liftUnification (state.inference.unify left right) with
  | error error => simp [inferenceResult, bind, Except.bind] at success
  | ok inference =>
      simp only [inferenceResult, bind, Except.bind] at success
      change Except.ok { state with inference } = Except.ok next at success
      injection success with nextEq
      subst next
      exact ⟨rfl, rfl⟩

/-! Small prefix-preservation adapters used by the eventual mutually
recursive occurrence proof.  The primitive state updates below do not touch
the node table, so an arbitrary older prefix remains exact across them. -/

private theorem unify_preserves_nodesPrefix
    {state next : State} {left right : Ty} {baseNodes : List Node}
    (success : unify state left right = .ok next)
    (nodesPrefix : baseNodes <+: state.nodes) :
    baseNodes <+: next.nodes := by
  rw [(unify_occurrenceState_eq success).1]
  exact nodesPrefix

private theorem fresh_preserves_nodesPrefix
    (state : State) {baseNodes : List Node}
    (nodesPrefix : baseNodes <+: state.nodes) :
    baseNodes <+: state.fresh.2.nodes := by
  change baseNodes <+: state.nodes
  exact nodesPrefix

private theorem withLocals_preserves_nodesPrefix
    (state : State) (locals : TypeSystem.Environment)
    {baseNodes : List Node} (nodesPrefix : baseNodes <+: state.nodes) :
    baseNodes <+: (state.withLocals locals).nodes := by
  change baseNodes <+: state.nodes
  exact nodesPrefix

private theorem restoreLexicalScope_preserves_nodesPrefix
    (state : State) (scope : LexicalScope) {baseNodes : List Node}
    (nodesPrefix : baseNodes <+: state.nodes) :
    baseNodes <+: (state.restoreLexicalScope scope).nodes := by
  simpa only [State.restoreLexicalScope_nodes] using nodesPrefix

private theorem allocateBinder_preserves_nodesPrefix
    (state : State) (name : String) (scheme : TypeSystem.Scheme)
    (span : Option Syntax.SourceSpan) (comptime : Bool)
    (schemeRequirements : List LocalSchemeRequirement)
    {baseNodes : List Node} (nodesPrefix : baseNodes <+: state.nodes) :
    baseNodes <+:
      (state.allocateBinder name scheme span comptime
        schemeRequirements).2.nodes := by
  change baseNodes <+: state.nodes
  exact nodesPrefix

private theorem allocateHiddenLocal_preserves_nodesPrefix
    (state : State) {baseNodes : List Node}
    (nodesPrefix : baseNodes <+: state.nodes) :
    baseNodes <+: state.allocateHiddenLocal.2.nodes := by
  change baseNodes <+: state.nodes
  exact nodesPrefix

private theorem allocateExpressionId_preserves_nodesPrefix
    (state : State) {baseNodes : List Node}
    (nodesPrefix : baseNodes <+: state.nodes) :
    baseNodes <+: state.allocateExpressionId.2.nodes := by
  simpa only [State.allocateExpressionId_nodes] using nodesPrefix

private theorem allocateStatementId_preserves_nodesPrefix
    (state : State) {baseNodes : List Node}
    (nodesPrefix : baseNodes <+: state.nodes) :
    baseNodes <+: state.allocateStatementId.2.nodes := by
  simpa only [State.allocateStatementId_nodes] using nodesPrefix

/-- Successful unification changes no occurrence allocation state. -/
theorem unify_occurrenceBoundExtends
    {state next : State} {left right : Ty}
    (success : unify state left right = .ok next) :
    state.OccurrenceBoundExtends next := by
  have exactState := unify_occurrenceState_eq success
  exact .of_nodes_eq_nextOccurrence_eq exactState.1 exactState.2

/-- Committing a coercion plan allocates requirements but no occurrences. -/
theorem commitCoercionPlan_occurrenceBoundExtends
    (state : State) (plan : List PlannedCoercionStep) :
    state.OccurrenceBoundExtends (commitCoercionPlan state plan).2 := by
  induction plan generalizing state with
  | nil => exact .refl state
  | cons step rest induction =>
      simp only [commitCoercionPlan]
      exact
        (State.OccurrenceBoundExtends.addRequirementWithId
          state step.predicate).trans
        ((State.OccurrenceBoundExtends.addRequirementsWithIds
          (state.addRequirementWithId step.predicate).2
          step.methodPredicates).trans
        (induction
          ((state.addRequirementWithId step.predicate).2
            |>.addRequirementsWithIds step.methodPredicates).2))

@[simp] theorem commitCoercionPlan_nodes
    (state : State) (plan : List PlannedCoercionStep) :
    (commitCoercionPlan state plan).2.nodes = state.nodes := by
  induction plan generalizing state with
  | nil => rfl
  | cons step rest induction =>
      simp only [commitCoercionPlan]
      rw [induction]
      simp [State.addRequirementWithId]

@[simp] theorem commitCoercionPlan_nextOccurrence
    (state : State) (plan : List PlannedCoercionStep) :
    (commitCoercionPlan state plan).2.nextOccurrence =
      state.nextOccurrence := by
  induction plan generalizing state with
  | nil => rfl
  | cons step rest induction =>
      simp only [commitCoercionPlan]
      rw [induction]
      simp [State.addRequirementWithId]

/-- Expected-type fitting preserves the occurrence bound in both the direct
unification and planned-coercion branches. -/
theorem withExpected_occurrenceBoundExtends
    {context : Context} {state : State} {actual : InferredExpression}
    {expected : Option Ty} {result : ExpectationResult}
    (success : withExpected context state actual expected = .ok result) :
    state.OccurrenceBoundExtends result.state := by
  cases expected with
  | none =>
      simp only [withExpected] at success
      injection success with resultEq
      subst result
      exact .refl _
  | some expected =>
      cases unification : state.inference.unify actual.type expected with
      | ok inference =>
          simp only [withExpected, unification] at success
          injection success with resultEq
          subst result
          exact .of_nodes_eq_nextOccurrence_eq rfl rfl
      | error error =>
          cases error with
          | occursCheck metavariable type =>
              simp [withExpected, unification] at success
          | exhausted =>
              simp [withExpected, unification] at success
          | mismatch left right =>
              simp only [withExpected, unification] at success
              cases planResult : coercionPlan? context state
                  (state.resolve actual.type) (state.resolve expected) with
              | error error =>
                  simp [planResult, bind, Except.bind] at success
              | ok plan? =>
                  cases plan? with
                  | none =>
                      simp [planResult, bind, Except.bind] at success
                  | some plan =>
                      simp only [planResult, bind, Except.bind] at success
                      change Except.ok _ = Except.ok result at success
                      injection success with resultEq
                      subst result
                      exact commitCoercionPlan_occurrenceBoundExtends state plan

/-- Expected-type fitting never changes the source occurrence identity. -/
theorem withExpected_success_expression_id
    {context : Context} {state : State} {actual : InferredExpression}
    {expected : Option Ty} {result : ExpectationResult}
    (success : withExpected context state actual expected = .ok result) :
    result.expression.id = actual.id := by
  cases expected with
  | none =>
      simp only [withExpected] at success
      injection success with resultEq
      subst result
      rfl
  | some expected =>
      cases unification : state.inference.unify actual.type expected with
      | ok inference =>
          simp only [withExpected, unification] at success
          injection success with resultEq
          subst result
          rfl
      | error error =>
          cases error with
          | occursCheck metavariable type =>
              simp [withExpected, unification] at success
          | exhausted =>
              simp [withExpected, unification] at success
          | mismatch left right =>
              simp only [withExpected, unification] at success
              cases planResult : coercionPlan? context state
                  (state.resolve actual.type) (state.resolve expected) with
              | error error =>
                  simp [planResult, bind, Except.bind] at success
              | ok plan? =>
                  cases plan? with
                  | none =>
                      simp [planResult, bind, Except.bind] at success
                  | some plan =>
                      simp only [planResult, bind, Except.bind] at success
                      change Except.ok _ = Except.ok result at success
                      injection success with resultEq
                      subst result
                      rfl

/-- Expected-type fitting allocates neither occurrence identities nor source
nodes. -/
theorem withExpected_occurrenceState_eq
    {context : Context} {state : State} {actual : InferredExpression}
    {expected : Option Ty} {result : ExpectationResult}
    (success : withExpected context state actual expected = .ok result) :
    result.state.nodes = state.nodes ∧
      result.state.nextOccurrence = state.nextOccurrence := by
  cases expected with
  | none =>
      simp only [withExpected] at success
      injection success with resultEq
      subst result
      exact ⟨rfl, rfl⟩
  | some expected =>
      cases unification : state.inference.unify actual.type expected with
      | ok inference =>
          simp only [withExpected, unification] at success
          injection success with resultEq
          subst result
          exact ⟨rfl, rfl⟩
      | error error =>
          cases error with
          | occursCheck metavariable type =>
              simp [withExpected, unification] at success
          | exhausted =>
              simp [withExpected, unification] at success
          | mismatch left right =>
              simp only [withExpected, unification] at success
              cases planResult : coercionPlan? context state
                  (state.resolve actual.type) (state.resolve expected) with
              | error error =>
                  simp [planResult, bind, Except.bind] at success
              | ok plan? =>
                  cases plan? with
                  | none =>
                      simp [planResult, bind, Except.bind] at success
                  | some plan =>
                      simp only [planResult, bind, Except.bind] at success
                      change Except.ok _ = Except.ok result at success
                      injection success with resultEq
                      subst result
                      exact ⟨commitCoercionPlan_nodes state plan,
                        commitCoercionPlan_nextOccurrence state plan⟩

/-- Expected-type fitting retains any node prefix visible on entry. -/
private theorem withExpected_preserves_nodesPrefix
    {context : Context} {state : State} {actual : InferredExpression}
    {expected : Option Ty} {result : ExpectationResult}
    {baseNodes : List Node}
    (success : withExpected context state actual expected = .ok result)
    (nodesPrefix : baseNodes <+: state.nodes) :
    baseNodes <+: result.state.nodes := by
  rw [(withExpected_occurrenceState_eq success).1]
  exact nodesPrefix

/-- Retaining one expected-type candidate preserves the occurrence bound. -/
theorem candidateWithExpected_some_occurrenceBoundExtends
    {context : Context} {state : State} {actual : InferredExpression}
    {expected : Option Ty} {result : ExpectationResult}
    (success : candidateWithExpected context state actual expected =
      .ok (some result)) :
    state.OccurrenceBoundExtends result.state := by
  unfold candidateWithExpected at success
  cases fittedResult : withExpected context state actual expected with
  | error error =>
      cases error <;> simp [fittedResult] at success
      all_goals cases ‹Unification.Error› <;> simp_all
  | ok fitted =>
      simp only [fittedResult] at success
      injection success with resultEq
      have fittedEq : fitted = result := Option.some.inj resultEq
      subst result
      exact withExpected_occurrenceBoundExtends fittedResult

/-- Retaining an expected-type candidate leaves nodes and the occurrence
counter exact. -/
theorem candidateWithExpected_some_occurrenceState_eq
    {context : Context} {state : State} {actual : InferredExpression}
    {expected : Option Ty} {result : ExpectationResult}
    (success : candidateWithExpected context state actual expected =
      .ok (some result)) :
    result.state.nodes = state.nodes ∧
      result.state.nextOccurrence = state.nextOccurrence := by
  unfold candidateWithExpected at success
  cases fittedResult : withExpected context state actual expected with
  | error error =>
      cases error <;> simp [fittedResult] at success
      all_goals cases ‹Unification.Error› <;> simp_all
  | ok fitted =>
      simp only [fittedResult] at success
      injection success with resultEq
      have fittedEq : fitted = result := Option.some.inj resultEq
      subst result
      exact withExpected_occurrenceState_eq fittedResult

/-- Candidate filtering does not alter the fitted expression occurrence. -/
theorem candidateWithExpected_some_expression_id
    {context : Context} {state : State} {actual : InferredExpression}
    {expected : Option Ty} {result : ExpectationResult}
    (success : candidateWithExpected context state actual expected =
      .ok (some result)) :
    result.expression.id = actual.id := by
  unfold candidateWithExpected at success
  cases fittedResult : withExpected context state actual expected with
  | error error =>
      cases error <;> simp [fittedResult] at success
      all_goals cases ‹Unification.Error› <;> simp_all
  | ok fitted =>
      simp only [fittedResult] at success
      injection success with resultEq
      have fittedEq : fitted = result := Option.some.inj resultEq
      subst result
      exact withExpected_success_expression_id fittedResult

/-- Fitting an argument spine preserves the occurrence bound from the shared
input state to the state returned by the final fitted argument. -/
theorem fitArguments_some_occurrenceBoundExtends
    {context : Context} {state : State}
    {arguments : List InferredExpression} {parameters : List Ty}
    {result : ArgumentFitResult}
    (success : fitArguments context state arguments parameters =
      .ok (some result)) :
    state.OccurrenceBoundExtends result.state := by
  induction arguments generalizing parameters state result with
  | nil =>
      cases parameters <;> simp [fitArguments] at success
      subst result
      exact .refl state
  | cons argument arguments induction =>
      cases parameters with
      | nil => simp [fitArguments] at success
      | cons parameter parameters =>
          simp only [fitArguments] at success
          cases fittedResult :
              candidateWithExpected context state argument (some parameter) with
          | error error =>
              simp [fittedResult, bind, Except.bind] at success
          | ok fitted? =>
              cases fitted? with
              | none =>
                  simp only [fittedResult, bind, Except.bind] at success
                  change Except.ok (none : Option ArgumentFitResult) =
                    Except.ok (some result) at success
                  simp at success
              | some fitted =>
                  simp only [fittedResult, bind, Except.bind] at success
                  cases tailResult : fitArguments context fitted.state arguments
                      parameters with
                  | error error => simp [tailResult] at success
                  | ok tail? =>
                      cases tail? with
                      | none =>
                          simp only [tailResult] at success
                          change Except.ok (none : Option ArgumentFitResult) =
                            Except.ok (some result) at success
                          simp at success
                      | some tail =>
                          simp only [tailResult] at success
                          change Except.ok (some {
                            state := tail.state
                            cost := fitted.coercions.length + tail.cost
                            coercions := {
                              expression := argument.id
                              coercions := fitted.coercions
                            } :: tail.coercions
                          }) = Except.ok (some result) at success
                          injection success with resultEq
                          have resultEq : _ = result :=
                            Option.some.inj resultEq
                          subst result
                          exact
                            (candidateWithExpected_some_occurrenceBoundExtends
                              fittedResult).trans
                            (induction (result := tail) tailResult)

/-- Fitting arguments changes only types and requirements, leaving occurrence
nodes and their allocator exact. -/
theorem fitArguments_some_occurrenceState_eq
    {context : Context} {state : State}
    {arguments : List InferredExpression} {parameters : List Ty}
    {result : ArgumentFitResult}
    (success : fitArguments context state arguments parameters =
      .ok (some result)) :
    result.state.nodes = state.nodes ∧
      result.state.nextOccurrence = state.nextOccurrence := by
  induction arguments generalizing parameters state result with
  | nil =>
      cases parameters <;> simp [fitArguments] at success
      subst result
      exact ⟨rfl, rfl⟩
  | cons argument arguments induction =>
      cases parameters with
      | nil => simp [fitArguments] at success
      | cons parameter parameters =>
          simp only [fitArguments] at success
          cases fittedResult :
              candidateWithExpected context state argument (some parameter) with
          | error error =>
              simp [fittedResult, bind, Except.bind] at success
          | ok fitted? =>
              cases fitted? with
              | none =>
                  simp only [fittedResult, bind, Except.bind] at success
                  change Except.ok (none : Option ArgumentFitResult) =
                    Except.ok (some result) at success
                  simp at success
              | some fitted =>
                  simp only [fittedResult, bind, Except.bind] at success
                  cases tailResult : fitArguments context fitted.state arguments
                      parameters with
                  | error error => simp [tailResult] at success
                  | ok tail? =>
                      cases tail? with
                      | none =>
                          simp only [tailResult] at success
                          change Except.ok (none : Option ArgumentFitResult) =
                            Except.ok (some result) at success
                          simp at success
                      | some tail =>
                          simp only [tailResult] at success
                          change Except.ok (some {
                            state := tail.state
                            cost := fitted.coercions.length + tail.cost
                            coercions := {
                              expression := argument.id
                              coercions := fitted.coercions
                            } :: tail.coercions
                          }) = Except.ok (some result) at success
                          injection success with resultEq
                          have resultEq : _ = result :=
                            Option.some.inj resultEq
                          subst result
                          have fittedEq :=
                            candidateWithExpected_some_occurrenceState_eq
                              fittedResult
                          have tailEq := induction (result := tail) tailResult
                          exact ⟨tailEq.1.trans fittedEq.1,
                            tailEq.2.trans fittedEq.2⟩

/-- Every delayed coercion emitted by argument fitting targets one of the
input argument occurrences.  Fitting may add coercion payloads, but cannot
invent an unrelated expression identity. -/
theorem fitArguments_some_coercion_expression_mem
    {context : Context} {state : State}
    {arguments : List InferredExpression} {parameters : List Ty}
    {result : ArgumentFitResult}
    (success : fitArguments context state arguments parameters =
      .ok (some result)) :
    ∀ entry ∈ result.coercions,
      entry.expression ∈ arguments.map (fun argument => argument.id) := by
  induction arguments generalizing parameters state result with
  | nil =>
      cases parameters <;> simp [fitArguments] at success
      subst result
      simp
  | cons argument arguments induction =>
      cases parameters with
      | nil => simp [fitArguments] at success
      | cons parameter parameters =>
          simp only [fitArguments] at success
          cases fittedResult :
              candidateWithExpected context state argument (some parameter) with
          | error error =>
              simp [fittedResult, bind, Except.bind] at success
          | ok fitted? =>
              cases fitted? with
              | none =>
                  simp only [fittedResult, bind, Except.bind] at success
                  change Except.ok (none : Option ArgumentFitResult) =
                    Except.ok (some result) at success
                  simp at success
              | some fitted =>
                  simp only [fittedResult, bind, Except.bind] at success
                  cases tailResult : fitArguments context fitted.state arguments
                      parameters with
                  | error error => simp [tailResult] at success
                  | ok tail? =>
                      cases tail? with
                      | none =>
                          simp only [tailResult] at success
                          change Except.ok (none : Option ArgumentFitResult) =
                            Except.ok (some result) at success
                          simp at success
                      | some tail =>
                          simp only [tailResult] at success
                          change Except.ok (some {
                            state := tail.state
                            cost := fitted.coercions.length + tail.cost
                            coercions := {
                              expression := argument.id
                              coercions := fitted.coercions
                            } :: tail.coercions
                          }) = Except.ok (some result) at success
                          injection success with resultEq
                          have resultEq : _ = result :=
                            Option.some.inj resultEq
                          subst result
                          intro entry member
                          simp only [List.map_cons, List.mem_cons] at member ⊢
                          cases member with
                          | inl headEq =>
                              subst entry
                              exact Or.inl rfl
                          | inr tailMember =>
                              exact Or.inr
                                (induction (result := tail) tailResult entry
                                  tailMember)

/-- Trying one overload candidate allocates no source occurrences. -/
theorem tryFunctionCandidate_some_occurrenceState_eq
    {context : Context} {arguments : List InferredExpression}
    {integerLiteralOrigins : List IntegerLiteralOrigin} {call : ExpressionId}
    {expected : Option Ty} {state : State}
    {signature : ProgramFunctionSignature} {result : CandidateAttemptResult}
    (success : tryFunctionCandidate context arguments integerLiteralOrigins
      call expected state signature = .ok (some result)) :
    result.state.nodes = state.nodes ∧
      result.state.nextOccurrence = state.nextOccurrence := by
  unfold tryFunctionCandidate at success
  simp_all [bind, Except.bind]
  repeat' first | split at success
  all_goals try cases success
  all_goals try
    have fittedArgumentsEq :=
      fitArguments_some_occurrenceState_eq (by assumption)
  all_goals try
    have fittedResultEq :=
      candidateWithExpected_some_occurrenceState_eq (by assumption)
  all_goals
    constructor
    · simpa [State.markDirectCallRequirements] using
        fittedResultEq.1.trans fittedArgumentsEq.1
    · simpa [State.markDirectCallRequirements] using
        fittedResultEq.2.trans fittedArgumentsEq.2

/-- Trying one retained overload candidate preserves the occurrence bound. -/
theorem tryFunctionCandidate_some_occurrenceBoundExtends
    {context : Context} {arguments : List InferredExpression}
    {integerLiteralOrigins : List IntegerLiteralOrigin} {call : ExpressionId}
    {expected : Option Ty} {state : State}
    {signature : ProgramFunctionSignature} {result : CandidateAttemptResult}
    (success : tryFunctionCandidate context arguments integerLiteralOrigins
      call expected state signature = .ok (some result)) :
    state.OccurrenceBoundExtends result.state := by
  have exactState := tryFunctionCandidate_some_occurrenceState_eq success
  exact .of_nodes_eq_nextOccurrence_eq exactState.1 exactState.2

/-- A retained overload attempt keeps the caller-provided call occurrence as
its result occurrence. -/
theorem tryFunctionCandidate_some_result_id
    {context : Context} {arguments : List InferredExpression}
    {integerLiteralOrigins : List IntegerLiteralOrigin} {call : ExpressionId}
    {expected : Option Ty} {state : State}
    {signature : ProgramFunctionSignature} {result : CandidateAttemptResult}
    (success : tryFunctionCandidate context arguments integerLiteralOrigins
      call expected state signature = .ok (some result)) :
    result.result.id = call := by
  unfold tryFunctionCandidate at success
  simp_all [bind, Except.bind]
  repeat' first | split at success
  all_goals try cases success
  all_goals try have fittedId :=
    candidateWithExpected_some_expression_id (by assumption)
  all_goals simp_all

/-- A retained overload attempt forwards exactly the delayed argument
coercions produced by fitting its input argument spine. -/
theorem tryFunctionCandidate_some_argumentCoercion_expression_mem
    {context : Context} {arguments : List InferredExpression}
    {integerLiteralOrigins : List IntegerLiteralOrigin} {call : ExpressionId}
    {expected : Option Ty} {state : State}
    {signature : ProgramFunctionSignature} {result : CandidateAttemptResult}
    (success : tryFunctionCandidate context arguments integerLiteralOrigins
      call expected state signature = .ok (some result)) :
    ∀ entry ∈ result.argumentCoercions,
      entry.expression ∈ arguments.map (fun argument => argument.id) := by
  unfold tryFunctionCandidate at success
  simp_all [bind, Except.bind]
  repeat' first | split at success
  all_goals try cases success
  all_goals try have fittedProvenance :=
    fitArguments_some_coercion_expression_mem (by assumption)
  all_goals simp_all

private theorem collectCandidateAttempts_success_occurrenceState_eq
    {attempt : ProgramFunctionSignature →
      Except Error (Option CandidateAttemptResult)}
    {state : State}
    (attemptEq : ∀ signature result,
      attempt signature = .ok (some result) →
        result.state.nodes = state.nodes ∧
          result.state.nextOccurrence = state.nextOccurrence) :
    ∀ candidates success,
      success ∈ (collectCandidateAttempts attempt candidates).successes →
        success.attempt.state.nodes = state.nodes ∧
          success.attempt.state.nextOccurrence = state.nextOccurrence := by
  intro candidates
  induction candidates with
  | nil => simp [collectCandidateAttempts]
  | cons signature candidates induction =>
      intro selected member
      simp only [collectCandidateAttempts] at member
      cases attemptResult : attempt signature with
      | error error =>
          simp only [attemptResult] at member
          exact induction selected member
      | ok result? =>
          cases result? with
          | none =>
              simp only [attemptResult] at member
              exact induction selected member
          | some result =>
              simp only [attemptResult, List.mem_cons] at member
              cases member with
              | inl selectedEq =>
                  subst selected
                  exact attemptEq signature result attemptResult
              | inr member => exact induction selected member

private theorem collectCandidateAttempts_success_result_id
    {attempt : ProgramFunctionSignature →
      Except Error (Option CandidateAttemptResult)}
    {call : ExpressionId}
    (attemptId : ∀ signature result,
      attempt signature = .ok (some result) → result.result.id = call) :
    ∀ candidates selected,
      selected ∈ (collectCandidateAttempts attempt candidates).successes →
        selected.attempt.result.id = call := by
  intro candidates
  induction candidates with
  | nil => simp [collectCandidateAttempts]
  | cons signature candidates induction =>
      intro selected member
      simp only [collectCandidateAttempts] at member
      cases attemptResult : attempt signature with
      | error error =>
          simp only [attemptResult] at member
          exact induction selected member
      | ok result? =>
          cases result? with
          | none =>
              simp only [attemptResult] at member
              exact induction selected member
          | some result =>
              simp only [attemptResult, List.mem_cons] at member
              cases member with
              | inl selectedEq =>
                  subst selected
                  exact attemptId signature result attemptResult
              | inr member => exact induction selected member

private theorem collectCandidateAttempts_success_argumentCoercion_expression_mem
    {attempt : ProgramFunctionSignature →
      Except Error (Option CandidateAttemptResult)}
    {argumentIds : List ExpressionId}
    (attemptProvenance : ∀ signature result,
      attempt signature = .ok (some result) →
        ∀ entry ∈ result.argumentCoercions,
          entry.expression ∈ argumentIds) :
    ∀ candidates selected,
      selected ∈ (collectCandidateAttempts attempt candidates).successes →
        ∀ entry ∈ selected.attempt.argumentCoercions,
          entry.expression ∈ argumentIds := by
  intro candidates
  induction candidates with
  | nil => simp [collectCandidateAttempts]
  | cons signature candidates induction =>
      intro selected member entry entryMember
      simp only [collectCandidateAttempts] at member
      cases attemptResult : attempt signature with
      | error error =>
          simp only [attemptResult] at member
          exact induction selected member entry entryMember
      | ok result? =>
          cases result? with
          | none =>
              simp only [attemptResult] at member
              exact induction selected member entry entryMember
          | some result =>
              simp only [attemptResult, List.mem_cons] at member
              cases member with
              | inl selectedEq =>
                  subst selected
                  exact attemptProvenance signature result attemptResult entry
                    entryMember
              | inr member =>
                  exact induction selected member entry entryMember

private theorem bestCandidateSuccesses_occurrence_subset
    (successes : List CandidateSuccess) :
    bestCandidateSuccesses successes ⊆ successes := by
  intro success member
  unfold bestCandidateSuccesses at member
  dsimp only at member
  split at member
  · contradiction
  · have preferredMember := (List.mem_filter.mp member).1
    by_cases empty :
        (successes.filter fun success =>
          !success.attempt.hasDeferredIntegerLiterals).isEmpty
    · simpa [empty] using preferredMember
    · have groundMember :
          success ∈ successes.filter fun success =>
            !success.attempt.hasDeferredIntegerLiterals := by
        simpa [empty] using preferredMember
      exact (List.mem_filter.mp groundMember).1

/-- Explicit-candidate overload selection returns a state with the exact input
occurrence table and allocator. -/
theorem selectFunctionCandidateFrom_occurrenceState_eq
    {context : Context} {name : String}
    {candidates : List ProgramFunctionSignature}
    {arguments : List InferredExpression}
    {integerLiteralOrigins : List IntegerLiteralOrigin}
    {call : ExpressionId} {expected : Option Ty} {state : State}
    {result : CandidateAttemptResult}
    (success : selectFunctionCandidateFrom context name candidates arguments
      integerLiteralOrigins call expected state = .ok result) :
    result.state.nodes = state.nodes ∧
      result.state.nextOccurrence = state.nextOccurrence := by
  unfold selectFunctionCandidateFrom at success
  let attempt := tryFunctionCandidate context arguments integerLiteralOrigins
    call expected state
  let search := collectCandidateAttempts attempt candidates
  change selectCandidateSearch name candidates search = .ok result at success
  unfold selectCandidateSearch at success
  cases selected : bestCandidateSuccesses search.successes with
  | nil =>
      simp only [selected] at success
      repeat' first | split at success
      all_goals contradiction
  | cons candidate rest =>
      cases rest with
      | cons second tail => simp [selected] at success
      | nil =>
          simp only [selected] at success
          split at success
          · contradiction
          · injection success with resultEq
            subst result
            have member : candidate ∈ search.successes :=
              bestCandidateSuccesses_occurrence_subset search.successes
                (by simp [selected])
            exact collectCandidateAttempts_success_occurrenceState_eq
              (state := state)
              (fun signature attemptResult attemptSuccess =>
                tryFunctionCandidate_some_occurrenceState_eq attemptSuccess)
              candidates candidate member

/-- Explicit overload selection cannot replace the caller-provided call
occurrence retained by the selected attempt. -/
theorem selectFunctionCandidateFrom_result_id
    {context : Context} {name : String}
    {candidates : List ProgramFunctionSignature}
    {arguments : List InferredExpression}
    {integerLiteralOrigins : List IntegerLiteralOrigin}
    {call : ExpressionId} {expected : Option Ty} {state : State}
    {result : CandidateAttemptResult}
    (success : selectFunctionCandidateFrom context name candidates arguments
      integerLiteralOrigins call expected state = .ok result) :
    result.result.id = call := by
  unfold selectFunctionCandidateFrom at success
  let attempt := tryFunctionCandidate context arguments integerLiteralOrigins
    call expected state
  let search := collectCandidateAttempts attempt candidates
  change selectCandidateSearch name candidates search = .ok result at success
  unfold selectCandidateSearch at success
  cases selected : bestCandidateSuccesses search.successes with
  | nil =>
      simp only [selected] at success
      repeat' first | split at success
      all_goals contradiction
  | cons candidate rest =>
      cases rest with
      | cons second tail => simp [selected] at success
      | nil =>
          simp only [selected] at success
          split at success
          · contradiction
          · injection success with resultEq
            subst result
            have member : candidate ∈ search.successes :=
              bestCandidateSuccesses_occurrence_subset search.successes
                (by simp [selected])
            exact collectCandidateAttempts_success_result_id
              (call := call)
              (fun signature attemptResult attemptSuccess =>
                tryFunctionCandidate_some_result_id attemptSuccess)
              candidates candidate member

/-- Explicit overload ranking cannot introduce delayed coercion targets that
were absent from the caller's argument spine. -/
theorem selectFunctionCandidateFrom_argumentCoercion_expression_mem
    {context : Context} {name : String}
    {candidates : List ProgramFunctionSignature}
    {arguments : List InferredExpression}
    {integerLiteralOrigins : List IntegerLiteralOrigin}
    {call : ExpressionId} {expected : Option Ty} {state : State}
    {result : CandidateAttemptResult}
    (success : selectFunctionCandidateFrom context name candidates arguments
      integerLiteralOrigins call expected state = .ok result) :
    ∀ entry ∈ result.argumentCoercions,
      entry.expression ∈ arguments.map (fun argument => argument.id) := by
  unfold selectFunctionCandidateFrom at success
  let attempt := tryFunctionCandidate context arguments integerLiteralOrigins
    call expected state
  let search := collectCandidateAttempts attempt candidates
  change selectCandidateSearch name candidates search = .ok result at success
  unfold selectCandidateSearch at success
  cases selected : bestCandidateSuccesses search.successes with
  | nil =>
      simp only [selected] at success
      repeat' first | split at success
      all_goals contradiction
  | cons candidate rest =>
      cases rest with
      | cons second tail => simp [selected] at success
      | nil =>
          simp only [selected] at success
          split at success
          · contradiction
          · injection success with resultEq
            subst result
            have member : candidate ∈ search.successes :=
              bestCandidateSuccesses_occurrence_subset search.successes
                (by simp [selected])
            exact
              collectCandidateAttempts_success_argumentCoercion_expression_mem
                (argumentIds := arguments.map (fun argument => argument.id))
                (fun signature attemptResult attemptSuccess =>
                  tryFunctionCandidate_some_argumentCoercion_expression_mem
                    attemptSuccess)
                candidates candidate member

/-- Freshness of every caller argument transfers to every delayed coercion
target retained by explicit overload selection. -/
theorem selectFunctionCandidateFrom_argumentCoercions_fresh
    {context : Context} {name : String}
    {candidates : List ProgramFunctionSignature}
    {arguments : List InferredExpression}
    {integerLiteralOrigins : List IntegerLiteralOrigin}
    {call : ExpressionId} {expected : Option Ty} {state : State}
    {result : CandidateAttemptResult} {cutoff : Nat}
    (success : selectFunctionCandidateFrom context name candidates arguments
      integerLiteralOrigins call expected state = .ok result)
    (argumentsFresh : ∀ argument ∈ arguments,
      cutoff ≤ argument.id.occurrence.index) :
    ∀ entry ∈ result.argumentCoercions,
      cutoff ≤ entry.expression.occurrence.index := by
  intro entry member
  have idMember :=
    selectFunctionCandidateFrom_argumentCoercion_expression_mem success entry
      member
  obtain ⟨argument, argumentMember, argumentId⟩ :=
    List.mem_map.mp idMember
  rw [← argumentId]
  exact argumentsFresh argument argumentMember

/-- Visible overload lookup itself is read-only, so ordinary selection retains
the explicit selector's exact occurrence state. -/
theorem selectFunctionCandidate_occurrenceState_eq
    {context : Context} {name : String}
    {arguments : List InferredExpression}
    {integerLiteralOrigins : List IntegerLiteralOrigin}
    {call : ExpressionId} {expected : Option Ty} {state : State}
    {result : CandidateAttemptResult}
    (success : selectFunctionCandidate context name arguments
      integerLiteralOrigins call expected state = .ok result) :
    result.state.nodes = state.nodes ∧
      result.state.nextOccurrence = state.nextOccurrence := by
  unfold selectFunctionCandidate at success
  cases candidatesResult : functionsNamed context name with
  | error error =>
      simp [candidatesResult, bind, Except.bind] at success
  | ok candidates =>
      simp only [candidatesResult, bind, Except.bind] at success
      exact selectFunctionCandidateFrom_occurrenceState_eq success

/-- Visible overload lookup inherits the explicit selector's result identity. -/
theorem selectFunctionCandidate_result_id
    {context : Context} {name : String}
    {arguments : List InferredExpression}
    {integerLiteralOrigins : List IntegerLiteralOrigin}
    {call : ExpressionId} {expected : Option Ty} {state : State}
    {result : CandidateAttemptResult}
    (success : selectFunctionCandidate context name arguments
      integerLiteralOrigins call expected state = .ok result) :
    result.result.id = call := by
  unfold selectFunctionCandidate at success
  cases candidatesResult : functionsNamed context name with
  | error error =>
      simp [candidatesResult, bind, Except.bind] at success
  | ok candidates =>
      simp only [candidatesResult, bind, Except.bind] at success
      exact selectFunctionCandidateFrom_result_id success

/-- Visible overload lookup inherits delayed-coercion target provenance from
the explicit selector. -/
theorem selectFunctionCandidate_argumentCoercion_expression_mem
    {context : Context} {name : String}
    {arguments : List InferredExpression}
    {integerLiteralOrigins : List IntegerLiteralOrigin}
    {call : ExpressionId} {expected : Option Ty} {state : State}
    {result : CandidateAttemptResult}
    (success : selectFunctionCandidate context name arguments
      integerLiteralOrigins call expected state = .ok result) :
    ∀ entry ∈ result.argumentCoercions,
      entry.expression ∈ arguments.map (fun argument => argument.id) := by
  unfold selectFunctionCandidate at success
  cases candidatesResult : functionsNamed context name with
  | error error =>
      simp [candidatesResult, bind, Except.bind] at success
  | ok candidates =>
      simp only [candidatesResult, bind, Except.bind] at success
      exact selectFunctionCandidateFrom_argumentCoercion_expression_mem success

/-- Ordinary visible overload selection also transfers caller-argument
freshness to every delayed coercion target. -/
theorem selectFunctionCandidate_argumentCoercions_fresh
    {context : Context} {name : String}
    {arguments : List InferredExpression}
    {integerLiteralOrigins : List IntegerLiteralOrigin}
    {call : ExpressionId} {expected : Option Ty} {state : State}
    {result : CandidateAttemptResult} {cutoff : Nat}
    (success : selectFunctionCandidate context name arguments
      integerLiteralOrigins call expected state = .ok result)
    (argumentsFresh : ∀ argument ∈ arguments,
      cutoff ≤ argument.id.occurrence.index) :
    ∀ entry ∈ result.argumentCoercions,
      cutoff ≤ entry.expression.occurrence.index := by
  intro entry member
  have idMember :=
    selectFunctionCandidate_argumentCoercion_expression_mem success entry member
  obtain ⟨argument, argumentMember, argumentId⟩ :=
    List.mem_map.mp idMember
  rw [← argumentId]
  exact argumentsFresh argument argumentMember

/-- Explicit-candidate overload selection preserves the occurrence bound. -/
theorem selectFunctionCandidateFrom_occurrenceBoundExtends
    {context : Context} {name : String}
    {candidates : List ProgramFunctionSignature}
    {arguments : List InferredExpression}
    {integerLiteralOrigins : List IntegerLiteralOrigin}
    {call : ExpressionId} {expected : Option Ty} {state : State}
    {result : CandidateAttemptResult}
    (success : selectFunctionCandidateFrom context name candidates arguments
      integerLiteralOrigins call expected state = .ok result) :
    state.OccurrenceBoundExtends result.state := by
  have exactState := selectFunctionCandidateFrom_occurrenceState_eq success
  exact .of_nodes_eq_nextOccurrence_eq exactState.1 exactState.2

/-- Applying an indirect function type changes no source occurrence state. -/
theorem applyFunctionType_occurrenceState_eq
    {context : Context} {call : ExpressionId} {calleeType : Ty}
    {arguments : List InferredExpression} {expected : Option Ty}
    {state : State} {result : IndirectApplicationResult}
    (success : applyFunctionType context call calleeType arguments expected
      state = .ok result) :
    result.state.nodes = state.nodes ∧
      result.state.nextOccurrence = state.nextOccurrence := by
  unfold applyFunctionType at success
  cases partsResult : functionParts? (state.resolve calleeType) with
  | some parts =>
      rcases parts with ⟨parameter, returnType⟩
      simp only [partsResult] at success
      cases argumentResult : withExpected context state
          { id := call, type := Ty.productMany (arguments.map (fun x => x.type)) }
          (some parameter) with
      | error error =>
          simp [argumentResult, bind, Except.bind] at success
      | ok fittedArgument =>
          simp only [argumentResult, bind, Except.bind] at success
          cases resultResult : withExpected context fittedArgument.state
              { id := call, type := returnType } expected with
          | error error =>
              simp [resultResult, bind, Except.bind] at success
          | ok fittedResult =>
              simp only [resultResult, bind, Except.bind] at success
              change Except.ok {
                result := fittedResult.expression
                argumentCoercions := fittedArgument.coercions
                callCoercions := fittedResult.coercions
                state := fittedResult.state
              } = Except.ok result at success
              injection success with resultEq
              subst result
              have argumentEq := withExpected_occurrenceState_eq argumentResult
              have resultEq := withExpected_occurrenceState_eq resultResult
              exact ⟨resultEq.1.trans argumentEq.1,
                resultEq.2.trans argumentEq.2⟩
  | none =>
      simp only [partsResult] at success
      generalize freshResultEq : state.fresh = freshResult at success
      rcases freshResult with ⟨resultType, freshState⟩
      cases unifyResult : unify freshState calleeType
          (.function (Ty.productMany (arguments.map fun x => x.type))
            resultType) with
      | error error =>
          simp [unifyResult, bind, Except.bind] at success
      | ok unifiedState =>
          simp only [unifyResult, bind, Except.bind] at success
          cases resultResult : withExpected context unifiedState
              { id := call, type := resultType } expected with
          | error error =>
              simp [resultResult, bind, Except.bind] at success
          | ok fittedResult =>
              simp only [resultResult, bind, Except.bind] at success
              change Except.ok {
                result := fittedResult.expression
                argumentCoercions := []
                callCoercions := fittedResult.coercions
                state := fittedResult.state
              } = Except.ok result at success
              injection success with resultEq
              subst result
              have freshNodes : freshState.nodes = state.nodes := by
                exact (congrArg (fun result => result.2.nodes)
                  freshResultEq).symm
              have freshNext :
                  freshState.nextOccurrence = state.nextOccurrence := by
                exact (congrArg (fun result => result.2.nextOccurrence)
                  freshResultEq).symm
              have unifiedEq := unify_occurrenceState_eq unifyResult
              have resultEq := withExpected_occurrenceState_eq resultResult
              exact ⟨resultEq.1.trans (unifiedEq.1.trans freshNodes),
                resultEq.2.trans (unifiedEq.2.trans freshNext)⟩

/-- Indirect application preserves the occurrence bound. -/
theorem applyFunctionType_occurrenceBoundExtends
    {context : Context} {call : ExpressionId} {calleeType : Ty}
    {arguments : List InferredExpression} {expected : Option Ty}
    {state : State} {result : IndirectApplicationResult}
    (success : applyFunctionType context call calleeType arguments expected
      state = .ok result) :
    state.OccurrenceBoundExtends result.state := by
  have exactState := applyFunctionType_occurrenceState_eq success
  exact .of_nodes_eq_nextOccurrence_eq exactState.1 exactState.2

/-- Indirect application fitting retains the caller-provided call identity. -/
theorem applyFunctionType_result_id
    {context : Context} {call : ExpressionId} {calleeType : Ty}
    {arguments : List InferredExpression} {expected : Option Ty}
    {state : State} {result : IndirectApplicationResult}
    (success : applyFunctionType context call calleeType arguments expected
      state = .ok result) :
    result.result.id = call := by
  unfold applyFunctionType at success
  simp_all [bind, Except.bind]
  repeat' first | split at success
  all_goals try cases success
  all_goals try have fittedId :=
    withExpected_success_expression_id (by assumption)
  all_goals simp_all [State.fresh]

/-- Attaching result coercions may refine node payloads, but the operation
preserves all occurrence identities and the allocation bound. -/
theorem attachExpressionCoercions_occurrenceBoundExtends
    (state : State) (entries : List ExpressionCoercions) :
    state.OccurrenceBoundExtends
      (attachExpressionCoercions state entries) := by
  unfold attachExpressionCoercions
  induction entries generalizing state with
  | nil => exact .refl state
  | cons entry entries induction =>
      simp only [List.foldl_cons]
      exact
        (State.OccurrenceBoundExtends.modifyExpressionNode
          state entry.expression _).trans
        (induction (state.modifyExpressionNode entry.expression fun node => {
          node with
          type := entry.coercions.foldl (fun _ step => step.target) node.type
          requirements := node.requirements ++
            coercionRequirements entry.coercions
          coercions := node.coercions ++ entry.coercions
        }))

@[simp] theorem attachExpressionCoercions_nextOccurrence
    (state : State) (entries : List ExpressionCoercions) :
    (attachExpressionCoercions state entries).nextOccurrence =
      state.nextOccurrence := by
  unfold attachExpressionCoercions
  induction entries generalizing state with
  | nil => rfl
  | cons entry entries induction =>
      simp only [List.foldl_cons]
      rw [induction]
      exact State.modifyExpressionNode_nextOccurrence state _ _

/-- Coercion attachment preserves an older exact node prefix when every
target expression was allocated at or after that prefix's cutoff. -/
theorem attachExpressionCoercions_preserves_nodesPrefix_of_fresh
    (state : State) (entries : List ExpressionCoercions)
    (baseNodes : List Node) (cutoff : Nat)
    (nodesPrefix : baseNodes <+: state.nodes)
    (baseBelow :
      ∀ node ∈ baseNodes, node.occurrenceId.index < cutoff)
    (entriesFresh :
      ∀ entry ∈ entries, cutoff ≤ entry.expression.occurrence.index) :
    baseNodes <+: (attachExpressionCoercions state entries).nodes := by
  unfold attachExpressionCoercions
  induction entries generalizing state with
  | nil => exact nodesPrefix
  | cons entry entries induction =>
      simp only [List.foldl_cons]
      let modify : ExpressionNode → ExpressionNode := fun node => {
        node with
        type := entry.coercions.foldl (fun _ step => step.target) node.type
        requirements := node.requirements ++
          coercionRequirements entry.coercions
        coercions := node.coercions ++ entry.coercions
      }
      have headFresh : cutoff ≤ entry.expression.occurrence.index :=
        entriesFresh entry (by simp)
      have modifiedPrefix :
          baseNodes <+:
            (state.modifyExpressionNode entry.expression modify).nodes :=
        State.modifyExpressionNode_preserves_nodesPrefix_of_fresh
          state baseNodes cutoff entry.expression modify nodesPrefix baseBelow
          headFresh
      apply induction (state := state.modifyExpressionNode entry.expression modify)
        modifiedPrefix
      intro tail member
      exact entriesFresh tail (by simp [member])

/-- Allocating several fresh types advances no occurrence state. -/
theorem freshTypes_occurrenceBoundExtends (count : Nat) (state : State) :
    state.OccurrenceBoundExtends (freshTypes count state).2 := by
  induction count generalizing state with
  | zero => exact .refl state
  | succ count induction =>
      exact (State.OccurrenceBoundExtends.fresh state).trans
        (induction state.fresh.2)

@[simp] theorem freshTypes_nodes (count : Nat) (state : State) :
    (freshTypes count state).2.nodes = state.nodes := by
  induction count generalizing state with
  | zero => rfl
  | succ count induction =>
      simpa [freshTypes, State.fresh] using induction state.fresh.2

@[simp] theorem freshTypes_nextOccurrence (count : Nat) (state : State) :
    (freshTypes count state).2.nextOccurrence = state.nextOccurrence := by
  induction count generalizing state with
  | zero => rfl
  | succ count induction =>
      simpa [freshTypes, State.fresh] using induction state.fresh.2

/-- Freshening a data-constructor instantiation advances no occurrence state. -/
theorem freshDataConstructorInstantiation_occurrenceBoundExtends
    (dataType : ProgramDataSignature)
    (constructor : ProgramDataConstructorSignature) (state : State) :
    state.OccurrenceBoundExtends
      (freshDataConstructorInstantiation dataType constructor state).2 := by
  let step : List Ty × State → TypeParameterId → List Ty × State :=
    fun result _ =>
      (result.1 ++ [result.2.fresh.1], result.2.fresh.2)
  have foldExtends (parameters : List TypeParameterId)
      (accumulator : List Ty × State) :
      accumulator.2.OccurrenceBoundExtends
        (parameters.foldl step accumulator).2 := by
    induction parameters generalizing accumulator with
    | nil => exact .refl accumulator.2
    | cons parameter parameters induction =>
        simp only [List.foldl_cons]
        exact (State.OccurrenceBoundExtends.fresh accumulator.2).trans
          (induction (step accumulator parameter))
  unfold freshDataConstructorInstantiation
  exact foldExtends dataType.parameters ([], state)

@[simp] theorem freshDataConstructorInstantiation_nodes
    (dataType : ProgramDataSignature)
    (constructor : ProgramDataConstructorSignature) (state : State) :
    (freshDataConstructorInstantiation dataType constructor state).2.nodes =
      state.nodes := by
  let step : List Ty × State → TypeParameterId → List Ty × State :=
    fun result _ =>
      (result.1 ++ [result.2.fresh.1], result.2.fresh.2)
  have foldEq (parameters : List TypeParameterId)
      (accumulator : List Ty × State) :
      (parameters.foldl step accumulator).2.nodes =
        accumulator.2.nodes := by
    induction parameters generalizing accumulator with
    | nil => rfl
    | cons parameter parameters induction =>
        simp only [List.foldl_cons]
        simpa [step, State.fresh] using
          induction (step accumulator parameter)
  unfold freshDataConstructorInstantiation
  exact foldEq dataType.parameters ([], state)

@[simp] theorem freshDataConstructorInstantiation_nextOccurrence
    (dataType : ProgramDataSignature)
    (constructor : ProgramDataConstructorSignature) (state : State) :
    (freshDataConstructorInstantiation dataType constructor state).2.nextOccurrence =
      state.nextOccurrence := by
  let step : List Ty × State → TypeParameterId → List Ty × State :=
    fun result _ =>
      (result.1 ++ [result.2.fresh.1], result.2.fresh.2)
  have foldEq (parameters : List TypeParameterId)
      (accumulator : List Ty × State) :
      (parameters.foldl step accumulator).2.nextOccurrence =
        accumulator.2.nextOccurrence := by
    induction parameters generalizing accumulator with
    | nil => rfl
    | cons parameter parameters induction =>
        simp only [List.foldl_cons]
        simpa [step, State.fresh] using
          induction (step accumulator parameter)
  unfold freshDataConstructorInstantiation
  exact foldEq dataType.parameters ([], state)

/-- Lambda-parameter binding changes lexical and type-inference state only. -/
theorem bindLambdaParameters_occurrenceState_eq
    {context : Context} {parameters : List Syntax.LambdaParameter}
    {index : Nat} {seen : List String} {state : State}
    {result : List TypedBinder × List Ty × State}
    (success : bindLambdaParameters context parameters index seen state =
      .ok result) :
    result.2.2.nodes = state.nodes ∧
      result.2.2.nextOccurrence = state.nextOccurrence := by
  induction parameters generalizing index seen state result with
  | nil =>
      simp only [bindLambdaParameters] at success
      injection success with resultEq
      subst result
      exact ⟨rfl, rfl⟩
  | cons parameter rest induction =>
      cases parameterValue : parameter.value with
      | error =>
          simp [bindLambdaParameters, parameterValue, bind, Except.bind]
            at success
      | inferred name =>
          simp only [bindLambdaParameters, parameterValue] at success
          simp only [bind, Except.bind] at success
          repeat' first | split at success
          all_goals try simp_all only [except_pure_eq_ok]
          all_goals try simp_all
          all_goals
            first
            | subst result
            | (change Except.ok _ = Except.ok result at success
               injection success with resultEq
               subst result)
            subst_vars
            have tailEq := induction _ _ _ (by assumption)
            simpa [State.fresh, State.allocateBinder] using tailEq
      | typed marker name sourceType =>
          simp only [bindLambdaParameters, parameterValue] at success
          cases typeResult : resolveSourceType context sourceType with
          | error error =>
              simp [typeResult, bind, Except.bind] at success
          | ok type =>
              simp only [typeResult, bind, Except.bind] at success
              repeat' first | split at success
              all_goals try simp_all only [except_pure_eq_ok]
              all_goals try simp_all
              all_goals
                first
                | subst result
                | (change Except.ok _ = Except.ok result at success
                   injection success with resultEq
                   subst result)
                subst_vars
                have tailEq := induction _ _ _ (by assumption)
                simpa [State.allocateBinder] using tailEq

/-- Lambda-parameter binding preserves the occurrence bound. -/
theorem bindLambdaParameters_occurrenceBoundExtends
    {context : Context} {parameters : List Syntax.LambdaParameter}
    {index : Nat} {seen : List String} {state : State}
    {result : List TypedBinder × List Ty × State}
    (success : bindLambdaParameters context parameters index seen state =
      .ok result) :
    state.OccurrenceBoundExtends result.2.2 := by
  have exactState := bindLambdaParameters_occurrenceState_eq success
  exact .of_nodes_eq_nextOccurrence_eq exactState.1 exactState.2

private def PreservesOccurrenceState {alpha : Type}
    (stateOf : alpha → State) (initial : State)
    (computation : Except Error alpha) : Prop :=
  ∀ result, computation = .ok result →
    (stateOf result).nodes = initial.nodes ∧
      (stateOf result).nextOccurrence = initial.nextOccurrence

/-- Match-pattern traversal never allocates a source occurrence. -/
private theorem inferMatchPatternFlatFuel_preserves_occurrenceState
    (fuel : Nat) (context : Context) (pattern : Syntax.Pattern)
    (expected : Ty) (seen : List String) (state : State) :
    PreservesOccurrenceState InferredPattern.state state
      (inferMatchPatternFlatFuel fuel context pattern expected seen state) := by
  apply inferMatchPatternFlatFuel.induct context
      (motive1 := fun fuel pattern expected seen state =>
        PreservesOccurrenceState InferredPattern.state state
          (inferMatchPatternFlatFuel fuel context pattern expected seen state))
      (motive2 := fun fuel patterns expected seen state =>
        PreservesOccurrenceState InferredPatterns.state state
          (inferMatchPatternsFlatFuel fuel context patterns expected seen state))
  all_goals
    intros
    unfold PreservesOccurrenceState at *
    intro result success
    simp_all [inferMatchPatternFlatFuel, inferMatchPatternsFlatFuel,
      bind, Except.bind]
    repeat' first | split at success
    all_goals try cases success
    all_goals try have exactState :=
      unify_occurrenceState_eq (by assumption)
    all_goals try specialize ih1 _ _ _ heq
    all_goals try specialize ih1 _ _ heq
    all_goals try simp_all [State.fresh, State.addRequirementWithId,
      State.allocateBinder, bind, Except.bind]
    all_goals grind [unify_occurrenceState_eq,
      freshDataConstructorInstantiation_nodes,
      freshDataConstructorInstantiation_nextOccurrence,
      freshTypes_nodes, freshTypes_nextOccurrence]

/-- The public match-pattern wrapper inherits exact occurrence state from its
flat traversal. -/
theorem inferMatchPatternFuel_occurrenceState_eq
    {fuel : Nat} {context : Context} {pattern : Syntax.Pattern}
    {expected : Ty} {state : State} {result : TypedMatchPattern × State}
    (success : inferMatchPatternFuel fuel context pattern expected state =
      .ok result) :
    result.2.nodes = state.nodes ∧
      result.2.nextOccurrence = state.nextOccurrence := by
  unfold inferMatchPatternFuel at success
  cases flatResult :
      inferMatchPatternFlatFuel fuel context pattern expected [] state with
  | error error => simp [flatResult, bind, Except.bind] at success
  | ok inferred =>
      simp only [flatResult, bind, Except.bind] at success
      change Except.ok ({
        source := inferred.source
        type := inferred.state.resolve expected
        resolution := inferred.resolution
        requirements := inferred.requirements
      }, inferred.state) = Except.ok result at success
      injection success with resultEq
      subst result
      exact inferMatchPatternFlatFuel_preserves_occurrenceState fuel context
        pattern expected [] state inferred flatResult

/-- Match-pattern inference preserves the occurrence bound. -/
theorem inferMatchPatternFuel_occurrenceBoundExtends
    {fuel : Nat} {context : Context} {pattern : Syntax.Pattern}
    {expected : Ty} {state : State} {result : TypedMatchPattern × State}
    (success : inferMatchPatternFuel fuel context pattern expected state =
      .ok result) :
    state.OccurrenceBoundExtends result.2 := by
  have exactState := inferMatchPatternFuel_occurrenceState_eq success
  exact .of_nodes_eq_nextOccurrence_eq exactState.1 exactState.2

/-- Expression recording appends one node and therefore retains any older
node prefix. -/
private theorem recordExpression_preserves_nodesPrefix
    (source : Syntax.Expr) (expression : InferredExpression)
    (form : ExpressionForm) (requirements : List RequirementId)
    (coercions : List CoercionStep) (state : State)
    {localSchemeInstantiationStart : Option Nat}
    {baseNodes : List Node} (nodesPrefix : baseNodes <+: state.nodes) :
    baseNodes <+:
      (recordExpression source expression form requirements coercions state
        localSchemeInstantiationStart).2.nodes := by
  exact nodesPrefix.trans (State.recordNode_nodesPrefix state _)

/-- Recording one expression is safe once its identity has already been
allocated below the current occurrence bound. -/
theorem recordExpression_occurrenceBoundExtends
    (source : Syntax.Expr) (expression : InferredExpression)
    (form : ExpressionForm) (requirements : List RequirementId)
    (coercions : List CoercionStep) (state : State)
    {localSchemeInstantiationStart : Option Nat}
    (idBelow : expression.id.occurrence.index < state.nextOccurrence) :
    state.OccurrenceBoundExtends
      (recordExpression source expression form requirements coercions state
        localSchemeInstantiationStart).2 := by
  unfold recordExpression
  exact State.OccurrenceBoundExtends.recordNode state _ idBelow

/-- Expected-type fitting followed by recording preserves the occurrence
bound for a previously allocated expression identity. -/
theorem recordExpressionWithExpected_occurrenceBoundExtends
    {context : Context} {source : Syntax.Expr} {id : ExpressionId}
    {type : Ty} {form : ExpressionForm} {requirements : List RequirementId}
    {expected : Option Ty} {state : State}
    {localSchemeInstantiationStart : Option Nat}
    {result : InferredExpression × State}
    (success : recordExpressionWithExpected context source id type form
      requirements expected state localSchemeInstantiationStart = .ok result)
    (idBelow : id.occurrence.index < state.nextOccurrence) :
    state.OccurrenceBoundExtends result.2 := by
  unfold recordExpressionWithExpected at success
  cases fittedResult : withExpected context state { id, type } expected with
  | error error => simp [fittedResult, bind, Except.bind] at success
  | ok fitted =>
      simp only [fittedResult, bind, Except.bind] at success
      change Except.ok _ = Except.ok result at success
      injection success with resultEq
      subst result
      have fittedExtends := withExpected_occurrenceBoundExtends fittedResult
      have fittedId : fitted.expression.id = id := by
        simpa using withExpected_success_expression_id fittedResult
      have fittedBelow :
          fitted.expression.id.occurrence.index <
            fitted.state.nextOccurrence := by
        rw [fittedId]
        exact Nat.lt_of_lt_of_le idBelow fittedExtends.nextOccurrence_le
      exact fittedExtends.trans
        (recordExpression_occurrenceBoundExtends source fitted.expression form
          (requirements ++ coercionRequirements fitted.coercions)
          fitted.coercions fitted.state fittedBelow
          (localSchemeInstantiationStart := localSchemeInstantiationStart))

/-- Invert successful expected-type recording into the exact fit result and
the exact expression node appended to that fit state's node table. -/
theorem recordExpressionWithExpected_success_record
    {context : Context} {source : Syntax.Expr} {id : ExpressionId}
    {type : Ty} {form : ExpressionForm} {requirements : List RequirementId}
    {expected : Option Ty} {state : State}
    {localSchemeInstantiationStart : Option Nat}
    {result : InferredExpression × State}
    (success : recordExpressionWithExpected context source id type form
      requirements expected state localSchemeInstantiationStart = .ok result) :
    ∃ fitted,
      withExpected context state { id, type } expected = .ok fitted ∧
      result.1 = fitted.expression ∧
      result.2 = fitted.state.recordNode (.expression {
        id := fitted.expression.id
        span := source.span
        type := fitted.expression.type
        form
        requirements := requirements ++
          coercionRequirements fitted.coercions
        coercions := fitted.coercions
        localSchemeInstantiationStart
      }) := by
  unfold recordExpressionWithExpected at success
  cases fittedResult : withExpected context state { id, type } expected with
  | error error => simp [fittedResult, bind, Except.bind] at success
  | ok fitted =>
      simp only [fittedResult, bind, Except.bind] at success
      change Except.ok _ = Except.ok result at success
      injection success with resultEq
      subst result
      exact ⟨fitted, rfl, rfl, rfl⟩

/-- The inversion above exposes the appended-node equation without requiring
clients to unfold either recording helper. -/
theorem recordExpressionWithExpected_success_nodes
    {context : Context} {source : Syntax.Expr} {id : ExpressionId}
    {type : Ty} {form : ExpressionForm} {requirements : List RequirementId}
    {expected : Option Ty} {state : State}
    {localSchemeInstantiationStart : Option Nat}
    {result : InferredExpression × State}
    (success : recordExpressionWithExpected context source id type form
      requirements expected state localSchemeInstantiationStart = .ok result) :
    ∃ fitted,
      withExpected context state { id, type } expected = .ok fitted ∧
      result.1 = fitted.expression ∧
      result.2.nodes = fitted.state.nodes ++ [.expression {
        id := fitted.expression.id
        span := source.span
        type := fitted.expression.type
        form
        requirements := requirements ++
          coercionRequirements fitted.coercions
        coercions := fitted.coercions
        localSchemeInstantiationStart
      }] := by
  obtain ⟨fitted, fittedSuccess, resultExpression, resultState⟩ :=
    recordExpressionWithExpected_success_record success
  refine ⟨fitted, fittedSuccess, resultExpression, ?_⟩
  rw [resultState]
  exact State.recordNode_nodes _ _

/-- Expected-type recording preserves every node prefix visible before
fitting, then appends the newly recorded expression node. -/
private theorem recordExpressionWithExpected_preserves_nodesPrefix
    {context : Context} {source : Syntax.Expr} {id : ExpressionId}
    {type : Ty} {form : ExpressionForm} {requirements : List RequirementId}
    {expected : Option Ty} {state : State}
    {localSchemeInstantiationStart : Option Nat}
    {result : InferredExpression × State} {baseNodes : List Node}
    (success : recordExpressionWithExpected context source id type form
      requirements expected state localSchemeInstantiationStart = .ok result)
    (nodesPrefix : baseNodes <+: state.nodes) :
    baseNodes <+: result.2.nodes := by
  obtain ⟨fitted, fittedSuccess, _, resultState⟩ :=
    recordExpressionWithExpected_success_record success
  rw [resultState]
  exact recordExpression_preserves_nodesPrefix source fitted.expression form
    (requirements ++ coercionRequirements fitted.coercions) fitted.coercions
    fitted.state (withExpected_preserves_nodesPrefix fittedSuccess nodesPrefix)
    (localSchemeInstantiationStart := localSchemeInstantiationStart)

/-- Successful recording retains the caller-supplied local-instantiation
allocator start on the exact expression node returned to the traversal. -/
theorem recordExpressionWithExpected_success_localSchemeInstantiationStart
    {context : Context} {source : Syntax.Expr} {id : ExpressionId}
    {type : Ty} {form : ExpressionForm} {requirements : List RequirementId}
    {expected : Option Ty} {state : State}
    {localSchemeInstantiationStart : Option Nat}
    {result : InferredExpression × State}
    (success : recordExpressionWithExpected context source id type form
      requirements expected state localSchemeInstantiationStart = .ok result) :
    ∃ node,
      .expression node ∈ result.2.nodes ∧
      node.id = result.1.id ∧
      node.localSchemeInstantiationStart = localSchemeInstantiationStart := by
  obtain ⟨fitted, _, resultExpression, resultNodes⟩ :=
    recordExpressionWithExpected_success_nodes success
  let node : ExpressionNode := {
    id := fitted.expression.id
    span := source.span
    type := fitted.expression.type
    form
    requirements := requirements ++
      coercionRequirements fitted.coercions
    coercions := fitted.coercions
    localSchemeInstantiationStart
  }
  refine ⟨node, ?_, ?_, rfl⟩
  · rw [resultNodes]
    simp [node]
  · rw [resultExpression]

/-- Expected-type recording returns the occurrence identity supplied by its
caller, regardless of whether fitting chose unification or coercion. -/
theorem recordExpressionWithExpected_success_id
    {context : Context} {source : Syntax.Expr} {id : ExpressionId}
    {type : Ty} {form : ExpressionForm} {requirements : List RequirementId}
    {expected : Option Ty} {state : State}
    {localSchemeInstantiationStart : Option Nat}
    {result : InferredExpression × State}
    (success : recordExpressionWithExpected context source id type form
      requirements expected state localSchemeInstantiationStart = .ok result) :
    result.1.id = id := by
  obtain ⟨fitted, fittedSuccess, resultExpression, _⟩ :=
    recordExpressionWithExpected_success_record success
  rw [resultExpression]
  exact withExpected_success_expression_id fittedSuccess

/-- Expected-type recording allocates no new occurrence identity; its root ID
was allocated by the enclosing traversal. -/
theorem recordExpressionWithExpected_success_nextOccurrence
    {context : Context} {source : Syntax.Expr} {id : ExpressionId}
    {type : Ty} {form : ExpressionForm} {requirements : List RequirementId}
    {expected : Option Ty} {state : State}
    {localSchemeInstantiationStart : Option Nat}
    {result : InferredExpression × State}
    (success : recordExpressionWithExpected context source id type form
      requirements expected state localSchemeInstantiationStart = .ok result) :
    result.2.nextOccurrence = state.nextOccurrence := by
  obtain ⟨fitted, fittedSuccess, _, resultState⟩ :=
    recordExpressionWithExpected_success_record success
  rw [resultState]
  change fitted.state.nextOccurrence = state.nextOccurrence
  exact (withExpected_occurrenceState_eq fittedSuccess).2

/-- Recording a selected declaration call preserves occurrence allocation
provided the call-result identity was allocated before the supplied state. -/
theorem recordSelectedCallResult_occurrenceBoundExtends
    (source callee : Syntax.Expr) (name : String)
    (arguments : List InferredExpression) (attempt : CandidateAttemptResult)
    (result : InferredExpression) (trailingCoercions : List CoercionStep)
    (state : State)
    (resultBelow : result.id.occurrence.index < state.nextOccurrence) :
    state.OccurrenceBoundExtends
      (recordSelectedCallResult source callee name arguments attempt result
        trailingCoercions state).2 := by
  let attachedState :=
    attachExpressionCoercions state attempt.argumentCoercions
  have attachedExtends : state.OccurrenceBoundExtends attachedState :=
    attachExpressionCoercions_occurrenceBoundExtends
      state attempt.argumentCoercions
  let allocation := attachedState.allocateExpressionId
  have allocatedExtends :
      attachedState.OccurrenceBoundExtends allocation.2 :=
    State.OccurrenceBoundExtends.allocateExpressionId attachedState
  let calleeExpression : InferredExpression := {
    id := allocation.1
    type := allocation.2.resolve attempt.instantiation.type
  }
  have calleeBelow :
      calleeExpression.id.occurrence.index < allocation.2.nextOccurrence := by
    exact State.allocateExpressionId_index_lt_nextOccurrence attachedState
  let calleeRecord := recordExpression callee calleeExpression
    (.reference name (.declaration attempt.instantiation)) [] [] allocation.2
  have calleeExtends :
      allocation.2.OccurrenceBoundExtends calleeRecord.2 :=
    recordExpression_occurrenceBoundExtends callee calleeExpression
      (.reference name (.declaration attempt.instantiation)) [] [] allocation.2
      calleeBelow
  have beforeResult :=
    attachedExtends.trans (allocatedExtends.trans calleeExtends)
  have resultBelowFinal :
      result.id.occurrence.index < calleeRecord.2.nextOccurrence :=
    Nat.lt_of_lt_of_le resultBelow beforeResult.nextOccurrence_le
  change state.OccurrenceBoundExtends
    (recordExpression source result
      (.call allocation.1 (arguments.map (fun argument => argument.id))
        (.declaration attempt.instantiation))
      (coercionRequirements attempt.callCoercions ++
        attempt.signatureRequirements ++
        coercionRequirements trailingCoercions)
      (attempt.callCoercions ++ trailingCoercions) calleeRecord.2).2
  exact beforeResult.trans
    (recordExpression_occurrenceBoundExtends source result _ _ _ _
      resultBelowFinal)

/-- The ordinary selected-call wrapper inherits the result-recording bound. -/
theorem recordSelectedCall_occurrenceBoundExtends
    (source callee : Syntax.Expr) (name : String)
    (arguments : List InferredExpression) (attempt : CandidateAttemptResult)
    (resultBelow :
      attempt.result.id.occurrence.index < attempt.state.nextOccurrence) :
    attempt.state.OccurrenceBoundExtends
      (recordSelectedCall source callee name arguments attempt).2 := by
  exact recordSelectedCallResult_occurrenceBoundExtends
    source callee name arguments attempt attempt.result [] attempt.state
    resultBelow

/-- Recording an indirect call preserves the occurrence bound once the call
identity returned by application fitting is known to be allocated. -/
theorem recordIndirectCall_occurrenceBoundExtends
    (source : Syntax.Expr) (callee : InferredExpression)
    (arguments : List InferredExpression) (result : IndirectApplicationResult)
    (resultBelow :
      result.result.id.occurrence.index < result.state.nextOccurrence) :
    result.state.OccurrenceBoundExtends
      (recordIndirectCall source callee arguments result).2 := by
  unfold recordIndirectCall
  exact recordExpression_occurrenceBoundExtends _ _ _ _ _ _ resultBelow

/-- Indirect-call recording only appends its outer call node. -/
private theorem recordIndirectCall_preserves_nodesPrefix
    (source : Syntax.Expr) (callee : InferredExpression)
    (arguments : List InferredExpression) (result : IndirectApplicationResult)
    {baseNodes : List Node}
    (nodesPrefix : baseNodes <+: result.state.nodes) :
    baseNodes <+: (recordIndirectCall source callee arguments result).2.nodes := by
  unfold recordIndirectCall
  exact recordExpression_preserves_nodesPrefix _ _ _ _ _ _ nodesPrefix

/-- Selected-call recording retains any exact older prefix when every delayed
argument-coercion target is fresh relative to that prefix. -/
theorem recordSelectedCallResult_preserves_nodesPrefix_of_fresh
    (source callee : Syntax.Expr) (name : String)
    (arguments : List InferredExpression) (attempt : CandidateAttemptResult)
    (result : InferredExpression) (trailingCoercions : List CoercionStep)
    (state : State) (baseNodes : List Node) (cutoff : Nat)
    (nodesPrefix : baseNodes <+: state.nodes)
    (baseBelow :
      ∀ node ∈ baseNodes, node.occurrenceId.index < cutoff)
    (entriesFresh : ∀ entry ∈ attempt.argumentCoercions,
      cutoff ≤ entry.expression.occurrence.index) :
    baseNodes <+:
      (recordSelectedCallResult source callee name arguments attempt result
        trailingCoercions state).2.nodes := by
  let attachedState :=
    attachExpressionCoercions state attempt.argumentCoercions
  have attachedPrefix : baseNodes <+: attachedState.nodes :=
    attachExpressionCoercions_preserves_nodesPrefix_of_fresh
      state attempt.argumentCoercions baseNodes cutoff nodesPrefix baseBelow
      entriesFresh
  let allocation := attachedState.allocateExpressionId
  have allocationNodes : allocation.2.nodes = attachedState.nodes := by
    rfl
  let calleeExpression : InferredExpression := {
    id := allocation.1
    type := allocation.2.resolve attempt.instantiation.type
  }
  let calleeRecord := recordExpression callee calleeExpression
    (.reference name (.declaration attempt.instantiation)) [] [] allocation.2
  have calleePrefix : baseNodes <+: calleeRecord.2.nodes := by
    exact (allocationNodes ▸ attachedPrefix).trans
      (State.recordNode_nodesPrefix allocation.2 (.expression {
        id := calleeExpression.id
        span := callee.span
        type := calleeExpression.type
        form := .reference name (.declaration attempt.instantiation)
      }))
  change baseNodes <+:
    (recordExpression source result
      (.call allocation.1 (arguments.map (fun argument => argument.id))
        (.declaration attempt.instantiation))
      (coercionRequirements attempt.callCoercions ++
        attempt.signatureRequirements ++
        coercionRequirements trailingCoercions)
      (attempt.callCoercions ++ trailingCoercions) calleeRecord.2).2.nodes
  exact calleePrefix.trans (State.recordNode_nodesPrefix calleeRecord.2 _)

/-- The ordinary selected-call wrapper inherits the anchored prefix theorem;
its only potentially destructive step is coercion attachment to fresh argument
occurrences. -/
private theorem recordSelectedCall_preserves_nodesPrefix_of_fresh
    (source callee : Syntax.Expr) (name : String)
    (arguments : List InferredExpression) (attempt : CandidateAttemptResult)
    (baseNodes : List Node) (cutoff : Nat)
    (nodesPrefix : baseNodes <+: attempt.state.nodes)
    (baseBelow :
      ∀ node ∈ baseNodes, node.occurrenceId.index < cutoff)
    (entriesFresh : ∀ entry ∈ attempt.argumentCoercions,
      cutoff ≤ entry.expression.occurrence.index) :
    baseNodes <+:
      (recordSelectedCall source callee name arguments attempt).2.nodes := by
  unfold recordSelectedCall
  exact recordSelectedCallResult_preserves_nodesPrefix_of_fresh
    source callee name arguments attempt attempt.result [] attempt.state
    baseNodes cutoff nodesPrefix baseBelow entriesFresh

/-- Invert selected-call recording into the exact synthetic callee node and
the exact call node appended after coercion attachment. -/
theorem recordSelectedCallResult_success_nodes
    {source callee : Syntax.Expr} {name : String}
    {arguments : List InferredExpression} {attempt : CandidateAttemptResult}
    {result : InferredExpression} {trailingCoercions : List CoercionStep}
    {state : State} {recorded : InferredExpression × State}
    (success : recordSelectedCallResult source callee name arguments attempt
      result trailingCoercions state = recorded) :
    recorded.1 = result ∧
      recorded.2.nodes =
        let attachedState :=
          attachExpressionCoercions state attempt.argumentCoercions
        let allocation := attachedState.allocateExpressionId
        let calleeExpression : InferredExpression := {
          id := allocation.1
          type := allocation.2.resolve attempt.instantiation.type
        }
        attachedState.nodes ++ [
          .expression {
            id := calleeExpression.id
            span := callee.span
            type := calleeExpression.type
            form := .reference name (.declaration attempt.instantiation)
          },
          .expression {
            id := result.id
            span := source.span
            type := result.type
            form := .call allocation.1
              (arguments.map (fun argument => argument.id))
              (.declaration attempt.instantiation)
            requirements :=
              coercionRequirements attempt.callCoercions ++
                attempt.signatureRequirements ++
                coercionRequirements trailingCoercions
            coercions := attempt.callCoercions ++ trailingCoercions
          }
        ] := by
  subst recorded
  simp [recordSelectedCallResult, recordExpression, State.recordNode,
    List.append_assoc]

/-- Selected-call recording allocates exactly the synthetic callee occurrence;
the call occurrence itself was allocated by the enclosing traversal. -/
@[simp] theorem recordSelectedCallResult_nextOccurrence
    (source callee : Syntax.Expr) (name : String)
    (arguments : List InferredExpression) (attempt : CandidateAttemptResult)
    (result : InferredExpression) (trailingCoercions : List CoercionStep)
    (state : State) :
    (recordSelectedCallResult source callee name arguments attempt result
      trailingCoercions state).2.nextOccurrence = state.nextOccurrence + 1 := by
  unfold recordSelectedCallResult recordExpression
  simp only [State.recordNode_nextOccurrence,
    State.allocateExpressionId_nextOccurrence,
    attachExpressionCoercions_nextOccurrence]

@[simp] theorem recordSelectedCallResult_fst
    (source callee : Syntax.Expr) (name : String)
    (arguments : List InferredExpression) (attempt : CandidateAttemptResult)
    (result : InferredExpression) (trailingCoercions : List CoercionStep)
    (state : State) :
    (recordSelectedCallResult source callee name arguments attempt result
      trailingCoercions state).1 = result := by
  simp [recordSelectedCallResult, recordExpression]

@[simp] theorem recordSelectedCall_fst
    (source callee : Syntax.Expr) (name : String)
    (arguments : List InferredExpression) (attempt : CandidateAttemptResult) :
    (recordSelectedCall source callee name arguments attempt).1 =
      attempt.result := by
  simp [recordSelectedCall]

@[simp] theorem recordSelectedCall_nextOccurrence
    (source callee : Syntax.Expr) (name : String)
    (arguments : List InferredExpression) (attempt : CandidateAttemptResult) :
    (recordSelectedCall source callee name arguments attempt).2.nextOccurrence =
      attempt.state.nextOccurrence + 1 := by
  unfold recordSelectedCall
  exact recordSelectedCallResult_nextOccurrence source callee name arguments
    attempt attempt.result [] attempt.state

@[simp] theorem recordIndirectCall_fst
    (source : Syntax.Expr) (callee : InferredExpression)
    (arguments : List InferredExpression) (result : IndirectApplicationResult) :
    (recordIndirectCall source callee arguments result).1 = result.result := by
  simp [recordIndirectCall, recordExpression, State.recordNode]

@[simp] theorem recordIndirectCall_nextOccurrence
    (source : Syntax.Expr) (callee : InferredExpression)
    (arguments : List InferredExpression) (result : IndirectApplicationResult) :
    (recordIndirectCall source callee arguments result).2.nextOccurrence =
      result.state.nextOccurrence := by
  unfold recordIndirectCall recordExpression
  exact State.recordNode_nextOccurrence _ _

/-- Builtin-function argument unification allocates no source occurrences. -/
theorem unifyBuiltinFunctionArgumentsEqual_occurrenceState_eq
    {arguments : List InferredExpression} {parameters : List Ty}
    {state next : State}
    (success : unifyBuiltinFunctionArgumentsEqual arguments parameters state =
      .ok next) :
    next.nodes = state.nodes ∧
      next.nextOccurrence = state.nextOccurrence := by
  induction arguments generalizing parameters state next with
  | nil =>
      simp only [unifyBuiltinFunctionArgumentsEqual] at success
      injection success with nextEq
      subst next
      exact ⟨rfl, rfl⟩
  | cons argument arguments induction =>
      cases parameters with
      | nil =>
          simp only [unifyBuiltinFunctionArgumentsEqual] at success
          injection success with nextEq
          subst next
          exact ⟨rfl, rfl⟩
      | cons parameter parameters =>
          simp only [unifyBuiltinFunctionArgumentsEqual] at success
          cases unifyResult : unify state argument.type parameter with
          | error error =>
              simp [unifyResult, bind, Except.bind] at success
          | ok unifiedState =>
              simp only [unifyResult, bind, Except.bind] at success
              have headEq := unify_occurrenceState_eq unifyResult
              have tailEq := induction success
              exact ⟨tailEq.1.trans headEq.1, tailEq.2.trans headEq.2⟩

/-- Builtin argument unification retains every node prefix visible before the
first argument is checked. -/
private theorem unifyBuiltinFunctionArgumentsEqual_preserves_nodesPrefix
    {arguments : List InferredExpression} {parameters : List Ty}
    {state next : State} {baseNodes : List Node}
    (success : unifyBuiltinFunctionArgumentsEqual arguments parameters state =
      .ok next)
    (nodesPrefix : baseNodes <+: state.nodes) :
    baseNodes <+: next.nodes := by
  rw [(unifyBuiltinFunctionArgumentsEqual_occurrenceState_eq success).1]
  exact nodesPrefix

/-- Builtin-function argument unification preserves the occurrence bound. -/
theorem unifyBuiltinFunctionArgumentsEqual_occurrenceBoundExtends
    {arguments : List InferredExpression} {parameters : List Ty}
    {state next : State}
    (success : unifyBuiltinFunctionArgumentsEqual arguments parameters state =
      .ok next) :
    state.OccurrenceBoundExtends next := by
  have exactState :=
    unifyBuiltinFunctionArgumentsEqual_occurrenceState_eq success
  exact .of_nodes_eq_nextOccurrence_eq exactState.1 exactState.2

/-- A trait method's call keeps the node table and the occurrence allocator until it records its
node, at the method's own fresh types: its fresh types, its arguments' unification and its
requirements change neither. -/
theorem recordTraitMethodCall_record
    {context : Context} {source : Syntax.Expr} {call : ExpressionId}
    {signature : ProgramTraitSignature} {method : ProgramTraitMethodSignature}
    {arguments : List InferredExpression} {expected : Option Ty} {state : State}
    {result : InferredExpression × State}
    (success : recordTraitMethodCall context source call signature method arguments expected
      state = .ok result) :
    ∃ type requirements before,
      before.nodes = state.nodes ∧ before.nextOccurrence = state.nextOccurrence ∧
      recordExpressionWithExpected context source call type
        (.methodCall signature.id method.name (freshMethodCallArguments signature method state).2.1
          (arguments.map (·.id))) requirements expected before = .ok result := by
  obtain ⟨traitArguments, methodArguments, freshState, predicates, unifiedState, freshEq, _, _,
    unified, recorded⟩ := recordTraitMethodCall_ok success
  have frame : ArgumentHintsFrame state
      (signature.parameters.length + method.typeParameters.length)
      (traitArguments ++ methodArguments) freshState := by
    have frame := freshMethodCallArguments_frame signature method state
    rw [freshEq] at frame
    exact frame
  have unifiedEq := unifyBuiltinFunctionArgumentsEqual_occurrenceState_eq unified
  refine ⟨_, _, _, ?_, ?_, by rw [freshEq]; exact recorded⟩
  · rw [State.addRequirementsWithIds_nodes, unifiedEq.1]
    exact argumentHints_start_field State.nodes (fun _ => rfl) frame.start_eq
  · rw [State.addRequirementsWithIds_nextOccurrence, unifiedEq.2]
    exact argumentHints_start_field State.nextOccurrence (fun _ => rfl) frame.start_eq

/-- Recording a builtin call preserves the occurrence bound once the caller's
call identity is known to have been allocated. -/
theorem recordBuiltinFunctionCall_occurrenceBoundExtends
    {source callee : Syntax.Expr} {name : String}
    {function : BuiltinFunctionId} {arguments : List InferredExpression}
    {call : ExpressionId} {expected : Option Ty} {state : State}
    {result : InferredExpression × State}
    (success : recordBuiltinFunctionCall source callee name function arguments
      call expected state = .ok result)
    (callBelow : call.occurrence.index < state.nextOccurrence) :
    state.OccurrenceBoundExtends result.2 := by
  unfold recordBuiltinFunctionCall at success
  by_cases arity : arguments.length = function.parameterTypes.length
  · simp only [arity, ↓reduceIte, bind, Except.bind] at success
    cases argumentsResult :
        unifyBuiltinFunctionArgumentsEqual arguments function.parameterTypes
          state with
    | error error =>
        simp [argumentsResult, bind, Except.bind] at success
    | ok argumentsState =>
        simp only [argumentsResult, bind, Except.bind] at success
        have argumentsExtends :
            state.OccurrenceBoundExtends argumentsState :=
          unifyBuiltinFunctionArgumentsEqual_occurrenceBoundExtends
            argumentsResult
        cases expected with
        | none =>
            simp only at success
            let fittedState := argumentsState
            have fittedExtends :
                argumentsState.OccurrenceBoundExtends fittedState :=
              .refl _
            let allocation := fittedState.allocateExpressionId
            let calleeExpression : InferredExpression := {
              id := allocation.1
              type := function.type
            }
            let calleeRecord := recordExpression callee calleeExpression
              (.reference name (.builtinFunction function)) [] [] allocation.2
            have allocatedExtends :
                fittedState.OccurrenceBoundExtends allocation.2 :=
              State.OccurrenceBoundExtends.allocateExpressionId fittedState
            have calleeBelow :
                calleeExpression.id.occurrence.index <
                  allocation.2.nextOccurrence :=
              State.allocateExpressionId_index_lt_nextOccurrence fittedState
            have calleeExtends :
                allocation.2.OccurrenceBoundExtends calleeRecord.2 :=
              recordExpression_occurrenceBoundExtends callee calleeExpression
                (.reference name (.builtinFunction function)) [] [] allocation.2
                calleeBelow
            have beforeResult := argumentsExtends.trans
              (fittedExtends.trans (allocatedExtends.trans calleeExtends))
            have resultBelow :
                call.occurrence.index < calleeRecord.2.nextOccurrence :=
              Nat.lt_of_lt_of_le callBelow beforeResult.nextOccurrence_le
            change Except.ok (recordExpression source {
              id := call
              type := calleeRecord.2.resolve function.returnType
            } (.call allocation.1 (arguments.map (fun argument => argument.id))
              (.builtinFunction function)) [] [] calleeRecord.2) =
                Except.ok result at success
            injection success with resultEq
            subst result
            exact beforeResult.trans
              (recordExpression_occurrenceBoundExtends source _ _ [] [] _
                resultBelow)
        | some expectedType =>
            cases expectedResult :
                unify argumentsState function.returnType expectedType with
            | error error =>
                simp [expectedResult, bind, Except.bind] at success
            | ok fittedState =>
                simp only [expectedResult, bind, Except.bind] at success
                have fittedExtends :
                    argumentsState.OccurrenceBoundExtends fittedState :=
                  unify_occurrenceBoundExtends expectedResult
                let allocation := fittedState.allocateExpressionId
                let calleeExpression : InferredExpression := {
                  id := allocation.1
                  type := function.type
                }
                let calleeRecord := recordExpression callee calleeExpression
                  (.reference name (.builtinFunction function)) [] []
                    allocation.2
                have allocatedExtends :
                    fittedState.OccurrenceBoundExtends allocation.2 :=
                  State.OccurrenceBoundExtends.allocateExpressionId fittedState
                have calleeBelow :
                    calleeExpression.id.occurrence.index <
                      allocation.2.nextOccurrence :=
                  State.allocateExpressionId_index_lt_nextOccurrence fittedState
                have calleeExtends :
                    allocation.2.OccurrenceBoundExtends calleeRecord.2 :=
                  recordExpression_occurrenceBoundExtends callee calleeExpression
                    (.reference name (.builtinFunction function)) [] []
                    allocation.2 calleeBelow
                have beforeResult := argumentsExtends.trans
                  (fittedExtends.trans (allocatedExtends.trans calleeExtends))
                have resultBelow :
                    call.occurrence.index < calleeRecord.2.nextOccurrence :=
                  Nat.lt_of_lt_of_le callBelow beforeResult.nextOccurrence_le
                change Except.ok (recordExpression source {
                  id := call
                  type := calleeRecord.2.resolve function.returnType
                } (.call allocation.1
                  (arguments.map (fun argument => argument.id))
                  (.builtinFunction function)) [] [] calleeRecord.2) =
                    Except.ok result at success
                injection success with resultEq
                subst result
                exact beforeResult.trans
                  (recordExpression_occurrenceBoundExtends source _ _ [] [] _
                    resultBelow)
  · simp [arity, bind, Except.bind] at success

/-- Successful builtin-call recording keeps every input node as an exact
prefix and appends the synthetic callee and outer call nodes. -/
private theorem recordBuiltinFunctionCall_preserves_nodesPrefix
    {source callee : Syntax.Expr} {name : String}
    {function : BuiltinFunctionId} {arguments : List InferredExpression}
    {call : ExpressionId} {expected : Option Ty} {state : State}
    {result : InferredExpression × State} {baseNodes : List Node}
    (success : recordBuiltinFunctionCall source callee name function arguments
      call expected state = .ok result)
    (nodesPrefix : baseNodes <+: state.nodes) :
    baseNodes <+: result.2.nodes := by
  unfold recordBuiltinFunctionCall at success
  by_cases arity : arguments.length = function.parameterTypes.length
  · simp only [arity, ↓reduceIte, bind, Except.bind] at success
    cases argumentsResult :
        unifyBuiltinFunctionArgumentsEqual arguments function.parameterTypes
          state with
    | error error =>
        simp [argumentsResult, bind, Except.bind] at success
    | ok argumentsState =>
        simp only [argumentsResult, bind, Except.bind] at success
        have argumentsPrefix : baseNodes <+: argumentsState.nodes :=
          unifyBuiltinFunctionArgumentsEqual_preserves_nodesPrefix
            argumentsResult nodesPrefix
        cases expected with
        | none =>
            simp only at success
            let fittedState := argumentsState
            have fittedPrefix : baseNodes <+: fittedState.nodes :=
              argumentsPrefix
            let allocation := fittedState.allocateExpressionId
            have allocatedPrefix : baseNodes <+: allocation.2.nodes :=
              allocateExpressionId_preserves_nodesPrefix fittedState
                fittedPrefix
            let calleeExpression : InferredExpression := {
              id := allocation.1
              type := function.type
            }
            let calleeRecord := recordExpression callee calleeExpression
              (.reference name (.builtinFunction function)) [] [] allocation.2
            have calleePrefix : baseNodes <+: calleeRecord.2.nodes :=
              recordExpression_preserves_nodesPrefix callee calleeExpression
                (.reference name (.builtinFunction function)) [] [] allocation.2
                allocatedPrefix
            change Except.ok (recordExpression source {
              id := call
              type := calleeRecord.2.resolve function.returnType
            } (.call allocation.1 (arguments.map (fun argument => argument.id))
              (.builtinFunction function)) [] [] calleeRecord.2) =
                Except.ok result at success
            injection success with resultEq
            subst result
            exact recordExpression_preserves_nodesPrefix source _ _ [] []
              calleeRecord.2 calleePrefix
        | some expectedType =>
            cases expectedResult :
                unify argumentsState function.returnType expectedType with
            | error error =>
                simp [expectedResult, bind, Except.bind] at success
            | ok fittedState =>
                simp only [expectedResult, bind, Except.bind] at success
                have fittedPrefix : baseNodes <+: fittedState.nodes :=
                  unify_preserves_nodesPrefix expectedResult argumentsPrefix
                let allocation := fittedState.allocateExpressionId
                have allocatedPrefix : baseNodes <+: allocation.2.nodes :=
                  allocateExpressionId_preserves_nodesPrefix fittedState
                    fittedPrefix
                let calleeExpression : InferredExpression := {
                  id := allocation.1
                  type := function.type
                }
                let calleeRecord := recordExpression callee calleeExpression
                  (.reference name (.builtinFunction function)) [] []
                    allocation.2
                have calleePrefix : baseNodes <+: calleeRecord.2.nodes :=
                  recordExpression_preserves_nodesPrefix callee calleeExpression
                    (.reference name (.builtinFunction function)) [] []
                    allocation.2 allocatedPrefix
                change Except.ok (recordExpression source {
                  id := call
                  type := calleeRecord.2.resolve function.returnType
                } (.call allocation.1
                  (arguments.map (fun argument => argument.id))
                  (.builtinFunction function)) [] [] calleeRecord.2) =
                    Except.ok result at success
                injection success with resultEq
                subst result
                exact recordExpression_preserves_nodesPrefix source _ _ [] []
                  calleeRecord.2 calleePrefix
  · simp [arity, bind, Except.bind] at success

/-- Invert successful builtin-call recording into the exact synthetic
builtin-reference callee and outer call nodes appended to the input node
table.  The caller-provided call identity is exposed separately by
`recordBuiltinFunctionCall_success_id`. -/
theorem recordBuiltinFunctionCall_success_nodes
    {source callee : Syntax.Expr} {name : String}
    {function : BuiltinFunctionId} {arguments : List InferredExpression}
    {call : ExpressionId} {expected : Option Ty} {state : State}
    {result : InferredExpression × State}
    (success : recordBuiltinFunctionCall source callee name function arguments
      call expected state = .ok result) :
    ∃ calleeId,
      result.2.nodes = state.nodes ++ [
        .expression {
          id := calleeId
          span := callee.span
          type := function.type
          form := .reference name (.builtinFunction function)
        },
        .expression {
          id := result.1.id
          span := source.span
          type := result.1.type
          form := .call calleeId (arguments.map (fun argument => argument.id))
            (.builtinFunction function)
        }
      ] := by
  unfold recordBuiltinFunctionCall at success
  by_cases arity : arguments.length = function.parameterTypes.length
  · simp only [arity, ↓reduceIte, bind, Except.bind] at success
    cases argumentsResult :
        unifyBuiltinFunctionArgumentsEqual arguments function.parameterTypes
          state with
    | error error =>
        simp [argumentsResult, bind, Except.bind] at success
    | ok argumentsState =>
        simp only [argumentsResult, bind, Except.bind] at success
        have argumentsNodes : argumentsState.nodes = state.nodes :=
          (unifyBuiltinFunctionArgumentsEqual_occurrenceState_eq
            argumentsResult).1
        cases expected with
        | none =>
            simp only at success
            let allocation := argumentsState.allocateExpressionId
            let calleeExpression : InferredExpression := {
              id := allocation.1
              type := function.type
            }
            let calleeRecord := recordExpression callee calleeExpression
              (.reference name (.builtinFunction function)) [] [] allocation.2
            change Except.ok (recordExpression source {
              id := call
              type := calleeRecord.2.resolve function.returnType
            } (.call allocation.1
              (arguments.map (fun argument => argument.id))
              (.builtinFunction function)) [] [] calleeRecord.2) =
                Except.ok result at success
            injection success with resultEq
            subst result
            refine ⟨allocation.1, ?_⟩
            simp [allocation, calleeExpression, calleeRecord,
              recordExpression, State.recordNode, argumentsNodes,
              List.append_assoc]
        | some expectedType =>
            cases expectedResult :
                unify argumentsState function.returnType expectedType with
            | error error =>
                simp [expectedResult, bind, Except.bind] at success
            | ok fittedState =>
                simp only [expectedResult, bind, Except.bind] at success
                have fittedNodes : fittedState.nodes = state.nodes :=
                  (unify_occurrenceState_eq expectedResult).1.trans
                    argumentsNodes
                let allocation := fittedState.allocateExpressionId
                let calleeExpression : InferredExpression := {
                  id := allocation.1
                  type := function.type
                }
                let calleeRecord := recordExpression callee calleeExpression
                  (.reference name (.builtinFunction function)) [] []
                    allocation.2
                change Except.ok (recordExpression source {
                  id := call
                  type := calleeRecord.2.resolve function.returnType
                } (.call allocation.1
                  (arguments.map (fun argument => argument.id))
                  (.builtinFunction function)) [] [] calleeRecord.2) =
                    Except.ok result at success
                injection success with resultEq
                subst result
                refine ⟨allocation.1, ?_⟩
                simp [allocation, calleeExpression, calleeRecord,
                  recordExpression, State.recordNode, fittedNodes,
                  List.append_assoc]
  · simp [arity, bind, Except.bind] at success

/-- Successful builtin-call recording returns the caller-allocated call
occurrence. -/
theorem recordBuiltinFunctionCall_success_id
    {source callee : Syntax.Expr} {name : String}
    {function : BuiltinFunctionId} {arguments : List InferredExpression}
    {call : ExpressionId} {expected : Option Ty} {state : State}
    {result : InferredExpression × State}
    (success : recordBuiltinFunctionCall source callee name function arguments
      call expected state = .ok result) :
    result.1.id = call := by
  unfold recordBuiltinFunctionCall at success
  simp_all [bind, Except.bind, recordExpression]
  repeat' first | split at success
  all_goals try cases success
  all_goals simp_all [recordExpression]

theorem recordTraitMethodCall_success_id
    {context : Context} {source : Syntax.Expr} {call : ExpressionId}
    {signature : ProgramTraitSignature} {method : ProgramTraitMethodSignature}
    {arguments : List InferredExpression} {expected : Option Ty} {state : State}
    {result : InferredExpression × State}
    (success : recordTraitMethodCall context source call signature method arguments expected
      state = .ok result) :
    result.1.id = call := by
  obtain ⟨_, _, _, _, _, recorded⟩ := recordTraitMethodCall_record success
  exact recordExpressionWithExpected_success_id recorded

theorem recordTraitMethodCall_success_nextOccurrence
    {context : Context} {source : Syntax.Expr} {call : ExpressionId}
    {signature : ProgramTraitSignature} {method : ProgramTraitMethodSignature}
    {arguments : List InferredExpression} {expected : Option Ty} {state : State}
    {result : InferredExpression × State}
    (success : recordTraitMethodCall context source call signature method arguments expected
      state = .ok result) :
    result.2.nextOccurrence = state.nextOccurrence := by
  obtain ⟨_, _, _, _, nextEq, recorded⟩ := recordTraitMethodCall_record success
  exact (recordExpressionWithExpected_success_nextOccurrence recorded).trans nextEq

/-- Ordinary unary-operator inference allocates no source occurrences. -/
theorem inferUnaryOperator_occurrenceState_eq
    {context : Context} {operator : Syntax.UnaryOp} {operandType : Ty}
    {expected : Option Ty} {integerLiterals : List IntegerLiteralOrigin}
    {state : State} {result : OperatorInferenceResult}
    (success : inferUnaryOperator context operator operandType expected
      integerLiterals state = .ok result) :
    result.state.nodes = state.nodes ∧
      result.state.nextOccurrence = state.nextOccurrence := by
  unfold inferUnaryOperator at success
  simp_all [bind, Except.bind]
  repeat' first | split at success
  all_goals try cases success
  all_goals try have exactState := unify_occurrenceState_eq (by assumption)
  all_goals try simp_all
  all_goals try simp_all [State.addRequirementsWithIds,
    State.addRequirementWithId]

/-- Ordinary binary-operator inference allocates no source occurrences. -/
theorem inferBinaryOperator_occurrenceState_eq
    {context : Context} {operator : Syntax.BinaryOp} {left right : Ty}
    {expected : Option Ty} {integerLiterals : List IntegerLiteralOrigin}
    {state : State} {result : OperatorInferenceResult}
    (success : inferBinaryOperator context operator left right expected
      integerLiterals state = .ok result) :
    result.state.nodes = state.nodes ∧
      result.state.nextOccurrence = state.nextOccurrence := by
  unfold inferBinaryOperator binaryOperatorTail at success
  simp_all [bind, Except.bind]
  repeat' first | split at success
  all_goals try cases success
  all_goals try have exactState := unify_occurrenceState_eq (by assumption)
  all_goals try simp_all
  all_goals try simp_all [State.addRequirementsWithIds,
    State.addRequirementWithId]
  all_goals grind [unify_occurrenceState_eq]

/-- Constructor application records its result at the occurrence identity
allocated by the enclosing expression traversal. -/
theorem inferConstructorApplicationFuel_success_id
    {fuel : Nat} {context : Context} {source : Syntax.Expr}
    {id : ExpressionId} {instantiation : DataConstructorInstantiation}
    {arguments : List Syntax.Expr} {expected : Option Ty} {state : State}
    {result : InferredExpression × State}
    (success : inferConstructorApplicationFuel fuel context source id
      instantiation arguments expected state = .ok result) :
    result.1.id = id := by
  unfold inferConstructorApplicationFuel at success
  simp_all [bind, Except.bind]
  repeat' first | split at success
  all_goals try cases success
  all_goals try have resultId :=
    recordExpressionWithExpected_success_id (by assumption)
  all_goals simp_all [recordExpression]

/-- Every successful expression traversal returns the exact root occurrence
reserved at entry, before any child traversal or coercion fitting runs. -/
theorem inferExprFuel_success_id
    {fuel : Nat} {context : Context} {expression : Syntax.Expr}
    {expected : Option Ty} {state : State}
    {result : InferredExpression × State}
    (success : inferExprFuel fuel context expression expected state =
      .ok result) :
    result.1.id = state.allocateExpressionId.1 := by
  unfold inferExprFuel at success
  simp_all (config := { maxSteps := 1000000 }) [bind, Except.bind]
  repeat' first | split at success
  all_goals try cases success
  all_goals try have recordId :=
    recordExpressionWithExpected_success_id (by assumption)
  all_goals try have constructorId :=
    inferConstructorApplicationFuel_success_id (by assumption)
  all_goals try have selectedId :=
    selectFunctionCandidateFrom_result_id (by assumption)
  all_goals try have fittedId :=
    withExpected_success_expression_id (by assumption)
  all_goals try have applicationId :=
    applyFunctionType_result_id (by assumption)
  all_goals try have builtinId :=
    recordBuiltinFunctionCall_success_id (by assumption)
  all_goals try have traitMethodId :=
    recordTraitMethodCall_success_id (by assumption)
  all_goals simp_all [recordSelectedCall, recordSelectedCallResult,
    recordIndirectCall, recordExpression]

/-- The returned root index is exactly the input allocator cutoff. -/
theorem inferExprFuel_success_id_index
    {fuel : Nat} {context : Context} {expression : Syntax.Expr}
    {expected : Option Ty} {state : State}
    {result : InferredExpression × State}
    (success : inferExprFuel fuel context expression expected state =
      .ok result) :
    result.1.id.occurrence.index = state.nextOccurrence := by
  rw [inferExprFuel_success_id success]
  rfl

private theorem allocateExpressionId_success_nextOccurrence
    {state next : State} {id : ExpressionId}
    (success : state.allocateExpressionId = (id, next)) :
    next.nextOccurrence = state.nextOccurrence + 1 := by
  have projected := congrArg (fun result => result.2.nextOccurrence) success
  simpa only [State.allocateExpressionId_nextOccurrence] using projected.symm

private theorem allocateStatementId_success_nextOccurrence
    {state next : State} {id : StatementId}
    (success : state.allocateStatementId = (id, next)) :
    next.nextOccurrence = state.nextOccurrence + 1 := by
  have projected := congrArg (fun result => result.2.nextOccurrence) success
  simpa only [State.allocateStatementId_nextOccurrence] using projected.symm

/-- Successful unification leaves the occurrence counter unchanged. -/
@[simp] private theorem unify_success_nextOccurrence
    {state next : State} {left right : Ty}
    (success : unify state left right = .ok next) :
    next.nextOccurrence = state.nextOccurrence :=
  (unify_occurrenceState_eq success).2

/-- Recording a successful builtin call allocates exactly its synthetic callee
occurrence; the outer call occurrence was allocated by its caller. -/
private theorem recordBuiltinFunctionCall_success_nextOccurrence
    {source callee : Syntax.Expr} {name : String}
    {function : BuiltinFunctionId} {arguments : List InferredExpression}
    {call : ExpressionId} {expected : Option Ty} {state : State}
    {result : InferredExpression × State}
    (success : recordBuiltinFunctionCall source callee name function arguments
      call expected state = .ok result) :
    result.2.nextOccurrence = state.nextOccurrence + 1 := by
  unfold recordBuiltinFunctionCall at success
  simp_all [bind, Except.bind]
  repeat' first | split at success
  all_goals try cases success
  all_goals try have argumentsState :=
    unifyBuiltinFunctionArgumentsEqual_occurrenceState_eq (by assumption)
  all_goals try have expectedState :=
    unify_occurrenceState_eq (by assumption)
  all_goals simp_all [recordExpression, State.recordNode]

private def PreservesNextOccurrence {alpha : Type}
    (stateOf : alpha → State) (initial : State)
    (computation : Except Error alpha) : Prop :=
  ∀ result, computation = .ok result →
    initial.nextOccurrence ≤ (stateOf result).nextOccurrence

private def StrictlyAdvancesNextOccurrence {alpha : Type}
    (stateOf : alpha → State) (initial : State)
    (computation : Except Error alpha) : Prop :=
  ∀ result, computation = .ok result →
    initial.nextOccurrence < (stateOf result).nextOccurrence

private theorem StrictlyAdvancesNextOccurrence.preserves
    {alpha : Type} {stateOf : alpha → State} {initial : State}
    {computation : Except Error alpha}
    (strict : StrictlyAdvancesNextOccurrence stateOf initial computation) :
    PreservesNextOccurrence stateOf initial computation := by
  intro result success
  exact Nat.le_of_lt (strict result success)

private theorem pair_except_nextOccurrence {epsilon alpha beta : Type}
    {computation : Except epsilon (alpha × beta)} {result : alpha × beta}
    {initial : State} {nextOccurrence : beta → Nat}
    (invariant : ∀ value state,
      computation = .ok (value, state) →
        initial.nextOccurrence ≤ nextOccurrence state)
    (success : computation = .ok result) :
    initial.nextOccurrence ≤ nextOccurrence result.2 := by
  rcases result with ⟨value, state⟩
  exact invariant value state success

private theorem pair_eq_nextOccurrence {alpha : Type}
    {result : alpha × State} {initial : State}
    (invariant : ∀ value state, result = (value, state) →
      initial.nextOccurrence ≤ state.nextOccurrence) :
    initial.nextOccurrence ≤ result.2.nextOccurrence := by
  exact invariant result.1 result.2 (Prod.eta result)

private theorem triple_eq_nextOccurrence {alpha beta : Type}
    {result : alpha × beta × State} {initial : State}
    (invariant : ∀ first second state,
      result = (first, second, state) →
        initial.nextOccurrence ≤ state.nextOccurrence) :
    initial.nextOccurrence ≤ result.2.2.nextOccurrence := by
  rcases result with ⟨first, second, state⟩
  exact invariant first second state rfl

set_option maxHeartbeats 800000 in
private theorem inference_preserves_nextOccurrence :
    (∀ fuel context expression expected state,
      StrictlyAdvancesNextOccurrence Prod.snd state
        (inferExprFuel fuel context expression expected state)) ∧
    (∀ fuel context source id instantiation arguments expected state,
      PreservesNextOccurrence Prod.snd state
        (inferConstructorApplicationFuel fuel context source id instantiation
          arguments expected state)) ∧
    (∀ fuel context sources expected state,
      PreservesNextOccurrence Prod.snd state
        (inferConstructorArgumentsFuel fuel context sources expected state)) ∧
    (∀ fuel context statements expectedReturn state,
      PreservesNextOccurrence BlockResult.state state
        (inferStatementsFuel fuel context statements expectedReturn state)) ∧
    (∀ fuel context statement expectedReturn state,
      PreservesNextOccurrence StatementResult.state state
        (inferStatementFuel fuel context statement expectedReturn state)) ∧
    (∀ fuel context items state,
      PreservesNextOccurrence InferredForItems.state state
        (inferForItemsFuel fuel context items state)) ∧
    (∀ fuel context item state,
      PreservesNextOccurrence Prod.snd state
        (inferForItemFuel fuel context item state)) ∧
    (∀ fuel context target state,
      PreservesNextOccurrence Prod.snd state
        (inferPlaceFuel fuel context target state)) ∧
    (∀ fuel context target operator value state,
      PreservesNextOccurrence (fun result => result.2.2) state
        (inferAssignedValueFuel fuel context target operator value state)) ∧
    (∀ fuel context expressions state,
      PreservesNextOccurrence Prod.snd state
        (inferExprsFuel fuel context expressions state)) ∧
    (∀ fuel context scrutineeType expectedReturn outerScope cases state,
      PreservesNextOccurrence MatchCasesResult.state state
        (inferMatchCasesFuel fuel context scrutineeType expectedReturn outerScope
          cases state)) := by
  apply inferExprFuel.mutual_induct
    (motive1 := fun fuel context expression expected state =>
      StrictlyAdvancesNextOccurrence Prod.snd state
        (inferExprFuel fuel context expression expected state))
    (motive2 := fun fuel context source id instantiation arguments expected
        state =>
      PreservesNextOccurrence Prod.snd state
        (inferConstructorApplicationFuel fuel context source id instantiation
          arguments expected state))
    (motive3 := fun fuel context sources expected state =>
      PreservesNextOccurrence Prod.snd state
        (inferConstructorArgumentsFuel fuel context sources expected state))
    (motive4 := fun fuel context statements expectedReturn state =>
      PreservesNextOccurrence BlockResult.state state
        (inferStatementsFuel fuel context statements expectedReturn state))
    (motive5 := fun fuel context statement expectedReturn state =>
      PreservesNextOccurrence StatementResult.state state
        (inferStatementFuel fuel context statement expectedReturn state))
    (motive6 := fun fuel context items state =>
      PreservesNextOccurrence InferredForItems.state state
        (inferForItemsFuel fuel context items state))
    (motive7 := fun fuel context item state =>
      PreservesNextOccurrence Prod.snd state
        (inferForItemFuel fuel context item state))
    (motive8 := fun fuel context target state =>
      PreservesNextOccurrence Prod.snd state
        (inferPlaceFuel fuel context target state))
    (motive9 := fun fuel context target operator value state =>
      PreservesNextOccurrence (fun result => result.2.2) state
        (inferAssignedValueFuel fuel context target operator value state))
    (motive10 := fun fuel context expressions state =>
      PreservesNextOccurrence Prod.snd state
        (inferExprsFuel fuel context expressions state))
    (motive11 := fun fuel context scrutineeType expectedReturn outerScope
        cases state =>
      PreservesNextOccurrence MatchCasesResult.state state
        (inferMatchCasesFuel fuel context scrutineeType expectedReturn outerScope
          cases state))
  case case12 =>
    intros context expression expected state fuel calleeId stateAfterId
      allocationEq keyword parameters returnType body expressionEq bodyInduction
    simp only [PreservesNextOccurrence, StrictlyAdvancesNextOccurrence] at *
    intro result success
    unfold inferExprFuel at success
    simp_all [bind, Except.bind]
    repeat' first | split at success
    all_goals try cases success
    all_goals try rcases v with ⟨v0a, v0b⟩
    all_goals try rcases v_1 with ⟨v1a, v1b⟩
    all_goals try rcases v_2 with ⟨v2a, v2b⟩
    all_goals try rcases v_3 with ⟨v3a, v3b⟩
    all_goals try rcases v_4 with ⟨v4a, v4b⟩
    all_goals try subst_vars
    all_goals try have bodyNext := bodyInduction _ _ _ (by assumption)
    all_goals try have allocationNext :=
      allocateExpressionId_success_nextOccurrence (by assumption)
    all_goals try have lambdaNext :=
      bindLambdaParameters_occurrenceState_eq (by assumption)
    all_goals try have unifiedNext := unify_occurrenceState_eq (by assumption)
    all_goals try have recordNext :=
      recordExpressionWithExpected_success_nextOccurrence (by assumption)
    all_goals simp_all only [except_pure_eq_ok]
    all_goals simp only [State.restoreLexicalScope]
    all_goals rw [unifiedNext.2]
    all_goals apply Nat.le_trans ?_ bodyNext
    all_goals grind [State.fresh, unify_occurrenceState_eq,
      unify_success_nextOccurrence,
      bindLambdaParameters_occurrenceState_eq]
  case case69 =>
    simp only [PreservesNextOccurrence, StrictlyAdvancesNextOccurrence] at *
    intros
    simp_all only [inferPlaceFuel]
  case case72 =>
    intros fuel context target operator value state placeInduction
      valueInduction
    have valueInductionWeak := fun target state =>
      (valueInduction target state).preserves
    simp only [PreservesNextOccurrence, StrictlyAdvancesNextOccurrence] at *
    intro result success
    unfold inferAssignedValueFuel at success
    simp_all [bind, Except.bind]
    repeat' first | split at success
    all_goals try cases success
    all_goals try have placeNext :=
      pair_except_nextOccurrence placeInduction (by assumption)
    all_goals try have valueNext :=
      pair_except_nextOccurrence (valueInductionWeak _ _) (by assumption)
    all_goals try have unifiedNext :=
      unify_occurrenceState_eq (by assumption)
    all_goals simp_all [Prod.eta]
    all_goals grind [unify_success_nextOccurrence]
  all_goals
    intros
    simp only [PreservesNextOccurrence, StrictlyAdvancesNextOccurrence] at *
    intro result success
    first
      | unfold inferExprFuel at success
      | unfold inferConstructorApplicationFuel at success
      | unfold inferConstructorArgumentsFuel at success
      | unfold inferStatementsFuel at success
      | unfold inferStatementFuel at success
      | unfold inferForItemsFuel at success
      | unfold inferForItemFuel at success
      | unfold inferPlaceFuel at success
      | unfold inferAssignedValueFuel at success
      | unfold inferExprsFuel at success
      | unfold inferMatchCasesFuel at success
    simp_all [bind, Except.bind]
    repeat' first | split at success
    all_goals try cases success
    all_goals try rcases v with ⟨v0a, v0b⟩
    all_goals try rcases v_1 with ⟨v1a, v1b⟩
    all_goals try rcases v_2 with ⟨v2a, v2b⟩
    all_goals try rcases v_3 with ⟨v3a, v3b⟩
    all_goals try rcases v_4 with ⟨v4a, v4b⟩
    all_goals try subst_vars
    all_goals first
      | specialize ih1 _ _ _ _ (by assumption)
      | specialize ih1 _ _ _ (by assumption)
      | specialize ih1 _ _ (by assumption)
      | skip
    all_goals first
      | specialize ih2 _ _ _ _ (by assumption)
      | specialize ih2 _ _ _ (by assumption)
      | specialize ih2 _ _ (by assumption)
      | skip
    all_goals first
      | specialize ih3 _ _ _ _ (by assumption)
      | specialize ih3 _ _ _ (by assumption)
      | specialize ih3 _ _ (by assumption)
      | skip
    all_goals try have unifiedState :=
      unify_occurrenceState_eq (by assumption)
    all_goals try have recordState :=
      recordExpressionWithExpected_success_nextOccurrence (by assumption)
    all_goals try have lambdaState :=
      bindLambdaParameters_occurrenceState_eq (by assumption)
    all_goals try have patternState :=
      inferMatchPatternFuel_occurrenceState_eq (by assumption)
    all_goals try have unaryState :=
      inferUnaryOperator_occurrenceState_eq (by assumption)
    all_goals try have binaryState :=
      inferBinaryOperator_occurrenceState_eq (by assumption)
    all_goals try have selectionState :=
      selectFunctionCandidateFrom_occurrenceState_eq (by assumption)
    all_goals try have expectedState :=
      withExpected_occurrenceState_eq (by assumption)
    all_goals try have applicationState :=
      applyFunctionType_occurrenceState_eq (by assumption)
    all_goals try have builtinState :=
      recordBuiltinFunctionCall_success_nextOccurrence (by assumption)
    all_goals try have traitMethodState :=
      recordTraitMethodCall_success_nextOccurrence (by assumption)
    all_goals first
      | have ih1Next := pair_eq_nextOccurrence ih1
      | have ih1Next := triple_eq_nextOccurrence ih1
      | skip
    all_goals first
      | have ih2Next := pair_eq_nextOccurrence ih2
      | have ih2Next := triple_eq_nextOccurrence ih2
      | skip
    all_goals first
      | have ih3Next := pair_eq_nextOccurrence ih3
      | have ih3Next := triple_eq_nextOccurrence ih3
      | skip
    all_goals try
      have argumentsNext := tupleArguments_preserved
        (property := fun state result => state.nextOccurrence ≤ result.2.nextOccurrence)
        (by with_reducible assumption)
        (fun start startEq result found => by rw [startEq] at found; exact found)
        (by with_reducible assumption) (by with_reducible assumption)
    all_goals try
      have argumentsNext := callArguments_preserved
        (property := fun state result => state.nextOccurrence ≤ result.2.nextOccurrence)
        (by with_reducible assumption)
        (fun start startEq result found => by rw [startEq] at found; exact found)
        (by with_reducible assumption) (by with_reducible assumption)
    all_goals try simp_all
    all_goals try simp_all [State.fresh, State.addRequirementWithId,
      State.addRequirementsWithIds, State.allocateBinder,
      State.allocateHiddenLocal, State.restoreLexicalScope, State.recordNode,
      bind, Except.bind]
    all_goals try simp_all only [State.allocateExpressionId_nextOccurrence,
      State.allocateStatementId_nextOccurrence]
    all_goals try simp_all [recordExpression]
    all_goals try grind [allocateExpressionId_success_nextOccurrence,
      allocateStatementId_success_nextOccurrence,
      unify_success_nextOccurrence,
      freshDataConstructorInstantiation_nextOccurrence]

/-- Every successful expression traversal strictly advances the occurrence
allocator beyond its input cutoff. -/
theorem inferExprFuel_nextOccurrence_lt
    {fuel : Nat} {context : Context} {expression : Syntax.Expr}
    {expected : Option Ty} {state : State}
    {result : InferredExpression × State}
    (success : inferExprFuel fuel context expression expected state =
      .ok result) :
    state.nextOccurrence < result.2.nextOccurrence :=
  inference_preserves_nextOccurrence.1 fuel context expression expected state
    result success

/-- Every successful expression traversal monotonically advances its input
occurrence cutoff. -/
theorem inferExprFuel_nextOccurrence_le
    {fuel : Nat} {context : Context} {expression : Syntax.Expr}
    {expected : Option Ty} {state : State}
    {result : InferredExpression × State}
    (success : inferExprFuel fuel context expression expected state =
      .ok result) :
    state.nextOccurrence ≤ result.2.nextOccurrence :=
  Nat.le_of_lt (inferExprFuel_nextOccurrence_lt success)

/-- Constructor-application inference monotonically advances occurrences. -/
theorem inferConstructorApplicationFuel_nextOccurrence_le
    {fuel : Nat} {context : Context} {source : Syntax.Expr}
    {id : ExpressionId} {instantiation : DataConstructorInstantiation}
    {arguments : List Syntax.Expr} {expected : Option Ty} {state : State}
    {result : InferredExpression × State}
    (success : inferConstructorApplicationFuel fuel context source id
      instantiation arguments expected state = .ok result) :
    state.nextOccurrence ≤ result.2.nextOccurrence :=
  inference_preserves_nextOccurrence.2.1 fuel context source id instantiation
    arguments expected state result success

/-- Constructor-argument inference monotonically advances occurrences. -/
theorem inferConstructorArgumentsFuel_nextOccurrence_le
    {fuel : Nat} {context : Context} {sources : List Syntax.Expr}
    {expected : List Ty} {state : State}
    {result : List InferredExpression × State}
    (success : inferConstructorArgumentsFuel fuel context sources expected
      state = .ok result) :
    state.nextOccurrence ≤ result.2.nextOccurrence :=
  inference_preserves_nextOccurrence.2.2.1 fuel context sources expected state
    result success

/-- Statement-list inference monotonically advances occurrences. -/
theorem inferStatementsFuel_nextOccurrence_le
    {fuel : Nat} {context : Context} {statements : List Syntax.Statement}
    {expectedReturn : Ty} {state : State} {result : BlockResult}
    (success : inferStatementsFuel fuel context statements expectedReturn state =
      .ok result) :
    state.nextOccurrence ≤ result.state.nextOccurrence :=
  inference_preserves_nextOccurrence.2.2.2.1 fuel context statements
    expectedReturn state result success

/-- Statement inference monotonically advances occurrences. -/
theorem inferStatementFuel_nextOccurrence_le
    {fuel : Nat} {context : Context} {statement : Syntax.Statement}
    {expectedReturn : Ty} {state : State} {result : StatementResult}
    (success : inferStatementFuel fuel context statement expectedReturn state =
      .ok result) :
    state.nextOccurrence ≤ result.state.nextOccurrence :=
  inference_preserves_nextOccurrence.2.2.2.2.1 fuel context statement
    expectedReturn state result success

/-- For-item list inference monotonically advances occurrences. -/
theorem inferForItemsFuel_nextOccurrence_le
    {fuel : Nat} {context : Context} {items : List Syntax.ForItem}
    {state : State} {result : InferredForItems}
    (success : inferForItemsFuel fuel context items state = .ok result) :
    state.nextOccurrence ≤ result.state.nextOccurrence :=
  inference_preserves_nextOccurrence.2.2.2.2.2.1 fuel context items state
    result success

/-- One for-item traversal monotonically advances occurrences. -/
theorem inferForItemFuel_nextOccurrence_le
    {fuel : Nat} {context : Context} {item : Syntax.ForItem}
    {state : State} {result : ForItemForm × State}
    (success : inferForItemFuel fuel context item state = .ok result) :
    state.nextOccurrence ≤ result.2.nextOccurrence :=
  inference_preserves_nextOccurrence.2.2.2.2.2.2.1 fuel context item state
    result success

/-- Place inference monotonically advances occurrences. -/
theorem inferPlaceFuel_nextOccurrence_le
    {fuel : Nat} {context : Context} {target : Syntax.Expr}
    {state : State} {result : PlaceResolution × State}
    (success : inferPlaceFuel fuel context target state = .ok result) :
    state.nextOccurrence ≤ result.2.nextOccurrence :=
  inference_preserves_nextOccurrence.2.2.2.2.2.2.2.1 fuel context target
    state result success

/-- Assigned-value inference monotonically advances occurrences. -/
theorem inferAssignedValueFuel_nextOccurrence_le
    {fuel : Nat} {context : Context} {target : Syntax.Expr}
    {operator : Syntax.ValueAssignOp} {value : Syntax.Expr} {state : State}
    {result : AssignmentResolution × InferredExpression × State}
    (success : inferAssignedValueFuel fuel context target operator value state =
      .ok result) :
    state.nextOccurrence ≤ result.2.2.nextOccurrence :=
  inference_preserves_nextOccurrence.2.2.2.2.2.2.2.2.1 fuel context target
    operator value state result success

/-- Expression-list inference monotonically advances occurrences. -/
theorem inferExprsFuel_nextOccurrence_le
    {fuel : Nat} {context : Context} {expressions : List Syntax.Expr}
    {state : State} {result : List InferredExpression × State}
    (success : inferExprsFuel fuel context expressions state = .ok result) :
    state.nextOccurrence ≤ result.2.nextOccurrence :=
  inference_preserves_nextOccurrence.2.2.2.2.2.2.2.2.2.1 fuel context
    expressions state result success

/-- Every root returned by expression-list inference was allocated at or after
the input state's occurrence cutoff. -/
theorem inferExprsFuel_success_ids_fresh
    {fuel : Nat} {context : Context} {expressions : List Syntax.Expr}
    {state : State} {result : List InferredExpression × State}
    (success : inferExprsFuel fuel context expressions state = .ok result) :
    ∀ expression ∈ result.1,
      state.nextOccurrence ≤ expression.id.occurrence.index := by
  induction fuel generalizing expressions state result with
  | zero =>
      simp [inferExprsFuel] at success
  | succ fuel induction =>
      cases expressions with
      | nil =>
          simp only [inferExprsFuel] at success
          injection success with resultEq
          subst result
          simp
      | cons expression expressions =>
          unfold inferExprsFuel at success
          simp_all [bind, Except.bind]
          repeat' first | split at success
          all_goals try cases success
          all_goals try rcases v with ⟨v0a, v0b⟩
          all_goals try rcases v_1 with ⟨v1a, v1b⟩
          all_goals try subst_vars
          all_goals try have headIndex :=
            inferExprFuel_success_id_index (by assumption)
          all_goals try have headNext :=
            inferExprFuel_nextOccurrence_le (by assumption)
          all_goals try have tailFresh := induction (by assumption)
          all_goals intro current member
          all_goals simp_all only [List.mem_cons]
          all_goals grind

/-- Constructor-argument inference also returns fresh roots: each argument's id is at or after
the input's occurrence counter. -/
theorem inferConstructorArgumentsFuel_success_ids_fresh
    {fuel : Nat} {context : Context} {sources : List Syntax.Expr} {expectedTypes : List Ty}
    {state : State} {result : List InferredExpression × State}
    (success : inferConstructorArgumentsFuel fuel context sources expectedTypes state =
      .ok result) :
    ∀ expression ∈ result.1,
      state.nextOccurrence ≤ expression.id.occurrence.index := by
  induction sources generalizing expectedTypes state result with
  | nil =>
      cases expectedTypes with
      | nil =>
          simp only [inferConstructorArgumentsFuel, pure, Except.pure, Except.ok.injEq] at success
          subst success
          simp
      | cons _ _ => simp [inferConstructorArgumentsFuel] at success
  | cons source sources induction =>
      cases expectedTypes with
      | nil => simp [inferConstructorArgumentsFuel] at success
      | cons expected expectedTypes =>
          unfold inferConstructorArgumentsFuel at success
          simp only [bind, Except.bind] at success
          cases head : inferExprFuel fuel context source (some (state.resolve expected)) state with
          | error error => simp [head] at success
          | ok headPair =>
              rcases headPair with ⟨headExpression, headState⟩
              simp only [head] at success
              cases tail : inferConstructorArgumentsFuel fuel context sources expectedTypes
                  headState with
              | error error => simp [tail] at success
              | ok tailPair =>
                  rcases tailPair with ⟨tailExpressions, tailState⟩
                  simp only [tail, pure, Except.pure, Except.ok.injEq] at success
                  subst success
                  intro current member
                  simp only [List.mem_cons] at member
                  rcases member with rfl | member
                  · exact Nat.le_of_eq (inferExprFuel_success_id_index head).symm
                  · exact Nat.le_trans (inferExprFuel_nextOccurrence_le head)
                      (induction tail current member)

/-- A call's arguments, either way, return fresh roots. -/
theorem callArguments_success_ids_fresh
    {fuel : Nat} {context : Context} {callee : Syntax.Expr} {sources : List Syntax.Expr}
    {state : State} {result : List InferredExpression × State}
    (success : callArguments fuel context callee sources state = .ok result) :
    ∀ expression ∈ result.1,
      state.nextOccurrence ≤ expression.id.occurrence.index := by
  rcases argumentsWithHints_cases success with plain | ⟨hints, start, hinted, inferred, _⟩
  · exact inferExprsFuel_success_ids_fresh plain
  · have startNext : start.nextOccurrence = state.nextOccurrence := by
      rw [(callArgumentHints_frame hinted).start_eq]
    intro expression member
    rw [← startNext]
    exact inferConstructorArgumentsFuel_success_ids_fresh inferred expression member

/-- Successful expression-list inference gives every returned root a distinct
source identity. -/
theorem inferExprsFuel_success_ids_nodup
    {fuel : Nat} {context : Context} {expressions : List Syntax.Expr}
    {state : State} {result : List InferredExpression × State}
    (success : inferExprsFuel fuel context expressions state = .ok result) :
    (result.1.map (fun expression => expression.id)).Nodup := by
  induction expressions generalizing fuel state result with
  | nil =>
      cases fuel with
      | zero => simp [inferExprsFuel] at success
      | succ fuel =>
          simp only [inferExprsFuel] at success
          injection success with resultEq
          subst result
          exact List.nodup_nil
  | cons source sources induction =>
      cases fuel with
      | zero => simp [inferExprsFuel] at success
      | succ fuel =>
          unfold inferExprsFuel at success
          cases headResult : inferExprFuel fuel context source none state with
          | error error =>
              simp only [headResult, bind, Except.bind] at success
              cases success
          | ok head =>
              rcases head with ⟨head, headState⟩
              simp only [headResult, bind, Except.bind] at success
              cases tailResult :
                  inferExprsFuel fuel context sources headState with
              | error error =>
                  simp only [tailResult, bind, Except.bind] at success
                  cases success
              | ok tail =>
                  rcases tail with ⟨tail, finalState⟩
                  simp only [tailResult, bind, Except.bind] at success
                  injection success with resultEq
                  subst result
                  simp only [List.map_cons, List.nodup_cons]
                  constructor
                  · intro headMember
                    rcases List.mem_map.mp headMember with
                      ⟨tailExpression, tailMember, tailIdEq⟩
                    have tailFresh :=
                      inferExprsFuel_success_ids_fresh tailResult
                        tailExpression tailMember
                    have headBeforeTail :
                        head.id.occurrence.index <
                          tailExpression.id.occurrence.index := by
                      rw [inferExprFuel_success_id_index headResult]
                      exact Nat.lt_of_lt_of_le
                        (inferExprFuel_nextOccurrence_lt headResult) tailFresh
                    have indexEq := congrArg
                      (fun id : ExpressionId => id.occurrence.index) tailIdEq
                    exact (Nat.ne_of_lt headBeforeTail) indexEq.symm
                  · exact induction tailResult

/-- Match-case inference monotonically advances occurrences. -/
theorem inferMatchCasesFuel_nextOccurrence_le
    {fuel : Nat} {context : Context} {scrutineeType expectedReturn : Ty}
    {outerScope : LexicalScope} {cases : List Syntax.MatchCase}
    {state : State} {result : MatchCasesResult}
    (success : inferMatchCasesFuel fuel context scrutineeType expectedReturn
      outerScope cases state = .ok result) :
    state.nextOccurrence ≤ result.state.nextOccurrence :=
  inference_preserves_nextOccurrence.2.2.2.2.2.2.2.2.2.2 fuel context
    scrutineeType expectedReturn outerScope cases state result success

private theorem allocationExpression_nodeGraph {initial next : State} {id : ExpressionId}
    (accepted : initial.allocateExpressionId = (id, next)) :
    next.nodes = initial.nodes := by
  have eq := State.allocateExpressionId_nodes initial
  rw [accepted] at eq
  exact eq

private theorem allocationStatement_nodeGraph {initial next : State} {id : StatementId}
    (accepted : initial.allocateStatementId = (id, next)) :
    next.nodes = initial.nodes := by
  have eq := State.allocateStatementId_nodes initial
  rw [accepted] at eq
  exact eq

private theorem fresh_nodeGraph {initial next : State} {type : Ty}
    (accepted : initial.fresh = (type, next)) :
    next.nodes = initial.nodes := by
  have eq : initial.fresh.2.nodes = initial.nodes := rfl
  rw [accepted] at eq
  exact eq

private theorem freshPair_nodeGraph {initial : State} {result : Ty × State}
    (accepted : initial.fresh = result) : result.2.nodes = initial.nodes := by
  rw [← accepted]
  rfl

private theorem freshPair_graph {initial : State} {result : Ty × State}
    (accepted : initial.fresh = result) : NodeGraphProgress initial result.2 := by
  apply NodeGraphProgress.of_nodes_eq
  rw [← accepted]
  rfl

private theorem recordExpression_fst (source : Syntax.Expr) (expression : InferredExpression)
    (form : ExpressionForm) (requirements : List RequirementId)
    (coercions : List CoercionStep) (state : State) (start : Option Nat) :
    (recordExpression source expression form requirements coercions state start).1 = expression := rfl

private theorem binder_nodeGraph {initial next : State} {binder : TypedBinder}
    {name : String} {scheme : Scheme} {span : Option Syntax.SourceSpan}
    {comptime : Bool} {requirements : List LocalSchemeRequirement}
    (accepted : initial.allocateBinder name scheme span comptime requirements = (binder, next)) :
    next.nodes = initial.nodes := by
  have eq : (initial.allocateBinder name scheme span comptime requirements).2.nodes = initial.nodes := rfl
  rw [accepted] at eq
  exact eq

private theorem hidden_nodeGraph {initial next : State} {id : Resolved.LocalId}
    (accepted : initial.allocateHiddenLocal = (id, next)) :
    next.nodes = initial.nodes := by
  have eq : initial.allocateHiddenLocal.2.nodes = initial.nodes := rfl
  rw [accepted] at eq
  exact eq

private theorem recordExpression_nodeGraph
    (source : Syntax.Expr) (expression : InferredExpression)
    (form : ExpressionForm) (requirements : List RequirementId)
    (coercions : List CoercionStep) (state : State)
    (start : Option Nat)
    (children : NodeIdsPresent form.references state.nodes) :
    NodeGraphProgress state
      (recordExpression source expression form requirements coercions state start).2 ∧
    NodeIdsPresent [.expression expression.id]
      (recordExpression source expression form requirements coercions state start).2.nodes := by
  constructor
  · exact NodeGraphProgress.recordNode _ _ children
  · intro node member
    have eq := List.mem_singleton.mp member
    subst node
    simp [recordExpression, State.recordNode, Node.id]

private theorem recordExpressionWithExpected_nodeGraph
    {context : Context} {source : Syntax.Expr} {id : ExpressionId}
    {type : Ty} {form : ExpressionForm} {requirements : List RequirementId}
    {expected : Option Ty} {state : State} {start : Option Nat}
    {result : InferredExpression × State}
    (accepted : recordExpressionWithExpected context source id type form
      requirements expected state start = .ok result)
    (children : NodeIdsPresent form.references state.nodes) :
    NodeGraphProgress state result.2 ∧
      NodeIdsPresent [.expression result.1.id] result.2.nodes := by
  obtain ⟨fitted, fittedAccepted, resultValue, resultState⟩ :=
    recordExpressionWithExpected_success_record accepted
  have initialGraph := NodeGraphProgress.of_nodes_eq
    (withExpected_occurrenceState_eq fittedAccepted).1
  have refs := children.transport initialGraph
  rw [resultState, resultValue]
  constructor
  · exact initialGraph.trans (NodeGraphProgress.recordNode _ _ refs)
  · intro node member
    have eq := List.mem_singleton.mp member
    subst node
    simp [State.recordNode, Node.id]

private theorem recordSelectedCallResult_nodeGraph
    (source callee : Syntax.Expr) (name : String)
    (arguments : List InferredExpression) (attempt : CandidateAttemptResult)
    (result : InferredExpression) (trailing : List CoercionStep)
    (state : State)
    (children : NodeIdsPresent
      (arguments.map (fun expression => NodeId.expression expression.id))
      state.nodes) :
    NodeGraphProgress state
      (recordSelectedCallResult source callee name arguments attempt result trailing state).2 ∧
    NodeIdsPresent [.expression result.id]
      (recordSelectedCallResult source callee name arguments attempt result trailing state).2.nodes := by
  let attached := attachExpressionCoercions state attempt.argumentCoercions
  have attachedGraph : NodeGraphProgress state attached :=
    NodeGraphProgress.attachExpressionCoercions _ _
  have allocatedGraph : NodeGraphProgress attached attached.allocateExpressionId.2 :=
    .of_nodes_eq rfl
  have calleeGraph := recordExpression_nodeGraph callee
    { id := attached.allocateExpressionId.1,
      type := attached.allocateExpressionId.2.resolve attempt.instantiation.type }
    (.reference name (.declaration attempt.instantiation)) [] []
    attached.allocateExpressionId.2 none (NodeIdsPresent.nil _)
  have initialGraph := attachedGraph.trans (allocatedGraph.trans calleeGraph.1)
  have refs := calleeGraph.2.cons (children.transport initialGraph)
  have callGraph := recordExpression_nodeGraph source result
    (.call attached.allocateExpressionId.1 (arguments.map (·.id))
      (.declaration attempt.instantiation))
    (coercionRequirements attempt.callCoercions ++ attempt.signatureRequirements ++
      coercionRequirements trailing)
    (attempt.callCoercions ++ trailing) _ none (by
      simpa only [ExpressionForm.references, List.map_map, Function.comp_def] using refs)
  exact ⟨initialGraph.trans callGraph.1, callGraph.2⟩

private theorem recordSelectedCall_nodeGraph
    (source callee : Syntax.Expr) (name : String)
    (arguments : List InferredExpression) (attempt : CandidateAttemptResult)
    (children : NodeIdsPresent
      (arguments.map (fun expression => NodeId.expression expression.id))
      attempt.state.nodes) :
    NodeGraphProgress attempt.state
      (recordSelectedCall source callee name arguments attempt).2 ∧
    NodeIdsPresent [.expression attempt.result.id]
      (recordSelectedCall source callee name arguments attempt).2.nodes :=
  recordSelectedCallResult_nodeGraph source callee name arguments attempt
    attempt.result [] attempt.state children

private theorem recordIndirectCall_nodeGraph
    (source : Syntax.Expr) (callee : InferredExpression)
    (arguments : List InferredExpression) (result : IndirectApplicationResult)
    (calleePresent : NodeIdsPresent [.expression callee.id] result.state.nodes)
    (children : NodeIdsPresent
      (arguments.map (fun expression => NodeId.expression expression.id))
      result.state.nodes) :
    NodeGraphProgress result.state (recordIndirectCall source callee arguments result).2 ∧
    NodeIdsPresent [.expression result.result.id]
      (recordIndirectCall source callee arguments result).2.nodes := by
  apply recordExpression_nodeGraph
  simpa only [ExpressionForm.references, List.map_map, Function.comp_def] using calleePresent.cons children

private theorem recordBuiltinFunctionCall_nodeGraph
    {source callee : Syntax.Expr} {name : String}
    {function : BuiltinFunctionId} {arguments : List InferredExpression}
    {id : ExpressionId} {expected : Option Ty} {state : State}
    {result : InferredExpression × State}
    (accepted : recordBuiltinFunctionCall source callee name function arguments
      id expected state = .ok result)
    (children : NodeIdsPresent
      (arguments.map (fun expression => NodeId.expression expression.id))
      state.nodes) :
    NodeGraphProgress state result.2 ∧
    NodeIdsPresent [.expression result.1.id] result.2.nodes := by
  obtain ⟨calleeId, nodes⟩ := recordBuiltinFunctionCall_success_nodes accepted
  let calleeNode : Node := .expression {
    id := calleeId, span := callee.span, type := function.type,
    form := .reference name (.builtinFunction function) }
  let callNode : Node := .expression {
    id := result.1.id, span := source.span, type := result.1.type,
    form := .call calleeId (arguments.map (·.id)) (.builtinFunction function) }
  have first := NodeGraphProgress.recordNode state calleeNode (NodeIdsPresent.nil _)
  have calleePresent := NodeGraphProgress.recordNode_present state calleeNode
  have second := NodeGraphProgress.recordNode (state.recordNode calleeNode) callNode (by
    simpa only [callNode, calleeNode, Node.id, Node.references,
      ExpressionForm.references, List.map_map, Function.comp_def] using calleePresent.cons (children.transport first))
  have exactNodes : result.2.nodes =
      ((state.recordNode calleeNode).recordNode callNode).nodes := by
    simpa only [State.recordNode_nodes, List.append_assoc, List.singleton_append,
      calleeNode, callNode] using nodes
  have last := NodeGraphProgress.of_nodes_eq exactNodes
  exact ⟨first.trans (second.trans last),
    (NodeGraphProgress.recordNode_present _ callNode).transport last⟩

private theorem recordTraitMethodCall_nodeGraph
    {context : Context} {source : Syntax.Expr} {call : ExpressionId}
    {signature : ProgramTraitSignature} {method : ProgramTraitMethodSignature}
    {arguments : List InferredExpression} {expected : Option Ty} {state : State}
    {result : InferredExpression × State}
    (children : NodeIdsPresent (arguments.map (fun expression => NodeId.expression expression.id))
      state.nodes)
    (success : recordTraitMethodCall context source call signature method arguments expected
      state = .ok result) :
    NodeGraphProgress state result.2 ∧
      NodeIdsPresent [.expression result.1.id] result.2.nodes := by
  obtain ⟨_, _, before, nodesEq, _, recorded⟩ := recordTraitMethodCall_record success
  have recordedGraph := recordExpressionWithExpected_nodeGraph recorded (by
    rw [nodesEq]
    simpa only [ExpressionForm.references, List.map_map, Function.comp_def] using children)
  exact ⟨(NodeGraphProgress.of_nodes_eq nodesEq).trans recordedGraph.1, recordedGraph.2⟩

private def PreservesOccurrenceBound {alpha : Type} [ReturnedNodeReferences alpha]
    (stateOf : alpha → State) (initial : State)
    (computation : Except Error alpha) : Prop :=
  ∀ result, computation = .ok result →
    OccurrenceGraphResult initial (stateOf result)
      (ReturnedNodeReferences.references result)

private theorem pair_except_occurrenceBoundExtends {epsilon alpha : Type}
    {computation : Except epsilon (alpha × State)}
    {result : alpha × State} {initial : State}
    (invariant : ∀ value state,
      computation = .ok (value, state) →
        initial.OccurrenceBoundExtends state)
    (success : computation = .ok result) :
    initial.OccurrenceBoundExtends result.2 := by
  rcases result with ⟨value, state⟩
  exact invariant value state success

private theorem pair_eq_occurrenceBoundExtends {alpha : Type}
    {result : alpha × State} {initial : State}
    (invariant : ∀ value state, result = (value, state) →
      initial.OccurrenceBoundExtends state) :
    initial.OccurrenceBoundExtends result.2 := by
  exact invariant result.1 result.2 (Prod.eta result)

private theorem triple_eq_occurrenceBoundExtends {alpha beta : Type}
    {result : alpha × beta × State} {initial : State}
    (invariant : ∀ first second state,
      result = (first, second, state) →
        initial.OccurrenceBoundExtends state) :
    initial.OccurrenceBoundExtends result.2.2 := by
  rcases result with ⟨first, second, state⟩
  exact invariant first second state rfl

private theorem allocateExpressionId_success_occurrenceBoundExtends
    {initial allocated : State} {id : ExpressionId}
    (success : initial.allocateExpressionId = (id, allocated)) :
    initial.OccurrenceBoundExtends allocated := by
  have boundExtends :=
    State.OccurrenceBoundExtends.allocateExpressionId initial
  rw [success] at boundExtends
  exact boundExtends

private theorem allocateStatementId_success_occurrenceBoundExtends
    {initial allocated : State} {id : StatementId}
    (success : initial.allocateStatementId = (id, allocated)) :
    initial.OccurrenceBoundExtends allocated := by
  have boundExtends :=
    State.OccurrenceBoundExtends.allocateStatementId initial
  rw [success] at boundExtends
  exact boundExtends

private theorem fresh_success_occurrenceBoundExtends
    {initial next : State} {type : Ty}
    (success : initial.fresh = (type, next)) :
    initial.OccurrenceBoundExtends next := by
  have boundExtends := State.OccurrenceBoundExtends.fresh initial
  rw [success] at boundExtends
  exact boundExtends

private theorem addRequirementWithId_success_occurrenceBoundExtends
    {initial next : State} {predicate : ProgramPredicate}
    {id : RequirementId}
    (success : initial.addRequirementWithId predicate = (id, next)) :
    initial.OccurrenceBoundExtends next := by
  have boundExtends :=
    State.OccurrenceBoundExtends.addRequirementWithId initial predicate
  rw [success] at boundExtends
  exact boundExtends

private theorem addRequirementsWithIds_success_occurrenceBoundExtends
    {initial next : State} {predicates : List ProgramPredicate}
    {ids : List RequirementId}
    (success : initial.addRequirementsWithIds predicates = (ids, next)) :
    initial.OccurrenceBoundExtends next := by
  have boundExtends :=
    State.OccurrenceBoundExtends.addRequirementsWithIds initial predicates
  rw [success] at boundExtends
  exact boundExtends

private theorem allocateBinder_success_occurrenceBoundExtends
    {initial next : State} {name : String} {scheme : TypeSystem.Scheme}
    {span : Option Syntax.SourceSpan} {comptime : Bool}
    {schemeRequirements : List LocalSchemeRequirement} {binder : TypedBinder}
    (success : initial.allocateBinder name scheme span comptime
      schemeRequirements = (binder, next)) :
    initial.OccurrenceBoundExtends next := by
  have boundExtends := State.OccurrenceBoundExtends.allocateBinder initial
    name scheme span comptime schemeRequirements
  rw [success] at boundExtends
  exact boundExtends

private theorem allocateHiddenLocal_success_occurrenceBoundExtends
    {initial next : State} {binder : Resolved.LocalId}
    (success : initial.allocateHiddenLocal = (binder, next)) :
    initial.OccurrenceBoundExtends next := by
  have boundExtends :=
    State.OccurrenceBoundExtends.allocateHiddenLocal initial
  rw [success] at boundExtends
  exact boundExtends

private theorem replaceInference_addRequirementsWithIds_occurrenceBoundExtends
    (state : State) (inference : TypeSystem.InferState)
    (predicates : List ProgramPredicate) :
    state.OccurrenceBoundExtends
      (({ state with inference }).addRequirementsWithIds predicates).2 := by
  have replaced : state.OccurrenceBoundExtends { state with inference } :=
    .of_nodes_eq_nextOccurrence_eq rfl rfl
  exact replaced.trans
    (State.OccurrenceBoundExtends.addRequirementsWithIds
      { state with inference } predicates)

private theorem replaceLocals_allocateBinder_occurrenceBoundExtends
    (state : State) (locals : TypeSystem.Environment) (name : String)
    (scheme : TypeSystem.Scheme) (span : Option Syntax.SourceSpan)
    (comptime : Bool) (schemeRequirements : List LocalSchemeRequirement) :
    state.OccurrenceBoundExtends
      (({ state with locals }).allocateBinder name scheme span comptime
        schemeRequirements).2 := by
  have replaced : state.OccurrenceBoundExtends { state with locals } :=
    .of_nodes_eq_nextOccurrence_eq rfl rfl
  exact replaced.trans
    (State.OccurrenceBoundExtends.allocateBinder { state with locals }
      name scheme span comptime schemeRequirements)

private theorem inferUnaryOperator_occurrenceBoundExtends
    {context : Context} {operator : Syntax.UnaryOp} {operand : Ty}
    {expected : Option Ty} {integerLiterals : List IntegerLiteralOrigin}
    {state : State} {result : OperatorInferenceResult}
    (success : inferUnaryOperator context operator operand expected
      integerLiterals state = .ok result) :
    state.OccurrenceBoundExtends result.state := by
  have exactState := inferUnaryOperator_occurrenceState_eq success
  exact .of_nodes_eq_nextOccurrence_eq exactState.1 exactState.2

private theorem inferBinaryOperator_occurrenceBoundExtends
    {context : Context} {operator : Syntax.BinaryOp} {left right : Ty}
    {expected : Option Ty} {integerLiterals : List IntegerLiteralOrigin}
    {state : State} {result : OperatorInferenceResult}
    (success : inferBinaryOperator context operator left right expected
      integerLiterals state = .ok result) :
    state.OccurrenceBoundExtends result.state := by
  have exactState := inferBinaryOperator_occurrenceState_eq success
  exact .of_nodes_eq_nextOccurrence_eq exactState.1 exactState.2

private theorem recordExpressionWithExpected_after_allocation_occurrenceBoundExtends
    {context : Context} {source : Syntax.Expr} {id : ExpressionId}
    {type : Ty} {form : ExpressionForm} {requirements : List RequirementId}
    {expected : Option Ty} {initial allocated state : State}
    {localSchemeInstantiationStart : Option Nat}
    {result : InferredExpression × State}
    (allocation : initial.allocateExpressionId = (id, allocated))
    (success : recordExpressionWithExpected context source id type form
      requirements expected state localSchemeInstantiationStart = .ok result)
    (beforeRecord : allocated.OccurrenceBoundExtends state) :
    initial.OccurrenceBoundExtends result.2 := by
  have allocatedBelow :
      id.occurrence.index < allocated.nextOccurrence := by
    have below := State.allocateExpressionId_index_lt_nextOccurrence initial
    rw [allocation] at below
    exact below
  have idBelow : id.occurrence.index < state.nextOccurrence :=
    Nat.lt_of_lt_of_le allocatedBelow beforeRecord.nextOccurrence_le
  exact
    (allocateExpressionId_success_occurrenceBoundExtends allocation).trans
      (beforeRecord.trans
        (recordExpressionWithExpected_occurrenceBoundExtends success idBelow))

private theorem recordStatement_after_allocation_occurrenceBoundExtends
    {initial allocated state : State} {id : StatementId}
    (allocation : initial.allocateStatementId = (id, allocated))
    (beforeRecord : allocated.OccurrenceBoundExtends state)
    (node : StatementNode) (nodeId : node.id = id) :
    initial.OccurrenceBoundExtends (state.recordNode (.statement node)) := by
  have allocatedBelow :
      id.occurrence.index < allocated.nextOccurrence := by
    have below := State.allocateStatementId_index_lt_nextOccurrence initial
    rw [allocation] at below
    exact below
  have nodeBelow : node.id.occurrence.index < state.nextOccurrence := by
    rw [nodeId]
    exact Nat.lt_of_lt_of_le allocatedBelow beforeRecord.nextOccurrence_le
  exact
    (allocateStatementId_success_occurrenceBoundExtends allocation).trans
      (beforeRecord.trans
        (State.OccurrenceBoundExtends.recordNode state (.statement node)
          nodeBelow))

private theorem recordExpressionNode_after_allocation_occurrenceBoundExtends
    (state : State) (node : ExpressionNode)
    (nodeId : node.id = state.allocateExpressionId.1) :
    state.OccurrenceBoundExtends
      (state.allocateExpressionId.2.recordNode (.expression node)) := by
  have nodeBelow :
      node.id.occurrence.index < state.allocateExpressionId.2.nextOccurrence := by
    rw [nodeId]
    exact State.allocateExpressionId_index_lt_nextOccurrence state
  exact
    (State.OccurrenceBoundExtends.allocateExpressionId state).trans
      (State.OccurrenceBoundExtends.recordNode state.allocateExpressionId.2
        (.expression node) nodeBelow)

private theorem recordSelectedCall_after_allocation_occurrenceBoundExtends
    {initial allocated : State} {call : ExpressionId}
    (source callee : Syntax.Expr) (name : String)
    (arguments : List InferredExpression) (attempt : CandidateAttemptResult)
    (allocation : initial.allocateExpressionId = (call, allocated))
    (beforeRecord : allocated.OccurrenceBoundExtends attempt.state)
    (resultId : attempt.result.id = call) :
    initial.OccurrenceBoundExtends
      (recordSelectedCall source callee name arguments attempt).2 := by
  have callBelow : call.occurrence.index < allocated.nextOccurrence := by
    have below := State.allocateExpressionId_index_lt_nextOccurrence initial
    rw [allocation] at below
    exact below
  have resultBelow :
      attempt.result.id.occurrence.index < attempt.state.nextOccurrence := by
    rw [resultId]
    exact Nat.lt_of_lt_of_le callBelow beforeRecord.nextOccurrence_le
  exact
    (allocateExpressionId_success_occurrenceBoundExtends allocation).trans
      (beforeRecord.trans
        (recordSelectedCall_occurrenceBoundExtends source callee name arguments
          attempt resultBelow))

private theorem recordSelectedCallResult_after_allocation_occurrenceBoundExtends
    {initial allocated state : State} {call : ExpressionId}
    (source callee : Syntax.Expr) (name : String)
    (arguments : List InferredExpression) (attempt : CandidateAttemptResult)
    (result : InferredExpression) (trailingCoercions : List CoercionStep)
    (allocation : initial.allocateExpressionId = (call, allocated))
    (beforeRecord : allocated.OccurrenceBoundExtends state)
    (resultId : result.id = call) :
    initial.OccurrenceBoundExtends
      (recordSelectedCallResult source callee name arguments attempt result
        trailingCoercions state).2 := by
  have callBelow : call.occurrence.index < allocated.nextOccurrence := by
    have below := State.allocateExpressionId_index_lt_nextOccurrence initial
    rw [allocation] at below
    exact below
  have resultBelow : result.id.occurrence.index < state.nextOccurrence := by
    rw [resultId]
    exact Nat.lt_of_lt_of_le callBelow beforeRecord.nextOccurrence_le
  exact
    (allocateExpressionId_success_occurrenceBoundExtends allocation).trans
      (beforeRecord.trans
        (recordSelectedCallResult_occurrenceBoundExtends source callee name
          arguments attempt result trailingCoercions state resultBelow))

private theorem recordIndirectCall_after_allocation_occurrenceBoundExtends
    {initial allocated : State} {call : ExpressionId}
    (source : Syntax.Expr) (callee : InferredExpression)
    (arguments : List InferredExpression) (result : IndirectApplicationResult)
    (allocation : initial.allocateExpressionId = (call, allocated))
    (beforeRecord : allocated.OccurrenceBoundExtends result.state)
    (resultId : result.result.id = call) :
    initial.OccurrenceBoundExtends
      (recordIndirectCall source callee arguments result).2 := by
  have callBelow : call.occurrence.index < allocated.nextOccurrence := by
    have below := State.allocateExpressionId_index_lt_nextOccurrence initial
    rw [allocation] at below
    exact below
  have resultBelow :
      result.result.id.occurrence.index < result.state.nextOccurrence := by
    rw [resultId]
    exact Nat.lt_of_lt_of_le callBelow beforeRecord.nextOccurrence_le
  exact
    (allocateExpressionId_success_occurrenceBoundExtends allocation).trans
      (beforeRecord.trans
        (recordIndirectCall_occurrenceBoundExtends source callee arguments
          result resultBelow))

private theorem recordBuiltinFunctionCall_after_allocation_occurrenceBoundExtends
    {initial allocated state : State} {call : ExpressionId}
    {source callee : Syntax.Expr} {name : String}
    {function : BuiltinFunctionId} {arguments : List InferredExpression}
    {expected : Option Ty} {result : InferredExpression × State}
    (allocation : initial.allocateExpressionId = (call, allocated))
    (beforeRecord : allocated.OccurrenceBoundExtends state)
    (success : recordBuiltinFunctionCall source callee name function arguments
      call expected state = .ok result) :
    initial.OccurrenceBoundExtends result.2 := by
  have callBelow : call.occurrence.index < allocated.nextOccurrence := by
    have below := State.allocateExpressionId_index_lt_nextOccurrence initial
    rw [allocation] at below
    exact below
  have callBelowFinal : call.occurrence.index < state.nextOccurrence :=
    Nat.lt_of_lt_of_le callBelow beforeRecord.nextOccurrence_le
  exact
    (allocateExpressionId_success_occurrenceBoundExtends allocation).trans
      (beforeRecord.trans
        (recordBuiltinFunctionCall_occurrenceBoundExtends success
          callBelowFinal))

private theorem recordTraitMethodCall_after_allocation_occurrenceBoundExtends
    {initial allocated state : State} {call : ExpressionId}
    {context : Context} {source : Syntax.Expr}
    {signature : ProgramTraitSignature} {method : ProgramTraitMethodSignature}
    {arguments : List InferredExpression} {expected : Option Ty}
    {result : InferredExpression × State}
    (allocation : initial.allocateExpressionId = (call, allocated))
    (beforeRecord : allocated.OccurrenceBoundExtends state)
    (success : recordTraitMethodCall context source call signature method arguments expected
      state = .ok result) :
    initial.OccurrenceBoundExtends result.2 := by
  obtain ⟨_, _, before, nodesEq, nextEq, recorded⟩ := recordTraitMethodCall_record success
  exact recordExpressionWithExpected_after_allocation_occurrenceBoundExtends allocation recorded
    (beforeRecord.trans (.of_nodes_eq_nextOccurrence_eq nodesEq nextEq))

attribute [local grind →]
  State.OccurrenceBoundExtends.nextOccurrence_le
  unify_occurrenceBoundExtends
  withExpected_occurrenceBoundExtends
  selectFunctionCandidateFrom_occurrenceBoundExtends
  applyFunctionType_occurrenceBoundExtends
  bindLambdaParameters_occurrenceBoundExtends
  inferMatchPatternFuel_occurrenceBoundExtends
  recordBuiltinFunctionCall_occurrenceBoundExtends
  fresh_success_occurrenceBoundExtends
  addRequirementWithId_success_occurrenceBoundExtends
  addRequirementsWithIds_success_occurrenceBoundExtends
  allocateBinder_success_occurrenceBoundExtends
  allocateHiddenLocal_success_occurrenceBoundExtends
  inferUnaryOperator_occurrenceBoundExtends
  inferBinaryOperator_occurrenceBoundExtends

/-- A slice's start and stop are among its present bounds' results. -/
theorem sliceBoundIds_mem {start stop : Option Syntax.Expr} {bounds : List InferredExpression}
    {id : ExpressionId}
    (member : id ∈ (sliceBoundIds start stop bounds).1.toList ++
      (sliceBoundIds start stop bounds).2.toList) :
    ∃ bound ∈ bounds, bound.id = id := by
  rcases start with _ | start <;> rcases stop with _ | stop <;>
    rcases bounds with _ | ⟨first, _ | ⟨last, rest⟩⟩ <;>
    simp only [sliceBoundIds, Option.toList_some, Option.toList_none, List.nil_append,
      List.append_nil, List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at member <;>
    first
    | (subst member; exact ⟨_, List.mem_cons_self, rfl⟩)
    | (rcases member with rfl | rfl
       · exact ⟨_, List.mem_cons_self, rfl⟩
       · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩)

/-- The nodes that hold a slice's children, its base and then its present bounds,
hold the slice's references. -/
theorem slice_references_present {values : List InferredExpression}
    {baseResult : InferredExpression} {start stop : Option Syntax.Expr} {nodes : List Node}
    (present : NodeIdsPresent (List.map (fun expression => NodeId.expression expression.id)
      values) nodes)
    (head : values.head? = some baseResult) :
    NodeIdsPresent (NodeId.expression baseResult.id ::
      (List.map NodeId.expression (sliceBoundIds start stop values.tail).1.toList ++
        List.map NodeId.expression (sliceBoundIds start stop values.tail).2.toList)) nodes := by
  cases values with
  | nil => cases head
  | cons first rest =>
    simp only [List.head?_cons, Option.some.injEq] at head
    subst head
    intro reference member
    apply present
    rcases List.mem_cons.mp member with rfl | member
    · exact List.mem_cons_self
    · rw [← List.map_append] at member
      obtain ⟨id, idMember, rfl⟩ := List.mem_map.mp member
      obtain ⟨bound, boundMember, rfl⟩ := sliceBoundIds_mem idMember
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨bound, boundMember, rfl⟩)

/-- An occurrence-graph result from a state that differs from another only in its inference
state is one from the other: it reads only the node table and the occurrence counter. -/
private theorem occurrenceGraphResult_of_inference {state after : State}
    {inference : TypeSystem.InferState} {references : List NodeId}
    (found : OccurrenceGraphResult { state with inference } after references) :
    OccurrenceGraphResult state after references :=
  ⟨⟨found.bound.nextOccurrence_le, found.bound.nodesBelowNextOccurrence⟩,
    ⟨found.graph.ids, found.graph.closed, found.graph.shapes⟩, found.returned⟩

set_option maxHeartbeats 4000000 in
set_option maxErrors 150 in
set_option trace.grind.debug false in
private theorem inference_occurrenceBoundExtends :
    (∀ fuel context expression expected state,
      PreservesOccurrenceBound Prod.snd state
        (inferExprFuel fuel context expression expected state)) ∧
    (∀ fuel context source id instantiation arguments expected state,
      id.occurrence.index < state.nextOccurrence →
        PreservesOccurrenceBound Prod.snd state
          (inferConstructorApplicationFuel fuel context source id instantiation
            arguments expected state)) ∧
    (∀ fuel context sources expected state,
      PreservesOccurrenceBound Prod.snd state
        (inferConstructorArgumentsFuel fuel context sources expected state)) ∧
    (∀ fuel context statements expectedReturn state,
      PreservesOccurrenceBound BlockResult.state state
        (inferStatementsFuel fuel context statements expectedReturn state)) ∧
    (∀ fuel context statement expectedReturn state,
      PreservesOccurrenceBound StatementResult.state state
        (inferStatementFuel fuel context statement expectedReturn state)) ∧
    (∀ fuel context items state,
      PreservesOccurrenceBound InferredForItems.state state
        (inferForItemsFuel fuel context items state)) ∧
    (∀ fuel context item state,
      PreservesOccurrenceBound Prod.snd state
        (inferForItemFuel fuel context item state)) ∧
    (∀ fuel context target state,
      PreservesOccurrenceBound Prod.snd state
        (inferPlaceFuel fuel context target state)) ∧
    (∀ fuel context target operator value state,
      PreservesOccurrenceBound (fun result => result.2.2) state
        (inferAssignedValueFuel fuel context target operator value state)) ∧
    (∀ fuel context expressions state,
      PreservesOccurrenceBound Prod.snd state
        (inferExprsFuel fuel context expressions state)) ∧
    (∀ fuel context scrutineeType expectedReturn outerScope cases state,
      PreservesOccurrenceBound MatchCasesResult.state state
        (inferMatchCasesFuel fuel context scrutineeType expectedReturn outerScope
          cases state)) := by
  apply inferExprFuel.mutual_induct
    (motive1 := fun fuel context expression expected state =>
      PreservesOccurrenceBound Prod.snd state
        (inferExprFuel fuel context expression expected state))
    (motive2 := fun fuel context source id instantiation arguments expected
        state =>
      id.occurrence.index < state.nextOccurrence →
        PreservesOccurrenceBound Prod.snd state
          (inferConstructorApplicationFuel fuel context source id instantiation
            arguments expected state))
    (motive3 := fun fuel context sources expected state =>
      PreservesOccurrenceBound Prod.snd state
        (inferConstructorArgumentsFuel fuel context sources expected state))
    (motive4 := fun fuel context statements expectedReturn state =>
      PreservesOccurrenceBound BlockResult.state state
        (inferStatementsFuel fuel context statements expectedReturn state))
    (motive5 := fun fuel context statement expectedReturn state =>
      PreservesOccurrenceBound StatementResult.state state
        (inferStatementFuel fuel context statement expectedReturn state))
    (motive6 := fun fuel context items state =>
      PreservesOccurrenceBound InferredForItems.state state
        (inferForItemsFuel fuel context items state))
    (motive7 := fun fuel context item state =>
      PreservesOccurrenceBound Prod.snd state
        (inferForItemFuel fuel context item state))
    (motive8 := fun fuel context target state =>
      PreservesOccurrenceBound Prod.snd state
        (inferPlaceFuel fuel context target state))
    (motive9 := fun fuel context target operator value state =>
      PreservesOccurrenceBound (fun result => result.2.2) state
        (inferAssignedValueFuel fuel context target operator value state))
    (motive10 := fun fuel context expressions state =>
      PreservesOccurrenceBound Prod.snd state
        (inferExprsFuel fuel context expressions state))
    (motive11 := fun fuel context scrutineeType expectedReturn outerScope
        cases state =>
      PreservesOccurrenceBound MatchCasesResult.state state
        (inferMatchCasesFuel fuel context scrutineeType expectedReturn outerScope
          cases state))
  case case12 =>
    intros context expression expected state fuel calleeId stateAfterId
      allocationEq keyword parameters returnType body expressionEq bodyInduction
    unfold PreservesOccurrenceBound at *
    intro result success
    apply OccurrenceGraphResult.of_bound_nodes
    · occurrence_bound_ihs
      unfold inferExprFuel at success
      simp_all [bind, Except.bind]
      repeat' first | split at success
      all_goals try cases success
      all_goals try rcases v with ⟨v0a, v0b⟩
      all_goals try rcases v_1 with ⟨v1a, v1b⟩
      all_goals try rcases v_2 with ⟨v2a, v2b⟩
      all_goals try rcases v_3 with ⟨v3a, v3b⟩
      all_goals try rcases v_4 with ⟨v4a, v4b⟩
      all_goals try subst_vars
      all_goals try have bodyExtends := bodyInduction _ _ _ (by assumption)
      all_goals try have lambdaExtends :=
        bindLambdaParameters_occurrenceBoundExtends (by assumption)
      all_goals try have unifiedExtends :=
        unify_occurrenceBoundExtends (by assumption)
      all_goals try have unifiedExtends1 :=
        unify_occurrenceBoundExtends heq_1
      all_goals try have unifiedExtends2 :=
        unify_occurrenceBoundExtends heq_2
      all_goals try have unifiedExtends3 :=
        unify_occurrenceBoundExtends heq_3
      all_goals try have unifiedExtends4 :=
        unify_occurrenceBoundExtends heq_4
      all_goals try have unifiedExtends5 :=
        unify_occurrenceBoundExtends heq_5
      all_goals try have unifiedExtends6 :=
        unify_occurrenceBoundExtends heq_6
      all_goals try have unifiedExtends7 :=
        unify_occurrenceBoundExtends heq_7
      all_goals try have unifiedExtends8 :=
        unify_occurrenceBoundExtends heq_8
      all_goals try have freshExtends :=
        fresh_success_occurrenceBoundExtends (by assumption)
      all_goals try
        have parameterExtends : v.2.2.OccurrenceBoundExtends v_1 :=
          unify_occurrenceBoundExtends heq_2
      all_goals try simp_all only [except_pure_eq_ok]
      all_goals
        apply recordExpressionWithExpected_after_allocation_occurrenceBoundExtends
          (allocation := allocationEq) (success := success)
      all_goals occurrence_bound_ihs
      all_goals grind [State.OccurrenceBoundExtends.trans,
        State.OccurrenceBoundExtends.of_nodes_eq_nextOccurrence_eq,
        State.OccurrenceBoundExtends.fresh,
        State.OccurrenceBoundExtends.restoreLexicalScope,
        unify_occurrenceBoundExtends]
    · first
        | unfold inferExprFuel at success
        | unfold inferConstructorApplicationFuel at success
        | unfold inferConstructorArgumentsFuel at success
        | unfold inferStatementsFuel at success
        | unfold inferStatementFuel at success
        | unfold inferForItemsFuel at success
        | unfold inferForItemFuel at success
        | unfold inferPlaceFuel at success
        | unfold inferAssignedValueFuel at success
        | unfold inferExprsFuel at success
        | unfold inferMatchCasesFuel at success
      simp_all [bind, Except.bind]
      repeat' first | split at success
      all_goals try cases success
      all_goals try rcases v with ⟨v0a, v0b⟩
      all_goals try rcases v_1 with ⟨v1a, v1b⟩
      all_goals try rcases v_2 with ⟨v2a, v2b⟩
      all_goals try rcases v_3 with ⟨v3a, v3b⟩
      all_goals try rcases v_4 with ⟨v4a, v4b⟩
      all_goals try subst_vars
      all_goals occurrence_graph_ihs
      all_goals occurrence_state_facts [unify_occurrenceState_eq, withExpected_occurrenceState_eq, bindLambdaParameters_occurrenceState_eq, inferMatchPatternFuel_occurrenceState_eq, selectFunctionCandidateFrom_occurrenceState_eq, applyFunctionType_occurrenceState_eq, inferUnaryOperator_occurrenceState_eq, inferBinaryOperator_occurrenceState_eq, allocationExpression_nodeGraph, allocationStatement_nodeGraph, fresh_nodeGraph, freshPair_nodeGraph, freshPair_graph, binder_nodeGraph, hidden_nodeGraph]
      all_goals dsimp only [ReturnedNodeReferences.references] at *
      all_goals try simp_all only [except_pure_eq_ok]
      all_goals try simp_all only [Prod.eta]
      all_goals try exact ⟨.refl _, NodeIdsPresent.nil _⟩
      all_goals occurrence_recorder_facts [recordExpression_nodeGraph, recordExpressionWithExpected_nodeGraph, recordSelectedCallResult_nodeGraph, recordSelectedCall_nodeGraph, recordIndirectCall_nodeGraph, recordBuiltinFunctionCall_nodeGraph, recordTraitMethodCall_nodeGraph, NodeGraphProgress.recordNode, NodeGraphProgress.recordNode_present]
      all_goals occurrence_equal_node_tables
      all_goals try simp_all only [Prod.mk.injEq, List.singleton_inj]
      all_goals occurrence_graph_ihs
      all_goals try simp only [ExpressionForm.references, StatementForm.references,
        PlaceResolution.references, ↓placeIndexProjection_references,
        PlaceProjection.references, AssignmentResolution.references,
        ForItemForm.references, TypedMatchCase.references, MatchResolution.references,
        Node.references, Node.id, List.map_append, List.flatMap_append,
        List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
        Function.comp_def, Option.map_none, Option.map_some,
        Option.getD_none, Option.getD_some, Option.toList_none, Option.toList_some,
        List.append_nil, List.map_map] at *
      all_goals try grind (instances := 10000) (gen := 30) only [→ OccurrenceGraphResult.graph, → OccurrenceGraphResult.returned,
        → NodeGraphProgress.trans, → NodeIdsPresent.transport,
        NodeIdsPresent.append, NodeIdsPresent.cons, NodeIdsPresent.nil]
      all_goals try grind [OccurrenceGraphResult.graph, OccurrenceGraphResult.returned,
        OccurrenceGraphResult.bound, → NodeGraphProgress.trans, → NodeGraphProgress.trans_nodes,
        → NodeGraphProgress.ids, → NodeIdsPresent.trans,
        NodeGraphProgress.of_nodes_eq, NodeGraphProgress.recordNode,
        NodeGraphProgress.recordNode_present, → NodeIdsPresent.transport,
        NodeIdsPresent.append, NodeIdsPresent.cons, NodeIdsPresent.nil,
        unify_occurrenceState_eq, withExpected_occurrenceState_eq,
        bindLambdaParameters_occurrenceState_eq, inferMatchPatternFuel_occurrenceState_eq,
        selectFunctionCandidateFrom_occurrenceState_eq, applyFunctionType_occurrenceState_eq,
        inferUnaryOperator_occurrenceState_eq, inferBinaryOperator_occurrenceState_eq,
        freshDataConstructorInstantiation_nodes,
        State.allocateExpressionId_nodes, State.allocateStatementId_nodes,
        State.addRequirementsWithIds_nodes, State.restoreLexicalScope_nodes,
        ReturnedNodeReferences.references, ExpressionForm.references,
        StatementForm.references, PlaceResolution.references, AssignmentResolution.references,
        ForItemForm.references, TypedMatchCase.references, MatchResolution.references,
        Node.references, Node.id, Function.comp_def,
        recordExpression_fst, recordSelectedCall_fst, recordSelectedCallResult_fst, recordIndirectCall_fst]
      all_goals occurrence_split_state_pairs
      all_goals occurrence_split_conjunctions
      all_goals occurrence_singleton_inputs
      all_goals occurrence_state_facts [freshPair_graph]
      all_goals try simp_all only [Prod.mk.injEq, List.singleton_inj,
        Option.map_none, Option.map_some, Option.getD_none, Option.getD_some,
        Option.toList_none, Option.toList_some, List.map_nil, List.append_nil,
        List.map_map, Function.comp_def]
      all_goals occurrence_split_conjunctions
      all_goals occurrence_singleton_inputs
      all_goals try simp_all only [Option.map_none, Option.map_some,
        Option.getD_none, Option.getD_some, Option.toList_none, Option.toList_some,
        List.map_nil, List.append_nil, List.map_map, Function.comp_def]
      all_goals occurrence_graph_ihs
      all_goals occurrence_equal_node_tables
      all_goals try grind (instances := 10000) (gen := 30) only [
        → OccurrenceGraphResult.graph, → OccurrenceGraphResult.returned,
        → NodeGraphProgress.trans, → NodeIdsPresent.transport,
        NodeIdsPresent.append, NodeIdsPresent.cons, NodeIdsPresent.nil]

  case case72 =>
    intros fuel context target operator value state placeInduction
      valueInduction
    unfold PreservesOccurrenceBound at *
    intro result success
    apply OccurrenceGraphResult.of_bound_nodes
    · occurrence_bound_ihs
      unfold inferAssignedValueFuel at success
      simp_all [bind, Except.bind]
      repeat' first | split at success
      all_goals try cases success
      all_goals try rcases v with ⟨v0a, v0b⟩
      all_goals try rcases v_1 with ⟨v1a, v1b⟩
      all_goals try rcases v_2 with ⟨v2a, v2b⟩
      all_goals try subst_vars
      all_goals try have placeExtends :=
        pair_except_occurrenceBoundExtends placeInduction (by assumption)
      all_goals try have valueExtends :=
        pair_except_occurrenceBoundExtends (valueInduction _ _) (by assumption)
      all_goals try have unifiedExtends :=
        unify_occurrenceBoundExtends (by assumption)
      all_goals simp_all [Prod.eta]
      all_goals grind [State.OccurrenceBoundExtends.trans]
    · first
        | unfold inferExprFuel at success
        | unfold inferConstructorApplicationFuel at success
        | unfold inferConstructorArgumentsFuel at success
        | unfold inferStatementsFuel at success
        | unfold inferStatementFuel at success
        | unfold inferForItemsFuel at success
        | unfold inferForItemFuel at success
        | unfold inferPlaceFuel at success
        | unfold inferAssignedValueFuel at success
        | unfold inferExprsFuel at success
        | unfold inferMatchCasesFuel at success
      simp_all [bind, Except.bind]
      repeat' first | split at success
      all_goals try cases success
      all_goals try rcases v with ⟨v0a, v0b⟩
      all_goals try rcases v_1 with ⟨v1a, v1b⟩
      all_goals try rcases v_2 with ⟨v2a, v2b⟩
      all_goals try rcases v_3 with ⟨v3a, v3b⟩
      all_goals try rcases v_4 with ⟨v4a, v4b⟩
      all_goals try subst_vars
      all_goals occurrence_graph_ihs
      all_goals occurrence_state_facts [unify_occurrenceState_eq, withExpected_occurrenceState_eq, bindLambdaParameters_occurrenceState_eq, inferMatchPatternFuel_occurrenceState_eq, selectFunctionCandidateFrom_occurrenceState_eq, applyFunctionType_occurrenceState_eq, inferUnaryOperator_occurrenceState_eq, inferBinaryOperator_occurrenceState_eq, allocationExpression_nodeGraph, allocationStatement_nodeGraph, fresh_nodeGraph, freshPair_nodeGraph, freshPair_graph, binder_nodeGraph, hidden_nodeGraph]
      all_goals dsimp only [ReturnedNodeReferences.references] at *
      all_goals try simp_all only [except_pure_eq_ok]
      all_goals try simp_all only [Prod.eta]
      all_goals try exact ⟨.refl _, NodeIdsPresent.nil _⟩
      all_goals occurrence_recorder_facts [recordExpression_nodeGraph, recordExpressionWithExpected_nodeGraph, recordSelectedCallResult_nodeGraph, recordSelectedCall_nodeGraph, recordIndirectCall_nodeGraph, recordBuiltinFunctionCall_nodeGraph, recordTraitMethodCall_nodeGraph, NodeGraphProgress.recordNode, NodeGraphProgress.recordNode_present]
      all_goals occurrence_equal_node_tables
      all_goals try simp_all only [Prod.mk.injEq, List.singleton_inj]
      all_goals occurrence_graph_ihs
      all_goals try simp only [ExpressionForm.references, StatementForm.references,
        PlaceResolution.references, ↓placeIndexProjection_references,
        PlaceProjection.references, AssignmentResolution.references,
        ForItemForm.references, TypedMatchCase.references, MatchResolution.references,
        Node.references, Node.id, List.map_append, List.flatMap_append,
        List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
        Function.comp_def, Option.map_none, Option.map_some,
        Option.getD_none, Option.getD_some, Option.toList_none, Option.toList_some,
        List.append_nil, List.map_map] at *
      all_goals try grind (instances := 10000) (gen := 30) only [→ OccurrenceGraphResult.graph, → OccurrenceGraphResult.returned,
        → NodeGraphProgress.trans, → NodeIdsPresent.transport,
        NodeIdsPresent.append, NodeIdsPresent.cons, NodeIdsPresent.nil]
      all_goals try grind [OccurrenceGraphResult.graph, OccurrenceGraphResult.returned,
        OccurrenceGraphResult.bound, → NodeGraphProgress.trans, → NodeGraphProgress.trans_nodes,
        → NodeGraphProgress.ids, → NodeIdsPresent.trans,
        NodeGraphProgress.of_nodes_eq, NodeGraphProgress.recordNode,
        NodeGraphProgress.recordNode_present, → NodeIdsPresent.transport,
        NodeIdsPresent.append, NodeIdsPresent.cons, NodeIdsPresent.nil,
        unify_occurrenceState_eq, withExpected_occurrenceState_eq,
        bindLambdaParameters_occurrenceState_eq, inferMatchPatternFuel_occurrenceState_eq,
        selectFunctionCandidateFrom_occurrenceState_eq, applyFunctionType_occurrenceState_eq,
        inferUnaryOperator_occurrenceState_eq, inferBinaryOperator_occurrenceState_eq,
        freshDataConstructorInstantiation_nodes,
        State.allocateExpressionId_nodes, State.allocateStatementId_nodes,
        State.addRequirementsWithIds_nodes, State.restoreLexicalScope_nodes,
        ReturnedNodeReferences.references, ExpressionForm.references,
        StatementForm.references, PlaceResolution.references, AssignmentResolution.references,
        ForItemForm.references, TypedMatchCase.references, MatchResolution.references,
        Node.references, Node.id, Function.comp_def,
        recordExpression_fst, recordSelectedCall_fst, recordSelectedCallResult_fst, recordIndirectCall_fst]
      all_goals occurrence_split_state_pairs
      all_goals occurrence_split_conjunctions
      all_goals occurrence_singleton_inputs
      all_goals occurrence_state_facts [freshPair_graph]
      all_goals try simp_all only [Prod.mk.injEq, List.singleton_inj,
        Option.map_none, Option.map_some, Option.getD_none, Option.getD_some,
        Option.toList_none, Option.toList_some, List.map_nil, List.append_nil,
        List.map_map, Function.comp_def]
      all_goals occurrence_split_conjunctions
      all_goals occurrence_singleton_inputs
      all_goals try simp_all only [Option.map_none, Option.map_some,
        Option.getD_none, Option.getD_some, Option.toList_none, Option.toList_some,
        List.map_nil, List.append_nil, List.map_map, Function.comp_def]
      all_goals occurrence_graph_ihs
      all_goals occurrence_equal_node_tables
      all_goals try grind (instances := 10000) (gen := 30) only [
        → OccurrenceGraphResult.graph, → OccurrenceGraphResult.returned,
        → NodeGraphProgress.trans, → NodeIdsPresent.transport,
        NodeIdsPresent.append, NodeIdsPresent.cons, NodeIdsPresent.nil]

  case case69 =>
    unfold PreservesOccurrenceBound at *
    intros
    simp_all only [inferPlaceFuel]
  all_goals
    intros
    unfold PreservesOccurrenceBound at *
    intro result success
    apply OccurrenceGraphResult.of_bound_nodes
    · occurrence_bound_ihs
      first
        | unfold inferExprFuel at success
        | unfold inferConstructorApplicationFuel at success
        | unfold inferConstructorArgumentsFuel at success
        | unfold inferStatementsFuel at success
        | unfold inferStatementFuel at success
        | unfold inferForItemsFuel at success
        | unfold inferForItemFuel at success
        | unfold inferPlaceFuel at success
        | unfold inferAssignedValueFuel at success
        | unfold inferExprsFuel at success
        | unfold inferMatchCasesFuel at success
      simp_all [bind, Except.bind]
      repeat' first | split at success
      all_goals try cases success
      all_goals try rcases v with ⟨v0a, v0b⟩
      all_goals try rcases v_1 with ⟨v1a, v1b⟩
      all_goals try rcases v_2 with ⟨v2a, v2b⟩
      all_goals try rcases v_3 with ⟨v3a, v3b⟩
      all_goals try rcases v_4 with ⟨v4a, v4b⟩
      all_goals try subst_vars
      all_goals try
        have argumentsGraph := tupleArguments_preserved
          (property := fun state result =>
            OccurrenceGraphResult state result.2 (ReturnedNodeReferences.references result))
          (by with_reducible assumption)
          (fun start startEq result found => by
            rw [startEq] at found
            exact occurrenceGraphResult_of_inference found)
          (by with_reducible assumption) (by with_reducible assumption)
      all_goals try
        have argumentsGraph := callArguments_preserved
          (property := fun state result =>
            OccurrenceGraphResult state result.2 (ReturnedNodeReferences.references result))
          (by with_reducible assumption)
          (fun start startEq result found => by
            rw [startEq] at found
            exact occurrenceGraphResult_of_inference found)
          (by with_reducible assumption) (by with_reducible assumption)
      all_goals try have argumentsBound := argumentsGraph.bound
      all_goals try have argumentsNodes := argumentsGraph.graph
      all_goals try have argumentsReturned := argumentsGraph.returned
      all_goals occurrence_bound_ihs
      all_goals try specialize ih1 (by
        grind [State.allocateExpressionId_index_lt_nextOccurrence,
          State.OccurrenceBoundExtends.trans])
      all_goals try specialize ih2 (by
        grind [State.allocateExpressionId_index_lt_nextOccurrence,
          State.OccurrenceBoundExtends.trans])
      all_goals try specialize ih3 (by
        grind [State.allocateExpressionId_index_lt_nextOccurrence,
          State.OccurrenceBoundExtends.trans])
      all_goals first
        | specialize ih1 _ _ _ _ (by assumption)
        | specialize ih1 _ _ _ (by assumption)
        | specialize ih1 _ _ (by assumption)
        | skip
      all_goals first
        | specialize ih2 _ _ _ _ (by assumption)
        | specialize ih2 _ _ _ (by assumption)
        | specialize ih2 _ _ (by assumption)
        | skip
      all_goals first
        | specialize ih3 _ _ _ _ (by assumption)
        | specialize ih3 _ _ _ (by assumption)
        | specialize ih3 _ _ (by assumption)
        | skip
      all_goals first
        | have ih1Extends := pair_eq_occurrenceBoundExtends ih1
        | have ih1Extends := triple_eq_occurrenceBoundExtends ih1
        | skip
      all_goals first
        | have ih2Extends := pair_eq_occurrenceBoundExtends ih2
        | have ih2Extends := triple_eq_occurrenceBoundExtends ih2
        | skip
      all_goals first
        | have ih3Extends := pair_eq_occurrenceBoundExtends ih3
        | have ih3Extends := triple_eq_occurrenceBoundExtends ih3
        | skip
      all_goals try have unifiedExtends :=
        unify_occurrenceBoundExtends (by assumption)
      all_goals try
        have recordDirectExtends :=
          recordExpressionWithExpected_occurrenceBoundExtends
            (success := by assumption)
            (idBelow := by
              grind [State.OccurrenceBoundExtends.trans])
      all_goals try
        have recordExtends :=
          recordExpressionWithExpected_after_allocation_occurrenceBoundExtends
            (allocation := by assumption)
            (success := by assumption)
            (beforeRecord := by
              first
                | exact
                    .of_nodes_eq_nextOccurrence_eq rfl rfl
                | grind [State.OccurrenceBoundExtends.trans,
                    State.OccurrenceBoundExtends.of_nodes_eq_nextOccurrence_eq,
                    State.OccurrenceBoundExtends.fresh,
                    State.OccurrenceBoundExtends.addRequirementWithId,
                    State.OccurrenceBoundExtends.addRequirementsWithIds])
      all_goals try have lambdaExtends :=
        bindLambdaParameters_occurrenceBoundExtends (by assumption)
      all_goals try have patternExtends :=
        inferMatchPatternFuel_occurrenceBoundExtends (by assumption)
      all_goals try have selectionExtends :=
        selectFunctionCandidateFrom_occurrenceBoundExtends (by assumption)
      all_goals try have selectionResultId :=
        selectFunctionCandidateFrom_result_id (by assumption)
      all_goals try have expectedExtends :=
        withExpected_occurrenceBoundExtends (by assumption)
      all_goals try have expectedExpressionId :=
        withExpected_success_expression_id (by assumption)
      all_goals try have applicationExtends :=
        applyFunctionType_occurrenceBoundExtends (by assumption)
      all_goals try have applicationResultId :=
        applyFunctionType_result_id (by assumption)
      all_goals try have unaryExtends :=
        inferUnaryOperator_occurrenceBoundExtends (by assumption)
      all_goals try have binaryExtends :=
        inferBinaryOperator_occurrenceBoundExtends (by assumption)
      all_goals try have selectedRecordExtends :=
        recordSelectedCall_occurrenceBoundExtends _ _ _ _ _ (by
          grind [State.allocateExpressionId_index_lt_nextOccurrence,
            State.OccurrenceBoundExtends.trans])
      all_goals try have selectedResultRecordExtends :=
        recordSelectedCallResult_occurrenceBoundExtends _ _ _ _ _ _ _ _ (by
          grind [State.allocateExpressionId_index_lt_nextOccurrence,
            State.OccurrenceBoundExtends.trans])
      all_goals try have indirectRecordExtends :=
        recordIndirectCall_occurrenceBoundExtends _ _ _ _ (by
          grind [State.allocateExpressionId_index_lt_nextOccurrence,
            State.OccurrenceBoundExtends.trans])
      all_goals try
        have builtinExtends :=
          recordBuiltinFunctionCall_occurrenceBoundExtends
            (success := by assumption)
            (callBelow := by
              grind [State.allocateExpressionId_index_lt_nextOccurrence,
                State.OccurrenceBoundExtends.trans])
      all_goals try have constructorExtends :=
        freshDataConstructorInstantiation_occurrenceBoundExtends _ _ _
      all_goals try have expressionAllocationExtends :=
        allocateExpressionId_success_occurrenceBoundExtends (by assumption)
      all_goals try have statementAllocationExtends :=
        allocateStatementId_success_occurrenceBoundExtends (by assumption)
      all_goals try have freshExtends :=
        fresh_success_occurrenceBoundExtends (by assumption)
      all_goals try have requirementExtends :=
        addRequirementWithId_success_occurrenceBoundExtends (by assumption)
      all_goals try have requirementsExtends :=
        addRequirementsWithIds_success_occurrenceBoundExtends (by assumption)
      all_goals try have binderExtends :=
        allocateBinder_success_occurrenceBoundExtends (by assumption)
      all_goals try have hiddenLocalExtends :=
        allocateHiddenLocal_success_occurrenceBoundExtends (by assumption)
      all_goals try have exactState12 :
          state_1.OccurrenceBoundExtends state_2 :=
        .of_nodes_eq_nextOccurrence_eq rfl rfl
      all_goals try have exactState23 :
          state_2.OccurrenceBoundExtends state_3 :=
        .of_nodes_eq_nextOccurrence_eq rfl rfl
      all_goals try have exactState34 :
          state_3.OccurrenceBoundExtends state_4 :=
        .of_nodes_eq_nextOccurrence_eq rfl rfl
      all_goals first
        | apply recordSelectedCall_after_allocation_occurrenceBoundExtends
            (allocation := by assumption) (resultId := by assumption)
        | apply recordSelectedCallResult_after_allocation_occurrenceBoundExtends
            (allocation := by assumption) (resultId := by assumption)
        | apply recordIndirectCall_after_allocation_occurrenceBoundExtends
            (allocation := by assumption) (resultId := by assumption)
        | apply
            recordBuiltinFunctionCall_after_allocation_occurrenceBoundExtends
              (allocation := by assumption) (success := by assumption)
        | apply
            recordTraitMethodCall_after_allocation_occurrenceBoundExtends
              (allocation := by assumption) (success := by assumption)
        | apply
            recordExpressionWithExpected_after_allocation_occurrenceBoundExtends
              (allocation := by assumption) (success := by assumption)
        | apply recordStatement_after_allocation_occurrenceBoundExtends
            (allocation := by assumption) (node := _) (nodeId := rfl)
        | skip
      all_goals try simp_all only [except_pure_eq_ok]
      all_goals try simp_all [Prod.eta]
      all_goals try simp_all [State.addRequirementWithId,
        State.addRequirementsWithIds, State.allocateBinder,
        bind, Except.bind]
      all_goals try exact
        replaceInference_addRequirementsWithIds_occurrenceBoundExtends _ _ _
      all_goals try exact
        replaceLocals_allocateBinder_occurrenceBoundExtends _ _ _ _ _ _ _
      all_goals try exact .refl _
      all_goals occurrence_bound_ihs
      all_goals grind [State.OccurrenceBoundExtends.trans,
        State.OccurrenceBoundExtends.of_nodes_eq_nextOccurrence_eq,
        State.OccurrenceBoundExtends.fresh,
        State.OccurrenceBoundExtends.withLocals,
        State.OccurrenceBoundExtends.restoreLexicalScope,
        State.OccurrenceBoundExtends.allocateBinder,
        State.OccurrenceBoundExtends.allocateHiddenLocal,
        State.OccurrenceBoundExtends.allocateExpressionId,
        State.OccurrenceBoundExtends.allocateStatementId,
        State.OccurrenceBoundExtends.recordNode,
        State.OccurrenceBoundExtends.addRequirementWithId,
        State.OccurrenceBoundExtends.addRequirementsWithIds,
        recordExpressionWithExpected_after_allocation_occurrenceBoundExtends,
        recordStatement_after_allocation_occurrenceBoundExtends,
        recordExpressionNode_after_allocation_occurrenceBoundExtends,
        recordSelectedCall_after_allocation_occurrenceBoundExtends,
        recordSelectedCallResult_after_allocation_occurrenceBoundExtends,
        recordIndirectCall_after_allocation_occurrenceBoundExtends,
        recordBuiltinFunctionCall_after_allocation_occurrenceBoundExtends,
        recordTraitMethodCall_after_allocation_occurrenceBoundExtends,
        recordExpression_occurrenceBoundExtends,
        recordSelectedCallResult_occurrenceBoundExtends,
        recordSelectedCall_occurrenceBoundExtends,
        recordIndirectCall_occurrenceBoundExtends,
        freshDataConstructorInstantiation_occurrenceBoundExtends,
        inferUnaryOperator_occurrenceState_eq,
        inferBinaryOperator_occurrenceState_eq,
        State.allocateExpressionId_value,
        State.allocateExpressionId_index_lt_nextOccurrence,
        State.allocateStatementId_index_lt_nextOccurrence]
    · first
        | unfold inferExprFuel at success
        | unfold inferConstructorApplicationFuel at success
        | unfold inferConstructorArgumentsFuel at success
        | unfold inferStatementsFuel at success
        | unfold inferStatementFuel at success
        | unfold inferForItemsFuel at success
        | unfold inferForItemFuel at success
        | unfold inferPlaceFuel at success
        | unfold inferAssignedValueFuel at success
        | unfold inferExprsFuel at success
        | unfold inferMatchCasesFuel at success
      simp_all [bind, Except.bind]
      repeat' first | split at success
      all_goals try cases success
      all_goals try rcases v with ⟨v0a, v0b⟩
      all_goals try rcases v_1 with ⟨v1a, v1b⟩
      all_goals try rcases v_2 with ⟨v2a, v2b⟩
      all_goals try rcases v_3 with ⟨v3a, v3b⟩
      all_goals try rcases v_4 with ⟨v4a, v4b⟩
      all_goals try subst_vars
      all_goals try
        have argumentsGraph := tupleArguments_preserved
          (property := fun state result =>
            OccurrenceGraphResult state result.2 (ReturnedNodeReferences.references result))
          (by with_reducible assumption)
          (fun start startEq result found => by
            rw [startEq] at found
            exact occurrenceGraphResult_of_inference found)
          (by with_reducible assumption) (by with_reducible assumption)
      all_goals try
        have argumentsGraph := callArguments_preserved
          (property := fun state result =>
            OccurrenceGraphResult state result.2 (ReturnedNodeReferences.references result))
          (by with_reducible assumption)
          (fun start startEq result found => by
            rw [startEq] at found
            exact occurrenceGraphResult_of_inference found)
          (by with_reducible assumption) (by with_reducible assumption)
      all_goals try have argumentsBound := argumentsGraph.bound
      all_goals try have argumentsNodes := argumentsGraph.graph
      all_goals try have argumentsReturned := argumentsGraph.returned
      all_goals occurrence_graph_ihs
      all_goals occurrence_state_facts [unify_occurrenceState_eq, withExpected_occurrenceState_eq, bindLambdaParameters_occurrenceState_eq, inferMatchPatternFuel_occurrenceState_eq, selectFunctionCandidateFrom_occurrenceState_eq, applyFunctionType_occurrenceState_eq, inferUnaryOperator_occurrenceState_eq, inferBinaryOperator_occurrenceState_eq, allocationExpression_nodeGraph, allocationStatement_nodeGraph, fresh_nodeGraph, freshPair_nodeGraph, freshPair_graph, binder_nodeGraph, hidden_nodeGraph]
      all_goals dsimp only [ReturnedNodeReferences.references] at *
      all_goals try simp_all only [except_pure_eq_ok]
      all_goals try simp_all only [Prod.eta]
      all_goals try exact ⟨.refl _, NodeIdsPresent.nil _⟩
      all_goals occurrence_recorder_facts [recordExpression_nodeGraph, recordExpressionWithExpected_nodeGraph, recordSelectedCallResult_nodeGraph, recordSelectedCall_nodeGraph, recordIndirectCall_nodeGraph, recordBuiltinFunctionCall_nodeGraph, recordTraitMethodCall_nodeGraph, NodeGraphProgress.recordNode, NodeGraphProgress.recordNode_present]
      all_goals occurrence_equal_node_tables
      all_goals try simp_all only [Prod.mk.injEq, List.singleton_inj]
      all_goals occurrence_graph_ihs
      all_goals try simp only [ExpressionForm.references, StatementForm.references,
        PlaceResolution.references, ↓placeIndexProjection_references,
        PlaceProjection.references, AssignmentResolution.references,
        ForItemForm.references, TypedMatchCase.references, MatchResolution.references,
        Node.references, Node.id, List.map_append, List.flatMap_append,
        List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
        Function.comp_def, Option.map_none, Option.map_some,
        Option.getD_none, Option.getD_some, Option.toList_none, Option.toList_some,
        List.append_nil, List.map_map] at *
      all_goals try grind (instances := 10000) (gen := 30) only [→ OccurrenceGraphResult.graph, → OccurrenceGraphResult.returned,
        → NodeGraphProgress.trans, → NodeIdsPresent.transport,
        NodeIdsPresent.append, NodeIdsPresent.cons, NodeIdsPresent.nil]
      all_goals try grind [OccurrenceGraphResult.graph, OccurrenceGraphResult.returned,
        OccurrenceGraphResult.bound, → NodeGraphProgress.trans, → NodeGraphProgress.trans_nodes,
        → NodeGraphProgress.ids, → NodeIdsPresent.trans,
        NodeGraphProgress.of_nodes_eq, NodeGraphProgress.recordNode,
        NodeGraphProgress.recordNode_present, → NodeIdsPresent.transport,
        NodeIdsPresent.append, NodeIdsPresent.cons, NodeIdsPresent.nil,
        unify_occurrenceState_eq, withExpected_occurrenceState_eq,
        bindLambdaParameters_occurrenceState_eq, inferMatchPatternFuel_occurrenceState_eq,
        selectFunctionCandidateFrom_occurrenceState_eq, applyFunctionType_occurrenceState_eq,
        inferUnaryOperator_occurrenceState_eq, inferBinaryOperator_occurrenceState_eq,
        freshDataConstructorInstantiation_nodes,
        State.allocateExpressionId_nodes, State.allocateStatementId_nodes,
        State.addRequirementsWithIds_nodes, State.restoreLexicalScope_nodes,
        ReturnedNodeReferences.references, ExpressionForm.references,
        StatementForm.references, PlaceResolution.references, AssignmentResolution.references,
        ForItemForm.references, TypedMatchCase.references, MatchResolution.references,
        Node.references, Node.id, Function.comp_def,
        recordExpression_fst, recordSelectedCall_fst, recordSelectedCallResult_fst, recordIndirectCall_fst]
      all_goals occurrence_split_state_pairs
      all_goals try (obtain ⟨argumentsEq, _⟩ := arrayLengthArgument_ok (by assumption); subst argumentsEq; try simp only [List.map_cons, List.map_nil] at *)
      all_goals try (obtain ⟨argumentsEq, _⟩ := sliceCopyArgument_ok (by assumption); subst argumentsEq; try simp only [List.map_cons, List.map_nil] at *)
      all_goals try (obtain ⟨argumentsEq, _⟩ := memrefStoreArguments_ok (by assumption); subst argumentsEq; try simp only [List.map_cons, List.map_nil] at *)
      all_goals try (obtain ⟨argumentsEq, _⟩ := memrefLoadArgument_ok (by assumption); subst argumentsEq; try simp only [List.map_cons, List.map_nil] at *)
      all_goals try (obtain ⟨argumentsEq, _⟩ := elementRefArguments_ok (by assumption); subst argumentsEq; try simp only [List.map_cons, List.map_nil] at *)
      all_goals occurrence_split_conjunctions
      all_goals occurrence_singleton_inputs
      all_goals occurrence_state_facts [freshPair_graph]
      all_goals try simp_all only [Prod.mk.injEq, List.singleton_inj,
        Option.map_none, Option.map_some, Option.getD_none, Option.getD_some,
        Option.toList_none, Option.toList_some, List.map_nil, List.append_nil,
        List.map_map, Function.comp_def]
      all_goals occurrence_split_conjunctions
      all_goals occurrence_singleton_inputs
      all_goals try simp_all only [Option.map_none, Option.map_some,
        Option.getD_none, Option.getD_some, Option.toList_none, Option.toList_some,
        List.map_nil, List.append_nil, List.map_map, Function.comp_def]
      all_goals occurrence_graph_ihs
      all_goals occurrence_equal_node_tables
      all_goals try grind (instances := 10000) (gen := 30) only [
        → OccurrenceGraphResult.graph, → OccurrenceGraphResult.returned,
        → NodeGraphProgress.trans, → NodeIdsPresent.transport,
        NodeIdsPresent.append, NodeIdsPresent.cons, NodeIdsPresent.nil]
      -- A slice's references are its children's: its base and its present bounds.
      all_goals try
        specialize recorder_graph (slice_references_present graph_fact (by assumption))
      all_goals try grind (instances := 10000) (gen := 30) only [
        → OccurrenceGraphResult.graph, → OccurrenceGraphResult.returned,
        → NodeGraphProgress.trans, → NodeIdsPresent.transport,
        NodeIdsPresent.append, NodeIdsPresent.cons, NodeIdsPresent.nil]
      -- Both a primitive proxy and a declared nullary witness have no child occurrences.
      all_goals
        obtain ⟨graph, present⟩ := recordExpressionWithExpected_nodeGraph success
          (by rw [ProxyWitness.references]; exact NodeIdsPresent.nil _)
        exact ⟨NodeGraphProgress.trans (by assumption) graph, present⟩


/-- Every successful expression traversal preserves the occurrence-allocation
bound from its input state. -/
theorem inferExprFuel_occurrenceGraph
    {fuel : Nat} {context : Context} {expression : Syntax.Expr}
    {expected : Option Ty} {state : State}
    {result : InferredExpression × State}
    (success : inferExprFuel fuel context expression expected state =
      .ok result) :
    OccurrenceGraphResult state result.2 (ReturnedNodeReferences.references result) :=
  (inference_occurrenceBoundExtends.1 fuel context expression expected state
    result success)

/-- Statement-list inference preserves the occurrence-allocation bound. -/
theorem inferStatementsFuel_occurrenceGraph
    {fuel : Nat} {context : Context} {statements : List Syntax.Statement}
    {expectedReturn : Ty} {state : State} {result : BlockResult}
    (success : inferStatementsFuel fuel context statements expectedReturn state =
      .ok result) :
    OccurrenceGraphResult state result.state (ReturnedNodeReferences.references result) :=
  (inference_occurrenceBoundExtends.2.2.2.1 fuel context statements
    expectedReturn state result success)

/-- Single-statement inference preserves the occurrence-allocation bound. -/
theorem inferStatementFuel_occurrenceGraph
    {fuel : Nat} {context : Context} {statement : Syntax.Statement}
    {expectedReturn : Ty} {state : State} {result : StatementResult}
    (success : inferStatementFuel fuel context statement expectedReturn state =
      .ok result) :
    OccurrenceGraphResult state result.state (ReturnedNodeReferences.references result) :=
  (inference_occurrenceBoundExtends.2.2.2.2.1 fuel context statement
    expectedReturn state result success)

/-- Expose the for-item-list component of the mutual occurrence theorem for
source-soundness proofs of `for` initializer and post-item traversals. -/
theorem inferForItemsFuel_occurrenceGraph
    {fuel : Nat} {context : Context} {items : List Syntax.ForItem}
    {state : State} {result : InferredForItems}
    (success : inferForItemsFuel fuel context items state = .ok result) :
    OccurrenceGraphResult state result.state (ReturnedNodeReferences.references result) :=
  (inference_occurrenceBoundExtends.2.2.2.2.2.1 fuel context items state
    result success)

/-- Expose the single-for-item component used by the source-ordered
initializer/post-item proof. -/
theorem inferForItemFuel_occurrenceGraph
    {fuel : Nat} {context : Context} {item : Syntax.ForItem}
    {state : State} {result : ForItemForm × State}
    (success : inferForItemFuel fuel context item state = .ok result) :
    OccurrenceGraphResult state result.2 (ReturnedNodeReferences.references result) :=
  (inference_occurrenceBoundExtends.2.2.2.2.2.2.1 fuel context item state
    result success)

/-- Expose the match-case component of the mutual occurrence theorem so
soundness proofs can follow a checked explicit arm into a default body. -/
theorem inferMatchCasesFuel_occurrenceGraph
    {fuel : Nat} {context : Context}
    {scrutineeType expectedReturn : Ty}
    {outerScope : LexicalScope} {cases : List Syntax.MatchCase}
    {state : State} {result : MatchCasesResult}
    (success : inferMatchCasesFuel fuel context scrutineeType expectedReturn
      outerScope cases state = .ok result) :
    OccurrenceGraphResult state result.state (ReturnedNodeReferences.references result) :=
  (inference_occurrenceBoundExtends.2.2.2.2.2.2.2.2.2.2 fuel context
    scrutineeType expectedReturn outerScope cases state result success)

/-- Expose expression-list occurrence preservation for the synthetic tuple
constructed when a `match` has multiple scrutinees. -/
theorem inferExprsFuel_occurrenceGraph
    {fuel : Nat} {context : Context}
    {expressions : List Syntax.Expr} {state : State}
    {result : List InferredExpression × State}
    (success : inferExprsFuel fuel context expressions state = .ok result) :
    OccurrenceGraphResult state result.2 (ReturnedNodeReferences.references result) :=
  (inference_occurrenceBoundExtends.2.2.2.2.2.2.2.2.2.1 fuel context
    expressions state result success)

/-- Place inference preserves the occurrence-allocation bound through each
mapping-key expression and nested place projection. -/
theorem inferPlaceFuel_occurrenceGraph
    {fuel : Nat} {context : Context} {target : Syntax.Expr}
    {state : State} {result : PlaceResolution × State}
    (success : inferPlaceFuel fuel context target state = .ok result) :
    OccurrenceGraphResult state result.2 (ReturnedNodeReferences.references result) :=
  (inference_occurrenceBoundExtends.2.2.2.2.2.2.2.1 fuel context target
    state result success)

/-- Assigned-value inference preserves the bound across its place and RHS. -/
theorem inferAssignedValueFuel_occurrenceGraph
    {fuel : Nat} {context : Context} {target : Syntax.Expr}
    {operator : Syntax.ValueAssignOp} {value : Syntax.Expr}
    {state : State}
    {result : AssignmentResolution × InferredExpression × State}
    (success : inferAssignedValueFuel fuel context target operator value
      state = .ok result) :
    OccurrenceGraphResult state result.2.2 (ReturnedNodeReferences.references result) :=
  (inference_occurrenceBoundExtends.2.2.2.2.2.2.2.2.1 fuel context target
    operator value state result success)

/-- Constructor application retains its actual recorded root and child edges. -/
theorem inferConstructorApplicationFuel_occurrenceGraph
    {fuel : Nat} {context : Context} {source : Syntax.Expr} {id : ExpressionId}
    {instantiation : DataConstructorInstantiation} {arguments : List Syntax.Expr}
    {expected : Option Ty} {state : State} {result : InferredExpression × State}
    (accepted : inferConstructorApplicationFuel fuel context source id instantiation
      arguments expected state = .ok result)
    (idBelow : id.occurrence.index < state.nextOccurrence) :
    OccurrenceGraphResult state result.2 (ReturnedNodeReferences.references result) :=
  inference_occurrenceBoundExtends.2.1 fuel context source id instantiation
    arguments expected state idBelow result accepted

/-- Ordered constructor arguments retain all actual returned expression roots. -/
theorem inferConstructorArgumentsFuel_occurrenceGraph
    {fuel : Nat} {context : Context} {sources : List Syntax.Expr}
    {expected : List Ty} {state : State} {result : List InferredExpression × State}
    (accepted : inferConstructorArgumentsFuel fuel context sources expected state = .ok result) :
    OccurrenceGraphResult state result.2 (ReturnedNodeReferences.references result) :=
  inference_occurrenceBoundExtends.2.2.1 fuel context sources expected state result accepted

/-- Every successful expression traversal preserves the occurrence-allocation
bound from its input state. -/
theorem inferExprFuel_occurrenceBoundExtends
    {fuel : Nat} {context : Context} {expression : Syntax.Expr}
    {expected : Option Ty} {state : State}
    {result : InferredExpression × State}
    (success : inferExprFuel fuel context expression expected state =
      .ok result) :
    state.OccurrenceBoundExtends result.2 :=
  (inference_occurrenceBoundExtends.1 fuel context expression expected state
    result success).bound

/-- Statement-list inference preserves the occurrence-allocation bound. -/
theorem inferStatementsFuel_occurrenceBoundExtends
    {fuel : Nat} {context : Context} {statements : List Syntax.Statement}
    {expectedReturn : Ty} {state : State} {result : BlockResult}
    (success : inferStatementsFuel fuel context statements expectedReturn state =
      .ok result) :
    state.OccurrenceBoundExtends result.state :=
  (inference_occurrenceBoundExtends.2.2.2.1 fuel context statements
    expectedReturn state result success).bound

/-- Single-statement inference preserves the occurrence-allocation bound. -/
theorem inferStatementFuel_occurrenceBoundExtends
    {fuel : Nat} {context : Context} {statement : Syntax.Statement}
    {expectedReturn : Ty} {state : State} {result : StatementResult}
    (success : inferStatementFuel fuel context statement expectedReturn state =
      .ok result) :
    state.OccurrenceBoundExtends result.state :=
  (inference_occurrenceBoundExtends.2.2.2.2.1 fuel context statement
    expectedReturn state result success).bound

/-- Expose the for-item-list component of the mutual occurrence theorem for
source-soundness proofs of `for` initializer and post-item traversals. -/
theorem inferForItemsFuel_occurrenceBoundExtends
    {fuel : Nat} {context : Context} {items : List Syntax.ForItem}
    {state : State} {result : InferredForItems}
    (success : inferForItemsFuel fuel context items state = .ok result) :
    state.OccurrenceBoundExtends result.state :=
  (inference_occurrenceBoundExtends.2.2.2.2.2.1 fuel context items state
    result success).bound

/-- Expose the single-for-item component used by the source-ordered
initializer/post-item proof. -/
theorem inferForItemFuel_occurrenceBoundExtends
    {fuel : Nat} {context : Context} {item : Syntax.ForItem}
    {state : State} {result : ForItemForm × State}
    (success : inferForItemFuel fuel context item state = .ok result) :
    state.OccurrenceBoundExtends result.2 :=
  (inference_occurrenceBoundExtends.2.2.2.2.2.2.1 fuel context item state
    result success).bound

/-- Expose the match-case component of the mutual occurrence theorem so
soundness proofs can follow a checked explicit arm into a default body. -/
theorem inferMatchCasesFuel_occurrenceBoundExtends
    {fuel : Nat} {context : Context}
    {scrutineeType expectedReturn : Ty}
    {outerScope : LexicalScope} {cases : List Syntax.MatchCase}
    {state : State} {result : MatchCasesResult}
    (success : inferMatchCasesFuel fuel context scrutineeType expectedReturn
      outerScope cases state = .ok result) :
    state.OccurrenceBoundExtends result.state :=
  (inference_occurrenceBoundExtends.2.2.2.2.2.2.2.2.2.2 fuel context
    scrutineeType expectedReturn outerScope cases state result success).bound

/-- Expose expression-list occurrence preservation for the synthetic tuple
constructed when a `match` has multiple scrutinees. -/
theorem inferExprsFuel_occurrenceBoundExtends
    {fuel : Nat} {context : Context}
    {expressions : List Syntax.Expr} {state : State}
    {result : List InferredExpression × State}
    (success : inferExprsFuel fuel context expressions state = .ok result) :
    state.OccurrenceBoundExtends result.2 :=
  (inference_occurrenceBoundExtends.2.2.2.2.2.2.2.2.2.1 fuel context
    expressions state result success).bound

/-- Place inference preserves the occurrence-allocation bound through each
mapping-key expression and nested place projection. -/
theorem inferPlaceFuel_occurrenceBoundExtends
    {fuel : Nat} {context : Context} {target : Syntax.Expr}
    {state : State} {result : PlaceResolution × State}
    (success : inferPlaceFuel fuel context target state = .ok result) :
    state.OccurrenceBoundExtends result.2 :=
  (inference_occurrenceBoundExtends.2.2.2.2.2.2.2.1 fuel context target
    state result success).bound

/-- Assigned-value inference preserves the bound across its place and RHS. -/
theorem inferAssignedValueFuel_occurrenceBoundExtends
    {fuel : Nat} {context : Context} {target : Syntax.Expr}
    {operator : Syntax.ValueAssignOp} {value : Syntax.Expr}
    {state : State}
    {result : AssignmentResolution × InferredExpression × State}
    (success : inferAssignedValueFuel fuel context target operator value
      state = .ok result) :
    state.OccurrenceBoundExtends result.2.2 :=
  (inference_occurrenceBoundExtends.2.2.2.2.2.2.2.2.1 fuel context target
    operator value state result success).bound

/-! ## Anchored node-prefix preservation

Selected-call fitting is the only traversal step that may rewrite already
recorded expression payloads.  The following adapters package the freshness
side condition which protects an older node prefix in the form needed by the
eventual mutual traversal proof. -/

/-- Explicit overload selection followed by selected-call recording retains
an older anchored prefix when all caller arguments are fresh at its cutoff. -/
theorem selectFunctionCandidateFrom_recordSelectedCall_preserves_nodesPrefix_of_fresh
    {context : Context} {name : String}
    {candidates : List ProgramFunctionSignature}
    {arguments : List InferredExpression}
    {integerLiteralOrigins : List IntegerLiteralOrigin}
    {call : ExpressionId} {expected : Option Ty} {state : State}
    {attempt : CandidateAttemptResult} {source callee : Syntax.Expr}
    {baseNodes : List Node} {cutoff : Nat}
    (selection : selectFunctionCandidateFrom context name candidates arguments
      integerLiteralOrigins call expected state = .ok attempt)
    (nodesPrefix : baseNodes <+: state.nodes)
    (baseBelow :
      ∀ node ∈ baseNodes, node.occurrenceId.index < cutoff)
    (argumentsFresh : ∀ argument ∈ arguments,
      cutoff ≤ argument.id.occurrence.index) :
    baseNodes <+:
      (recordSelectedCall source callee name arguments attempt).2.nodes := by
  have attemptPrefix : baseNodes <+: attempt.state.nodes := by
    rw [(selectFunctionCandidateFrom_occurrenceState_eq selection).1]
    exact nodesPrefix
  exact recordSelectedCall_preserves_nodesPrefix_of_fresh source callee name
    arguments attempt baseNodes cutoff attemptPrefix baseBelow
    (selectFunctionCandidateFrom_argumentCoercions_fresh selection
      argumentsFresh)

/-- Expression-list inference supplies exactly the root freshness needed by
the selected-call prefix adapter.  The caller only has to thread the prefix
through the argument traversal itself. -/
theorem callArguments_selectFunctionCandidateFrom_recordSelectedCall_preserves_nodesPrefix
    {fuel : Nat} {context : Context} {callee : Syntax.Expr} {sources : List Syntax.Expr}
    {initial argumentState : State} {arguments : List InferredExpression}
    {name : String} {candidates : List ProgramFunctionSignature}
    {integerLiteralOrigins : List IntegerLiteralOrigin}
    {call : ExpressionId} {expected : Option Ty}
    {attempt : CandidateAttemptResult} {source : Syntax.Expr}
    {baseNodes : List Node} {cutoff : Nat}
    (argumentsSuccess : callArguments fuel context callee sources initial =
      .ok (arguments, argumentState))
    (selection : selectFunctionCandidateFrom context name candidates arguments
      integerLiteralOrigins call expected argumentState = .ok attempt)
    (argumentPrefix : baseNodes <+: argumentState.nodes)
    (baseBelow :
      ∀ node ∈ baseNodes, node.occurrenceId.index < cutoff)
    (cutoffLe : cutoff ≤ initial.nextOccurrence) :
    baseNodes <+:
      (recordSelectedCall source callee name arguments attempt).2.nodes := by
  apply
    selectFunctionCandidateFrom_recordSelectedCall_preserves_nodesPrefix_of_fresh
      selection argumentPrefix baseBelow
  intro argument member
  exact Nat.le_trans cutoffLe
    (callArguments_success_ids_fresh argumentsSuccess argument member)

theorem inferExprsFuel_selectFunctionCandidateFrom_recordSelectedCall_preserves_nodesPrefix
    {fuel : Nat} {context : Context} {sources : List Syntax.Expr}
    {initial argumentState : State} {arguments : List InferredExpression}
    {name : String} {candidates : List ProgramFunctionSignature}
    {integerLiteralOrigins : List IntegerLiteralOrigin}
    {call : ExpressionId} {expected : Option Ty}
    {attempt : CandidateAttemptResult} {source callee : Syntax.Expr}
    {baseNodes : List Node} {cutoff : Nat}
    (argumentsSuccess : inferExprsFuel fuel context sources initial =
      .ok (arguments, argumentState))
    (selection : selectFunctionCandidateFrom context name candidates arguments
      integerLiteralOrigins call expected argumentState = .ok attempt)
    (argumentPrefix : baseNodes <+: argumentState.nodes)
    (baseBelow :
      ∀ node ∈ baseNodes, node.occurrenceId.index < cutoff)
    (cutoffLe : cutoff ≤ initial.nextOccurrence) :
    baseNodes <+:
      (recordSelectedCall source callee name arguments attempt).2.nodes := by
  apply
    selectFunctionCandidateFrom_recordSelectedCall_preserves_nodesPrefix_of_fresh
      selection argumentPrefix baseBelow
  intro argument member
  exact Nat.le_trans cutoffLe
    (inferExprsFuel_success_ids_fresh argumentsSuccess argument member)

/-! The mutual traversal proof is most conveniently phrased as a private
transitive relation.  In addition to monotonic occurrence allocation, the
relation remembers that every prefix anchored below an older cutoff remains
byte-for-byte unchanged.  A selected call does not in general relate its
immediate input state to its output in this sense: it may refine argument
nodes already present in that input.  The overloaded-expression cases below
therefore establish the relation directly from the enclosing traversal's
input, using argument-root freshness. -/

private structure AnchoredNodePrefixExtends (before after : State) : Prop where
  nextOccurrence_le : before.nextOccurrence ≤ after.nextOccurrence
  preserves_nodesPrefix :
    ∀ {baseNodes : List Node} {cutoff : Nat},
      baseNodes <+: before.nodes →
      (∀ node ∈ baseNodes, node.occurrenceId.index < cutoff) →
      cutoff ≤ before.nextOccurrence →
      baseNodes <+: after.nodes

namespace AnchoredNodePrefixExtends

theorem refl (state : State) : AnchoredNodePrefixExtends state state :=
  ⟨Nat.le_refl _, fun nodesPrefix _ _ => nodesPrefix⟩

theorem trans {first second third : State}
    (left : AnchoredNodePrefixExtends first second)
    (right : AnchoredNodePrefixExtends second third) :
    AnchoredNodePrefixExtends first third := by
  constructor
  · exact Nat.le_trans left.nextOccurrence_le right.nextOccurrence_le
  · intro baseNodes cutoff nodesPrefix baseBelow cutoffLe
    exact right.preserves_nodesPrefix
      (left.preserves_nodesPrefix nodesPrefix baseBelow cutoffLe) baseBelow
      (Nat.le_trans cutoffLe left.nextOccurrence_le)

theorem of_nodesPrefix {before after : State}
    (nodesPrefix : before.nodes <+: after.nodes)
    (nextOccurrence_le : before.nextOccurrence ≤ after.nextOccurrence) :
    AnchoredNodePrefixExtends before after := by
  constructor
  · exact nextOccurrence_le
  · intro baseNodes cutoff basePrefix _ _
    exact basePrefix.trans nodesPrefix

theorem of_occurrenceState_eq {before after : State}
    (nodesEq : after.nodes = before.nodes)
    (nextOccurrenceEq : after.nextOccurrence = before.nextOccurrence) :
    AnchoredNodePrefixExtends before after := by
  apply of_nodesPrefix
  · rw [nodesEq]
    exact List.prefix_rfl
  · rw [nextOccurrenceEq]
    exact Nat.le_refl _

/-- An anchored prefix extension from a state that differs from another only in its inference
state is one from the other: it reads only the node table and the occurrence counter. -/
theorem of_inference {state after : State} {inference : TypeSystem.InferState}
    (found : AnchoredNodePrefixExtends { state with inference } after) :
    AnchoredNodePrefixExtends state after :=
  ⟨found.nextOccurrence_le, found.preserves_nodesPrefix⟩

end AnchoredNodePrefixExtends

private def PreservesAnchoredNodePrefix {alpha : Type}
    (stateOf : alpha → State) (initial : State)
    (computation : Except Error alpha) : Prop :=
  ∀ result, computation = .ok result →
    AnchoredNodePrefixExtends initial (stateOf result)

private theorem pair_eq_anchoredNodePrefixExtends {alpha : Type}
    {result : alpha × State} {initial : State}
    (invariant : ∀ value state, result = (value, state) →
      AnchoredNodePrefixExtends initial state) :
    AnchoredNodePrefixExtends initial result.2 := by
  exact invariant result.1 result.2 (Prod.eta result)

private theorem triple_eq_anchoredNodePrefixExtends {alpha beta : Type}
    {result : alpha × beta × State} {initial : State}
    (invariant : ∀ first second state,
      result = (first, second, state) →
        AnchoredNodePrefixExtends initial state) :
    AnchoredNodePrefixExtends initial result.2.2 := by
  rcases result with ⟨first, second, state⟩
  exact invariant first second state rfl

private theorem allocateExpressionId_success_anchoredNodePrefixExtends
    {initial allocated : State} {id : ExpressionId}
    (success : initial.allocateExpressionId = (id, allocated)) :
    AnchoredNodePrefixExtends initial allocated := by
  apply AnchoredNodePrefixExtends.of_nodesPrefix
  · have nodesPrefix := allocateExpressionId_preserves_nodesPrefix initial
      (List.prefix_rfl)
    rw [success] at nodesPrefix
    exact nodesPrefix
  · exact (allocateExpressionId_success_occurrenceBoundExtends success).nextOccurrence_le

private theorem allocateStatementId_success_anchoredNodePrefixExtends
    {initial allocated : State} {id : StatementId}
    (success : initial.allocateStatementId = (id, allocated)) :
    AnchoredNodePrefixExtends initial allocated := by
  apply AnchoredNodePrefixExtends.of_nodesPrefix
  · have nodesPrefix := allocateStatementId_preserves_nodesPrefix initial
      (List.prefix_rfl)
    rw [success] at nodesPrefix
    exact nodesPrefix
  · exact (allocateStatementId_success_occurrenceBoundExtends success).nextOccurrence_le

private theorem recordExpressionWithExpected_anchoredNodePrefixExtends
    {context : Context} {source : Syntax.Expr} {id : ExpressionId}
    {type : Ty} {form : ExpressionForm} {requirements : List RequirementId}
    {expected : Option Ty} {state : State}
    {localSchemeInstantiationStart : Option Nat}
    {result : InferredExpression × State}
    (success : recordExpressionWithExpected context source id type form
      requirements expected state localSchemeInstantiationStart = .ok result) :
    AnchoredNodePrefixExtends state result.2 := by
  apply AnchoredNodePrefixExtends.of_nodesPrefix
  · exact recordExpressionWithExpected_preserves_nodesPrefix success
      (List.prefix_rfl)
  · rw [recordExpressionWithExpected_success_nextOccurrence success]
    exact Nat.le_refl _

private theorem recordBuiltinFunctionCall_anchoredNodePrefixExtends
    {source callee : Syntax.Expr} {name : String}
    {function : BuiltinFunctionId} {arguments : List InferredExpression}
    {call : ExpressionId} {expected : Option Ty} {state : State}
    {result : InferredExpression × State}
    (success : recordBuiltinFunctionCall source callee name function arguments
      call expected state = .ok result) :
    AnchoredNodePrefixExtends state result.2 := by
  apply AnchoredNodePrefixExtends.of_nodesPrefix
  · exact recordBuiltinFunctionCall_preserves_nodesPrefix success
      (List.prefix_rfl)
  · rw [recordBuiltinFunctionCall_success_nextOccurrence success]
    exact Nat.le_succ _

private theorem recordIndirectCall_anchoredNodePrefixExtends
    (source : Syntax.Expr) (callee : InferredExpression)
    (arguments : List InferredExpression) (result : IndirectApplicationResult) :
    AnchoredNodePrefixExtends result.state
      (recordIndirectCall source callee arguments result).2 := by
  apply AnchoredNodePrefixExtends.of_nodesPrefix
  · exact recordIndirectCall_preserves_nodesPrefix source callee arguments result
      (List.prefix_rfl)
  · rw [recordIndirectCall_nextOccurrence]
    exact Nat.le_refl _

private theorem syntheticTuple_anchoredNodePrefixExtends
    (state : State) (elements : List InferredExpression)
    (span : Syntax.SourceSpan) :
    AnchoredNodePrefixExtends state
      (state.allocateExpressionId.2.recordNode (.expression {
        id := state.allocateExpressionId.1
        span
        type := Ty.productMany (elements.map (·.type))
        form := .tuple (elements.map (·.id))
      })) := by
  apply AnchoredNodePrefixExtends.of_nodesPrefix
  · exact (allocateExpressionId_preserves_nodesPrefix state (List.prefix_rfl)).trans
      (State.recordNode_nodesPrefix state.allocateExpressionId.2 _)
  · simp only [State.recordNode_nextOccurrence,
      State.allocateExpressionId_nextOccurrence]
    exact Nat.le_succ _

private theorem unify_anchoredNodePrefixExtends
    {state next : State} {left right : Ty}
    (success : unify state left right = .ok next) :
    AnchoredNodePrefixExtends state next := by
  exact AnchoredNodePrefixExtends.of_occurrenceState_eq
    (unify_occurrenceState_eq success).1 (unify_occurrenceState_eq success).2

private theorem recordTraitMethodCall_anchoredNodePrefixExtends
    {context : Context} {source : Syntax.Expr} {call : ExpressionId}
    {signature : ProgramTraitSignature} {method : ProgramTraitMethodSignature}
    {arguments : List InferredExpression} {expected : Option Ty} {state : State}
    {result : InferredExpression × State}
    (success : recordTraitMethodCall context source call signature method arguments expected
      state = .ok result) :
    AnchoredNodePrefixExtends state result.2 := by
  obtain ⟨_, _, before, nodesEq, nextEq, recorded⟩ := recordTraitMethodCall_record success
  exact (AnchoredNodePrefixExtends.of_occurrenceState_eq nodesEq nextEq).trans
    (recordExpressionWithExpected_anchoredNodePrefixExtends recorded)

private theorem withExpected_anchoredNodePrefixExtends
    {context : Context} {state : State} {actual : InferredExpression}
    {expected : Option Ty} {result : ExpectationResult}
    (success : withExpected context state actual expected = .ok result) :
    AnchoredNodePrefixExtends state result.state := by
  exact AnchoredNodePrefixExtends.of_occurrenceState_eq
    (withExpected_occurrenceState_eq success).1
    (withExpected_occurrenceState_eq success).2

private theorem selectFunctionCandidateFrom_anchoredNodePrefixExtends
    {context : Context} {name : String}
    {candidates : List ProgramFunctionSignature}
    {arguments : List InferredExpression}
    {integerLiteralOrigins : List IntegerLiteralOrigin}
    {call : ExpressionId} {expected : Option Ty} {state : State}
    {result : CandidateAttemptResult}
    (success : selectFunctionCandidateFrom context name candidates arguments
      integerLiteralOrigins call expected state = .ok result) :
    AnchoredNodePrefixExtends state result.state := by
  exact AnchoredNodePrefixExtends.of_occurrenceState_eq
    (selectFunctionCandidateFrom_occurrenceState_eq success).1
    (selectFunctionCandidateFrom_occurrenceState_eq success).2

private theorem applyFunctionType_anchoredNodePrefixExtends
    {context : Context} {call : ExpressionId} {calleeType : Ty}
    {arguments : List InferredExpression}
    {expected : Option Ty} {state : State}
    {result : IndirectApplicationResult}
    (success : applyFunctionType context call calleeType arguments expected state =
      .ok result) :
    AnchoredNodePrefixExtends state result.state := by
  exact AnchoredNodePrefixExtends.of_occurrenceState_eq
    (applyFunctionType_occurrenceState_eq success).1
    (applyFunctionType_occurrenceState_eq success).2

private theorem bindLambdaParameters_anchoredNodePrefixExtends
    {context : Context} {parameters : List Syntax.LambdaParameter}
    {index : Nat} {seen : List String} {state : State}
    {result : List TypedBinder × List Ty × State}
    (success : bindLambdaParameters context parameters index seen state =
      .ok result) :
    AnchoredNodePrefixExtends state result.2.2 := by
  exact AnchoredNodePrefixExtends.of_occurrenceState_eq
    (bindLambdaParameters_occurrenceState_eq success).1
    (bindLambdaParameters_occurrenceState_eq success).2

private theorem bindLambdaParameters_then_unify_anchoredNodePrefixExtends
    {context : Context} {parameters : List Syntax.LambdaParameter}
    {index : Nat} {seen : List String} {initial : State}
    {bound : List TypedBinder × List Ty × State} {expectedParameter : Ty}
    {next : State}
    (binding : bindLambdaParameters context parameters index seen initial =
      .ok bound)
    (unification : unify bound.2.2 (Ty.productMany bound.2.1)
      expectedParameter = .ok next) :
    AnchoredNodePrefixExtends initial next :=
  (bindLambdaParameters_anchoredNodePrefixExtends binding).trans
    (unify_anchoredNodePrefixExtends unification)

private theorem bindLambdaParameters_then_unify_pair_anchoredNodePrefixExtends
    {context : Context} {parameters : List Syntax.LambdaParameter}
    {index : Nat} {seen : List String} {initial : State}
    {bound : List TypedBinder × List Ty × State} {expectedParameter : Ty}
    {next : State} {resultType : Ty} {pair : Ty × State}
    (binding : bindLambdaParameters context parameters index seen initial =
      .ok bound)
    (unification : unify bound.2.2 (Ty.productMany bound.2.1)
      expectedParameter = .ok next)
    (pairEq : (resultType, next) = pair) :
    AnchoredNodePrefixExtends initial pair.2 := by
  have prefixExtends :=
    bindLambdaParameters_then_unify_anchoredNodePrefixExtends binding
      unification
  rw [← congrArg Prod.snd pairEq]
  exact prefixExtends

private theorem lambdaTraversal_anchoredNodePrefixExtends
    {context : Context} {parameters : List Syntax.LambdaParameter}
    {index : Nat} {seen : List String} {initial : State}
    {bound : List TypedBinder × List Ty × State} {expectedParameter : Ty}
    {parameterState : State} {resultType : Ty} {pair : Ty × State}
    {bodyState finalState : State} {bodyType : Ty}
    (binding : bindLambdaParameters context parameters index seen initial =
      .ok bound)
    (parameterUnification : unify bound.2.2 (Ty.productMany bound.2.1)
      expectedParameter = .ok parameterState)
    (pairEq : (resultType, parameterState) = pair)
    (bodyExtends : AnchoredNodePrefixExtends pair.2 bodyState)
    (finalUnification : unify bodyState bodyType pair.1 = .ok finalState)
    (scope : LexicalScope) :
    AnchoredNodePrefixExtends initial
      (finalState.restoreLexicalScope scope) :=
  (bindLambdaParameters_then_unify_pair_anchoredNodePrefixExtends binding
    parameterUnification pairEq).trans
    (bodyExtends.trans
      ((unify_anchoredNodePrefixExtends finalUnification).trans
        (AnchoredNodePrefixExtends.of_nodesPrefix
          (restoreLexicalScope_preserves_nodesPrefix finalState scope
            List.prefix_rfl)
          (State.OccurrenceBoundExtends.restoreLexicalScope finalState
            scope).nextOccurrence_le)))

private theorem inferMatchPatternFuel_anchoredNodePrefixExtends
    {fuel : Nat} {context : Context} {pattern : Syntax.Pattern}
    {expected : Ty} {state : State} {result : TypedMatchPattern × State}
    (success : inferMatchPatternFuel fuel context pattern expected state =
      .ok result) :
    AnchoredNodePrefixExtends state result.2 := by
  exact AnchoredNodePrefixExtends.of_occurrenceState_eq
    (inferMatchPatternFuel_occurrenceState_eq success).1
    (inferMatchPatternFuel_occurrenceState_eq success).2

private theorem inferUnaryOperator_anchoredNodePrefixExtends
    {context : Context} {operator : Syntax.UnaryOp} {operand : Ty}
    {expected : Option Ty} {integerLiterals : List IntegerLiteralOrigin}
    {state : State} {result : OperatorInferenceResult}
    (success : inferUnaryOperator context operator operand expected
      integerLiterals state = .ok result) :
    AnchoredNodePrefixExtends state result.state := by
  exact AnchoredNodePrefixExtends.of_occurrenceState_eq
    (inferUnaryOperator_occurrenceState_eq success).1
    (inferUnaryOperator_occurrenceState_eq success).2

private theorem inferBinaryOperator_anchoredNodePrefixExtends
    {context : Context} {operator : Syntax.BinaryOp} {left right : Ty}
    {expected : Option Ty} {integerLiterals : List IntegerLiteralOrigin}
    {state : State} {result : OperatorInferenceResult}
    (success : inferBinaryOperator context operator left right expected
      integerLiterals state = .ok result) :
    AnchoredNodePrefixExtends state result.state := by
  exact AnchoredNodePrefixExtends.of_occurrenceState_eq
    (inferBinaryOperator_occurrenceState_eq success).1
    (inferBinaryOperator_occurrenceState_eq success).2

private theorem recordNode_anchoredNodePrefixExtends
    (state : State) (node : Node) :
    AnchoredNodePrefixExtends state (state.recordNode node) := by
  exact AnchoredNodePrefixExtends.of_nodesPrefix
    (State.recordNode_nodesPrefix state node) (by
      rw [State.recordNode_nextOccurrence]
      exact Nat.le_refl _)

private theorem fresh_anchoredNodePrefixExtends (state : State) :
    AnchoredNodePrefixExtends state state.fresh.2 := by
  exact AnchoredNodePrefixExtends.of_nodesPrefix
    (fresh_preserves_nodesPrefix state List.prefix_rfl)
    (State.OccurrenceBoundExtends.fresh state).nextOccurrence_le

private theorem withLocals_anchoredNodePrefixExtends
    (state : State) (locals : TypeSystem.Environment) :
    AnchoredNodePrefixExtends state (state.withLocals locals) := by
  exact AnchoredNodePrefixExtends.of_nodesPrefix
    (withLocals_preserves_nodesPrefix state locals List.prefix_rfl)
    (State.OccurrenceBoundExtends.withLocals state locals).nextOccurrence_le

private theorem restoreLexicalScope_anchoredNodePrefixExtends
    (state : State) (scope : LexicalScope) :
    AnchoredNodePrefixExtends state (state.restoreLexicalScope scope) := by
  exact AnchoredNodePrefixExtends.of_nodesPrefix
    (restoreLexicalScope_preserves_nodesPrefix state scope List.prefix_rfl)
    (State.OccurrenceBoundExtends.restoreLexicalScope state scope).nextOccurrence_le

private theorem addRequirementWithId_anchoredNodePrefixExtends
    (state : State) (predicate : ProgramPredicate) :
    AnchoredNodePrefixExtends state (state.addRequirementWithId predicate).2 := by
  exact AnchoredNodePrefixExtends.of_nodesPrefix List.prefix_rfl
    (State.OccurrenceBoundExtends.addRequirementWithId state predicate).nextOccurrence_le

private theorem addRequirementsWithIds_anchoredNodePrefixExtends
    (state : State) (predicates : List ProgramPredicate) :
    AnchoredNodePrefixExtends state
      (state.addRequirementsWithIds predicates).2 := by
  exact AnchoredNodePrefixExtends.of_nodesPrefix (by
    rw [State.addRequirementsWithIds_nodes]
    exact List.prefix_rfl)
    (State.OccurrenceBoundExtends.addRequirementsWithIds state predicates).nextOccurrence_le

private theorem allocateBinder_anchoredNodePrefixExtends
    (state : State) (name : String) (scheme : TypeSystem.Scheme)
    (span : Option Syntax.SourceSpan) (comptime : Bool)
    (schemeRequirements : List LocalSchemeRequirement) :
    AnchoredNodePrefixExtends state
      (state.allocateBinder name scheme span comptime schemeRequirements).2 := by
  exact AnchoredNodePrefixExtends.of_nodesPrefix
    (allocateBinder_preserves_nodesPrefix state name scheme span comptime
      schemeRequirements List.prefix_rfl)
    (State.OccurrenceBoundExtends.allocateBinder state name scheme span comptime
      schemeRequirements).nextOccurrence_le

private theorem allocateHiddenLocal_anchoredNodePrefixExtends (state : State) :
    AnchoredNodePrefixExtends state state.allocateHiddenLocal.2 := by
  exact AnchoredNodePrefixExtends.of_nodesPrefix
    (allocateHiddenLocal_preserves_nodesPrefix state List.prefix_rfl)
    (State.OccurrenceBoundExtends.allocateHiddenLocal state).nextOccurrence_le

private theorem freshDataConstructorInstantiation_anchoredNodePrefixExtends
    (dataType : ProgramDataSignature)
    (constructor : ProgramDataConstructorSignature) (state : State) :
    AnchoredNodePrefixExtends state
      (freshDataConstructorInstantiation dataType constructor state).2 := by
  exact AnchoredNodePrefixExtends.of_occurrenceState_eq
    (freshDataConstructorInstantiation_nodes dataType constructor state)
    (freshDataConstructorInstantiation_nextOccurrence dataType constructor
      state)

private theorem replaceInference_anchoredNodePrefixExtends
    (state : State) (inference : TypeSystem.InferState) :
    AnchoredNodePrefixExtends state { state with inference } :=
  .of_occurrenceState_eq rfl rfl

private theorem replaceLocals_anchoredNodePrefixExtends
    (state : State) (locals : TypeSystem.Environment) :
    AnchoredNodePrefixExtends state { state with locals } :=
  .of_occurrenceState_eq rfl rfl

private theorem recordExpression_anchoredNodePrefixExtends
    (source : Syntax.Expr) (expression : InferredExpression)
    (form : ExpressionForm) (requirements : List RequirementId)
    (coercions : List CoercionStep) (state : State) :
    AnchoredNodePrefixExtends state
      (recordExpression source expression form requirements coercions state).2 := by
  apply AnchoredNodePrefixExtends.of_nodesPrefix
  · exact recordExpression_preserves_nodesPrefix source expression form
      requirements coercions state List.prefix_rfl
  · simp only [recordExpression, State.recordNode_nextOccurrence]
    exact Nat.le_refl _

private theorem fresh_success_anchoredNodePrefixExtends
    {initial next : State} {type : Ty}
    (success : initial.fresh = (type, next)) :
    AnchoredNodePrefixExtends initial next := by
  have step := fresh_anchoredNodePrefixExtends initial
  rw [success] at step
  exact step

private theorem addRequirementWithId_success_anchoredNodePrefixExtends
    {initial next : State} {predicate : ProgramPredicate}
    {id : RequirementId}
    (success : initial.addRequirementWithId predicate = (id, next)) :
    AnchoredNodePrefixExtends initial next := by
  have step := addRequirementWithId_anchoredNodePrefixExtends initial predicate
  rw [success] at step
  exact step

private theorem addRequirementsWithIds_success_anchoredNodePrefixExtends
    {initial next : State} {predicates : List ProgramPredicate}
    {ids : List RequirementId}
    (success : initial.addRequirementsWithIds predicates = (ids, next)) :
    AnchoredNodePrefixExtends initial next := by
  have step :=
    addRequirementsWithIds_anchoredNodePrefixExtends initial predicates
  rw [success] at step
  exact step

private theorem allocateBinder_success_anchoredNodePrefixExtends
    {initial next : State} {name : String} {scheme : TypeSystem.Scheme}
    {span : Option Syntax.SourceSpan} {comptime : Bool}
    {schemeRequirements : List LocalSchemeRequirement} {binder : TypedBinder}
    (success : initial.allocateBinder name scheme span comptime
      schemeRequirements = (binder, next)) :
    AnchoredNodePrefixExtends initial next := by
  have step := allocateBinder_anchoredNodePrefixExtends initial name scheme
    span comptime schemeRequirements
  rw [success] at step
  exact step

private theorem allocateHiddenLocal_success_anchoredNodePrefixExtends
    {initial next : State} {binder : Resolved.LocalId}
    (success : initial.allocateHiddenLocal = (binder, next)) :
    AnchoredNodePrefixExtends initial next := by
  have step := allocateHiddenLocal_anchoredNodePrefixExtends initial
  rw [success] at step
  exact step

private theorem recordExpressionWithExpected_after_allocation_anchoredNodePrefixExtends
    {context : Context} {source : Syntax.Expr} {id : ExpressionId}
    {type : Ty} {form : ExpressionForm} {requirements : List RequirementId}
    {expected : Option Ty} {initial allocated state : State}
    {localSchemeInstantiationStart : Option Nat}
    {result : InferredExpression × State}
    (allocation : initial.allocateExpressionId = (id, allocated))
    (success : recordExpressionWithExpected context source id type form
      requirements expected state localSchemeInstantiationStart = .ok result)
    (beforeRecord : AnchoredNodePrefixExtends allocated state) :
    AnchoredNodePrefixExtends initial result.2 :=
  (allocateExpressionId_success_anchoredNodePrefixExtends allocation).trans
    (beforeRecord.trans
      (recordExpressionWithExpected_anchoredNodePrefixExtends success))

private theorem recordStatement_after_allocation_anchoredNodePrefixExtends
    {initial allocated state : State} {id : StatementId}
    (allocation : initial.allocateStatementId = (id, allocated))
    (beforeRecord : AnchoredNodePrefixExtends allocated state)
    (node : StatementNode) :
    AnchoredNodePrefixExtends initial (state.recordNode (.statement node)) :=
  (allocateStatementId_success_anchoredNodePrefixExtends allocation).trans
    (beforeRecord.trans (recordNode_anchoredNodePrefixExtends state _))

private theorem recordExpressionNode_after_allocation_anchoredNodePrefixExtends
    (state : State) (node : ExpressionNode) :
    AnchoredNodePrefixExtends state
      (state.allocateExpressionId.2.recordNode (.expression node)) :=
  (AnchoredNodePrefixExtends.of_nodesPrefix
    (allocateExpressionId_preserves_nodesPrefix state List.prefix_rfl)
    (State.OccurrenceBoundExtends.allocateExpressionId state).nextOccurrence_le)
    |>.trans (recordNode_anchoredNodePrefixExtends _ _)

private theorem recordIndirectCall_after_allocation_anchoredNodePrefixExtends
    {initial allocated : State} {call : ExpressionId}
    (source : Syntax.Expr) (callee : InferredExpression)
    (arguments : List InferredExpression) (result : IndirectApplicationResult)
    (allocation : initial.allocateExpressionId = (call, allocated))
    (beforeRecord : AnchoredNodePrefixExtends allocated result.state) :
    AnchoredNodePrefixExtends initial
      (recordIndirectCall source callee arguments result).2 :=
  (allocateExpressionId_success_anchoredNodePrefixExtends allocation).trans
    (beforeRecord.trans
      (recordIndirectCall_anchoredNodePrefixExtends source callee arguments
        result))

private theorem recordBuiltinFunctionCall_after_allocation_anchoredNodePrefixExtends
    {initial allocated state : State} {call : ExpressionId}
    {source callee : Syntax.Expr} {name : String}
    {function : BuiltinFunctionId} {arguments : List InferredExpression}
    {expected : Option Ty} {result : InferredExpression × State}
    (allocation : initial.allocateExpressionId = (call, allocated))
    (beforeRecord : AnchoredNodePrefixExtends allocated state)
    (success : recordBuiltinFunctionCall source callee name function arguments
      call expected state = .ok result) :
    AnchoredNodePrefixExtends initial result.2 :=
  (allocateExpressionId_success_anchoredNodePrefixExtends allocation).trans
    (beforeRecord.trans
      (recordBuiltinFunctionCall_anchoredNodePrefixExtends success))

attribute [local grind →]
  AnchoredNodePrefixExtends.nextOccurrence_le

set_option maxHeartbeats 3000000 in
private theorem inference_anchoredNodePrefixExtends :
    (∀ fuel context expression expected state,
      PreservesAnchoredNodePrefix Prod.snd state
        (inferExprFuel fuel context expression expected state)) ∧
    (∀ fuel context source id instantiation arguments expected state,
      PreservesAnchoredNodePrefix Prod.snd state
        (inferConstructorApplicationFuel fuel context source id instantiation
          arguments expected state)) ∧
    (∀ fuel context sources expected state,
      PreservesAnchoredNodePrefix Prod.snd state
        (inferConstructorArgumentsFuel fuel context sources expected state)) ∧
    (∀ fuel context statements expectedReturn state,
      PreservesAnchoredNodePrefix BlockResult.state state
        (inferStatementsFuel fuel context statements expectedReturn state)) ∧
    (∀ fuel context statement expectedReturn state,
      PreservesAnchoredNodePrefix StatementResult.state state
        (inferStatementFuel fuel context statement expectedReturn state)) ∧
    (∀ fuel context items state,
      PreservesAnchoredNodePrefix InferredForItems.state state
        (inferForItemsFuel fuel context items state)) ∧
    (∀ fuel context item state,
      PreservesAnchoredNodePrefix Prod.snd state
        (inferForItemFuel fuel context item state)) ∧
    (∀ fuel context target state,
      PreservesAnchoredNodePrefix Prod.snd state
        (inferPlaceFuel fuel context target state)) ∧
    (∀ fuel context target operator value state,
      PreservesAnchoredNodePrefix (fun result => result.2.2) state
        (inferAssignedValueFuel fuel context target operator value state)) ∧
    (∀ fuel context expressions state,
      PreservesAnchoredNodePrefix Prod.snd state
        (inferExprsFuel fuel context expressions state)) ∧
    (∀ fuel context scrutineeType expectedReturn outerScope cases state,
      PreservesAnchoredNodePrefix MatchCasesResult.state state
        (inferMatchCasesFuel fuel context scrutineeType expectedReturn outerScope
          cases state)) := by
  apply inferExprFuel.mutual_induct
    (motive1 := fun fuel context expression expected state =>
      PreservesAnchoredNodePrefix Prod.snd state
        (inferExprFuel fuel context expression expected state))
    (motive2 := fun fuel context source id instantiation arguments expected
        state =>
      PreservesAnchoredNodePrefix Prod.snd state
        (inferConstructorApplicationFuel fuel context source id instantiation
          arguments expected state))
    (motive3 := fun fuel context sources expected state =>
      PreservesAnchoredNodePrefix Prod.snd state
        (inferConstructorArgumentsFuel fuel context sources expected state))
    (motive4 := fun fuel context statements expectedReturn state =>
      PreservesAnchoredNodePrefix BlockResult.state state
        (inferStatementsFuel fuel context statements expectedReturn state))
    (motive5 := fun fuel context statement expectedReturn state =>
      PreservesAnchoredNodePrefix StatementResult.state state
        (inferStatementFuel fuel context statement expectedReturn state))
    (motive6 := fun fuel context items state =>
      PreservesAnchoredNodePrefix InferredForItems.state state
        (inferForItemsFuel fuel context items state))
    (motive7 := fun fuel context item state =>
      PreservesAnchoredNodePrefix Prod.snd state
        (inferForItemFuel fuel context item state))
    (motive8 := fun fuel context target state =>
      PreservesAnchoredNodePrefix Prod.snd state
        (inferPlaceFuel fuel context target state))
    (motive9 := fun fuel context target operator value state =>
      PreservesAnchoredNodePrefix (fun result => result.2.2) state
        (inferAssignedValueFuel fuel context target operator value state))
    (motive10 := fun fuel context expressions state =>
      PreservesAnchoredNodePrefix Prod.snd state
        (inferExprsFuel fuel context expressions state))
    (motive11 := fun fuel context scrutineeType expectedReturn outerScope
        cases state =>
      PreservesAnchoredNodePrefix MatchCasesResult.state state
        (inferMatchCasesFuel fuel context scrutineeType expectedReturn outerScope
          cases state))
  case case9 =>
    intros context expression expected initial fuel id allocated allocationEq
      operator operand expressionEq operandInduction
    unfold PreservesAnchoredNodePrefix
    intro result success
    have overallSuccess := success
    have allocationExtends :=
      allocateExpressionId_success_anchoredNodePrefixExtends allocationEq
    unfold inferExprFuel at success
    simp only [allocationEq, expressionEq, bind, Except.bind] at success
    cases operandResult : inferExprFuel fuel context operand none allocated with
    | error error =>
        simp [operandResult, bind, Except.bind] at success
    | ok operandPair =>
        rcases operandPair with ⟨inferredOperand, operandState⟩
        simp only [operandResult, bind, Except.bind, Prod.eta] at success
        have operandExtends := operandInduction
          (inferredOperand, operandState) operandResult
        have throughOperand := allocationExtends.trans operandExtends
        let integerLiterals := relevantIntegerLiterals operandState
          allocated.integerLiterals.length [inferredOperand]
        have finishInferred (inferred : OperatorInferenceResult)
            (inferenceSuccess : inferUnaryOperator context operator.value
              inferredOperand.type expected integerLiterals operandState =
                .ok inferred)
            (recordSuccess : recordExpressionWithExpected context expression id
              inferred.type (.unary operator.value inferredOperand.id)
              inferred.requirements expected inferred.state = .ok result) :
            AnchoredNodePrefixExtends initial result.2 :=
          throughOperand.trans
            ((inferUnaryOperator_anchoredNodePrefixExtends inferenceSuccess).trans
              (recordExpressionWithExpected_anchoredNodePrefixExtends
                recordSuccess))
        cases dispatchEq : unaryOperatorDispatch operator.value with
        | traitMethod traitName methodName =>
            simp only [integerLiterals, dispatchEq] at success
            cases routeEq : unaryOperatorMethodCall? context operator.value
                (operandState.resolve inferredOperand.type) with
            | error error =>
                simp [routeEq, bind, Except.bind] at success
            | ok route =>
                simp only [routeEq, bind, Except.bind] at success
                cases route with
                | some pair =>
                    obtain ⟨signature, method⟩ := pair
                    exact throughOperand.trans
                        (recordTraitMethodCall_anchoredNodePrefixExtends success)
                | none =>
                    simp only at success
                    cases inferredResult : inferUnaryOperator context operator.value
                        inferredOperand.type expected integerLiterals operandState with
                    | error error =>
                        simp [integerLiterals, inferredResult, bind, Except.bind]
                          at success
                    | ok inferred =>
                        simp only [integerLiterals, inferredResult, bind,
                          Except.bind] at success
                        exact finishInferred inferred inferredResult success
        | function name =>
            simp only [integerLiterals, dispatchEq, compiler_operatorFunctions] at success
            cases functionsResult : functionsNamed context name with
            | error error =>
                simp [functionsResult, bind, Except.bind] at success
            | ok candidates =>
                simp only [functionsResult, bind, Except.bind] at success
                cases candidates with
                | nil =>
                    cases builtinResult : operatorBuiltin? context
                        (unaryCallsFunctionInScope operator.value) name with
                    | some function =>
                        simp only [builtinResult] at success
                        exact throughOperand.trans
                          (recordBuiltinFunctionCall_anchoredNodePrefixExtends
                            success)
                    | none =>
                        simp only [builtinResult] at success
                        cases inferredResult : inferUnaryOperator context
                            operator.value inferredOperand.type expected
                            integerLiterals operandState with
                        | error error =>
                            simp [integerLiterals, inferredResult, bind,
                              Except.bind] at success
                        | ok inferred =>
                            simp only [integerLiterals, inferredResult, bind,
                              Except.bind] at success
                            exact finishInferred inferred inferredResult success
                | cons candidate rest =>
                    cases selectionResult : selectFunctionCandidateFrom context
                        name (candidate :: rest) [inferredOperand]
                        integerLiterals id expected operandState with
                    | error error =>
                        simp [integerLiterals, selectionResult, bind,
                          Except.bind] at success
                    | ok attempt =>
                        simp only [integerLiterals, selectionResult, bind,
                          Except.bind, pure, Pure.pure, Except.pure] at success
                        let callee : Syntax.Expr := {
                          span := operator.span
                          value := .identifier {
                            span := operator.span
                            value := name
                          }
                        }
                        change Except.ok (recordSelectedCall expression callee
                          name [inferredOperand] attempt) = Except.ok result
                            at success
                        injection success with resultEq
                        have overallNext :=
                          (inferExprFuel_occurrenceBoundExtends
                            overallSuccess).nextOccurrence_le
                        rw [← resultEq] at overallNext
                        rw [← resultEq]
                        constructor
                        · exact overallNext
                        · intro baseNodes cutoff nodesPrefix baseBelow cutoffLe
                          have operandPrefix :=
                            throughOperand.preserves_nodesPrefix nodesPrefix
                              baseBelow cutoffLe
                          apply
                            selectFunctionCandidateFrom_recordSelectedCall_preserves_nodesPrefix_of_fresh
                              selectionResult operandPrefix baseBelow
                          intro argument member
                          simp only [List.mem_singleton] at member
                          subst argument
                          rw [inferExprFuel_success_id_index operandResult]
                          exact Nat.le_trans cutoffLe
                            allocationExtends.nextOccurrence_le
  case case10 =>
    intros context expression expected initial fuel id allocated allocationEq
      left operator right expressionEq leftInduction rightInduction
    unfold PreservesAnchoredNodePrefix
    intro result success
    have overallSuccess := success
    have allocationExtends :=
      allocateExpressionId_success_anchoredNodePrefixExtends allocationEq
    unfold inferExprFuel at success
    simp only [allocationEq, expressionEq, bind, Except.bind] at success
    cases leftResult : inferExprFuel fuel context left
        (logicalOperandExpected operator.value) allocated with
    | error error =>
        simp [leftResult, bind, Except.bind] at success
    | ok leftPair =>
        rcases leftPair with ⟨inferredLeft, leftState⟩
        simp only [leftResult, bind, Except.bind, Prod.eta] at success
        have leftExtends := leftInduction (inferredLeft, leftState) leftResult
        cases rightResult : inferExprFuel fuel context right
            (logicalOperandExpected operator.value) leftState with
        | error error =>
            simp [rightResult, bind, Except.bind] at success
        | ok rightPair =>
            rcases rightPair with ⟨inferredRight, rightState⟩
            simp only [rightResult, bind, Except.bind, Prod.eta] at success
            have rightExtends := rightInduction leftState
              (inferredRight, rightState) rightResult
            have throughArguments := allocationExtends.trans
              (leftExtends.trans rightExtends)
            let integerLiterals := relevantIntegerLiterals rightState
              allocated.integerLiterals.length [inferredLeft, inferredRight]
            have finishInferred (inferred : OperatorInferenceResult)
                (inferenceSuccess : inferBinaryOperator context operator.value
                  inferredLeft.type inferredRight.type expected integerLiterals
                    rightState = .ok inferred)
                (recordSuccess : recordExpressionWithExpected context expression
                  id inferred.type
                  (.binary inferredLeft.id operator.value inferredRight.id)
                  inferred.requirements expected inferred.state = .ok result) :
                AnchoredNodePrefixExtends initial result.2 :=
              throughArguments.trans
                ((inferBinaryOperator_anchoredNodePrefixExtends
                  inferenceSuccess).trans
                  (recordExpressionWithExpected_anchoredNodePrefixExtends
                    recordSuccess))
            cases dispatchEq : binaryOperatorDispatch operator.value with
            | traitMethod traitName methodName =>
                simp only [integerLiterals, dispatchEq] at success
                cases routeEq : binaryOperatorMethodCall? context operator.value
                    (rightState.resolve inferredLeft.type) with
                | error error =>
                    simp [routeEq, bind, Except.bind] at success
                | ok route =>
                    simp only [routeEq, bind, Except.bind] at success
                    cases route with
                    | some pair =>
                        obtain ⟨signature, method⟩ := pair
                        exact throughArguments.trans
                            (recordTraitMethodCall_anchoredNodePrefixExtends success)
                    | none =>
                        simp only at success
                        cases inferredResult : inferBinaryOperator context
                            operator.value inferredLeft.type inferredRight.type expected
                            integerLiterals rightState with
                        | error error =>
                            simp [integerLiterals, inferredResult, bind, Except.bind]
                              at success
                        | ok inferred =>
                            simp only [integerLiterals, inferredResult, bind,
                              Except.bind] at success
                            exact finishInferred inferred inferredResult success
            | function name =>
                simp only [integerLiterals, dispatchEq, compiler_operatorFunctions] at success
                cases functionsResult : functionsNamed context name with
                | error error =>
                    simp [functionsResult, bind, Except.bind] at success
                | ok candidates =>
                    simp only [functionsResult, bind, Except.bind] at success
                    cases candidates with
                    | nil =>
                        cases builtinResult : operatorBuiltin? context
                            (binaryCallsFunctionInScope operator.value) name with
                        | some function =>
                            simp only [builtinResult] at success
                            exact throughArguments.trans
                              (recordBuiltinFunctionCall_anchoredNodePrefixExtends
                                success)
                        | none =>
                            simp only [builtinResult] at success
                            cases routeEq : binaryOperatorMethodCall? context operator.value
                                (rightState.resolve inferredLeft.type) with
                            | error error =>
                                simp [routeEq, bind, Except.bind] at success
                            | ok route =>
                                simp only [routeEq, bind, Except.bind] at success
                                cases route with
                                | some pair =>
                                    obtain ⟨signature, method⟩ := pair
                                    exact throughArguments.trans
                                        (recordTraitMethodCall_anchoredNodePrefixExtends success)
                                | none =>
                                    simp only at success
                                    cases inferredResult : inferBinaryOperator context
                                        operator.value inferredLeft.type inferredRight.type
                                        expected integerLiterals rightState with
                                    | error error =>
                                        simp [integerLiterals, inferredResult, bind,
                                          Except.bind] at success
                                    | ok inferred =>
                                        simp only [integerLiterals, inferredResult, bind,
                                          Except.bind] at success
                                        exact finishInferred inferred inferredResult success
                    | cons candidate rest =>
                        cases selectionResult : selectFunctionCandidateFrom
                            context name (candidate :: rest)
                            [inferredLeft, inferredRight] integerLiterals id
                            (some .bool) rightState with
                        | error error =>
                            simp [integerLiterals, selectionResult, bind,
                              Except.bind] at success
                        | ok attempt =>
                            simp only [integerLiterals, selectionResult, bind,
                              Except.bind] at success
                            cases fittedResult : withExpected context
                                attempt.state attempt.result expected with
                            | error error =>
                                simp [fittedResult, bind, Except.bind]
                                  at success
                            | ok fitted =>
                                simp only [fittedResult, bind, Except.bind,
                                  pure, Pure.pure, Except.pure] at success
                                let callee : Syntax.Expr := {
                                  span := operator.span
                                  value := .identifier {
                                    span := operator.span
                                    value := name
                                  }
                                }
                                change Except.ok
                                  (recordSelectedCallResult expression callee
                                    name [inferredLeft, inferredRight] attempt
                                    fitted.expression fitted.coercions
                                    fitted.state) = Except.ok result at success
                                injection success with resultEq
                                have overallNext :=
                                  (inferExprFuel_occurrenceBoundExtends
                                    overallSuccess).nextOccurrence_le
                                rw [← resultEq] at overallNext
                                rw [← resultEq]
                                constructor
                                · exact overallNext
                                · intro baseNodes cutoff nodesPrefix baseBelow
                                    cutoffLe
                                  have argumentPrefix :=
                                    throughArguments.preserves_nodesPrefix
                                      nodesPrefix baseBelow cutoffLe
                                  have attemptPrefix :
                                      baseNodes <+: attempt.state.nodes := by
                                    rw [(selectFunctionCandidateFrom_occurrenceState_eq
                                      selectionResult).1]
                                    exact argumentPrefix
                                  have fittedPrefix :
                                      baseNodes <+: fitted.state.nodes := by
                                    rw [(withExpected_occurrenceState_eq
                                      fittedResult).1]
                                    exact attemptPrefix
                                  apply
                                    recordSelectedCallResult_preserves_nodesPrefix_of_fresh
                                      expression callee name
                                      [inferredLeft, inferredRight] attempt
                                      fitted.expression fitted.coercions
                                      fitted.state baseNodes cutoff fittedPrefix
                                      baseBelow
                                  apply
                                    selectFunctionCandidateFrom_argumentCoercions_fresh
                                      selectionResult
                                  intro argument member
                                  simp only [List.mem_cons,
                                    List.mem_singleton] at member
                                  rcases member with rfl | member
                                  · rw [inferExprFuel_success_id_index
                                      leftResult]
                                    exact Nat.le_trans cutoffLe
                                      allocationExtends.nextOccurrence_le
                                  · rcases member with rfl | member
                                    · rw [inferExprFuel_success_id_index
                                        rightResult]
                                      exact Nat.le_trans cutoffLe
                                        (Nat.le_trans
                                          allocationExtends.nextOccurrence_le
                                          leftExtends.nextOccurrence_le)
                                    · simp at member
  case case12 =>
    intros context expression expected state fuel calleeId stateAfterId
      allocationEq keyword parameters returnType body expressionEq bodyInduction
    unfold PreservesAnchoredNodePrefix at *
    intro result success
    unfold inferExprFuel at success
    simp_all [bind, Except.bind]
    repeat' first | split at success
    all_goals try cases success
    all_goals try rcases v with ⟨v0a, v0b⟩
    all_goals try rcases v_1 with ⟨v1a, v1b⟩
    all_goals try rcases v_2 with ⟨v2a, v2b⟩
    all_goals try rcases v_3 with ⟨v3a, v3b⟩
    all_goals try rcases v_4 with ⟨v4a, v4b⟩
    all_goals try subst_vars
    all_goals try have bodyExtends := bodyInduction _ _ _ (by assumption)
    all_goals try have lambdaExtends :=
      bindLambdaParameters_anchoredNodePrefixExtends (by assumption)
    all_goals try have unifiedExtends :=
      unify_anchoredNodePrefixExtends (by assumption)
    all_goals try have unifiedExtends1 :=
      unify_anchoredNodePrefixExtends heq_1
    all_goals try have unifiedExtends2 :=
      unify_anchoredNodePrefixExtends heq_2
    all_goals try have unifiedExtends3 :=
      unify_anchoredNodePrefixExtends heq_3
    all_goals try have unifiedExtends4 :=
      unify_anchoredNodePrefixExtends heq_4
    all_goals try have unifiedExtends5 :=
      unify_anchoredNodePrefixExtends heq_5
    all_goals try have unifiedExtends6 :=
      unify_anchoredNodePrefixExtends heq_6
    all_goals try have unifiedExtends7 :=
      unify_anchoredNodePrefixExtends heq_7
    all_goals try have unifiedExtends8 :=
      unify_anchoredNodePrefixExtends heq_8
    all_goals try have freshExtends :=
      fresh_success_anchoredNodePrefixExtends (by assumption)
    all_goals try simp_all only [except_pure_eq_ok]
    all_goals
      apply
        recordExpressionWithExpected_after_allocation_anchoredNodePrefixExtends
          (allocation := allocationEq) (success := success)
    all_goals first
      | exact lambdaTraversal_anchoredNodePrefixExtends
          (binding := by assumption)
          (parameterUnification := by assumption)
          (pairEq := by assumption)
          (bodyExtends := by assumption)
          (finalUnification := by assumption)
          (scope := _)
      | grind [AnchoredNodePrefixExtends.trans,
          AnchoredNodePrefixExtends.of_occurrenceState_eq,
          fresh_anchoredNodePrefixExtends,
          restoreLexicalScope_anchoredNodePrefixExtends,
          unify_anchoredNodePrefixExtends]
  case case13 =>
    intros context expression expected initial fuel id allocated allocationEq
      callee sourceArguments expressionEq
    dsimp only [compiler_sourceUpdateCall]
    intros constructorInduction argumentsInduction hintedArgumentsInduction calleeInduction
    unfold PreservesAnchoredNodePrefix
    intro result success
    have overallSuccess := success
    have allocationExtends :=
      allocateExpressionId_success_anchoredNodePrefixExtends allocationEq
    unfold inferExprFuel at success
    simp only [allocationEq, expressionEq, compiler_sourceUpdateCall, compiler_qualifiedBodyFunctions,
      compiler_qualifiedSourceMethod, compiler_fallback, Bool.true_and, ↓reduceIte, bind, Except.bind] at success
    cases candidatesResult :
        constructorCalleeCandidates context allocated callee with
    | error error =>
        simp [candidatesResult, bind, Except.bind] at success
    | ok candidates =>
        simp only [candidatesResult, bind, Except.bind] at success
        cases candidates with
        | cons candidate rest =>
            cases rest with
            | cons second tail => simp at success
            | nil =>
                rcases candidate with ⟨dataType, constructor⟩
                let freshResult :=
                  freshDataConstructorInstantiation dataType constructor
                    allocated
                have freshExtends :=
                  freshDataConstructorInstantiation_anchoredNodePrefixExtends
                    dataType constructor allocated
                have constructorExtends := constructorInduction freshResult.1
                  freshResult.2 result (by
                    simpa only [freshResult] using success)
                exact allocationExtends.trans
                  (freshExtends.trans constructorExtends)
        | nil =>
            simp only [bind, Except.bind] at success
            split at success
            · cases success
            · next _ missing _ =>
              cases missing with
              | some missing =>
                  rcases missing with ⟨qualifiers, name⟩
                  simp at success
              | none =>
                cases argumentsResult : callArguments fuel context callee
                    (callElements context allocated callee sourceArguments.elements) allocated with
                | error error =>
                    simp [argumentsResult, bind, Except.bind] at success
                | ok argumentsPair =>
                    rcases argumentsPair with ⟨arguments, argumentState⟩
                    simp only [argumentsResult, bind, Except.bind,
                      Prod.eta] at success
                    have argumentsExtends : AnchoredNodePrefixExtends allocated argumentState :=
                      callArguments_preserved
                        (property := fun state result => AnchoredNodePrefixExtends state result.2)
                        argumentsResult
                        (fun start startEq result found => by
                          rw [startEq] at found
                          exact AnchoredNodePrefixExtends.of_inference found)
                        (fun arguments final found => argumentsInduction (arguments, final) found)
                        (fun hints start arguments final found =>
                          hintedArgumentsInduction hints start (arguments, final) found)
                    have throughArguments := allocationExtends.trans
                      argumentsExtends
                    have finishSelected
                        (name : String)
                        (candidates : List ProgramFunctionSignature)
                        (attempt : CandidateAttemptResult)
                        (selectionSuccess :
                          selectFunctionCandidateFrom context name candidates
                            arguments
                            (relevantIntegerLiterals argumentState
                              allocated.integerLiterals.length arguments)
                            id expected argumentState = .ok attempt)
                        (resultEq :
                          recordSelectedCall expression callee name arguments
                            attempt = result) :
                        AnchoredNodePrefixExtends initial result.2 := by
                      have overallNext :=
                        (inferExprFuel_occurrenceBoundExtends
                          overallSuccess).nextOccurrence_le
                      rw [← resultEq] at overallNext
                      rw [← resultEq]
                      constructor
                      · exact overallNext
                      · intro baseNodes cutoff nodesPrefix baseBelow cutoffLe
                        have argumentPrefix :=
                          throughArguments.preserves_nodesPrefix nodesPrefix
                            baseBelow cutoffLe
                        exact
                          callArguments_selectFunctionCandidateFrom_recordSelectedCall_preserves_nodesPrefix
                            argumentsResult selectionSuccess argumentPrefix
                            baseBelow
                            (Nat.le_trans cutoffLe
                              allocationExtends.nextOccurrence_le)
                    have finishIndirect
                        (calleeResult : InferredExpression)
                        (calleeState : State)
                        (calleeSuccess :
                          inferExprFuel fuel context callee none argumentState =
                            .ok (calleeResult, calleeState))
                        (application : IndirectApplicationResult)
                        (applicationSuccess :
                          applyFunctionType context id calleeResult.type
                            arguments expected calleeState = .ok application)
                        (resultEq :
                          recordIndirectCall expression calleeResult arguments
                            application = result) :
                        AnchoredNodePrefixExtends initial result.2 := by
                      have calleeExtends := calleeInduction argumentState
                        (calleeResult, calleeState) calleeSuccess
                      have applicationExtends :=
                        applyFunctionType_anchoredNodePrefixExtends
                          applicationSuccess
                      rw [← resultEq]
                      exact throughArguments.trans
                        (calleeExtends.trans
                          (applicationExtends.trans
                            (recordIndirectCall_anchoredNodePrefixExtends
                              expression calleeResult arguments application)))
                    have finishMethod
                        (calleeResult : InferredExpression)
                        (calleeState : State)
                        (calleeSuccess :
                          inferExprFuel fuel context callee none argumentState =
                            .ok (calleeResult, calleeState))
                        (recorded :
                          recordExpressionWithExpected context expression id
                            calleeResult.type (.group calleeResult.id) [] expected
                            calleeState = .ok result) :
                        AnchoredNodePrefixExtends initial result.2 := by
                      have calleeExtends := calleeInduction argumentState
                        (calleeResult, calleeState) calleeSuccess
                      exact throughArguments.trans (calleeExtends.trans
                        (recordExpressionWithExpected_anchoredNodePrefixExtends recorded))
                    cases typedefReceiverEq : receiverTypedefCall? context allocated callee
                    case some found =>
                      rcases found with ⟨_, call⟩
                      simp only [typedefReceiverEq] at success
                      cases functionResult : typedefFunction call arguments expected
                          argumentState with
                      | error error => simp [functionResult, bind, Except.bind] at success
                      | ok function =>
                        simp only [functionResult, bind, Except.bind] at success
                        exact throughArguments.trans
                          (recordBuiltinFunctionCall_anchoredNodePrefixExtends success)
                    simp only [typedefReceiverEq] at success
                    cases qualifiedEq : calleeQualifiedIdentifier? callee with
                    | some qualified =>
                        rcases qualified with ⟨namespacePath, name⟩
                        simp only [qualifiedEq] at success
                        cases binderEq :
                            argumentState.lookupBinder? namespacePath.head! with
                        | some binder =>
                            simp only [binderEq] at success
                            cases receiverEq : receiverMethodCall? context allocated callee
                            case some found =>
                              rcases found with ⟨receiver, signature, method⟩
                              simp only [receiverEq] at success
                              exact throughArguments.trans
                                (recordTraitMethodCall_anchoredNodePrefixExtends success)
                            simp only [receiverEq] at success
                            cases refusalEq : fieldCallWithoutMethod? context callee arguments
                            case some refusal => simp [refusalEq] at success
                            simp only [refusalEq] at success
                            cases calleeResult : inferExprFuel fuel context callee
                                none argumentState with
                            | error error =>
                                simp [calleeResult, bind, Except.bind]
                                  at success
                            | ok calleePair =>
                                rcases calleePair with
                                  ⟨inferredCallee, calleeState⟩
                                simp only [calleeResult, bind, Except.bind,
                                  Prod.eta] at success
                                cases methodEq : lengthMethodCall callee arguments
                                case true =>
                                  simp only [methodEq, ite_true] at success
                                  exact finishMethod inferredCallee calleeState calleeResult success
                                simp only [methodEq, Bool.false_eq_true, ite_false] at success
                                cases applicationResult : applyFunctionType
                                    context id inferredCallee.type arguments
                                    expected calleeState with
                                | error error =>
                                    simp [applicationResult, bind, Except.bind]
                                      at success
                                | ok application =>
                                    simp only [applicationResult, bind,
                                      Except.bind, pure, Pure.pure, Except.pure]
                                      at success
                                    injection success with resultEq
                                    exact finishIndirect inferredCallee
                                      calleeState calleeResult application
                                      applicationResult resultEq
                        | none =>
                            simp only [binderEq] at success
                            cases functionsResult : qualifiedFunctionsNamed
                                context namespacePath name with
                            | error error =>
                                simp [functionsResult, bind, Except.bind]
                                  at success
                            | ok candidatesOption =>
                                simp only [functionsResult, bind, Except.bind]
                                  at success
                                cases candidatesOption with
                                | some candidates =>
                                    cases selectionResult :
                                        selectFunctionCandidateFrom context
                                          (String.intercalate "."
                                            (namespacePath ++ [name]))
                                          candidates arguments
                                          (relevantIntegerLiterals argumentState
                                            allocated.integerLiterals.length
                                            arguments)
                                          id expected argumentState with
                                    | error error =>
                                        simp [selectionResult, bind,
                                          Except.bind] at success
                                    | ok attempt =>
                                        simp only [selectionResult, bind,
                                          Except.bind, pure, Pure.pure,
                                          Except.pure] at success
                                        injection success with resultEq
                                        exact finishSelected
                                          (String.intercalate "."
                                            (namespacePath ++ [name]))
                                          candidates attempt selectionResult
                                          resultEq
                                | none =>
                                    cases qualifiedBuiltinEq : qualifiedBuiltinNamed? context namespacePath name
                                    case some function =>
                                      simp only [qualifiedBuiltinEq] at success
                                      exact throughArguments.trans
                                        (recordBuiltinFunctionCall_anchoredNodePrefixExtends success)
                                    simp only [qualifiedBuiltinEq] at success
                                    cases traitEq : qualifiedTraitMethod? context namespacePath name
                                    case some found =>
                                      simp only [traitEq] at success
                                      exact throughArguments.trans
                                        (recordTraitMethodCall_anchoredNodePrefixExtends success)
                                    simp only [traitEq] at success
                                    cases typedefEq : typedefCall? namespacePath name
                                    case some call =>
                                      simp only [typedefEq] at success
                                      cases functionResult : typedefFunction call arguments expected
                                          argumentState with
                                      | error error => simp [functionResult, bind, Except.bind] at success
                                      | ok function =>
                                        simp only [functionResult, bind, Except.bind] at success
                                        exact throughArguments.trans
                                          (recordBuiltinFunctionCall_anchoredNodePrefixExtends success)
                                    simp only [typedefEq] at success
                                    cases lengthEq : lengthCall namespacePath name
                                    case true =>
                                      simp only [lengthEq, ite_true] at success
                                      cases argumentResult : arrayLengthArgument arguments
                                          argumentState with
                                      | error error => simp [argumentResult, bind, Except.bind] at success
                                      | ok array =>
                                        simp only [argumentResult, bind, Except.bind] at success
                                        exact throughArguments.trans
                                          (recordExpressionWithExpected_anchoredNodePrefixExtends success)
                                    simp only [lengthEq, Bool.false_eq_true, ite_false] at success
                                    cases loadEq : loadCall namespacePath name
                                    case true =>
                                      simp only [loadEq, ite_true] at success
                                      cases loadResult : memrefLoadArgument arguments argumentState with
                                      | error error => simp [loadResult, bind, Except.bind] at success
                                      | ok loaded =>
                                        simp only [loadResult, bind, Except.bind] at success
                                        exact throughArguments.trans
                                          (recordExpressionWithExpected_anchoredNodePrefixExtends success)
                                    simp only [loadEq, Bool.false_eq_true, ite_false] at success
                                    cases storeEq : storeCall namespacePath name
                                    case true =>
                                      simp only [storeEq, ite_true] at success
                                      cases storeResult : memrefStoreArguments arguments argumentState with
                                      | error error => simp [storeResult, bind, Except.bind] at success
                                      | ok stored =>
                                        simp only [storeResult, bind, Except.bind] at success
                                        cases unifyResult : unify argumentState stored.2.1.type stored.2.2 with
                                        | error error => simp [unifyResult, bind, Except.bind] at success
                                        | ok unifiedState =>
                                          simp only [unifyResult, bind, Except.bind] at success
                                          exact throughArguments.trans ((unify_anchoredNodePrefixExtends unifyResult).trans
                                            (recordExpressionWithExpected_anchoredNodePrefixExtends success))
                                    simp only [storeEq, Bool.false_eq_true, ite_false] at success
                                    cases calleeResult : inferExprFuel fuel
                                        context callee none argumentState with
                                    | error error =>
                                        simp [calleeResult, bind, Except.bind]
                                          at success
                                    | ok calleePair =>
                                        rcases calleePair with
                                          ⟨inferredCallee, calleeState⟩
                                        simp only [calleeResult, bind,
                                          Except.bind, Prod.eta] at success
                                        cases applicationResult :
                                            applyFunctionType context id
                                              inferredCallee.type arguments
                                              expected calleeState with
                                        | error error =>
                                            simp [applicationResult, bind,
                                              Except.bind] at success
                                        | ok application =>
                                            simp only [applicationResult, bind,
                                              Except.bind, pure, Pure.pure,
                                              Except.pure] at success
                                            injection success with resultEq
                                            exact finishIndirect inferredCallee
                                              calleeState calleeResult
                                              application applicationResult
                                              resultEq
                    | none =>
                        simp only [qualifiedEq] at success
                        cases identifierEq : calleeIdentifier? callee with
                        | none =>
                            simp only [identifierEq] at success
                            cases receiverEq : receiverMethodCall? context allocated callee
                            case some found =>
                              rcases found with ⟨receiver, signature, method⟩
                              simp only [receiverEq] at success
                              exact throughArguments.trans
                                (recordTraitMethodCall_anchoredNodePrefixExtends success)
                            simp only [receiverEq] at success
                            cases refusalEq : fieldCallWithoutMethod? context callee arguments
                            case some refusal => simp [refusalEq] at success
                            simp only [refusalEq] at success
                            cases calleeResult : inferExprFuel fuel context callee
                                none argumentState with
                            | error error =>
                                simp [calleeResult, bind, Except.bind]
                                  at success
                            | ok calleePair =>
                                rcases calleePair with
                                  ⟨inferredCallee, calleeState⟩
                                simp only [calleeResult, bind, Except.bind,
                                  Prod.eta] at success
                                cases methodEq : lengthMethodCall callee arguments
                                case true =>
                                  simp only [methodEq, ite_true] at success
                                  exact finishMethod inferredCallee calleeState calleeResult success
                                simp only [methodEq, Bool.false_eq_true, ite_false] at success
                                cases applicationResult : applyFunctionType
                                    context id inferredCallee.type arguments
                                    expected calleeState with
                                | error error =>
                                    simp [applicationResult, bind, Except.bind]
                                      at success
                                | ok application =>
                                    simp only [applicationResult, bind,
                                      Except.bind, pure, Pure.pure, Except.pure]
                                      at success
                                    injection success with resultEq
                                    exact finishIndirect inferredCallee
                                      calleeState calleeResult application
                                      applicationResult resultEq
                        | some name =>
                            simp only [identifierEq] at success
                            cases binderEq : argumentState.lookupBinder? name with
                            | some binder =>
                                simp only [binderEq] at success
                                cases calleeResult : inferExprFuel fuel context
                                    callee none argumentState with
                                | error error =>
                                    simp [calleeResult, bind, Except.bind]
                                      at success
                                | ok calleePair =>
                                    rcases calleePair with
                                      ⟨inferredCallee, calleeState⟩
                                    simp only [calleeResult, bind, Except.bind,
                                      Prod.eta] at success
                                    cases applicationResult : applyFunctionType
                                        context id inferredCallee.type arguments
                                        expected calleeState with
                                    | error error =>
                                        simp [applicationResult, bind,
                                          Except.bind] at success
                                    | ok application =>
                                        simp only [applicationResult, bind,
                                          Except.bind, pure, Pure.pure,
                                          Except.pure] at success
                                        injection success with resultEq
                                        exact finishIndirect inferredCallee
                                          calleeState calleeResult application
                                          applicationResult resultEq
                            | none =>
                                simp only [binderEq] at success
                                cases functionsResult : functionsNamed context
                                    name with
                                | error error =>
                                    simp [functionsResult, bind, Except.bind]
                                      at success
                                | ok candidates =>
                                    simp only [functionsResult, bind,
                                      Except.bind] at success
                                    cases candidates with
                                    | nil =>
                                        cases builtinEq :
                                            builtinNamed? context name with
                                        | none =>
                                            simp only [builtinEq] at success
                                            cases traitEq : ownTraitMethodNamed? context name
                                            case some found =>
                                              simp only [traitEq] at success
                                              exact throughArguments.trans
                                                (recordTraitMethodCall_anchoredNodePrefixExtends success)
                                            simp only [traitEq] at success
                                            cases copyEq : toArrayCall name
                                            case false =>
                                              simp only [copyEq, Bool.false_eq_true, ↓reduceIte] at success
                                              cases refEq : lidxCall name
                                              case false =>
                                                simp [refEq] at success
                                              simp only [refEq, ite_true] at success
                                              cases refResult : elementRefArguments arguments argumentState with
                                              | error error => simp [refResult, bind, Except.bind] at success
                                              | ok reference =>
                                                simp only [refResult, bind, Except.bind] at success
                                                exact throughArguments.trans
                                                  (recordExpressionWithExpected_anchoredNodePrefixExtends success)
                                            simp only [copyEq, ite_true] at success
                                            cases copyResult : sliceCopyArgument arguments argumentState with
                                            | error error => simp [copyResult, bind, Except.bind] at success
                                            | ok copied =>
                                              simp only [copyResult, bind, Except.bind] at success
                                              exact throughArguments.trans
                                                (recordExpressionWithExpected_anchoredNodePrefixExtends success)
                                        | some function =>
                                            simp only [builtinEq] at success
                                            exact throughArguments.trans
                                              (recordBuiltinFunctionCall_anchoredNodePrefixExtends
                                                success)
                                    | cons candidate rest =>
                                        cases selectionResult :
                                            selectFunctionCandidateFrom context
                                              name (candidate :: rest) arguments
                                              (relevantIntegerLiterals
                                                argumentState
                                                allocated.integerLiterals.length
                                                arguments)
                                              id expected argumentState with
                                        | error error =>
                                            simp [selectionResult, bind,
                                              Except.bind] at success
                                        | ok attempt =>
                                            simp only [selectionResult, bind,
                                              Except.bind, pure, Pure.pure,
                                              Except.pure] at success
                                            injection success with resultEq
                                            exact finishSelected name
                                              (candidate :: rest) attempt
                                              selectionResult resultEq
  case case23 =>
    intros context expression expected initial fuel id allocated allocationEq
      name expressionEq lookupNone notBool constructorInduction
    unfold PreservesAnchoredNodePrefix
    intro result success
    have allocationExtends :=
      allocateExpressionId_success_anchoredNodePrefixExtends allocationEq
    unfold inferExprFuel at success
    simp only [allocationEq, expressionEq, lookupNone, notBool, Bool.false_eq_true, ite_false, bind,
      Except.bind] at success
    cases functionsResult : functionsNamed context name.value with
    | error error => simp [functionsResult] at success
    | ok functionCandidates =>
        simp only [functionsResult] at success
        cases functionCandidates with
        | nil =>
            cases builtinResult : builtinNamed? context name.value with
            | some function =>
                simp only [builtinResult] at success
                exact allocationExtends.trans
                  (recordExpressionWithExpected_anchoredNodePrefixExtends success)
            | none =>
                simp only [builtinResult, bind, Except.bind] at success
                cases candidatesResult :
                    constructorCalleeCandidates context allocated expression with
                | error error => simp [candidatesResult] at success
                | ok candidates =>
                    simp only [candidatesResult] at success
                    cases candidates with
                    | nil => simp at success
                    | cons candidate rest =>
                        cases rest with
                        | cons second tail => simp at success
                        | nil =>
                            rcases candidate with ⟨dataType, constructor⟩
                            let freshResult :=
                              freshDataConstructorInstantiation dataType constructor
                                allocated
                            have freshExtends :=
                              freshDataConstructorInstantiation_anchoredNodePrefixExtends
                                dataType constructor allocated
                            have constructorExtends := constructorInduction freshResult.1
                              freshResult.2 result (by
                                simpa only [freshResult] using success)
                            exact allocationExtends.trans
                              (freshExtends.trans constructorExtends)
        | cons signature rest =>
            cases rest with
            | cons second tail => simp at success
            | nil =>
                simp only at success
                exact recordExpressionWithExpected_after_allocation_anchoredNodePrefixExtends
                  allocationEq success (by
                    apply AnchoredNodePrefixExtends.trans _
                      (addRequirementsWithIds_anchoredNodePrefixExtends _ _)
                    exact .of_occurrenceState_eq rfl rfl)
  case case17 =>
    intros context expression expected initial fuel id allocated allocationEq
      base dot name expressionEq constructorInduction baseInduction
    unfold PreservesAnchoredNodePrefix
    intro result success
    have overallSuccess := success
    have allocationExtends :=
      allocateExpressionId_success_anchoredNodePrefixExtends allocationEq
    unfold inferExprFuel at success
    simp only [allocationEq, expressionEq, bind, Except.bind] at success
    cases candidatesResult :
        constructorCalleeCandidates context allocated expression with
    | error error =>
        simp [candidatesResult, bind, Except.bind] at success
    | ok candidates =>
        simp only [candidatesResult, bind, Except.bind] at success
        cases candidates with
        | nil =>
            cases builtinResult : qualifiedValueReference? context allocated expression with
            | some found =>
                rcases found with ⟨reference, function | signature⟩
                · have recorded := inferExprFuel_success_fieldBuiltin_facts expressionEq
                    allocationEq candidatesResult builtinResult overallSuccess
                  exact allocationExtends.trans
                    (recordExpressionWithExpected_anchoredNodePrefixExtends recorded)
                · have recorded := inferExprFuel_success_fieldDeclaration_record expressionEq
                    allocationEq candidatesResult builtinResult overallSuccess
                  simp only at recorded
                  exact recordExpressionWithExpected_after_allocation_anchoredNodePrefixExtends
                    allocationEq recorded (by
                      apply AnchoredNodePrefixExtends.trans _
                        (addRequirementsWithIds_anchoredNodePrefixExtends _ _)
                      exact .of_occurrenceState_eq rfl rfl)
            | none =>
                obtain ⟨arrayResult, arrayState, _, _, baseRun, _, recorded⟩ :=
                  inferExprFuel_success_fieldRead_facts expressionEq allocationEq candidatesResult builtinResult overallSuccess
                have baseExtends := baseInduction (arrayResult, arrayState) baseRun
                exact allocationExtends.trans (baseExtends.trans
                  (recordExpressionWithExpected_anchoredNodePrefixExtends recorded))
        | cons candidate rest =>
            cases rest with
            | cons second tail => simp at success
            | nil =>
                rcases candidate with ⟨dataType, constructor⟩
                let freshResult :=
                  freshDataConstructorInstantiation dataType constructor
                    allocated
                have freshExtends :=
                  freshDataConstructorInstantiation_anchoredNodePrefixExtends
                    dataType constructor allocated
                have constructorExtends := constructorInduction freshResult.1
                  freshResult.2 result (by
                    simpa only [freshResult] using success)
                exact allocationExtends.trans
                  (freshExtends.trans constructorExtends)
  case case72 =>
    intros fuel context target operator value state placeInduction
      valueInduction
    unfold PreservesAnchoredNodePrefix at *
    intro result success
    unfold inferAssignedValueFuel at success
    simp_all [bind, Except.bind]
    repeat' first | split at success
    all_goals try cases success
    all_goals try rcases v with ⟨v0a, v0b⟩
    all_goals try rcases v_1 with ⟨v1a, v1b⟩
    all_goals try rcases v_2 with ⟨v2a, v2b⟩
    all_goals try subst_vars
    all_goals try have placeExtends :=
      pair_eq_anchoredNodePrefixExtends placeInduction
    all_goals try have valueExtends :=
      valueInduction _ _ _ _ (by assumption)
    all_goals try have unifiedExtends :=
      unify_anchoredNodePrefixExtends (by assumption)
    all_goals simp_all [Prod.eta]
    all_goals grind [AnchoredNodePrefixExtends.trans]
  case case69 =>
    unfold PreservesAnchoredNodePrefix at *
    intros
    simp_all only [inferPlaceFuel]
  all_goals
    intros
    unfold PreservesAnchoredNodePrefix at *
    intro result success
    first
      | unfold inferExprFuel at success
      | unfold inferConstructorApplicationFuel at success
      | unfold inferConstructorArgumentsFuel at success
      | unfold inferStatementsFuel at success
      | unfold inferStatementFuel at success
      | unfold inferForItemsFuel at success
      | unfold inferForItemFuel at success
      | unfold inferPlaceFuel at success
      | unfold inferAssignedValueFuel at success
      | unfold inferExprsFuel at success
      | unfold inferMatchCasesFuel at success
    simp_all [bind, Except.bind]
    repeat' first | split at success
    all_goals try cases success
    all_goals try rcases v with ⟨v0a, v0b⟩
    all_goals try rcases v_1 with ⟨v1a, v1b⟩
    all_goals try rcases v_2 with ⟨v2a, v2b⟩
    all_goals try rcases v_3 with ⟨v3a, v3b⟩
    all_goals try rcases v_4 with ⟨v4a, v4b⟩
    all_goals try subst_vars
    all_goals first
      | specialize ih1 _ _ _ _ (by assumption)
      | specialize ih1 _ _ _ (by assumption)
      | specialize ih1 _ _ (by assumption)
      | skip
    all_goals first
      | specialize ih2 _ _ _ _ (by assumption)
      | specialize ih2 _ _ _ (by assumption)
      | specialize ih2 _ _ (by assumption)
      | skip
    all_goals first
      | specialize ih3 _ _ _ _ (by assumption)
      | specialize ih3 _ _ _ (by assumption)
      | specialize ih3 _ _ (by assumption)
      | skip
    all_goals first
      | have ih1Extends := pair_eq_anchoredNodePrefixExtends ih1
      | have ih1Extends := triple_eq_anchoredNodePrefixExtends ih1
      | skip
    all_goals first
      | have ih2Extends := pair_eq_anchoredNodePrefixExtends ih2
      | have ih2Extends := triple_eq_anchoredNodePrefixExtends ih2
      | skip
    all_goals first
      | have ih3Extends := pair_eq_anchoredNodePrefixExtends ih3
      | have ih3Extends := triple_eq_anchoredNodePrefixExtends ih3
      | skip
    all_goals try have unifiedExtends :=
      unify_anchoredNodePrefixExtends (by assumption)
    all_goals try have recordDirectExtends :=
      recordExpressionWithExpected_anchoredNodePrefixExtends (by assumption)
    all_goals try have lambdaExtends :=
      bindLambdaParameters_anchoredNodePrefixExtends (by assumption)
    all_goals try have patternExtends :=
      inferMatchPatternFuel_anchoredNodePrefixExtends (by assumption)
    all_goals try have selectionExtends :=
      selectFunctionCandidateFrom_anchoredNodePrefixExtends (by assumption)
    all_goals try have expectedExtends :=
      withExpected_anchoredNodePrefixExtends (by assumption)
    all_goals try have applicationExtends :=
      applyFunctionType_anchoredNodePrefixExtends (by assumption)
    all_goals try have unaryExtends :=
      inferUnaryOperator_anchoredNodePrefixExtends (by assumption)
    all_goals try have binaryExtends :=
      inferBinaryOperator_anchoredNodePrefixExtends (by assumption)
    all_goals try have constructorExtends :=
      freshDataConstructorInstantiation_anchoredNodePrefixExtends _ _ _
    all_goals try have directRecordExtends :=
      recordExpression_anchoredNodePrefixExtends _ _ _ _ _ _
    all_goals try have expressionAllocationExtends :=
      allocateExpressionId_success_anchoredNodePrefixExtends (by assumption)
    all_goals try have statementAllocationExtends :=
      allocateStatementId_success_anchoredNodePrefixExtends (by assumption)
    all_goals try have freshExtends :=
      fresh_success_anchoredNodePrefixExtends (by assumption)
    all_goals try have requirementExtends :=
      addRequirementWithId_success_anchoredNodePrefixExtends (by assumption)
    all_goals try have requirementsExtends :=
      addRequirementsWithIds_success_anchoredNodePrefixExtends (by assumption)
    all_goals try have binderExtends :=
      allocateBinder_success_anchoredNodePrefixExtends (by assumption)
    all_goals try have hiddenLocalExtends :=
      allocateHiddenLocal_success_anchoredNodePrefixExtends (by assumption)
    all_goals try have exactState12 :
        AnchoredNodePrefixExtends state_1 state_2 :=
      .of_occurrenceState_eq rfl rfl
    all_goals try have exactState23 :
        AnchoredNodePrefixExtends state_2 state_3 :=
      .of_occurrenceState_eq rfl rfl
    all_goals try have exactState34 :
        AnchoredNodePrefixExtends state_3 state_4 :=
      .of_occurrenceState_eq rfl rfl
    all_goals first
      | apply recordIndirectCall_after_allocation_anchoredNodePrefixExtends
          (allocation := by assumption)
      | apply
          recordBuiltinFunctionCall_after_allocation_anchoredNodePrefixExtends
            (allocation := by assumption) (success := by assumption)
      | apply
          recordExpressionWithExpected_after_allocation_anchoredNodePrefixExtends
            (allocation := by assumption) (success := by assumption)
      | apply recordStatement_after_allocation_anchoredNodePrefixExtends
          (allocation := by assumption) (node := _)
      | skip
    all_goals try
      have argumentsExtends := tupleArguments_preserved
        (property := fun state result => AnchoredNodePrefixExtends state result.2)
        (by with_reducible assumption)
        (fun start startEq result found => by
          rw [startEq] at found
          exact AnchoredNodePrefixExtends.of_inference found)
        (by with_reducible assumption) (by with_reducible assumption)
    all_goals try
      have argumentsExtends := callArguments_preserved
        (property := fun state result => AnchoredNodePrefixExtends state result.2)
        (by with_reducible assumption)
        (fun start startEq result found => by
          rw [startEq] at found
          exact AnchoredNodePrefixExtends.of_inference found)
        (by with_reducible assumption) (by with_reducible assumption)
    all_goals try simp_all only [except_pure_eq_ok]
    all_goals try simp_all [Prod.eta]
    all_goals try simp_all [State.addRequirementWithId,
      State.addRequirementsWithIds, State.allocateBinder,
      bind, Except.bind]
    all_goals try exact .refl _
    all_goals grind [AnchoredNodePrefixExtends.trans,
      AnchoredNodePrefixExtends.of_occurrenceState_eq,
      fresh_anchoredNodePrefixExtends,
      withLocals_anchoredNodePrefixExtends,
      restoreLexicalScope_anchoredNodePrefixExtends,
      addRequirementWithId_anchoredNodePrefixExtends,
      addRequirementsWithIds_anchoredNodePrefixExtends,
      allocateBinder_anchoredNodePrefixExtends,
      allocateHiddenLocal_anchoredNodePrefixExtends,
      recordNode_anchoredNodePrefixExtends,
      replaceInference_anchoredNodePrefixExtends,
      replaceLocals_anchoredNodePrefixExtends,
      recordExpression_anchoredNodePrefixExtends,
      recordExpressionWithExpected_after_allocation_anchoredNodePrefixExtends,
      recordStatement_after_allocation_anchoredNodePrefixExtends,
      recordExpressionNode_after_allocation_anchoredNodePrefixExtends,
      recordIndirectCall_after_allocation_anchoredNodePrefixExtends,
      recordBuiltinFunctionCall_after_allocation_anchoredNodePrefixExtends,
      State.allocateExpressionId_value]

/-- Successful expression inference retains every input node prefix anchored
strictly below an input occurrence cutoff. -/
theorem inferExprFuel_preserves_nodesPrefix
    {fuel : Nat} {context : Context} {expression : Syntax.Expr}
    {expected : Option Ty} {state : State}
    {result : InferredExpression × State}
    {baseNodes : List Node} {cutoff : Nat}
    (success : inferExprFuel fuel context expression expected state =
      .ok result)
    (nodesPrefix : baseNodes <+: state.nodes)
    (baseBelow : ∀ node ∈ baseNodes,
      node.occurrenceId.index < cutoff)
    (cutoffLe : cutoff ≤ state.nextOccurrence) :
    baseNodes <+: result.2.nodes :=
  (inference_anchoredNodePrefixExtends.1 fuel context expression expected state
    result success).preserves_nodesPrefix nodesPrefix baseBelow cutoffLe

/-- Constructor-application inference retains an anchored input node prefix. -/
theorem inferConstructorApplicationFuel_preserves_nodesPrefix
    {fuel : Nat} {context : Context} {source : Syntax.Expr}
    {id : ExpressionId} {instantiation : DataConstructorInstantiation}
    {arguments : List Syntax.Expr} {expected : Option Ty} {state : State}
    {result : InferredExpression × State}
    {baseNodes : List Node} {cutoff : Nat}
    (success : inferConstructorApplicationFuel fuel context source id
      instantiation arguments expected state = .ok result)
    (nodesPrefix : baseNodes <+: state.nodes)
    (baseBelow : ∀ node ∈ baseNodes,
      node.occurrenceId.index < cutoff)
    (cutoffLe : cutoff ≤ state.nextOccurrence) :
    baseNodes <+: result.2.nodes :=
  (inference_anchoredNodePrefixExtends.2.1 fuel context source id instantiation
    arguments expected state result success).preserves_nodesPrefix nodesPrefix
      baseBelow cutoffLe

/-- Constructor-argument inference retains an anchored input node prefix. -/
theorem inferConstructorArgumentsFuel_preserves_nodesPrefix
    {fuel : Nat} {context : Context} {sources : List Syntax.Expr}
    {expected : List Ty} {state : State}
    {result : List InferredExpression × State}
    {baseNodes : List Node} {cutoff : Nat}
    (success : inferConstructorArgumentsFuel fuel context sources expected state =
      .ok result)
    (nodesPrefix : baseNodes <+: state.nodes)
    (baseBelow : ∀ node ∈ baseNodes,
      node.occurrenceId.index < cutoff)
    (cutoffLe : cutoff ≤ state.nextOccurrence) :
    baseNodes <+: result.2.nodes :=
  (inference_anchoredNodePrefixExtends.2.2.1 fuel context sources expected state
    result success).preserves_nodesPrefix nodesPrefix baseBelow cutoffLe

/-- Statement-list inference retains an anchored input node prefix. -/
theorem inferStatementsFuel_preserves_nodesPrefix
    {fuel : Nat} {context : Context} {statements : List Syntax.Statement}
    {expectedReturn : Ty} {state : State} {result : BlockResult}
    {baseNodes : List Node} {cutoff : Nat}
    (success : inferStatementsFuel fuel context statements expectedReturn state =
      .ok result)
    (nodesPrefix : baseNodes <+: state.nodes)
    (baseBelow : ∀ node ∈ baseNodes,
      node.occurrenceId.index < cutoff)
    (cutoffLe : cutoff ≤ state.nextOccurrence) :
    baseNodes <+: result.state.nodes :=
  (inference_anchoredNodePrefixExtends.2.2.2.1 fuel context statements
    expectedReturn state result success).preserves_nodesPrefix nodesPrefix
      baseBelow cutoffLe

/-- Single-statement inference retains an anchored input node prefix. -/
theorem inferStatementFuel_preserves_nodesPrefix
    {fuel : Nat} {context : Context} {statement : Syntax.Statement}
    {expectedReturn : Ty} {state : State} {result : StatementResult}
    {baseNodes : List Node} {cutoff : Nat}
    (success : inferStatementFuel fuel context statement expectedReturn state =
      .ok result)
    (nodesPrefix : baseNodes <+: state.nodes)
    (baseBelow : ∀ node ∈ baseNodes,
      node.occurrenceId.index < cutoff)
    (cutoffLe : cutoff ≤ state.nextOccurrence) :
    baseNodes <+: result.state.nodes :=
  (inference_anchoredNodePrefixExtends.2.2.2.2.1 fuel context statement
    expectedReturn state result success).preserves_nodesPrefix nodesPrefix
      baseBelow cutoffLe

/-- For-item-list inference retains an anchored input node prefix. -/
theorem inferForItemsFuel_preserves_nodesPrefix
    {fuel : Nat} {context : Context} {items : List Syntax.ForItem}
    {state : State} {result : InferredForItems}
    {baseNodes : List Node} {cutoff : Nat}
    (success : inferForItemsFuel fuel context items state = .ok result)
    (nodesPrefix : baseNodes <+: state.nodes)
    (baseBelow : ∀ node ∈ baseNodes,
      node.occurrenceId.index < cutoff)
    (cutoffLe : cutoff ≤ state.nextOccurrence) :
    baseNodes <+: result.state.nodes :=
  (inference_anchoredNodePrefixExtends.2.2.2.2.2.1 fuel context items state
    result success).preserves_nodesPrefix nodesPrefix baseBelow cutoffLe

/-- Single for-item inference retains an anchored input node prefix. -/
theorem inferForItemFuel_preserves_nodesPrefix
    {fuel : Nat} {context : Context} {item : Syntax.ForItem}
    {state : State} {result : ForItemForm × State}
    {baseNodes : List Node} {cutoff : Nat}
    (success : inferForItemFuel fuel context item state = .ok result)
    (nodesPrefix : baseNodes <+: state.nodes)
    (baseBelow : ∀ node ∈ baseNodes,
      node.occurrenceId.index < cutoff)
    (cutoffLe : cutoff ≤ state.nextOccurrence) :
    baseNodes <+: result.2.nodes :=
  (inference_anchoredNodePrefixExtends.2.2.2.2.2.2.1 fuel context item state
    result success).preserves_nodesPrefix nodesPrefix baseBelow cutoffLe

/-- Place inference retains an anchored input node prefix. -/
theorem inferPlaceFuel_preserves_nodesPrefix
    {fuel : Nat} {context : Context} {target : Syntax.Expr}
    {state : State} {result : PlaceResolution × State}
    {baseNodes : List Node} {cutoff : Nat}
    (success : inferPlaceFuel fuel context target state = .ok result)
    (nodesPrefix : baseNodes <+: state.nodes)
    (baseBelow : ∀ node ∈ baseNodes,
      node.occurrenceId.index < cutoff)
    (cutoffLe : cutoff ≤ state.nextOccurrence) :
    baseNodes <+: result.2.nodes :=
  (inference_anchoredNodePrefixExtends.2.2.2.2.2.2.2.1 fuel context target
    state result success).preserves_nodesPrefix nodesPrefix baseBelow cutoffLe

/-- Assigned-value inference retains an anchored input node prefix. -/
theorem inferAssignedValueFuel_preserves_nodesPrefix
    {fuel : Nat} {context : Context} {target : Syntax.Expr}
    {operator : Syntax.ValueAssignOp} {value : Syntax.Expr}
    {state : State}
    {result : AssignmentResolution × InferredExpression × State}
    {baseNodes : List Node} {cutoff : Nat}
    (success : inferAssignedValueFuel fuel context target operator value state =
      .ok result)
    (nodesPrefix : baseNodes <+: state.nodes)
    (baseBelow : ∀ node ∈ baseNodes,
      node.occurrenceId.index < cutoff)
    (cutoffLe : cutoff ≤ state.nextOccurrence) :
    baseNodes <+: result.2.2.nodes :=
  (inference_anchoredNodePrefixExtends.2.2.2.2.2.2.2.2.1 fuel context target
    operator value state result success).preserves_nodesPrefix nodesPrefix
      baseBelow cutoffLe

/-- Expression-list inference retains an anchored input node prefix. -/
theorem inferExprsFuel_preserves_nodesPrefix
    {fuel : Nat} {context : Context} {expressions : List Syntax.Expr}
    {state : State} {result : List InferredExpression × State}
    {baseNodes : List Node} {cutoff : Nat}
    (success : inferExprsFuel fuel context expressions state = .ok result)
    (nodesPrefix : baseNodes <+: state.nodes)
    (baseBelow : ∀ node ∈ baseNodes,
      node.occurrenceId.index < cutoff)
    (cutoffLe : cutoff ≤ state.nextOccurrence) :
    baseNodes <+: result.2.nodes :=
  (inference_anchoredNodePrefixExtends.2.2.2.2.2.2.2.2.2.1 fuel context
    expressions state result success).preserves_nodesPrefix nodesPrefix
      baseBelow cutoffLe

/-- Match-case inference retains an anchored input node prefix. -/
theorem inferMatchCasesFuel_preserves_nodesPrefix
    {fuel : Nat} {context : Context} {scrutineeType expectedReturn : Ty}
    {outerScope : LexicalScope} {cases : List Syntax.MatchCase}
    {state : State} {result : MatchCasesResult}
    {baseNodes : List Node} {cutoff : Nat}
    (success : inferMatchCasesFuel fuel context scrutineeType expectedReturn
      outerScope cases state = .ok result)
    (nodesPrefix : baseNodes <+: state.nodes)
    (baseBelow : ∀ node ∈ baseNodes,
      node.occurrenceId.index < cutoff)
    (cutoffLe : cutoff ≤ state.nextOccurrence) :
    baseNodes <+: result.state.nodes :=
  (inference_anchoredNodePrefixExtends.2.2.2.2.2.2.2.2.2.2 fuel context
    scrutineeType expectedReturn outerScope cases state result
    success).preserves_nodesPrefix nodesPrefix baseBelow cutoffLe


end Solcore.Frontend.SourceInference.Detail
