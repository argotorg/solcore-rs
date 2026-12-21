import Solcore.SourceSemantics.Internal.Inference.ExpressionLedgers
import Solcore.SourceSemantics.Internal.Inference.ExpressionCalls
import Solcore.SourceSemantics.Internal.Inference.LedgerFamilies

/-!
# Soundness of the ledgers

The whole operational ledger family, independently of declarative typing. It sits above both
expression and family ledgers, which a third file may do.
-/

section
-- leanmerge: from Solcore.SourceSemantics.SourceInferenceActualExpressionLedger
/-! Requirement and local-template ledgers follow every actual expression
branch. Recursive premises apply only to the computations returned by that
branch, including nested lambda statements and constructor payloads. -/
set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSimpArgs false

namespace Solcore.SourceSemantics.SourceInferenceSoundness
open Frontend Frontend.SourceInference TypeSystem

private theorem lambdaPrefixLedger
    {context : Frontend.SourceInference.Context} {expected : Option Ty}
    {annotation : Option Syntax.TypeExpr} {types : List Ty}
    {initial final : State} {resultType : Ty} {pending : List RequirementId}
    (tracked : RecursiveLedgerInvariant initial pending)
    (facts : Detail.LambdaPrefixFacts context expected annotation types
      initial resultType final) : RecursiveLedgerInvariant final pending := by
  cases facts with
  | noExpectedPartsAnnotated => exact tracked
  | noExpectedPartsFresh _ _ fresh =>
    have stateEq : initial.fresh.2 = final := congrArg Prod.snd fresh
    rw [← stateEq]
    exact tracked.fresh
  | expectedPartsAnnotated _ unified => exact tracked.unify unified
  | expectedPartsInferred _ unified => exact tracked.unify unified

/-- A call's or a tuple's arguments preserve both ledgers whichever way they are inferred: the
hints' start state differs from the arm's only in its inference state. -/
private theorem argumentsWithHintsLedger {fuel : Nat}
    (expressionsIH : InferExprsFuelLedgerPreservation fuel)
    (argumentsIH : InferConstructorArgumentsFuelLedgerPreservation fuel)
    {context : Frontend.SourceInference.Context} {sources : List Syntax.Expr}
    {hinted : Option (List Ty × State)} {state : State} {arity : Nat}
    {result : List InferredExpression × State} {pending : List RequirementId}
    (success : Detail.argumentsWithHints hinted (Detail.inferExprsFuel fuel context sources state)
      (fun hints start => Detail.inferConstructorArgumentsFuel fuel context sources hints start) =
        .ok result)
    (frame : ∀ hints start, hinted = some (hints, start) →
      Detail.ArgumentHintsFrame state arity hints start)
    (tracked : RecursiveLedgerInvariant state pending) :
    RecursiveLedgerInvariant result.2 pending := by
  obtain ⟨arguments, final⟩ := result
  rcases Detail.argumentsWithHints_cases success with found | ⟨hints, start, hintedEq, inferred, _⟩
  · exact expressionsIH found tracked
  · have startTracked : RecursiveLedgerInvariant start pending := by
      rw [(frame hints start hintedEq).start_eq]
      exact tracked.withInference
    exact argumentsIH inferred startTracked

/-- One expression-fuel step preserves the actual ledger and any surrounding
pending template suffix. -/
theorem inferExprFuelLedgerPreservation_step
    {fuel : Nat}
    (expressionIH : InferExprFuelLedgerPreservation fuel)
    (expressionsIH : InferExprsFuelLedgerPreservation fuel)
    (statementsIH : InferStatementsFuelLedgerPreservation fuel) :
    InferExprFuelLedgerPreservation (fuel + 1) := by
  intro context expression expected initial final inferred pending accepted tracked
  have allocatedTracked := tracked.allocateExpressionId
  generalize allocation : initial.allocateExpressionId = allocatedPair at *
  rcases allocatedPair with ⟨id, allocated⟩
  have argumentsIH : InferConstructorArgumentsFuelLedgerPreservation fuel :=
    inferConstructorArgumentsFuelLedgerPreservation_of_expr expressionIH
  have constructorIH : InferConstructorApplicationFuelLedgerPreservation fuel :=
    inferConstructorApplicationFuelLedgerPreservation_of_arguments argumentsIH
  cases form : expression.value with
  | literal literal =>
    cases literalForm : literal.value with
    | string _ => simp [Detail.inferExprFuel, allocation, form, literalForm] at accepted
    | decimal spelling | hexadecimal spelling =>
      cases decoded : literalMagnitude? literal.value with
      | none =>
        unfold Detail.inferExprFuel at accepted
        simp only [allocation, form] at accepted
        rw [literalForm] at decoded
        simp [literalForm, decoded, bind, Except.bind] at accepted
      | some rawValue =>
        obtain ⟨recorded, _, _⟩ := Detail.inferExprFuel_success_numericLiteral_record
          form rfl decoded allocation accepted
        exact ((allocatedTracked.fresh.addRequirementWithId _).withIntegerLiterals)
          |>.recordExpressionWithExpected recorded
  | identifier name =>
    cases found : allocated.lookupBinder? name.value with
    | some binder =>
      have recorded := Detail.inferExprFuel_success_localIdentifier_record
        form allocation found accepted
      exact ((allocatedTracked.withInference).addRequirementsWithIds _)
        |>.recordExpressionWithExpected recorded
    | none =>
      cases boolean : (name.value == "true" || name.value == "false") with
      | true =>
        exact allocatedTracked.recordExpressionWithExpected
          (Detail.inferExprFuel_success_builtinBooleanIdentifier_record
            form allocation found boolean accepted)
      | false =>
        cases functions : Detail.functionsNamed context name.value with
        | error error =>
          simp [Detail.inferExprFuel, allocation, form, found, boolean,
            functions, bind, Except.bind] at accepted
        | ok candidates =>
          cases candidates with
          | nil =>
            cases builtin : Detail.builtinNamed? context name.value with
            | none =>
              cases discovery : Detail.constructorCalleeCandidates context allocated expression with
              | error error =>
                simp [Detail.inferExprFuel, allocation, form, found, boolean,
                  functions, builtin, discovery, bind, Except.bind] at accepted
              | ok candidates =>
                unfold Detail.inferExprFuel at accepted
                simp only [allocation, form, found, boolean, functions, builtin, discovery,
                  Bool.false_eq_true, ite_false, bind, Except.bind] at accepted
                repeat' first | split at accepted
                all_goals try contradiction
                all_goals
                  exact constructorIH accepted (allocatedTracked.freshDataConstructorInstantiation _ _)
            | some function =>
              exact allocatedTracked.recordExpressionWithExpected
                (Detail.inferExprFuel_success_builtinFunctionIdentifier_record
                  form allocation found boolean functions builtin accepted)
          | cons signature rest =>
            cases rest with
            | nil =>
              have recorded := Detail.inferExprFuel_success_declarationIdentifier_record
                form allocation found boolean functions accepted
              exact ((allocatedTracked.withInference).addRequirementsWithIds _)
                |>.recordExpressionWithExpected recorded
            | cons _ _ =>
              simp [Detail.inferExprFuel, allocation, form, found, boolean,
                functions, bind, Except.bind] at accepted
  | group inner =>
    obtain ⟨_, _, child, recorded⟩ := Detail.inferExprFuel_success_group_facts
      form allocation accepted
    exact (expressionIH child allocatedTracked).recordExpressionWithExpected recorded
  | tuple elements =>
    obtain ⟨_, _, children, recorded⟩ := Detail.inferExprFuel_success_tuple_facts
      form allocation accepted
    exact (argumentsWithHintsLedger expressionsIH argumentsIH children
      (fun _ _ hinted => Detail.tupleElementHints_frame hinted) allocatedTracked).recordExpressionWithExpected
        recorded
  | unary operator operand =>
    obtain ⟨_, _, child, dispatch⟩ := Detail.inferExprFuel_success_unary_facts
      form allocation accepted
    have operandTracked := expressionIH child allocatedTracked
    cases dispatch with
    | directFunction _ _ operation recorded
    | traitMethod _ operation recorded =>
      exact (operandTracked.inferUnaryOperator operation).recordExpressionWithExpected recorded
    | methodCall _ _ _ recorded =>
      exact operandTracked.recordTraitMethodCall recorded
    | builtinFunction _ _ _ recorded =>
      exact operandTracked.recordBuiltinFunctionCall recorded
    | selectedFunction _ _ selected recorded =>
      change RecursiveLedgerInvariant (inferred, final).2 pending
      rw [← recorded]
      exact (operandTracked.selectFunctionCandidateFrom selected).recordSelectedCall _ _ _ _
  | binary left operator right =>
    obtain ⟨_, _, _, _, first, second, dispatch⟩ := Detail.inferExprFuel_success_binary_facts
      form allocation accepted
    have operandTracked := expressionIH second (expressionIH first allocatedTracked)
    cases dispatch with
    | directFunction _ _ operation recorded
    | traitMethod _ operation recorded =>
      exact (operandTracked.inferBinaryOperator operation).recordExpressionWithExpected recorded
    | methodCall _ _ _ recorded =>
      exact operandTracked.recordTraitMethodCall recorded
    | selectedFunction _ _ selected fitted recorded =>
      change RecursiveLedgerInvariant (inferred, final).2 pending
      rw [← recorded]
      exact ((operandTracked.selectFunctionCandidateFrom selected).withExpected fitted)
        |>.recordSelectedCallResult _ _ _ _ _ _ _
  | conditional condition question thenBranch colon elseBranch =>
    obtain ⟨_, _, _, _, _, _, _, first, second, third, unified, recorded⟩ :=
      Detail.inferExprFuel_success_conditional_facts form allocation accepted
    exact ((expressionIH third (expressionIH second
      (expressionIH first allocatedTracked))).unify unified).recordExpressionWithExpected recorded
  | lambda keyword parameters returnType body =>
    obtain ⟨_, _, _, _, _, _, _, _, parametersAccepted, headerFacts, bodyAccepted,
      unified, restored, recorded⟩ := Detail.inferExprFuel_success_lambda_facts
        form allocation accepted
    subst_vars
    exact (((statementsIH bodyAccepted
      (lambdaPrefixLedger (allocatedTracked.bindLambdaParameters parametersAccepted) headerFacts)).unify unified).restoreLexicalScope _).recordExpressionWithExpected recorded
  | call callee arguments =>
    have dispatch := inferExprFuel_success_call_dispatch_facts form allocation accepted
    cases dispatch with
    | @constructor dataType constructor instantiation constructorState _ fresh application =>
      have constructorTracked := allocatedTracked.freshDataConstructorInstantiation dataType constructor
      rw [fresh] at constructorTracked
      exact constructorIH application constructorTracked
    | selected argumentsAccepted _ selected recorded =>
      change RecursiveLedgerInvariant (inferred, final).2 pending
      rw [← recorded]
      exact ((argumentsWithHintsLedger expressionsIH argumentsIH argumentsAccepted
        (fun _ _ hinted => Detail.callArgumentHints_frame hinted) allocatedTracked).selectFunctionCandidateFrom selected)
        |>.recordSelectedCall _ _ _ _
    | builtin argumentsAccepted recorded =>
      exact (argumentsWithHintsLedger expressionsIH argumentsIH argumentsAccepted
        (fun _ _ hinted => Detail.callArgumentHints_frame hinted) allocatedTracked).recordBuiltinFunctionCall recorded
    | traitMethod argumentsAccepted _ _ recorded =>
      exact (argumentsWithHintsLedger expressionsIH argumentsIH argumentsAccepted
        (fun _ _ hinted => Detail.callArgumentHints_frame hinted) allocatedTracked).recordTraitMethodCall recorded
    | arrayLength argumentsAccepted _ recorded =>
      exact (argumentsWithHintsLedger expressionsIH argumentsIH argumentsAccepted
        (fun _ _ hinted => Detail.callArgumentHints_frame hinted) allocatedTracked).recordExpressionWithExpected recorded
    | toArray argumentsAccepted _ recorded =>
      exact (argumentsWithHintsLedger expressionsIH argumentsIH argumentsAccepted
        (fun _ _ hinted => Detail.callArgumentHints_frame hinted) allocatedTracked).recordExpressionWithExpected recorded
    | memrefLoad argumentsAccepted _ recorded =>
      exact (argumentsWithHintsLedger expressionsIH argumentsIH argumentsAccepted
        (fun _ _ hinted => Detail.callArgumentHints_frame hinted) allocatedTracked).recordExpressionWithExpected recorded
    | memrefStore argumentsAccepted _ unification recorded =>
      exact ((argumentsWithHintsLedger expressionsIH argumentsIH argumentsAccepted
        (fun _ _ hinted => Detail.callArgumentHints_frame hinted) allocatedTracked).unify unification).recordExpressionWithExpected
        recorded
    | elementRef argumentsAccepted _ recorded =>
      exact (argumentsWithHintsLedger expressionsIH argumentsIH argumentsAccepted
        (fun _ _ hinted => Detail.callArgumentHints_frame hinted) allocatedTracked).recordExpressionWithExpected recorded
    | indirect argumentsAccepted calleeAccepted application recorded =>
      change RecursiveLedgerInvariant (inferred, final).2 pending
      rw [← recorded]
      exact ((expressionIH calleeAccepted
        (argumentsWithHintsLedger expressionsIH argumentsIH argumentsAccepted
        (fun _ _ hinted => Detail.callArgumentHints_frame hinted) allocatedTracked)).applyFunctionType application)
        |>.recordIndirectCall _ _ _
    | lengthMethod argumentsAccepted calleeAccepted _ recorded =>
      exact (expressionIH calleeAccepted
        (argumentsWithHintsLedger expressionsIH argumentsIH argumentsAccepted
        (fun _ _ hinted => Detail.callArgumentHints_frame hinted) allocatedTracked)).recordExpressionWithExpected recorded
  | proxy keyword sourceType =>
    obtain ⟨_, _, _, recorded⟩ := Detail.inferExprFuel_success_proxy_facts form allocation accepted
    exact allocatedTracked.recordExpressionWithExpected recorded
  | index base brackets key =>
    obtain ⟨baseResult, baseState, baseRun⟩ :=
      Detail.inferExprFuel_success_index_base form allocation accepted
    cases arrayEq : (baseState.resolve baseResult.type).viewElement?
    case some _ =>
      obtain ⟨_, _, second, recorded⟩ :=
        Detail.inferExprFuel_success_arrayIndex_facts form allocation baseRun arrayEq accepted
      exact (expressionIH second (expressionIH baseRun allocatedTracked)).recordExpressionWithExpected
        recorded
    obtain ⟨_, _, _, _, _, _, _, _, _, first, keyFresh, valueFresh,
      unified, second, recorded⟩ := Detail.inferExprFuel_success_index_facts form allocation
        (Detail.index_notArray_of_run baseRun arrayEq) accepted
    have keyTracked := (expressionIH first allocatedTracked).fresh
    rw [keyFresh] at keyTracked
    have valueTracked := keyTracked.fresh
    rw [valueFresh] at valueTracked
    exact (expressionIH second (valueTracked.unify unified)).recordExpressionWithExpected recorded
  | dotConstructor keyword name arguments =>
    cases booleanResult : Detail.leadingDotBoolean? allocated expected name.value arguments with
    | some value =>
      have recorded := Detail.inferExprFuel_success_leadingDotBoolean_record form allocation
        booleanResult accepted
      exact allocatedTracked.recordExpressionWithExpected recorded
    | none =>
      have accepted := Detail.inferExprFuel_success_dotConstructor_application form allocation
        booleanResult accepted
      simp only [bind, Except.bind] at accepted
      split at accepted
      · contradiction
      · exact constructorIH accepted allocatedTracked
  | field base dot name =>
    cases discovery : Detail.constructorCalleeCandidates context allocated expression with
    | error error =>
      simp [Detail.inferExprFuel, allocation, form, discovery, bind, Except.bind] at accepted
    | ok candidates =>
      cases candidates with
      | nil =>
        cases builtinResult : Detail.qualifiedValueReference? context allocated expression with
        | some found =>
            rcases found with ⟨reference, function | signature⟩
            · have recorded := Detail.inferExprFuel_success_fieldBuiltin_facts form allocation
                discovery builtinResult accepted
              exact allocatedTracked.recordExpressionWithExpected recorded
            · have recorded := Detail.inferExprFuel_success_fieldDeclaration_record form allocation
                discovery builtinResult accepted
              exact ((allocatedTracked.withInference).addRequirementsWithIds _)
                |>.recordExpressionWithExpected recorded
        | none =>
            obtain ⟨_, _, _, _, baseRun, _, recorded⟩ :=
              Detail.inferExprFuel_success_fieldRead_facts form allocation discovery builtinResult accepted
            exact (expressionIH baseRun allocatedTracked).recordExpressionWithExpected recorded
      | cons candidate rest =>
        unfold Detail.inferExprFuel at accepted
        simp only [allocation, form, discovery, bind, Except.bind] at accepted
        repeat' first | split at accepted
        all_goals try contradiction
        all_goals
          exact constructorIH accepted (allocatedTracked.freshDataConstructorInstantiation _ _)
  | newArray keyword sourceType length =>
    obtain ⟨_, _, _, _, _, _, child, recorded⟩ :=
      Detail.inferExprFuel_success_newArray_facts form allocation accepted
    exact (expressionIH child allocatedTracked).recordExpressionWithExpected recorded
  | array elements =>
    obtain ⟨_, _, _, _, _, children, elementFresh, unified, recorded⟩ :=
      Detail.inferExprFuel_success_arrayLiteral_facts form allocation accepted
    have freshTracked := (expressionsIH children allocatedTracked).fresh
    rw [elementFresh] at freshTracked
    exact (freshTracked.unify unified).recordExpressionWithExpected recorded
  | slice _ _ _ _ _ =>
    obtain ⟨_, _, _, _, children, _, unified, recorded⟩ :=
      Detail.inferExprFuel_success_slice_facts form allocation accepted
    exact ((expressionsIH children allocatedTracked).unify unified).recordExpressionWithExpected
      recorded
  | error =>
    simp [Detail.inferExprFuel, allocation, form] at accepted

end Solcore.SourceSemantics.SourceInferenceSoundness
end

section
-- leanmerge: from Solcore.SourceSemantics.SourceInferenceActualLedgerSoundness
/-! The operational ledger family is independent of declarative typing. -/
set_option autoImplicit false
set_option Elab.async false
namespace Solcore.SourceSemantics.SourceInferenceSoundness
open Frontend Frontend.SourceInference TypeSystem

structure ActualLedgerFamily (fuel : Nat) : Prop where
  expression : InferExprFuelLedgerPreservation fuel
  expressions : InferExprsFuelLedgerPreservation fuel
  place : InferPlaceFuelLedgerPreservation fuel
  assigned : InferAssignedValueFuelLedgerPreservation fuel
  statements : StatementFamilyLedgerPreservation fuel

theorem actualLedgerFamily_of_patternPreservation
    (patterns : ∀ fuel, ∀ {context : Frontend.SourceInference.Context}
      {pattern : Syntax.Pattern} {expected : Ty}
      {initial final : State} {inferred : TypedMatchPattern}
      {pending : List RequirementId},
      Detail.inferMatchPatternFuel fuel context pattern expected initial = .ok (inferred, final) →
      RecursiveLedgerInvariant initial pending → RecursiveLedgerInvariant final pending) :
    ∀ fuel, ActualLedgerFamily fuel := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel previous =>
      have expression : InferExprFuelLedgerPreservation fuel := by
        cases fuel with
        | zero =>
            intro context expression expected initial final inferred pending success _
            simp [Detail.inferExprFuel] at success
        | succ child =>
            have prior := previous child (Nat.lt_succ_self child)
            intro context expression expected initial final inferred pending accepted tracked
            exact inferExprFuelLedgerPreservation_step prior.expression prior.expressions prior.statements.statements
              accepted tracked
      have expressions : InferExprsFuelLedgerPreservation fuel :=
        inferExprsFuelLedgerPreservation_step
          (fun child bound => (previous child bound).expression)
          (fun child bound => (previous child bound).expressions)
      have place : InferPlaceFuelLedgerPreservation fuel :=
        inferPlaceFuel_ledgerPreservation fuel
          (fun child bound => (previous child bound).expression)
      have assigned : InferAssignedValueFuelLedgerPreservation fuel :=
        inferAssignedValueFuel_ledgerPreservation place expression
      have statements : StatementFamilyLedgerPreservation fuel :=
        statementFamilyLedgerPreservation_step
          (fun child bound => (previous child bound).expression)
          (fun child bound => (previous child bound).expressions)
          (fun child bound => (previous child bound).place)
          (fun child bound => (previous child bound).assigned)
          (fun child _ => patterns child)
          (fun child bound => (previous child bound).statements)
      exact ⟨expression, expressions, place, assigned, statements⟩

/-- The entire executable inference family preserves its actual ledger state.
The statement family includes local declarations, loop headers and match arms. -/
theorem actualLedgerFamily : ∀ fuel, ActualLedgerFamily fuel := by
  apply actualLedgerFamily_of_patternPreservation
  intro fuel context pattern expected initial final inferred pending accepted tracked
  exact inferMatchPatternFuel_ledgerPreservation accepted tracked

end Solcore.SourceSemantics.SourceInferenceSoundness
end
