import Solcore.Prove.Eval.Evaluator
import Solcore.SourceSemantics.Dynamic.Fault

/-!
# Soundness of the evaluator

A run of the evaluator that returns is a derivation of the judgment of the semantics, and a
run that stops with `Stop.fault` is a derivation of the fault judgment. There is no premise
about the program. Main declarations: `evalExpression_evaluates`, `evalStatement_executes`,
`evalStatements_execute`, `evalFunctionStatements_execute`, `evalLoop_executes`,
`invokeBody_invokes`, `applyFunction_applies`, and their fault counterparts
`evalExpression_faults`, `evalStatement_faults`, `evalStatements_fault`,
`evalFunctionStatements_fault`, `evalLoop_faults`, `invokeBody_faults`,
`applyFunction_faults`; `evaluate?` and `invoke?` run the evaluator and keep the derivation.

Each of the evaluator's eight functions has one statement, `EvalM.Sound` of its two
judgments, since a fault rule asks for the derivations of what ran before the fault. The
statements are proved together by `fixpoint_induct`, each step function from the statements of
the functions it calls. A closure's application, `closureStep`, is sound from the statement of
`evalFunctionStatements`.
-/

set_option autoImplicit false

namespace Solcore.Prove.Eval

open Solcore.Frontend
open Solcore.Frontend.SourceInference
open Solcore.SourceSemantics
open Solcore.SourceSemantics.Dynamic

/-! ## The statements -/

/-- What a run of an expression occurrence shows. -/
abbrev ExpressionSoundAt (frame : Frame) (id : ExpressionId) (action : EvalM Value) : Prop :=
  action.Sound
    (fun before value after =>
      ExpressionEvaluates frame.program frame.context frame.evidence frame.source
        frame.environment before id value after)
    (fun before reason after =>
      ExpressionFaults frame.program frame.context frame.evidence frame.source
        frame.environment before id reason after)

/-- What a run of an expression form shows, at every node whose form owns the requirements
the run was given. -/
abbrev FormSoundAt (frame : Frame) (owned : List RequirementId) (form : ExpressionForm)
    (action : EvalM Value) : Prop :=
  action.Sound
    (fun before value after =>
      ∀ requirements coercions, OrdinaryRequirementLayout requirements coercions owned →
        ExpressionFormEvaluates frame.program frame.context frame.evidence frame.source
          frame.environment before form requirements coercions value after)
    (fun before reason after =>
      ∀ requirements coercions, OrdinaryRequirementLayout requirements coercions owned →
        ExpressionFormFaults frame.program frame.context frame.evidence frame.source
          frame.environment before form requirements coercions reason after)

/-- What a run of a list of expression occurrences shows. -/
abbrev ExpressionsSoundAt (frame : Frame) (ids : List ExpressionId)
    (action : EvalM (List Value)) : Prop :=
  action.Sound
    (fun before values after =>
      ExpressionsEvaluate frame.program frame.context frame.evidence frame.source
        frame.environment before ids values after)
    (fun before reason after =>
      ExpressionsFault frame.program frame.context frame.evidence frame.source
        frame.environment before ids reason after)

/-- What a run of a statement occurrence shows. -/
abbrev StatementSoundAt (frame : Frame) (id : StatementId) (action : EvalM StatementResult) :
    Prop :=
  action.Sound
    (fun before result after =>
      StatementExecutes frame.program frame.context frame.evidence frame.source
        frame.environment before id result.1 result.2 after)
    (fun before reason after =>
      StatementFaults frame.program frame.context frame.evidence frame.source
        frame.environment before id reason after)

/-- What a run of a list of statements shows. -/
abbrev StatementsSoundAt (frame : Frame) (ids : List StatementId)
    (action : EvalM StatementResult) : Prop :=
  action.Sound
    (fun before result after =>
      StatementsExecute frame.program frame.context frame.evidence frame.source
        frame.environment before ids result.1 result.2 after)
    (fun before reason after =>
      ∃ finalContext,
        StatementsFault frame.program frame.context frame.evidence frame.source
          frame.environment before ids finalContext reason after)

/-- What a run of the statements of a function shows. -/
abbrev FunctionStatementsSoundAt (frame : Frame) (ids : List StatementId)
    (action : EvalM StatementResult) : Prop :=
  action.Sound
    (fun before result after =>
      FunctionStatementsExecute frame.program frame.context frame.evidence frame.source
        frame.environment before ids result.1 result.2 after)
    (fun before reason after =>
      ∃ finalContext,
        FunctionStatementsFault frame.program frame.context frame.evidence frame.source
          frame.environment before ids finalContext reason after)

/-- What a run of a body shows. -/
abbrev BodySoundAt (program : SourceSemantics.Program) (bodyInstance : BodyInstance)
    (evidence : EvidenceEnvironment) (arguments : List Value) (action : EvalM Value) : Prop :=
  action.Sound
    (fun before result after =>
      BodyInvokes program bodyInstance evidence before arguments result after)
    (fun before reason after =>
      BodyFaults program bodyInstance evidence before arguments reason after)

/-- What a run of an item of a loop's header shows. -/
abbrev ForItemSoundAt (frame : Frame) (item : ForItemForm) (action : EvalM ItemResult) :
    Prop :=
  action.Sound
    (fun before result after =>
      ForItemExecutes frame.program frame.context frame.evidence frame.source
        frame.environment before item result.1 result.2 after)
    (fun before reason after =>
      ForItemFaults frame.program frame.context frame.evidence frame.source
        frame.environment before item reason after)

/-- What a run of the items of a loop's header shows. -/
abbrev ForItemsSoundAt (frame : Frame) (items : List ForItemForm)
    (action : EvalM ItemResult) : Prop :=
  action.Sound
    (fun before result after =>
      ForItemsExecute frame.program frame.context frame.evidence frame.source
        frame.environment before items result.1 result.2 after)
    (fun before reason after =>
      ∃ finalContext,
        ForItemsFault frame.program frame.context frame.evidence frame.source
          frame.environment before items finalContext reason after)

/-- What a run of a loop after its header's initializer shows. -/
abbrev LoopSoundAt (frame : Frame) (condition : ExpressionId) (post : List ForItemForm)
    (body : List StatementId) (action : EvalM StatementResult) : Prop :=
  action.Sound
    (fun before result after =>
      result.1 = frame.context ∧
        ForLoopExecutes frame.program frame.context frame.evidence frame.source
          frame.environment before condition post body frame.context result.2 after)
    (fun before reason after =>
      ForLoopFaults frame.program frame.context frame.evidence frame.source
        frame.environment before condition post body reason after)

/-- What a run of a closure's application shows, at every caller and under the closure's own
dictionary. -/
abbrev ClosureSoundAt (program : SourceSemantics.Program) (function : Closure)
    (arguments : List Value) (action : EvalM Value) : Prop :=
  action.Sound
    (fun before result after => ∀ context callerEvidence,
      CallableApplies program context callerEvidence function.evidence before
        (.closure function) arguments result after)
    (fun before reason after => ∀ context callerEvidence,
      CallableFaults program context callerEvidence function.evidence before
        (.closure function) arguments reason after)

def LoopSound
    (eval : Frame → ExpressionId → List ForItemForm → List StatementId →
      EvalM StatementResult) : Prop :=
  ∀ frame condition post body, LoopSoundAt frame condition post body
    (eval frame condition post body)

def ExpressionSound (eval : Frame → ExpressionId → EvalM Value) : Prop :=
  ∀ frame id, ExpressionSoundAt frame id (eval frame id)

def FormSound (eval : Frame → List RequirementId → ExpressionForm → EvalM Value) : Prop :=
  ∀ frame owned form, FormSoundAt frame owned form (eval frame owned form)

def ExpressionsSound (eval : Frame → List ExpressionId → EvalM (List Value)) : Prop :=
  ∀ frame ids, ExpressionsSoundAt frame ids (eval frame ids)

def StatementSound (eval : Frame → StatementId → EvalM StatementResult) : Prop :=
  ∀ frame id, StatementSoundAt frame id (eval frame id)

def StatementsSound (eval : Frame → List StatementId → EvalM StatementResult) : Prop :=
  ∀ frame ids, StatementsSoundAt frame ids (eval frame ids)

def FunctionStatementsSound (eval : Frame → List StatementId → EvalM StatementResult) : Prop :=
  ∀ frame ids, FunctionStatementsSoundAt frame ids (eval frame ids)

def BodySound
    (invoke : SourceSemantics.Program → BodyInstance → EvidenceEnvironment → List Value →
      EvalM Value) : Prop :=
  ∀ program bodyInstance evidence arguments,
    BodySoundAt program bodyInstance evidence arguments
      (invoke program bodyInstance evidence arguments)

/-! ## Two rules of the semantics, as the steps use them -/

theorem appliedCallable_sound {value : Value} (applied : appliedCallable value = true) :
    CallableValue value := by
  cases value <;> first | trivial | cases applied

/-- A direct call whose node's form owns the function's requirements, with no coercion that
selects its result. -/
theorem directCallEvidence {context : SourceSemantics.Context}
    {evidence calleeEvidence : EvidenceEnvironment} {requirements owned : List RequirementId}
    {coercions : List CoercionStep} {predicates : List ProgramPredicate}
    (layout : OrdinaryRequirementLayout requirements coercions owned)
    (produces : RequirementsProduceEnvironment context evidence owned predicates
      calleeEvidence) :
    DirectCallProducesEvidence context evidence requirements coercions predicates
      calleeEvidence :=
  .intro (selected := []) (contextual := coercions) rfl layout produces

/-- The dictionary of a body that was invoked covers the body's context. -/
theorem bodyInvokes_covers {program : SourceSemantics.Program} {bodyInstance : BodyInstance}
    {evidence : EvidenceEnvironment} {before after : Heap} {arguments : List Value}
    {result : Value}
    (invokes : BodyInvokes program bodyInstance evidence before arguments result after) :
    evidence.Covers bodyInstance.context := by
  cases invokes with
  | returned covers => exact covers
  | unit covers => exact covers

/-! ## Closures -/

theorem closureStep_sound
    {evalFunctionStatements : Frame → List StatementId → EvalM StatementResult}
    (functionStatementsSound : FunctionStatementsSound evalFunctionStatements)
    (program : SourceSemantics.Program) (function : Closure) (arguments : List Value) :
    ClosureSoundAt program function arguments
      (closureStep evalFunctionStatements program function arguments) := by
  constructor
  · intro before value after returns context callerEvidence
    unfold closureStep at returns
    split at returns
    · simp only [EvalM.returns_bind, EvalM.returns_test, EvalM.returns_require] at returns
      obtain ⟨_, _, ⟨frameOK, rfl⟩, callContext, _, ⟨extends_, rfl⟩, entry, copied, copies,
        environment, bound, allocates, result, middle, statementsReturn, returns⟩ := returns
      have executes :=
        (functionStatementsSound
          ⟨program, callContext, function.evidence, function.source, environment⟩
          function.body).1 _ _ _ statementsReturn
      have frame := closureFrameOK_sound frameOK
      split at returns
      · next returned outcomeEq =>
          obtain ⟨rfl, rfl⟩ := EvalM.returns_pure.mp returns
          exact .closure rfl frame (extendBinders?_mono extends_) (copyEnvironment_sound copies)
            (allocateBinders_sound allocates) executes outcomeEq
      · next final outcomeEq =>
          simp only [EvalM.returns_bind, EvalM.returns_test, decide_eq_true_eq] at returns
          obtain ⟨_, _, ⟨unitResult, rfl⟩, returns⟩ := returns
          obtain ⟨rfl, rfl⟩ := EvalM.returns_pure.mp returns
          exact .closureUnit rfl frame unitResult (extendBinders?_mono extends_)
            (copyEnvironment_sound copies) (allocateBinders_sound allocates) executes
            ⟨final, outcomeEq⟩
      · exact (EvalM.returns_refuse returns).elim
    · exact (EvalM.returns_fault.mp returns).elim
  · intro before reason after faults context callerEvidence
    unfold closureStep at faults
    split at faults
    · simp only [EvalM.faults_bind, EvalM.faults_test, EvalM.faults_require,
        EvalM.returns_test, EvalM.returns_require, copyEnvironment_faults,
        allocateBinders_faults, false_or] at faults
      obtain ⟨_, _, ⟨frameOK, rfl⟩, callContext, _, ⟨extends_, rfl⟩, entry, copied, copies,
        environment, bound, allocates, faults⟩ := faults
      rcases faults with statementsFault | ⟨result, middle, _, faults⟩
      · obtain ⟨finalContext, fault⟩ :=
          (functionStatementsSound
            ⟨program, callContext, function.evidence, function.source, environment⟩
            function.body).2 _ _ _ statementsFault
        exact .closureBody rfl (closureFrameOK_sound frameOK) (extendBinders?_mono extends_)
          (copyEnvironment_sound copies) (allocateBinders_sound allocates) fault
      · split at faults
        · exact (EvalM.faults_pure.mp faults).elim
        · simp only [EvalM.faults_bind, EvalM.faults_test, EvalM.faults_pure, false_or,
            and_false, exists_false] at faults
        · exact (EvalM.faults_refuse.mp faults).elim
    · next mismatch =>
        obtain ⟨rfl, rfl⟩ := EvalM.faults_fault.mp faults
        exact .closureArity mismatch

/-! ## Expressions -/

theorem expressionStep_sound
    {evalForm : Frame → List RequirementId → ExpressionForm → EvalM Value}
    (formSound : FormSound evalForm) :
    ExpressionSound (fun frame id => expressionStep frame (evalForm frame) id) := by
  intro frame id
  constructor
  · intro before value after returns
    simp only [expressionStep, EvalM.returns_bind, EvalM.returns_require] at returns
    obtain ⟨node, _, ⟨found, rfl⟩, owned, _, ⟨layout, rfl⟩, raw, middle, formReturns,
      coercionReturns⟩ := returns
    exact .intro (lookupExpression?_sound found)
      ((formSound frame owned node.form).1 _ _ _ formReturns _ _
        (ownedRequirements?_sound layout))
      (evalCoercions_sound (frame := frame) coercionReturns)
  · intro before reason after faults
    simp only [expressionStep, EvalM.faults_bind, EvalM.faults_require, EvalM.returns_require,
      evalCoercions_faults, false_or, and_false, exists_false, or_false] at faults
    obtain ⟨node, _, ⟨found, rfl⟩, owned, _, ⟨layout, rfl⟩, formFaults⟩ := faults
    exact .form (lookupExpression?_sound found)
      ((formSound frame owned node.form).2 _ _ _ formFaults _ _
        (ownedRequirements?_sound layout))

theorem expressionsStep_sound {frame : Frame} {evalExpression : ExpressionId → EvalM Value}
    {evalExpressions : List ExpressionId → EvalM (List Value)}
    (expressionSound : ∀ id, ExpressionSoundAt frame id (evalExpression id))
    (expressionsSound : ∀ ids, ExpressionsSoundAt frame ids (evalExpressions ids))
    (ids : List ExpressionId) :
    ExpressionsSoundAt frame ids (expressionsStep evalExpression evalExpressions ids) := by
  constructor
  · intro before values after returns
    cases ids with
    | nil =>
        simp only [expressionsStep] at returns
        obtain ⟨rfl, rfl⟩ := EvalM.returns_pure.mp returns
        exact .nil
    | cons id rest =>
        simp only [expressionsStep, EvalM.returns_bind] at returns
        obtain ⟨value, middle, headReturns, tailValues, _, tailReturns, returns⟩ := returns
        obtain ⟨rfl, rfl⟩ := EvalM.returns_pure.mp returns
        exact .cons ((expressionSound id).1 _ _ _ headReturns)
          ((expressionsSound rest).1 _ _ _ tailReturns)
  · intro before reason after faults
    cases ids with
    | nil =>
        simp only [expressionsStep] at faults
        exact (EvalM.faults_pure.mp faults).elim
    | cons id rest =>
        simp only [expressionsStep, EvalM.faults_bind, EvalM.faults_pure, and_false,
          exists_false, or_false] at faults
        rcases faults with headFaults | ⟨value, middle, headReturns, tailFaults⟩
        · exact .head ((expressionSound id).2 _ _ _ headFaults)
        · exact .tail ((expressionSound id).1 _ _ _ headReturns)
            ((expressionsSound rest).2 _ _ _ tailFaults)

theorem applyStringPrim_returns {op values before value after}
    (returns : (applyStringPrim op values).Returns before value after) :
    Dynamic.StringPrim.Applies op values before value after := by
  rw [EvalM.returns_iff_outcome, applyStringPrim_outcome] at returns
  split at returns <;> cases returns
  assumption

theorem applyStringPrim_faults {op values before reason after}
    (faults : (applyStringPrim op values).Faults before reason after) :
    Dynamic.StringPrim.Halts op values before reason after := by
  rw [EvalM.faults_iff_outcome, applyStringPrim_outcome] at faults
  split at faults <;> cases faults
  assumption

theorem formStep_returns {frame : Frame} {evalExpression : ExpressionId → EvalM Value}
    {evalExpressions : List ExpressionId → EvalM (List Value)}
    {invoke : BodyInstance → EvidenceEnvironment → List Value → EvalM Value}
    (expressionSound : ∀ id, ExpressionSoundAt frame id (evalExpression id))
    (expressionsSound : ∀ ids, ExpressionsSoundAt frame ids (evalExpressions ids))
    (invokeSound : ∀ bodyInstance evidence arguments,
      BodySoundAt frame.program bodyInstance evidence arguments
        (invoke bodyInstance evidence arguments))
    {applyClosure : Closure → List Value → EvalM Value}
    (closureSound : ∀ function arguments,
      ClosureSoundAt frame.program function arguments (applyClosure function arguments))
    {owned : List RequirementId} {form : ExpressionForm} {before after : Heap} {value : Value}
    (returns : (formStep frame evalExpression evalExpressions invoke applyClosure owned
      form).Returns before value after)
    {requirements : List RequirementId} {coercions : List CoercionStep}
    (layout : OrdinaryRequirementLayout requirements coercions owned) :
    ExpressionFormEvaluates frame.program frame.context frame.evidence frame.source
      frame.environment before form requirements coercions value after := by
  cases form
  case literal literal =>
    simp only [formStep, EvalM.returns_bind, EvalM.returns_test,
      EvalM.returns_require] at returns
    obtain ⟨_, _, ⟨empty, rfl⟩, found, rfl⟩ := returns
    cases List.isEmpty_iff.mp empty
    exact .literal layout (literalValue?_sound found)
  case stringPrim op arguments =>
    simp only [formStep, EvalM.returns_bind, EvalM.returns_test] at returns
    obtain ⟨_, _, ⟨empty, rfl⟩, values, middle, children, applies⟩ := returns
    cases List.isEmpty_iff.mp empty
    exact .stringPrim layout ((expressionsSound arguments).1 _ _ _ children)
      (applyStringPrim_returns applies)
  case integerLiteral literal resolution =>
    simp only [formStep] at returns
    obtain ⟨rfl, rfl, constructs⟩ := evalIntegerLiteral_sound returns
    exact .integerLiteral layout constructs
  case fromIntegerLiteral literal resolution =>
    simp only [formStep] at returns
    split at returns
    · next constant constant_eq =>
      simp only [EvalM.returns_bind, EvalM.returns_test, EvalM.returns_pure,
        decide_eq_true_eq, Bool.not_eq_true'] at returns
      obtain ⟨_, _, ⟨rfl, rfl⟩, _, _, ⟨carrier, rfl⟩, _, _, ⟨typed, rfl⟩, rfl, rfl⟩ := returns
      exact .fromIntegerLiteralConstant layout (integerLiteralCarrier_sound carrier) constant_eq
        (constantHasType_sound _ _ typed)
    · next noConstant =>
      split at returns
      · obtain ⟨rfl, rfl, constructs⟩ := evalIntegerLiteral_sound returns
        exact .fromIntegerLiteralBuiltin layout constructs
      · simp only [EvalM.returns_bind, EvalM.returns_test, EvalM.returns_require,
          decide_eq_true_eq, Bool.not_eq_true'] at returns
        obtain ⟨_, _, ⟨rfl, rfl⟩, _, _, ⟨carrier, rfl⟩, integer, _, ⟨denotes, rfl⟩, selected, _,
          ⟨selects, rfl⟩, invokes⟩ := returns
        exact .fromIntegerLiteralMethod layout (literalInteger?_sound denotes)
          (integerLiteralCarrier_sound carrier) noConstant (selectFromInteger?_sound selects)
          ((invokeSound selected.1 selected.2 [.integer integer]).1 _ _ _ invokes)
  case fromInteger argument target =>
    simp only [formStep, EvalM.returns_bind, EvalM.returns_test, EvalM.returns_require,
      decide_eq_true_eq] at returns
    obtain ⟨requirement, _, ⟨_, rfl⟩, _, _, ⟨rfl, rfl⟩, returns⟩ := returns
    split at returns
    · simp only [EvalM.returns_bind, EvalM.returns_test, EvalM.returns_require] at returns
      obtain ⟨_, _, ⟨proves, rfl⟩, _, _, argumentReturns, _, _, ⟨found, rfl⟩, converted, rfl⟩ :=
        returns
      cases integerOf?_sound found
      exact .fromIntegerBuiltin layout ((expressionSound argument).1 _ _ _ argumentReturns)
        (requirementProves_sound proves) converted
    · next carrier =>
      simp only [EvalM.returns_bind, EvalM.returns_require] at returns
      obtain ⟨_, _, argumentReturns, integer, _, ⟨found, rfl⟩, selected, _, ⟨selects, rfl⟩,
        invokes⟩ := returns
      cases integerOf?_sound found
      exact .fromIntegerMethod layout ((expressionSound argument).1 _ _ _ argumentReturns)
        (integerLiteralCarrier_sound (by simpa using carrier)) (selectFromInteger?_sound selects)
        ((invokeSound selected.1 selected.2 [.integer integer]).1 _ _ _ invokes)
  case reference name resolution =>
    simp only [formStep] at returns
    exact evalReference_sound layout returns
  case group inner =>
    simp only [formStep, EvalM.returns_bind, EvalM.returns_test] at returns
    obtain ⟨_, _, ⟨empty, rfl⟩, returns⟩ := returns
    cases List.isEmpty_iff.mp empty
    exact .group layout ((expressionSound inner).1 _ _ _ returns)
  case tuple elements =>
    simp only [formStep, EvalM.returns_bind, EvalM.returns_test] at returns
    obtain ⟨_, _, ⟨empty, rfl⟩, values, _, elementsReturn, returns⟩ := returns
    cases List.isEmpty_iff.mp empty
    obtain ⟨rfl, rfl⟩ := EvalM.returns_pure.mp returns
    exact .tuple layout ((expressionsSound elements).1 _ _ _ elementsReturn)
      (packValues_packs values)
  case unary operator operand =>
    simp only [formStep, EvalM.returns_bind, EvalM.returns_test,
      EvalM.returns_require] at returns
    obtain ⟨_, _, ⟨empty, rfl⟩, input, middle, operandReturns, found, rfl⟩ := returns
    cases List.isEmpty_iff.mp empty
    exact .unary layout ((expressionSound operand).1 _ _ _ operandReturns)
      (.primitive (unaryValue?_sound found))
  case binary left operator right =>
    simp only [formStep, EvalM.returns_bind, EvalM.returns_test] at returns
    obtain ⟨_, _, ⟨empty, rfl⟩, leftValue, leftHeap, leftReturns, returns⟩ := returns
    cases List.isEmpty_iff.mp empty
    split at returns
    · next result circuit =>
        obtain ⟨rfl, rfl⟩ := EvalM.returns_pure.mp returns
        exact .binaryShortCircuit layout ((expressionSound left).1 _ _ _ leftReturns)
          (shortCircuit?_sound circuit) rfl
    · simp only [EvalM.returns_bind, EvalM.returns_test] at returns
      obtain ⟨_, _, ⟨evaluates, rfl⟩, rightValue, rightHeap, rightReturns, applies⟩ := returns
      obtain ⟨found, rfl⟩ := applyBinary_returns applies
      exact .binaryEvaluateRight layout ((expressionSound left).1 _ _ _ leftReturns)
        (evaluatesRight_sound evaluates) ((expressionSound right).1 _ _ _ rightReturns)
        (.primitive (binaryValue?_sound found))
  case conditional condition thenBranch elseBranch =>
    simp only [formStep, EvalM.returns_bind, EvalM.returns_test] at returns
    obtain ⟨_, _, ⟨empty, rfl⟩, chosen, middle, conditionReturns, returns⟩ := returns
    cases List.isEmpty_iff.mp empty
    split at returns
    · exact .conditionalTrue layout ((expressionSound condition).1 _ _ _ conditionReturns)
        ((expressionSound thenBranch).1 _ _ _ returns)
    · exact .conditionalFalse layout ((expressionSound condition).1 _ _ _ conditionReturns)
        ((expressionSound elseBranch).1 _ _ _ returns)
    · exact (EvalM.returns_refuse returns).elim
  case constructor instantiation arguments =>
    simp only [formStep, EvalM.returns_bind, EvalM.returns_test] at returns
    obtain ⟨_, _, ⟨empty, rfl⟩, _, _, ⟨valid, rfl⟩, values, _, argumentsReturn, returns⟩ :=
      returns
    cases List.isEmpty_iff.mp empty
    obtain ⟨rfl, rfl⟩ := EvalM.returns_pure.mp returns
    exact .constructor layout (constructorInstantiationValid_sound valid)
      ((expressionsSound arguments).1 _ _ _ argumentsReturn)
  case member base name index =>
    simp only [formStep, EvalM.returns_bind, EvalM.returns_test] at returns
    obtain ⟨_, _, ⟨empty, rfl⟩, baseValue, baseHeap, baseReturns, returns⟩ := returns
    cases List.isEmpty_iff.mp empty
    split at returns
    · obtain ⟨found, rfl⟩ := EvalM.returns_require.mp returns
      exact .member layout ((expressionSound base).1 _ _ _ baseReturns)
        (valueAt_of_getElem? found)
    · exact (EvalM.returns_refuse returns).elim
  case proxy inner =>
    simp only [formStep, EvalM.returns_bind, EvalM.returns_test] at returns
    obtain ⟨_, _, ⟨empty, rfl⟩, returns⟩ := returns
    cases List.isEmpty_iff.mp empty
    obtain ⟨rfl, rfl⟩ := EvalM.returns_pure.mp returns
    exact .proxy layout
  case lambda parameters returnType body =>
    simp only [formStep, EvalM.returns_bind, EvalM.returns_test] at returns
    obtain ⟨_, _, ⟨empty, rfl⟩, captured, middle, copies, returns⟩ := returns
    cases List.isEmpty_iff.mp empty
    obtain ⟨rfl, rfl⟩ := EvalM.returns_pure.mp returns
    exact .lambda layout (copyEnvironment_sound copies)
  case call callee arguments resolution =>
    cases resolution with
    | indirect metadata =>
        simp only [formStep, EvalM.returns_bind, EvalM.returns_test] at returns
        obtain ⟨_, _, ⟨empty, rfl⟩, _, _, ⟨noCoercions, rfl⟩, _, _, ⟨arity, rfl⟩, callable,
          calleeHeap, calleeReturns, _, _, ⟨covered, rfl⟩, values, argumentsHeap,
          argumentsReturn, _, _, ⟨applied, rfl⟩, applies⟩ := returns
        cases List.isEmpty_iff.mp empty
        have requirementsEq : requirements =
            coercionRequirementIds metadata.argumentCoercions ++
              coercionRequirementIds coercions := by
          rw [List.isEmpty_iff.mp noCoercions]
          exact layout
        simp only [decide_eq_true_eq] at arity applied
        have calleeEvaluates := (expressionSound callee).1 _ _ _ calleeReturns
        have argumentsEvaluate := (expressionsSound arguments).1 _ _ _ argumentsReturn
        split at applies
        · next function =>
            simp only [EvalM.returns_bind, EvalM.returns_require] at applies
            obtain ⟨bodyInstance, _, ⟨instantiates, rfl⟩, invokes⟩ := applies
            have bodyInvokes :=
              (invokeSound bodyInstance function.evidence values).1 _ _ _ invokes
            exact .indirectCall requirementsEq calleeEvaluates argumentsEvaluate
              (packValues_packs values)
              (by rw [List.isEmpty_iff.mp noCoercions]; exact .nil)
              (packValues_packs values) arity applied
              (.global (functionInstance?_sound instantiates) rfl
                (bodyInvokes_covers bodyInvokes) bodyInvokes)
        · next function =>
            obtain ⟨found, rfl⟩ := applyBuiltin_returns applies
            exact .indirectCall (invocationEvidence := []) requirementsEq calleeEvaluates
              argumentsEvaluate (packValues_packs values)
              (by rw [List.isEmpty_iff.mp noCoercions]; exact .nil)
              (packValues_packs values) arity applied (.builtin (builtinValue?_sound found))
        · next function =>
            exact .indirectCall (invocationEvidence := function.evidence) requirementsEq
              calleeEvaluates argumentsEvaluate (packValues_packs values)
              (by rw [List.isEmpty_iff.mp noCoercions]; exact .nil)
              (packValues_packs values) arity applied
              ((closureSound function values).1 _ _ _ applies _ _)
        · exact (EvalM.returns_refuse applies).elim
    | builtinFunction function =>
        simp only [formStep, EvalM.returns_bind, EvalM.returns_test] at returns
        obtain ⟨_, _, ⟨empty, rfl⟩, values, argumentsHeap, argumentsReturn, applies⟩ := returns
        cases List.isEmpty_iff.mp empty
        obtain ⟨found, rfl⟩ := applyBuiltin_returns applies
        exact .builtinCall layout ((expressionsSound arguments).1 _ _ _ argumentsReturn)
          (.builtin (builtinValue?_sound found))
    | declaration instantiation =>
        simp only [formStep, EvalM.returns_bind, EvalM.returns_test,
          EvalM.returns_require] at returns
        obtain ⟨calleeNode, _, ⟨calleeFound, rfl⟩, _, _, ⟨direct, rfl⟩, _, _, ⟨valid, rfl⟩,
          values, argumentsHeap, argumentsReturn, calleeEvidence, _, ⟨produces, rfl⟩,
          bodyInstance, _, ⟨instantiates, rfl⟩, invokes⟩ := returns
        obtain ⟨⟨name, calleeForm⟩, calleeRequirements, calleeCoercions⟩ :=
          directCallee_sound direct
        have bodyInvokes := (invokeSound bodyInstance calleeEvidence values).1 _ _ _ invokes
        exact .directCall (lookupExpression?_sound calleeFound) calleeForm calleeRequirements
          calleeCoercions (declarationInstantiationValid_sound valid)
          ((expressionsSound arguments).1 _ _ _ argumentsReturn)
          (directCallEvidence layout (produceEnvironment?_sound produces))
          (.global (functionInstance?_sound instantiates) rfl (bodyInvokes_covers bodyInvokes)
            bodyInvokes)
  case methodCall trait method typeArguments arguments =>
    simp only [formStep, EvalM.returns_bind, EvalM.returns_require] at returns
    obtain ⟨values, argumentsHeap, argumentsReturn, selected, _, ⟨selects, rfl⟩, invokes⟩ :=
      returns
    obtain ⟨traitName, methodSelected⟩ := selectMethod?_sound selects
    exact .methodCall layout ((expressionsSound arguments).1 _ _ _ argumentsReturn)
      methodSelected ((invokeSound selected.1 selected.2 values).1 _ _ _ invokes)
  all_goals
    simp only [formStep] at returns
    exact (EvalM.returns_refuse returns).elim

theorem formStep_faults {frame : Frame} {evalExpression : ExpressionId → EvalM Value}
    {evalExpressions : List ExpressionId → EvalM (List Value)}
    {invoke : BodyInstance → EvidenceEnvironment → List Value → EvalM Value}
    (expressionSound : ∀ id, ExpressionSoundAt frame id (evalExpression id))
    (expressionsSound : ∀ ids, ExpressionsSoundAt frame ids (evalExpressions ids))
    (invokeSound : ∀ bodyInstance evidence arguments,
      BodySoundAt frame.program bodyInstance evidence arguments
        (invoke bodyInstance evidence arguments))
    {applyClosure : Closure → List Value → EvalM Value}
    (closureSound : ∀ function arguments,
      ClosureSoundAt frame.program function arguments (applyClosure function arguments))
    {owned : List RequirementId} {form : ExpressionForm} {before after : Heap}
    {reason : SemanticFault}
    (faults : (formStep frame evalExpression evalExpressions invoke applyClosure owned
      form).Faults before reason after)
    {requirements : List RequirementId} {coercions : List CoercionStep}
    (layout : OrdinaryRequirementLayout requirements coercions owned) :
    ExpressionFormFaults frame.program frame.context frame.evidence frame.source
      frame.environment before form requirements coercions reason after := by
  cases form
  case literal literal =>
    simp only [formStep, EvalM.faults_bind, EvalM.faults_test, EvalM.faults_require,
      false_or, and_false, exists_false] at faults
  case stringPrim op arguments =>
    simp only [formStep, EvalM.faults_bind, EvalM.faults_test, EvalM.returns_test,
      false_or] at faults
    obtain ⟨_, _, ⟨empty, rfl⟩, faults⟩ := faults
    cases List.isEmpty_iff.mp empty
    rcases faults with children | ⟨values, middle, children, halts⟩
    · exact .stringPrimArguments layout ((expressionsSound arguments).2 _ _ _ children)
    · exact .stringPrimHalts layout ((expressionsSound arguments).1 _ _ _ children)
        (applyStringPrim_faults halts)
  case integerLiteral literal resolution =>
    simp only [formStep, evalIntegerLiteral_faults] at faults
  case fromIntegerLiteral literal resolution =>
    simp only [formStep] at faults
    split at faults
    · simp only [EvalM.faults_bind, EvalM.faults_test, EvalM.returns_test, EvalM.faults_pure,
        false_or, and_false, exists_false] at faults
    · next noConstant =>
      split at faults
      · exact (evalIntegerLiteral_faults.mp faults).elim
      · simp only [EvalM.faults_bind, EvalM.faults_test, EvalM.faults_require, EvalM.returns_test,
          EvalM.returns_require, decide_eq_true_eq, Bool.not_eq_true', false_or] at faults
        obtain ⟨_, _, ⟨rfl, rfl⟩, _, _, ⟨carrier, rfl⟩, integer, _, ⟨denotes, rfl⟩, selected, _,
          ⟨selects, rfl⟩, invokeFaults⟩ := faults
        exact .fromIntegerBody layout (literalInteger?_sound denotes)
          (integerLiteralCarrier_sound carrier) noConstant (selectFromInteger?_sound selects)
          ((invokeSound selected.1 selected.2 [.integer integer]).2 _ _ _ invokeFaults)
  case fromInteger argument target =>
    simp only [formStep, EvalM.faults_bind, EvalM.faults_test, EvalM.faults_require,
      EvalM.returns_test, EvalM.returns_require, decide_eq_true_eq, false_or] at faults
    obtain ⟨requirement, _, ⟨_, rfl⟩, _, _, ⟨rfl, rfl⟩, faults⟩ := faults
    split at faults
    · simp only [EvalM.faults_bind, EvalM.faults_test, EvalM.faults_require,
        EvalM.returns_test, EvalM.returns_require, false_or, and_false, exists_false,
        or_false] at faults
      obtain ⟨_, _, ⟨_, rfl⟩, argumentFaults⟩ := faults
      exact .fromIntegerArgument layout ((expressionSound argument).2 _ _ _ argumentFaults)
    · next carrier =>
      simp only [EvalM.faults_bind, EvalM.faults_require, EvalM.returns_require,
        false_or] at faults
      rcases faults with argumentFaults | ⟨_, _, argumentReturns, faults⟩
      · exact .fromIntegerArgument layout ((expressionSound argument).2 _ _ _ argumentFaults)
      · obtain ⟨integer, _, ⟨found, rfl⟩, selected, _, ⟨selects, rfl⟩, invokeFaults⟩ := faults
        cases integerOf?_sound found
        exact .fromIntegerMethodBody layout ((expressionSound argument).1 _ _ _ argumentReturns)
          (integerLiteralCarrier_sound (by simpa using carrier))
          (selectFromInteger?_sound selects)
          ((invokeSound selected.1 selected.2 [.integer integer]).2 _ _ _ invokeFaults)
  case reference name resolution =>
    simp only [formStep, evalReference_faults] at faults
  case group inner =>
    simp only [formStep, EvalM.faults_bind, EvalM.faults_test, EvalM.returns_test,
      false_or] at faults
    obtain ⟨_, _, ⟨empty, rfl⟩, faults⟩ := faults
    cases List.isEmpty_iff.mp empty
    exact .group layout ((expressionSound inner).2 _ _ _ faults)
  case tuple elements =>
    simp only [formStep, EvalM.faults_bind, EvalM.faults_test, EvalM.returns_test,
      EvalM.faults_pure, false_or, and_false, exists_false, or_false] at faults
    obtain ⟨_, _, ⟨empty, rfl⟩, faults⟩ := faults
    cases List.isEmpty_iff.mp empty
    exact .tuple layout ((expressionsSound elements).2 _ _ _ faults)
  case unary operator operand =>
    simp only [formStep, EvalM.faults_bind, EvalM.faults_test, EvalM.returns_test,
      EvalM.faults_require, false_or, and_false, exists_false, or_false] at faults
    obtain ⟨_, _, ⟨empty, rfl⟩, faults⟩ := faults
    exact .unaryOperand layout ((expressionSound operand).2 _ _ _ faults)
  case binary left operator right =>
    simp only [formStep, EvalM.faults_bind, EvalM.faults_test, EvalM.returns_test,
      false_or] at faults
    obtain ⟨_, _, ⟨empty, rfl⟩, faults⟩ := faults
    cases List.isEmpty_iff.mp empty
    rcases faults with leftFaults | ⟨leftValue, leftHeap, leftReturns, faults⟩
    · exact .binaryLeft layout ((expressionSound left).2 _ _ _ leftFaults)
    · split at faults
      · exact (EvalM.faults_pure.mp faults).elim
      · simp only [EvalM.faults_bind, EvalM.faults_test, EvalM.returns_test,
          false_or] at faults
        obtain ⟨_, _, ⟨evaluates, rfl⟩, faults⟩ := faults
        rcases faults with rightFaults | ⟨rightValue, rightHeap, rightReturns, applies⟩
        · exact .binaryRight layout ((expressionSound left).1 _ _ _ leftReturns)
            (evaluatesRight_sound evaluates) ((expressionSound right).2 _ _ _ rightFaults)
        · obtain ⟨code, panics, rfl, rfl⟩ := applyBinary_faults applies
          exact .binaryApply layout ((expressionSound left).1 _ _ _ leftReturns)
            (evaluatesRight_sound evaluates) ((expressionSound right).1 _ _ _ rightReturns)
            (.panic (binaryPanic?_sound panics))
  case conditional condition thenBranch elseBranch =>
    simp only [formStep, EvalM.faults_bind, EvalM.faults_test, EvalM.returns_test,
      false_or] at faults
    obtain ⟨_, _, ⟨empty, rfl⟩, faults⟩ := faults
    cases List.isEmpty_iff.mp empty
    rcases faults with conditionFaults | ⟨chosen, middle, conditionReturns, faults⟩
    · exact .conditionalCondition layout ((expressionSound condition).2 _ _ _ conditionFaults)
    · split at faults
      · exact .conditionalTrueBranch layout
          ((expressionSound condition).1 _ _ _ conditionReturns)
          ((expressionSound thenBranch).2 _ _ _ faults)
      · exact .conditionalFalseBranch layout
          ((expressionSound condition).1 _ _ _ conditionReturns)
          ((expressionSound elseBranch).2 _ _ _ faults)
      · exact (EvalM.faults_refuse.mp faults).elim
  case constructor instantiation arguments =>
    simp only [formStep, EvalM.faults_bind, EvalM.faults_test, EvalM.returns_test,
      EvalM.faults_pure, false_or, and_false, exists_false, or_false] at faults
    obtain ⟨_, _, ⟨empty, rfl⟩, _, _, ⟨valid, rfl⟩, faults⟩ := faults
    cases List.isEmpty_iff.mp empty
    exact .constructorArgument layout ((expressionsSound arguments).2 _ _ _ faults)
  case member base name index =>
    simp only [formStep, EvalM.faults_bind, EvalM.faults_test, EvalM.returns_test,
      false_or] at faults
    obtain ⟨_, _, ⟨empty, rfl⟩, faults⟩ := faults
    cases List.isEmpty_iff.mp empty
    rcases faults with baseFaults | ⟨baseValue, baseHeap, baseReturns, faults⟩
    · exact .memberBase layout ((expressionSound base).2 _ _ _ baseFaults)
    · split at faults
      · exact (EvalM.faults_require.mp faults).elim
      · exact (EvalM.faults_refuse.mp faults).elim
  case proxy inner =>
    simp only [formStep, EvalM.faults_bind, EvalM.faults_test, EvalM.faults_pure, false_or,
      and_false, exists_false] at faults
  case lambda parameters returnType body =>
    simp only [formStep, EvalM.faults_bind, EvalM.faults_test, EvalM.returns_test,
      copyEnvironment_faults, EvalM.faults_pure, and_false, exists_false, or_false] at faults
  case call callee arguments resolution =>
    cases resolution with
    | indirect metadata =>
        simp only [formStep, EvalM.faults_bind, EvalM.faults_test, EvalM.returns_test,
          false_or] at faults
        obtain ⟨_, _, ⟨empty, rfl⟩, _, _, ⟨noCoercions, rfl⟩, _, _, ⟨arity, rfl⟩, faults⟩ :=
          faults
        simp only [decide_eq_true_eq] at arity
        rcases faults with calleeFault | ⟨callable, calleeHeap, calleeReturns, _, _,
          ⟨covered, rfl⟩, faults⟩
        · exact .indirectCallee ((expressionSound callee).2 _ _ _ calleeFault)
        · have calleeEvaluates := (expressionSound callee).1 _ _ _ calleeReturns
          rcases faults with argumentsFault | ⟨values, argumentsHeap, argumentsReturn, _, _,
            ⟨applied, rfl⟩, applyFaults⟩
          · exact .indirectArguments calleeEvaluates (appliedCallable_sound covered)
              ((expressionsSound arguments).2 _ _ _ argumentsFault)
          · simp only [decide_eq_true_eq] at applied
            have argumentsEvaluate := (expressionsSound arguments).1 _ _ _ argumentsReturn
            split at applyFaults
            · next function =>
                simp only [EvalM.faults_bind, EvalM.faults_require, EvalM.returns_require,
                  false_or] at applyFaults
                obtain ⟨bodyInstance, _, ⟨instantiates, rfl⟩, invokeFaults⟩ := applyFaults
                exact .indirectApply calleeEvaluates argumentsEvaluate (packValues_packs values)
                  (by rw [List.isEmpty_iff.mp noCoercions]; exact .nil)
                  (packValues_packs values) arity applied
                  (.globalBody (functionInstance?_sound instantiates) rfl
                    ((invokeSound bodyInstance function.evidence values).2 _ _ _ invokeFaults))
            · next function =>
                obtain ⟨found, rfl⟩ := applyBuiltin_faults applyFaults
                exact .indirectApply (invocationEvidence := []) calleeEvaluates
                  argumentsEvaluate (packValues_packs values)
                  (by rw [List.isEmpty_iff.mp noCoercions]; exact .nil)
                  (packValues_packs values) arity applied
                  (.builtinFaults (builtinFault?_sound found))
            · next function =>
                exact .indirectApply (invocationEvidence := function.evidence) calleeEvaluates
                  argumentsEvaluate (packValues_packs values)
                  (by rw [List.isEmpty_iff.mp noCoercions]; exact .nil)
                  (packValues_packs values) arity applied
                  ((closureSound function values).2 _ _ _ applyFaults _ _)
            · exact (EvalM.faults_refuse.mp applyFaults).elim
    | builtinFunction function =>
        simp only [formStep, EvalM.faults_bind, EvalM.faults_test, EvalM.returns_test,
          false_or] at faults
        obtain ⟨_, _, ⟨empty, rfl⟩, faults⟩ := faults
        cases List.isEmpty_iff.mp empty
        rcases faults with argumentsFault | ⟨values, argumentsHeap, argumentsReturn, applies⟩
        · exact .builtinArguments layout ((expressionsSound arguments).2 _ _ _ argumentsFault)
        · obtain ⟨found, rfl⟩ := applyBuiltin_faults applies
          exact .builtinApply layout ((expressionsSound arguments).1 _ _ _ argumentsReturn)
            (.builtinFaults (builtinFault?_sound found))
    | declaration instantiation =>
        simp only [formStep, EvalM.faults_bind, EvalM.faults_test, EvalM.faults_require,
          EvalM.returns_test, EvalM.returns_require, false_or] at faults
        obtain ⟨calleeNode, _, ⟨calleeFound, rfl⟩, _, _, ⟨direct, rfl⟩, _, _, ⟨valid, rfl⟩,
          faults⟩ := faults
        obtain ⟨⟨name, calleeForm⟩, _, _⟩ := directCallee_sound direct
        rcases faults with argumentsFault | ⟨values, argumentsHeap, argumentsReturn,
          calleeEvidence, _, ⟨produces, rfl⟩, bodyInstance, _, ⟨instantiates, rfl⟩,
          invokeFaults⟩
        · exact .directArguments (lookupExpression?_sound calleeFound) calleeForm
            ((expressionsSound arguments).2 _ _ _ argumentsFault)
        · exact .directApply ((expressionsSound arguments).1 _ _ _ argumentsReturn)
            (directCallEvidence layout (produceEnvironment?_sound produces))
            (.globalBody (functionInstance?_sound instantiates) rfl
              ((invokeSound bodyInstance calleeEvidence values).2 _ _ _ invokeFaults))
  case methodCall trait method typeArguments arguments =>
    simp only [formStep, EvalM.faults_bind, EvalM.faults_require, EvalM.returns_require,
      false_or] at faults
    rcases faults with argumentsFault | ⟨values, argumentsHeap, argumentsReturn, selected, _,
      ⟨selects, rfl⟩, invokeFaults⟩
    · exact .methodCallArguments layout ((expressionsSound arguments).2 _ _ _ argumentsFault)
    · obtain ⟨traitName, methodSelected⟩ := selectMethod?_sound selects
      exact .methodCallBody layout ((expressionsSound arguments).1 _ _ _ argumentsReturn)
        methodSelected ((invokeSound selected.1 selected.2 values).2 _ _ _ invokeFaults)
  all_goals
    simp only [formStep, EvalM.faults_refuse] at faults

theorem formStep_sound
    {evalExpression : Frame → ExpressionId → EvalM Value}
    {evalExpressions : Frame → List ExpressionId → EvalM (List Value)}
    {invoke : SourceSemantics.Program → BodyInstance → EvidenceEnvironment → List Value →
      EvalM Value}
    {evalFunctionStatements : Frame → List StatementId → EvalM StatementResult}
    (expressionSound : ExpressionSound evalExpression)
    (expressionsSound : ExpressionsSound evalExpressions) (invokeSound : BodySound invoke)
    (functionStatementsSound : FunctionStatementsSound evalFunctionStatements) :
    FormSound (fun frame owned form =>
      formStep frame (evalExpression frame) (evalExpressions frame) (invoke frame.program)
        (closureStep evalFunctionStatements frame.program) owned form) :=
  fun frame _ _ =>
    ⟨fun _ _ _ returns _ _ layout =>
        formStep_returns (expressionSound frame) (expressionsSound frame)
          (invokeSound frame.program) (closureStep_sound functionStatementsSound frame.program)
          returns layout,
      fun _ _ _ faults _ _ layout =>
        formStep_faults (expressionSound frame) (expressionsSound frame)
          (invokeSound frame.program) (closureStep_sound functionStatementsSound frame.program)
          faults layout⟩

/-! ## Loops -/

theorem forItemStep_sound {frame : Frame} {evalExpression : ExpressionId → EvalM Value}
    (expressionSound : ∀ id, ExpressionSoundAt frame id (evalExpression id))
    (item : ForItemForm) :
    ForItemSoundAt frame item (forItemStep frame evalExpression item) := by
  constructor
  · intro before result after returns
    cases item
    case letDecl binder initializer =>
      cases initializer with
      | none =>
          simp only [forItemStep, EvalM.returns_bind, EvalM.returns_require] at returns
          obtain ⟨extended, _, ⟨extends_, rfl⟩, location, _, allocates, returns⟩ := returns
          obtain ⟨rfl, rfl⟩ := EvalM.returns_pure.mp returns
          exact .letUninitialized (extendBinder?_sound extends_).1
            (extendBinder?_sound extends_).2 (allocate_sound allocates)
      | some initializer =>
          simp only [forItemStep, EvalM.returns_bind, EvalM.returns_require] at returns
          obtain ⟨extended, _, ⟨extends_, rfl⟩, value, middle, initializerReturns, location,
            _, allocates, returns⟩ := returns
          obtain ⟨rfl, rfl⟩ := EvalM.returns_pure.mp returns
          exact .letInitialized ((expressionSound initializer).1 _ _ _ initializerReturns)
            (extendBinder?_sound extends_).1 (extendBinder?_sound extends_).2
            (allocate_sound allocates)
    case expression expression =>
      simp only [forItemStep, EvalM.returns_bind] at returns
      obtain ⟨value, _, expressionReturns, returns⟩ := returns
      obtain ⟨rfl, rfl⟩ := EvalM.returns_pure.mp returns
      exact .expression ((expressionSound expression).1 _ _ _ expressionReturns)
    case assignValue assignment operator rhs =>
      simp only [forItemStep, EvalM.returns_bind, EvalM.returns_test,
        decide_eq_true_eq] at returns
      obtain ⟨_, _, ⟨rfl, rfl⟩, target, targetHeap, resolves, value, rhsHeap, rhsReturns, _,
        written, writes, returns⟩ := returns
      obtain ⟨rfl, rfl⟩ := EvalM.returns_pure.mp returns
      obtain ⟨rfl, initial, resolved⟩ := resolveLocal_sound resolves
      exact .assignValue
        (.intro resolved ((expressionSound rhs).1 _ _ _ rhsReturns)
          (writeLocal_sound writes
            (fun _ => CompoundAssignmentApplies.primitive
              (CompoundAssignmentApplies.plain_of_profile (.inl rfl))
              (AssignmentValueApplies.equal _ _))
            _ _))
    case assignBitNot assignment =>
      simp only [forItemStep] at returns
      exact (EvalM.returns_refuse returns).elim
  · intro before reason after faults
    cases item
    case letDecl binder initializer =>
      cases initializer with
      | none =>
          simp only [forItemStep, EvalM.faults_bind, EvalM.faults_require,
            allocate_faults, EvalM.faults_pure, false_or, and_false, exists_false] at faults
      | some initializer =>
          simp only [forItemStep, EvalM.faults_bind, EvalM.faults_require,
            EvalM.returns_require, allocate_faults, EvalM.faults_pure, false_or, and_false,
            exists_false, or_false] at faults
          obtain ⟨extended, _, ⟨extends_, rfl⟩, faults⟩ := faults
          exact .letInitializer (extendBinder?_sound extends_).1
            ((expressionSound initializer).2 _ _ _ faults)
    case expression expression =>
      simp only [forItemStep, EvalM.faults_bind, EvalM.faults_pure, and_false,
        exists_false, or_false] at faults
      exact .expression ((expressionSound expression).2 _ _ _ faults)
    case assignValue assignment operator rhs =>
      simp only [forItemStep, EvalM.faults_bind, EvalM.faults_test, EvalM.returns_test,
        resolveLocal_faults, writeLocal_faults, EvalM.faults_pure, false_or, and_false,
        exists_false, or_false] at faults
      obtain ⟨_, _, ⟨_, rfl⟩, target, targetHeap, resolves, faults⟩ := faults
      obtain ⟨rfl, initial, resolved⟩ := resolveLocal_sound resolves
      exact .assignValue (.rhs resolved ((expressionSound rhs).2 _ _ _ faults))
    case assignBitNot assignment =>
      simp only [forItemStep, EvalM.faults_refuse] at faults

theorem forItemsStep_sound {evalExpression : Frame → ExpressionId → EvalM Value}
    (expressionSound : ExpressionSound evalExpression) (items : List ForItemForm) :
    ∀ frame : Frame, ForItemsSoundAt frame items (forItemsStep evalExpression frame items) := by
  induction items with
  | nil =>
      intro frame
      constructor
      · intro before result after returns
        simp only [forItemsStep] at returns
        obtain ⟨rfl, rfl⟩ := EvalM.returns_pure.mp returns
        exact .nil
      · intro before reason after faults
        simp only [forItemsStep] at faults
        exact (EvalM.faults_pure.mp faults).elim
  | cons item items ih =>
      intro frame
      constructor
      · intro before result after returns
        simp only [forItemsStep, EvalM.returns_bind] at returns
        obtain ⟨headResult, middle, headReturns, returns⟩ := returns
        exact .cons ((forItemStep_sound (expressionSound frame) item).1 _ _ _ headReturns)
          ((ih ⟨frame.program, headResult.1, frame.evidence, frame.source, headResult.2⟩).1
            _ _ _ returns)
      · intro before reason after faults
        simp only [forItemsStep, EvalM.faults_bind] at faults
        rcases faults with headFaults | ⟨headResult, middle, headReturns, faults⟩
        · exact ⟨_, .head ((forItemStep_sound (expressionSound frame) item).2 _ _ _ headFaults)⟩
        · obtain ⟨finalContext, tailFault⟩ :=
            (ih ⟨frame.program, headResult.1, frame.evidence, frame.source, headResult.2⟩).2
              _ _ _ faults
          exact ⟨finalContext,
            .tail ((forItemStep_sound (expressionSound frame) item).1 _ _ _ headReturns)
              tailFault⟩

theorem loopStep_sound {frame : Frame} {evalExpression : ExpressionId → EvalM Value}
    {evalStatements : List StatementId → EvalM StatementResult}
    {evalItems : List ForItemForm → EvalM ItemResult} {again : EvalM StatementResult}
    {condition : ExpressionId} {post : List ForItemForm} {body : List StatementId}
    (expressionSound : ∀ id, ExpressionSoundAt frame id (evalExpression id))
    (statementsSound : ∀ ids, StatementsSoundAt frame ids (evalStatements ids))
    (itemsSound : ∀ items, ForItemsSoundAt frame items (evalItems items))
    (againSound : LoopSoundAt frame condition post body again) :
    LoopSoundAt frame condition post body
      (loopStep frame evalExpression evalStatements evalItems again condition post body) := by
  constructor
  · intro before result after returns
    simp only [loopStep, EvalM.returns_bind] at returns
    obtain ⟨chosen, conditionHeap, conditionReturns, returns⟩ := returns
    have conditionEvaluates := (expressionSound condition).1 _ _ _ conditionReturns
    split at returns
    · obtain ⟨rfl, rfl⟩ := EvalM.returns_pure.mp returns
      exact ⟨rfl, .done conditionEvaluates⟩
    · simp only [EvalM.returns_bind] at returns
      obtain ⟨bodyResult, bodyHeap, bodyReturns, returns⟩ := returns
      have bodyExecutes := (statementsSound body).1 _ _ _ bodyReturns
      split at returns
      · next bodyEnvironment outcomeEq =>
          simp only [EvalM.returns_bind] at returns
          obtain ⟨postResult, postHeap, postReturns, returns⟩ := returns
          simp only [outcomeEq] at bodyExecutes
          obtain ⟨same, next⟩ := againSound.1 _ _ _ returns
          exact ⟨same, .nextFallthrough conditionEvaluates bodyExecutes
            ((itemsSound post).1 _ _ _ postReturns) next⟩
      · next bodyEnvironment outcomeEq =>
          simp only [EvalM.returns_bind] at returns
          obtain ⟨postResult, postHeap, postReturns, returns⟩ := returns
          simp only [outcomeEq] at bodyExecutes
          obtain ⟨same, next⟩ := againSound.1 _ _ _ returns
          exact ⟨same, .nextContinue conditionEvaluates bodyExecutes
            ((itemsSound post).1 _ _ _ postReturns) next⟩
      · next bodyEnvironment outcomeEq =>
          obtain ⟨rfl, rfl⟩ := EvalM.returns_pure.mp returns
          simp only [outcomeEq] at bodyExecutes
          exact ⟨rfl, .breaks conditionEvaluates bodyExecutes⟩
      · next value outcomeEq =>
          obtain ⟨rfl, rfl⟩ := EvalM.returns_pure.mp returns
          simp only [outcomeEq] at bodyExecutes
          exact ⟨rfl, .returns conditionEvaluates bodyExecutes⟩
      · exact (EvalM.returns_refuse returns).elim
    · exact (EvalM.returns_refuse returns).elim
  · intro before reason after faults
    simp only [loopStep, EvalM.faults_bind] at faults
    rcases faults with conditionFaults | ⟨chosen, conditionHeap, conditionReturns, faults⟩
    · exact .condition ((expressionSound condition).2 _ _ _ conditionFaults)
    · have conditionEvaluates := (expressionSound condition).1 _ _ _ conditionReturns
      split at faults
      · exact (EvalM.faults_pure.mp faults).elim
      · simp only [EvalM.faults_bind] at faults
        rcases faults with bodyFaults | ⟨bodyResult, bodyHeap, bodyReturns, faults⟩
        · obtain ⟨finalContext, bodyFault⟩ := (statementsSound body).2 _ _ _ bodyFaults
          exact .body conditionEvaluates bodyFault
        · have bodyExecutes := (statementsSound body).1 _ _ _ bodyReturns
          split at faults
          · next bodyEnvironment outcomeEq =>
              simp only [EvalM.faults_bind] at faults
              simp only [outcomeEq] at bodyExecutes
              rcases faults with postFaults | ⟨postResult, postHeap, postReturns, faults⟩
              · obtain ⟨finalContext, postFault⟩ := (itemsSound post).2 _ _ _ postFaults
                exact .postFallthrough conditionEvaluates bodyExecutes postFault
              · exact .nextFallthrough conditionEvaluates bodyExecutes
                  ((itemsSound post).1 _ _ _ postReturns) (againSound.2 _ _ _ faults)
          · next bodyEnvironment outcomeEq =>
              simp only [EvalM.faults_bind] at faults
              simp only [outcomeEq] at bodyExecutes
              rcases faults with postFaults | ⟨postResult, postHeap, postReturns, faults⟩
              · obtain ⟨finalContext, postFault⟩ := (itemsSound post).2 _ _ _ postFaults
                exact .postContinue conditionEvaluates bodyExecutes postFault
              · exact .nextContinue conditionEvaluates bodyExecutes
                  ((itemsSound post).1 _ _ _ postReturns) (againSound.2 _ _ _ faults)
          · exact (EvalM.faults_pure.mp faults).elim
          · exact (EvalM.faults_pure.mp faults).elim
          · exact (EvalM.faults_refuse.mp faults).elim
      · exact (EvalM.faults_refuse.mp faults).elim

/-! ## A `while` loop is a `for` loop without post items -/

theorem whileExecutes_of_forLoop {program : SourceSemantics.Program}
    {context finalContext : SourceSemantics.Context} {evidence : EvidenceEnvironment}
    {source : TypedSource} {environment : Environment} {condition : ExpressionId}
    {post : List ForItemForm} {body : List StatementId} {outcome : ControlOutcome}
    {before after : Heap}
    (trace : ForLoopExecutes program context evidence source environment before condition
      post body finalContext outcome after) (noPost : post = []) :
    WhileExecutes program context evidence source environment before condition body
      finalContext outcome after :=
  match trace with
  | .done conditionEvaluates => .done conditionEvaluates
  | .nextFallthrough conditionEvaluates bodyExecutes postExecutes next =>
      have rest := whileExecutes_of_forLoop next noPost
      by
        subst noPost
        cases postExecutes
        exact .nextFallthrough conditionEvaluates bodyExecutes rest
  | .nextContinue conditionEvaluates bodyExecutes postExecutes next =>
      have rest := whileExecutes_of_forLoop next noPost
      by
        subst noPost
        cases postExecutes
        exact .nextContinue conditionEvaluates bodyExecutes rest
  | .breaks conditionEvaluates bodyExecutes => .breaks conditionEvaluates bodyExecutes
  | .returns conditionEvaluates bodyExecutes => .returns conditionEvaluates bodyExecutes

theorem whileFaults_of_forLoop {program : SourceSemantics.Program}
    {context : SourceSemantics.Context} {evidence : EvidenceEnvironment}
    {source : TypedSource} {environment : Environment} {condition : ExpressionId}
    {post : List ForItemForm} {body : List StatementId} {reason : SemanticFault}
    {before after : Heap}
    (trace : ForLoopFaults program context evidence source environment before condition post
      body reason after) (noPost : post = []) :
    WhileFaults program context evidence source environment before condition body reason
      after :=
  match trace with
  | .condition fault => .condition fault
  | .conditionType evaluate notBoolean actualType =>
      .conditionType evaluate notBoolean actualType
  | .body conditionEvaluates fault => .body conditionEvaluates fault
  | .postFallthrough _ _ fault => by
      subst noPost
      cases fault
  | .postContinue _ _ fault => by
      subst noPost
      cases fault
  | .nextFallthrough conditionEvaluates bodyExecutes postExecutes next =>
      have rest := whileFaults_of_forLoop next noPost
      by
        subst noPost
        cases postExecutes
        exact .nextFallthrough conditionEvaluates bodyExecutes rest
  | .nextContinue conditionEvaluates bodyExecutes postExecutes next =>
      have rest := whileFaults_of_forLoop next noPost
      by
        subst noPost
        cases postExecutes
        exact .nextContinue conditionEvaluates bodyExecutes rest

theorem loopStep_sound_all {evalExpression : Frame → ExpressionId → EvalM Value}
    {evalStatements : Frame → List StatementId → EvalM StatementResult}
    {evalLoop : Frame → ExpressionId → List ForItemForm → List StatementId →
      EvalM StatementResult}
    (expressionSound : ExpressionSound evalExpression)
    (statementsSound : StatementsSound evalStatements) (loopSound : LoopSound evalLoop) :
    LoopSound (fun frame condition post body =>
      loopStep frame (evalExpression frame) (evalStatements frame)
        (forItemsStep evalExpression frame) (evalLoop frame condition post body) condition
        post body) :=
  fun frame condition post body =>
    loopStep_sound (expressionSound frame) (statementsSound frame)
      (fun items => forItemsStep_sound expressionSound items frame)
      (loopSound frame condition post body)

/-! ## Statements -/

theorem statementFormStep_returns {frame : Frame}
    {evalExpression : ExpressionId → EvalM Value}
    {evalStatements : Frame → List StatementId → EvalM StatementResult}
    {evalItems : List ForItemForm → EvalM ItemResult}
    {evalLoop : Frame → ExpressionId → List ForItemForm → List StatementId →
      EvalM StatementResult}
    (expressionSound : ∀ id, ExpressionSoundAt frame id (evalExpression id))
    (statementsSound : StatementsSound evalStatements)
    (itemsSound : ∀ items, ForItemsSoundAt frame items (evalItems items))
    (loopSound : LoopSound evalLoop)
    {id : StatementId} {node : StatementNode} (contains : ContainsStatement frame.source id node)
    {form : StatementForm} (formEq : node.form = form) {before after : Heap}
    {result : StatementResult}
    (returns : (statementFormStep frame evalExpression evalStatements evalItems evalLoop
      form).Returns before result after) :
    StatementExecutes frame.program frame.context frame.evidence frame.source
      frame.environment before id result.1 result.2 after := by
  cases form
  case letDecl binder initializer =>
    cases initializer with
    | none =>
        simp only [statementFormStep, EvalM.returns_bind, EvalM.returns_require] at returns
        obtain ⟨extended, _, ⟨extends_, rfl⟩, location, _, allocates, returns⟩ := returns
        obtain ⟨rfl, rfl⟩ := EvalM.returns_pure.mp returns
        exact .letUninitialized contains formEq (extendBinder?_sound extends_).1
          (extendBinder?_sound extends_).2 (allocate_sound allocates)
    | some initializer =>
        simp only [statementFormStep, EvalM.returns_bind, EvalM.returns_require] at returns
        obtain ⟨extended, _, ⟨extends_, rfl⟩, value, middle, initializerReturns, location, _,
          allocates, returns⟩ := returns
        obtain ⟨rfl, rfl⟩ := EvalM.returns_pure.mp returns
        exact .letInitialized contains formEq
          ((expressionSound initializer).1 _ _ _ initializerReturns)
          (extendBinder?_sound extends_).1 (extendBinder?_sound extends_).2
          (allocate_sound allocates)
  case returnStmt value =>
    cases value with
    | none =>
        simp only [statementFormStep] at returns
        obtain ⟨rfl, rfl⟩ := EvalM.returns_pure.mp returns
        exact .returnUnit contains formEq
    | some expression =>
        simp only [statementFormStep, EvalM.returns_bind] at returns
        obtain ⟨value, _, expressionReturns, returns⟩ := returns
        obtain ⟨rfl, rfl⟩ := EvalM.returns_pure.mp returns
        exact .returnValue contains formEq
          ((expressionSound expression).1 _ _ _ expressionReturns)
  case expression expression semicolon =>
    simp only [statementFormStep, EvalM.returns_bind] at returns
    obtain ⟨value, _, expressionReturns, returns⟩ := returns
    obtain ⟨rfl, rfl⟩ := EvalM.returns_pure.mp returns
    exact .expression contains formEq ((expressionSound expression).1 _ _ _ expressionReturns)
  case assignValue assignment operator rhs =>
    simp only [statementFormStep, EvalM.returns_bind, EvalM.returns_test,
      decide_eq_true_eq] at returns
    obtain ⟨_, _, ⟨rfl, rfl⟩, target, targetHeap, resolves, value, rhsHeap, rhsReturns, _,
      written, writes, returns⟩ := returns
    obtain ⟨rfl, rfl⟩ := EvalM.returns_pure.mp returns
    obtain ⟨rfl, initial, resolved⟩ := resolveLocal_sound resolves
    exact .assignValue contains formEq
      (.intro resolved ((expressionSound rhs).1 _ _ _ rhsReturns)
        (writeLocal_sound writes
          (fun _ => CompoundAssignmentApplies.primitive
            (CompoundAssignmentApplies.plain_of_profile (.inl rfl))
            (AssignmentValueApplies.equal _ _))
          _ _))
  case ifThen condition thenBody elseBody =>
    simp only [statementFormStep, EvalM.returns_bind] at returns
    obtain ⟨chosen, middle, conditionReturns, returns⟩ := returns
    have conditionEvaluates := (expressionSound condition).1 _ _ _ conditionReturns
    split at returns
    · simp only [EvalM.returns_bind] at returns
      obtain ⟨bodyResult, _, bodyReturns, returns⟩ := returns
      obtain ⟨rfl, rfl⟩ := EvalM.returns_pure.mp returns
      exact .ifTrue contains formEq conditionEvaluates
        ((statementsSound frame thenBody).1 _ _ _ bodyReturns)
    · next body =>
        simp only [EvalM.returns_bind] at returns
        obtain ⟨bodyResult, _, bodyReturns, returns⟩ := returns
        obtain ⟨rfl, rfl⟩ := EvalM.returns_pure.mp returns
        exact .ifFalseWithElse contains formEq conditionEvaluates
          ((statementsSound frame body).1 _ _ _ bodyReturns)
    · obtain ⟨rfl, rfl⟩ := EvalM.returns_pure.mp returns
      exact .ifFalseWithoutElse contains formEq conditionEvaluates
    · exact (EvalM.returns_refuse returns).elim
  case block body =>
    simp only [statementFormStep, EvalM.returns_bind] at returns
    obtain ⟨bodyResult, _, bodyReturns, returns⟩ := returns
    obtain ⟨rfl, rfl⟩ := EvalM.returns_pure.mp returns
    exact .block contains formEq ((statementsSound frame body).1 _ _ _ bodyReturns)
  case matchWith resolution =>
    simp only [statementFormStep, EvalM.returns_bind, EvalM.returns_require] at returns
    obtain ⟨scrutineeNode, _, ⟨scrutineeFound, rfl⟩, scrutinee, scrutineeHeap,
      scrutineeReturns, hidden, hiddenHeap, hiddenAllocates, returns⟩ := returns
    have scrutineeEvaluates := (expressionSound resolution.scrutinee).1 _ _ _ scrutineeReturns
    split at returns
    · next body bindings selected =>
        simp only [EvalM.returns_bind, EvalM.returns_require] at returns
        obtain ⟨armContext, _, ⟨extends_, rfl⟩, armEnvironment, bound, bindersAllocate,
          bodyResult, _, bodyReturns, returns⟩ := returns
        obtain ⟨rfl, rfl⟩ := EvalM.returns_pure.mp returns
        exact .matchArm contains formEq (lookupExpression?_sound scrutineeFound)
          scrutineeEvaluates (allocate_sound hiddenAllocates) (selectCase?_sound selected)
          rfl rfl (extendBinders?_sound extends_) (allocateBinders_sound bindersAllocate)
          ((statementsSound
            ⟨frame.program, armContext, frame.evidence, frame.source, armEnvironment⟩
            body).1 _ _ _ bodyReturns)
    · next body selected =>
        simp only [EvalM.returns_bind] at returns
        obtain ⟨bodyResult, _, bodyReturns, returns⟩ := returns
        obtain ⟨rfl, rfl⟩ := EvalM.returns_pure.mp returns
        exact .matchDefault contains formEq (lookupExpression?_sound scrutineeFound)
          scrutineeEvaluates (allocate_sound hiddenAllocates) (selectCase?_sound selected)
          ((statementsSound frame body).1 _ _ _ bodyReturns)
    · next selected =>
        obtain ⟨rfl, rfl⟩ := EvalM.returns_pure.mp returns
        exact .matchNoBranch contains formEq (lookupExpression?_sound scrutineeFound)
          scrutineeEvaluates (allocate_sound hiddenAllocates) (selectCase?_sound selected)
    · exact (EvalM.returns_refuse returns).elim
  case forLoop initializer condition post body =>
    simp only [statementFormStep, EvalM.returns_bind] at returns
    obtain ⟨loop, initialized, initializerReturns, loopResult, _, loopReturns, returns⟩ :=
      returns
    obtain ⟨rfl, rfl⟩ := EvalM.returns_pure.mp returns
    obtain ⟨_, iterate⟩ :=
      (loopSound ⟨frame.program, loop.1, frame.evidence, frame.source, loop.2⟩ condition post
        body).1 _ _ _ loopReturns
    exact .forLoop contains formEq ((itemsSound initializer).1 _ _ _ initializerReturns)
      iterate
  case whileLoop condition body =>
    simp only [statementFormStep, EvalM.returns_bind] at returns
    obtain ⟨loopResult, _, loopReturns, returns⟩ := returns
    obtain ⟨rfl, rfl⟩ := EvalM.returns_pure.mp returns
    obtain ⟨_, iterate⟩ := (loopSound frame condition [] body).1 _ _ _ loopReturns
    exact .whileLoop contains formEq (whileExecutes_of_forLoop iterate rfl)
  case breakStmt =>
    simp only [statementFormStep] at returns
    obtain ⟨rfl, rfl⟩ := EvalM.returns_pure.mp returns
    exact .breakStmt contains formEq
  case continueStmt =>
    simp only [statementFormStep] at returns
    obtain ⟨rfl, rfl⟩ := EvalM.returns_pure.mp returns
    exact .continueStmt contains formEq
  case assembly =>
    obtain ⟨_, _, assembly, next⟩ := EvalM.returns_bind.mp returns
    obtain ⟨rfl, rfl⟩ := EvalM.returns_pure.mp next
    exact .assembly contains formEq (evalAssembly_executes assembly)
  all_goals
    simp only [statementFormStep] at returns
    exact (EvalM.returns_refuse returns).elim

theorem statementFormStep_faults {frame : Frame}
    {evalExpression : ExpressionId → EvalM Value}
    {evalStatements : Frame → List StatementId → EvalM StatementResult}
    {evalItems : List ForItemForm → EvalM ItemResult}
    {evalLoop : Frame → ExpressionId → List ForItemForm → List StatementId →
      EvalM StatementResult}
    (expressionSound : ∀ id, ExpressionSoundAt frame id (evalExpression id))
    (statementsSound : StatementsSound evalStatements)
    (itemsSound : ∀ items, ForItemsSoundAt frame items (evalItems items))
    (loopSound : LoopSound evalLoop)
    {id : StatementId} {node : StatementNode} (contains : ContainsStatement frame.source id node)
    {form : StatementForm} (formEq : node.form = form) {before after : Heap}
    {reason : SemanticFault}
    (faults : (statementFormStep frame evalExpression evalStatements evalItems evalLoop
      form).Faults before reason after) :
    StatementFaults frame.program frame.context frame.evidence frame.source
      frame.environment before id reason after := by
  cases form
  case letDecl binder initializer =>
    cases initializer with
    | none =>
        simp only [statementFormStep, EvalM.faults_bind, EvalM.faults_require,
          allocate_faults, EvalM.faults_pure, false_or, and_false, exists_false] at faults
    | some initializer =>
        simp only [statementFormStep, EvalM.faults_bind, EvalM.faults_require,
          EvalM.returns_require, allocate_faults, EvalM.faults_pure, false_or, and_false,
          exists_false, or_false] at faults
        obtain ⟨extended, _, ⟨extends_, rfl⟩, faults⟩ := faults
        exact .letInitializer contains formEq (extendBinder?_sound extends_).1
          ((expressionSound initializer).2 _ _ _ faults)
  case returnStmt value =>
    cases value with
    | none => simp only [statementFormStep, EvalM.faults_pure] at faults
    | some expression =>
        simp only [statementFormStep, EvalM.faults_bind, EvalM.faults_pure, and_false,
          exists_false, or_false] at faults
        exact .returnValue contains formEq ((expressionSound expression).2 _ _ _ faults)
  case expression expression semicolon =>
    simp only [statementFormStep, EvalM.faults_bind, EvalM.faults_pure, and_false,
      exists_false, or_false] at faults
    exact .expression contains formEq ((expressionSound expression).2 _ _ _ faults)
  case assignValue assignment operator rhs =>
    simp only [statementFormStep, EvalM.faults_bind, EvalM.faults_test, EvalM.returns_test,
      resolveLocal_faults, writeLocal_faults, EvalM.faults_pure, false_or, and_false,
      exists_false, or_false] at faults
    obtain ⟨_, _, ⟨_, rfl⟩, target, targetHeap, resolves, faults⟩ := faults
    obtain ⟨rfl, initial, resolved⟩ := resolveLocal_sound resolves
    exact .assignValue contains formEq (.rhs resolved ((expressionSound rhs).2 _ _ _ faults))
  case ifThen condition thenBody elseBody =>
    simp only [statementFormStep, EvalM.faults_bind] at faults
    rcases faults with conditionFaults | ⟨chosen, middle, conditionReturns, faults⟩
    · exact .ifCondition contains formEq ((expressionSound condition).2 _ _ _ conditionFaults)
    · have conditionEvaluates := (expressionSound condition).1 _ _ _ conditionReturns
      split at faults
      · simp only [EvalM.faults_bind, EvalM.faults_pure, and_false, exists_false,
          or_false] at faults
        obtain ⟨finalContext, bodyFault⟩ := (statementsSound frame thenBody).2 _ _ _ faults
        exact .ifTrueBody contains formEq conditionEvaluates bodyFault
      · next body =>
          simp only [EvalM.faults_bind, EvalM.faults_pure, and_false, exists_false,
            or_false] at faults
          obtain ⟨finalContext, bodyFault⟩ := (statementsSound frame body).2 _ _ _ faults
          exact .ifFalseBody contains formEq conditionEvaluates bodyFault
      · exact (EvalM.faults_pure.mp faults).elim
      · exact (EvalM.faults_refuse.mp faults).elim
  case block body =>
    simp only [statementFormStep, EvalM.faults_bind, EvalM.faults_pure, and_false,
      exists_false, or_false] at faults
    obtain ⟨finalContext, bodyFault⟩ := (statementsSound frame body).2 _ _ _ faults
    exact .block contains formEq bodyFault
  case matchWith resolution =>
    simp only [statementFormStep, EvalM.faults_bind, EvalM.faults_require,
      EvalM.returns_require, allocate_faults, false_or] at faults
    obtain ⟨scrutineeNode, _, ⟨scrutineeFound, rfl⟩, faults⟩ := faults
    rcases faults with scrutineeFaults | ⟨scrutinee, scrutineeHeap, scrutineeReturns, hidden,
      hiddenHeap, hiddenAllocates, faults⟩
    · exact .matchScrutinee contains formEq
        ((expressionSound resolution.scrutinee).2 _ _ _ scrutineeFaults)
    · have scrutineeEvaluates :=
        (expressionSound resolution.scrutinee).1 _ _ _ scrutineeReturns
      split at faults
      · next body bindings selected =>
          simp only [EvalM.faults_bind, EvalM.faults_require, EvalM.returns_require,
            allocateBinders_faults, EvalM.faults_pure, false_or, and_false, exists_false,
            or_false] at faults
          obtain ⟨armContext, _, ⟨extends_, rfl⟩, armEnvironment, bound, bindersAllocate,
            faults⟩ := faults
          obtain ⟨finalContext, bodyFault⟩ :=
            (statementsSound
              ⟨frame.program, armContext, frame.evidence, frame.source, armEnvironment⟩
              body).2 _ _ _ faults
          exact .matchArmBody contains formEq (lookupExpression?_sound scrutineeFound)
            scrutineeEvaluates (allocate_sound hiddenAllocates) (selectCase?_sound selected)
            rfl rfl (extendBinders?_sound extends_) (allocateBinders_sound bindersAllocate)
            bodyFault
      · next body selected =>
          simp only [EvalM.faults_bind, EvalM.faults_pure, and_false, exists_false,
            or_false] at faults
          obtain ⟨finalContext, bodyFault⟩ := (statementsSound frame body).2 _ _ _ faults
          exact .matchDefaultBody contains formEq (lookupExpression?_sound scrutineeFound)
            scrutineeEvaluates (allocate_sound hiddenAllocates) (selectCase?_sound selected)
            bodyFault
      · exact (EvalM.faults_pure.mp faults).elim
      · exact (EvalM.faults_refuse.mp faults).elim
  case forLoop initializer condition post body =>
    simp only [statementFormStep, EvalM.faults_bind, EvalM.faults_pure, and_false,
      exists_false, or_false] at faults
    rcases faults with initializerFaults | ⟨loop, initialized, initializerReturns, loopFaults⟩
    · obtain ⟨finalContext, fault⟩ := (itemsSound initializer).2 _ _ _ initializerFaults
      exact .forInitializer contains formEq fault
    · exact .forIteration contains formEq ((itemsSound initializer).1 _ _ _ initializerReturns)
        ((loopSound ⟨frame.program, loop.1, frame.evidence, frame.source, loop.2⟩ condition
          post body).2 _ _ _ loopFaults)
  case whileLoop condition body =>
    simp only [statementFormStep, EvalM.faults_bind, EvalM.faults_pure, and_false,
      exists_false, or_false] at faults
    exact .whileIteration contains formEq
      (whileFaults_of_forLoop ((loopSound frame condition [] body).2 _ _ _ faults) rfl)
  case breakStmt => simp only [statementFormStep, EvalM.faults_pure] at faults
  case continueStmt => simp only [statementFormStep, EvalM.faults_pure] at faults
  case assembly =>
    simp only [statementFormStep, EvalM.faults_bind, EvalM.faults_pure, and_false,
      exists_false, or_false] at faults
    obtain ⟨halt, rfl, halts⟩ := evalAssembly_halts faults
    exact .assemblyHalts contains formEq halts
  all_goals
    simp only [statementFormStep, EvalM.faults_refuse] at faults

theorem statementStep_sound {evalExpression : Frame → ExpressionId → EvalM Value}
    {evalStatements : Frame → List StatementId → EvalM StatementResult}
    {evalLoop : Frame → ExpressionId → List ForItemForm → List StatementId →
      EvalM StatementResult}
    (expressionSound : ExpressionSound evalExpression)
    (statementsSound : StatementsSound evalStatements) (loopSound : LoopSound evalLoop) :
    StatementSound (fun frame id =>
      statementStep frame (evalExpression frame) evalStatements
        (forItemsStep evalExpression frame) evalLoop id) := by
  intro frame id
  have itemsSound := fun items => forItemsStep_sound expressionSound items frame
  constructor
  · intro before result after returns
    simp only [statementStep, EvalM.returns_bind, EvalM.returns_require] at returns
    obtain ⟨node, _, ⟨found, rfl⟩, returns⟩ := returns
    exact statementFormStep_returns (expressionSound frame) statementsSound itemsSound
      loopSound (lookupStatement?_sound found) rfl returns
  · intro before reason after faults
    simp only [statementStep, EvalM.faults_bind, EvalM.faults_require, EvalM.returns_require,
      false_or] at faults
    obtain ⟨node, _, ⟨found, rfl⟩, faults⟩ := faults
    exact statementFormStep_faults (expressionSound frame) statementsSound itemsSound
      loopSound (lookupStatement?_sound found) rfl faults

theorem statementsStep_sound {evalStatement : Frame → StatementId → EvalM StatementResult}
    {evalStatements : Frame → List StatementId → EvalM StatementResult}
    (statementSound : StatementSound evalStatement)
    (statementsSound : StatementsSound evalStatements) :
    StatementsSound (fun frame ids =>
      statementsStep frame (evalStatement frame) evalStatements ids) := by
  intro frame ids
  constructor
  · intro before result after returns
    cases ids with
    | nil =>
        simp only [statementsStep] at returns
        obtain ⟨rfl, rfl⟩ := EvalM.returns_pure.mp returns
        exact .nil
    | cons id rest =>
        simp only [statementsStep, EvalM.returns_bind] at returns
        obtain ⟨headResult, middle, headReturns, returns⟩ := returns
        have head := (statementSound frame id).1 _ _ _ headReturns
        split at returns
        · next next outcomeEq =>
            simp only [outcomeEq] at head
            exact .cons head
              ((statementsSound
                ⟨frame.program, headResult.1, frame.evidence, frame.source, next⟩
                rest).1 _ _ _ returns)
        · next terminal =>
            obtain ⟨rfl, rfl⟩ := EvalM.returns_pure.mp returns
            exact .terminal head (terminal_of_not_fallthrough terminal)
  · intro before reason after faults
    cases ids with
    | nil =>
        simp only [statementsStep] at faults
        exact (EvalM.faults_pure.mp faults).elim
    | cons id rest =>
        simp only [statementsStep, EvalM.faults_bind] at faults
        rcases faults with headFaults | ⟨headResult, middle, headReturns, faults⟩
        · exact ⟨_, .head ((statementSound frame id).2 _ _ _ headFaults)⟩
        · have head := (statementSound frame id).1 _ _ _ headReturns
          split at faults
          · next next outcomeEq =>
              simp only [outcomeEq] at head
              obtain ⟨finalContext, tailFault⟩ :=
                (statementsSound
                  ⟨frame.program, headResult.1, frame.evidence, frame.source, next⟩
                  rest).2 _ _ _ faults
              exact ⟨finalContext, .tail head tailFault⟩
          · exact (EvalM.faults_pure.mp faults).elim

theorem functionStatementsStep_sound {evalExpression : Frame → ExpressionId → EvalM Value}
    {evalFunctionStatements : Frame → List StatementId → EvalM StatementResult}
    {evalStatement : Frame → StatementId → EvalM StatementResult}
    (expressionSound : ExpressionSound evalExpression)
    (functionStatementsSound : FunctionStatementsSound evalFunctionStatements)
    (statementSound : StatementSound evalStatement) :
    FunctionStatementsSound (fun frame ids =>
      functionStatementsStep frame (evalExpression frame) (evalStatement frame)
        evalFunctionStatements ids) := by
  intro frame ids
  constructor
  · intro before result after returns
    cases ids with
    | nil =>
        simp only [functionStatementsStep] at returns
        obtain ⟨rfl, rfl⟩ := EvalM.returns_pure.mp returns
        exact .nil
    | cons id rest =>
        cases rest with
        | nil =>
            simp only [functionStatementsStep, EvalM.returns_bind,
              EvalM.returns_require] at returns
            obtain ⟨node, _, ⟨found, rfl⟩, returns⟩ := returns
            split at returns
            · next expression formEq =>
                simp only [EvalM.returns_bind] at returns
                obtain ⟨value, _, expressionReturns, returns⟩ := returns
                obtain ⟨rfl, rfl⟩ := EvalM.returns_pure.mp returns
                exact .tailExpression (lookupStatement?_sound found) formEq
                  ((expressionSound frame expression).1 _ _ _ expressionReturns)
            · next notTail =>
                exact .singleton (lookupStatement?_sound found)
                  (fun expression formEq => notTail expression formEq)
                  ((statementSound frame id).1 _ _ _ returns)
        | cons following rest =>
            simp only [functionStatementsStep, EvalM.returns_bind] at returns
            obtain ⟨headResult, middle, headReturns, returns⟩ := returns
            have head := (statementSound frame id).1 _ _ _ headReturns
            split at returns
            · next next outcomeEq =>
                simp only [outcomeEq] at head
                exact .cons head
                  ((functionStatementsSound
                    ⟨frame.program, headResult.1, frame.evidence, frame.source, next⟩
                    (following :: rest)).1 _ _ _ returns)
            · next terminal =>
                obtain ⟨rfl, rfl⟩ := EvalM.returns_pure.mp returns
                exact .terminal head (terminal_of_not_fallthrough terminal)
  · intro before reason after faults
    cases ids with
    | nil =>
        simp only [functionStatementsStep] at faults
        exact (EvalM.faults_pure.mp faults).elim
    | cons id rest =>
        cases rest with
        | nil =>
            simp only [functionStatementsStep, EvalM.faults_bind, EvalM.faults_require,
              EvalM.returns_require, false_or] at faults
            obtain ⟨node, _, ⟨found, rfl⟩, faults⟩ := faults
            split at faults
            · next expression formEq =>
                simp only [EvalM.faults_bind, EvalM.faults_pure, and_false, exists_false,
                  or_false] at faults
                exact ⟨_, .tailExpression (lookupStatement?_sound found) formEq
                  ((expressionSound frame expression).2 _ _ _ faults)⟩
            · exact ⟨_, .singleton ((statementSound frame id).2 _ _ _ faults)⟩
        | cons following rest =>
            simp only [functionStatementsStep, EvalM.faults_bind] at faults
            rcases faults with headFaults | ⟨headResult, middle, headReturns, faults⟩
            · exact ⟨_, .head ((statementSound frame id).2 _ _ _ headFaults)⟩
            · have head := (statementSound frame id).1 _ _ _ headReturns
              split at faults
              · next next outcomeEq =>
                  simp only [outcomeEq] at head
                  obtain ⟨finalContext, tailFault⟩ :=
                    (functionStatementsSound
                      ⟨frame.program, headResult.1, frame.evidence, frame.source, next⟩
                      (following :: rest)).2 _ _ _ faults
                  exact ⟨finalContext, .tail head tailFault⟩
              · exact (EvalM.faults_pure.mp faults).elim

/-! ## Bodies -/

theorem bodyStep_sound
    {evalFunctionStatements : Frame → List StatementId → EvalM StatementResult}
    (functionStatementsSound : FunctionStatementsSound evalFunctionStatements) :
    BodySound (fun program bodyInstance evidence arguments =>
      bodyStep evalFunctionStatements program bodyInstance evidence arguments) := by
  intro program bodyInstance evidence arguments
  constructor
  · intro before value after returns
    simp only [bodyStep, EvalM.returns_bind, EvalM.returns_test,
      EvalM.returns_require] at returns
    obtain ⟨_, _, ⟨covers, rfl⟩, roots, _, ⟨rootsFound, rfl⟩, lexicalContext, _,
      ⟨extends_, rfl⟩, environment, bound, allocates, result, middle, statementsReturn,
      returns⟩ := returns
    have executes :=
      (functionStatementsSound
        ⟨program, lexicalContext, evidence, bodyInstance.source, environment⟩
        roots).1 _ _ _ statementsReturn
    split at returns
    · next returned outcomeEq =>
        obtain ⟨rfl, rfl⟩ := EvalM.returns_pure.mp returns
        exact .returned (evidenceCovers_sound covers) (statementRoots?_sound rootsFound)
          (extendBinders?_mono extends_) (allocateBinders_sound allocates) executes outcomeEq
    · next final outcomeEq =>
        simp only [EvalM.returns_bind, EvalM.returns_test, decide_eq_true_eq] at returns
        obtain ⟨_, _, ⟨unitResult, rfl⟩, returns⟩ := returns
        obtain ⟨rfl, rfl⟩ := EvalM.returns_pure.mp returns
        exact .unit (evidenceCovers_sound covers) unitResult
          (statementRoots?_sound rootsFound) (extendBinders?_mono extends_)
          (allocateBinders_sound allocates) executes ⟨final, outcomeEq⟩
    · exact (EvalM.returns_refuse returns).elim
  · intro before reason after faults
    simp only [bodyStep, EvalM.faults_bind, EvalM.faults_test, EvalM.faults_require,
      EvalM.returns_test, EvalM.returns_require, allocateBinders_faults, false_or] at faults
    obtain ⟨_, _, ⟨covers, rfl⟩, roots, _, ⟨rootsFound, rfl⟩, lexicalContext, _,
      ⟨extends_, rfl⟩, environment, bound, allocates, faults⟩ := faults
    rcases faults with statementsFault | ⟨result, middle, _, faults⟩
    · obtain ⟨finalContext, fault⟩ :=
        (functionStatementsSound
          ⟨program, lexicalContext, evidence, bodyInstance.source, environment⟩
          roots).2 _ _ _ statementsFault
      exact .statements (statementRoots?_sound rootsFound) (extendBinders?_mono extends_)
        (allocateBinders_sound allocates) fault
    · split at faults
      · exact (EvalM.faults_pure.mp faults).elim
      · simp only [EvalM.faults_bind, EvalM.faults_test, EvalM.faults_pure, false_or,
          and_false, exists_false] at faults
      · exact (EvalM.faults_refuse.mp faults).elim

/-! ## The fixed point -/

/-- `fixpoint_induct` of one of the evaluator's functions at the eight statements. -/
local macro "evaluator_sound" principle:ident : term =>
  `($principle ExpressionSound FormSound FunctionStatementsSound StatementSound LoopSound
      StatementsSound BodySound ExpressionsSound
      (admissible_sound₂ _ _) (admissible_sound₃ _ _) (admissible_sound₂ _ _)
      (admissible_sound₂ _ _) (admissible_sound₄ _ _) (admissible_sound₂ _ _)
      (admissible_sound₄ _ _) (admissible_sound₂ _ _)
      (fun _ formSound => expressionStep_sound formSound)
      (fun _ _ _ _ expressionSound functionStatementsSound invokeSound expressionsSound =>
        formStep_sound expressionSound expressionsSound invokeSound functionStatementsSound)
      (fun _ _ _ expressionSound functionStatementsSound statementSound =>
        functionStatementsStep_sound expressionSound functionStatementsSound statementSound)
      (fun _ _ _ expressionSound loopSound statementsSound =>
        statementStep_sound expressionSound statementsSound loopSound)
      (fun _ _ _ expressionSound loopSound statementsSound =>
        loopStep_sound_all expressionSound statementsSound loopSound)
      (fun _ _ statementSound statementsSound =>
        statementsStep_sound statementSound statementsSound)
      (fun _ functionStatementsSound => bodyStep_sound functionStatementsSound)
      (fun _ _ expressionSound expressionsSound frame ids =>
        expressionsStep_sound (expressionSound frame) (expressionsSound frame) ids))

theorem evalExpression_sound : ExpressionSound evalExpression :=
  evaluator_sound evalExpression.fixpoint_induct

theorem evalExpressions_sound : ExpressionsSound evalExpressions :=
  evaluator_sound evalExpressions.fixpoint_induct

theorem evalStatement_sound : StatementSound evalStatement :=
  evaluator_sound evalStatement.fixpoint_induct

theorem evalStatements_sound : StatementsSound evalStatements :=
  evaluator_sound evalStatements.fixpoint_induct

theorem evalLoop_sound : LoopSound evalLoop :=
  evaluator_sound evalLoop.fixpoint_induct

theorem evalFunctionStatements_sound : FunctionStatementsSound evalFunctionStatements :=
  evaluator_sound evalFunctionStatements.fixpoint_induct

theorem invokeBody_sound : BodySound invokeBody :=
  evaluator_sound invokeBody.fixpoint_induct

/-! ## The theorems -/

/-- A run of the evaluator on an expression occurrence that returns `value` in `after` is a
derivation: the expression evaluates to `value` from `before`, leaving `after`. -/
theorem evalExpression_evaluates {frame : Frame} {id : ExpressionId} {before after : Heap}
    {value : Value}
    (returns : (evalExpression frame id).Returns before value after) :
    ExpressionEvaluates frame.program frame.context frame.evidence frame.source
      frame.environment before id value after :=
  (evalExpression_sound frame id).1 before value after returns

/-- A run on an expression occurrence that stops with a fault is a derivation of the fault,
with the heap at the fault. -/
theorem evalExpression_faults {frame : Frame} {id : ExpressionId} {before after : Heap}
    {reason : SemanticFault}
    (faults : (evalExpression frame id).Faults before reason after) :
    ExpressionFaults frame.program frame.context frame.evidence frame.source
      frame.environment before id reason after :=
  (evalExpression_sound frame id).2 before reason after faults

theorem evalExpressions_evaluate {frame : Frame} {ids : List ExpressionId}
    {before after : Heap} {values : List Value}
    (returns : (evalExpressions frame ids).Returns before values after) :
    ExpressionsEvaluate frame.program frame.context frame.evidence frame.source
      frame.environment before ids values after :=
  (evalExpressions_sound frame ids).1 before values after returns

theorem evalExpressions_fault {frame : Frame} {ids : List ExpressionId}
    {before after : Heap} {reason : SemanticFault}
    (faults : (evalExpressions frame ids).Faults before reason after) :
    ExpressionsFault frame.program frame.context frame.evidence frame.source
      frame.environment before ids reason after :=
  (evalExpressions_sound frame ids).2 before reason after faults

/-- A run on a statement occurrence that returns a context and a control outcome is a
derivation of `StatementExecutes` with them. -/
theorem evalStatement_executes {frame : Frame} {id : StatementId} {before after : Heap}
    {result : StatementResult}
    (returns : (evalStatement frame id).Returns before result after) :
    StatementExecutes frame.program frame.context frame.evidence frame.source
      frame.environment before id result.1 result.2 after :=
  (evalStatement_sound frame id).1 before result after returns

theorem evalStatement_faults {frame : Frame} {id : StatementId} {before after : Heap}
    {reason : SemanticFault}
    (faults : (evalStatement frame id).Faults before reason after) :
    StatementFaults frame.program frame.context frame.evidence frame.source
      frame.environment before id reason after :=
  (evalStatement_sound frame id).2 before reason after faults

theorem evalStatements_execute {frame : Frame} {ids : List StatementId} {before after : Heap}
    {result : StatementResult}
    (returns : (evalStatements frame ids).Returns before result after) :
    StatementsExecute frame.program frame.context frame.evidence frame.source
      frame.environment before ids result.1 result.2 after :=
  (evalStatements_sound frame ids).1 before result after returns

theorem evalStatements_fault {frame : Frame} {ids : List StatementId} {before after : Heap}
    {reason : SemanticFault}
    (faults : (evalStatements frame ids).Faults before reason after) :
    ∃ finalContext,
      StatementsFault frame.program frame.context frame.evidence frame.source
        frame.environment before ids finalContext reason after :=
  (evalStatements_sound frame ids).2 before reason after faults

theorem evalFunctionStatements_execute {frame : Frame} {ids : List StatementId}
    {before after : Heap} {result : StatementResult}
    (returns : (evalFunctionStatements frame ids).Returns before result after) :
    FunctionStatementsExecute frame.program frame.context frame.evidence frame.source
      frame.environment before ids result.1 result.2 after :=
  (evalFunctionStatements_sound frame ids).1 before result after returns

theorem evalFunctionStatements_fault {frame : Frame} {ids : List StatementId}
    {before after : Heap} {reason : SemanticFault}
    (faults : (evalFunctionStatements frame ids).Faults before reason after) :
    ∃ finalContext,
      FunctionStatementsFault frame.program frame.context frame.evidence frame.source
        frame.environment before ids finalContext reason after :=
  (evalFunctionStatements_sound frame ids).2 before reason after faults

/-- A run of a loop after its header's initializer that returns is a derivation of
`ForLoopExecutes` at the loop's own context, which the result keeps. -/
theorem evalLoop_executes {frame : Frame} {condition : ExpressionId}
    {post : List ForItemForm} {body : List StatementId} {before after : Heap}
    {result : StatementResult}
    (returns : (evalLoop frame condition post body).Returns before result after) :
    result.1 = frame.context ∧
      ForLoopExecutes frame.program frame.context frame.evidence frame.source
        frame.environment before condition post body frame.context result.2 after :=
  (evalLoop_sound frame condition post body).1 before result after returns

theorem evalLoop_faults {frame : Frame} {condition : ExpressionId}
    {post : List ForItemForm} {body : List StatementId} {before after : Heap}
    {reason : SemanticFault}
    (faults : (evalLoop frame condition post body).Faults before reason after) :
    ForLoopFaults frame.program frame.context frame.evidence frame.source
      frame.environment before condition post body reason after :=
  (evalLoop_sound frame condition post body).2 before reason after faults

/-- A run of a body's instance under a dictionary on argument values that returns `result`
is a derivation of `BodyInvokes`. -/
theorem invokeBody_invokes {program : SourceSemantics.Program} {bodyInstance : BodyInstance}
    {evidence : EvidenceEnvironment} {arguments : List Value} {before after : Heap}
    {result : Value}
    (returns : (invokeBody program bodyInstance evidence arguments).Returns before result
      after) :
    BodyInvokes program bodyInstance evidence before arguments result after :=
  (invokeBody_sound program bodyInstance evidence arguments).1 before result after returns

/-- A run of a body that stops with a fault is a derivation of `BodyFaults`. -/
theorem invokeBody_faults {program : SourceSemantics.Program} {bodyInstance : BodyInstance}
    {evidence : EvidenceEnvironment} {arguments : List Value} {before after : Heap}
    {reason : SemanticFault}
    (faults : (invokeBody program bodyInstance evidence arguments).Faults before reason
      after) :
    BodyFaults program bodyInstance evidence before arguments reason after :=
  (invokeBody_sound program bodyInstance evidence arguments).2 before reason after faults

/-- A run of the function that an instantiation names, under a dictionary on argument values,
that returns `result`: the function's value applies to the arguments, at every caller. -/
theorem applyFunction_applies {program : SourceSemantics.Program}
    {instantiation : DeclarationInstantiation} {evidence : EvidenceEnvironment}
    {arguments : List Value} {before after : Heap} {result : Value}
    (returns : (applyFunction program instantiation evidence arguments).Returns before result
      after)
    (context : SourceSemantics.Context) (callerEvidence : EvidenceEnvironment) :
    CallableApplies program context callerEvidence evidence before
      (.global ⟨instantiation, evidence⟩) arguments result after := by
  simp only [applyFunction, EvalM.returns_bind, EvalM.returns_require] at returns
  obtain ⟨bodyInstance, _, ⟨instantiates, rfl⟩, invokes⟩ := returns
  have bodyInvokes := invokeBody_invokes invokes
  exact .global (functionInstance?_sound instantiates) rfl (bodyInvokes_covers bodyInvokes)
    bodyInvokes

/-- A run of the function that an instantiation names that stops with a fault: the
application of the function's value faults, at every caller. -/
theorem applyFunction_faults {program : SourceSemantics.Program}
    {instantiation : DeclarationInstantiation} {evidence : EvidenceEnvironment}
    {arguments : List Value} {before after : Heap} {reason : SemanticFault}
    (faults : (applyFunction program instantiation evidence arguments).Faults before reason
      after)
    (context : SourceSemantics.Context) (callerEvidence : EvidenceEnvironment) :
    CallableFaults program context callerEvidence evidence before
      (.global ⟨instantiation, evidence⟩) arguments reason after := by
  simp only [applyFunction, EvalM.faults_bind, EvalM.faults_require, EvalM.returns_require,
    false_or] at faults
  obtain ⟨bodyInstance, _, ⟨instantiates, rfl⟩, bodyFaults⟩ := faults
  exact .globalBody (functionInstance?_sound instantiates) rfl (invokeBody_faults bodyFaults)

/-- A run of a callable value on argument values that returns: the value applies, at every
caller, under the dictionary that the value carries. -/
theorem applyValue_applies {program : SourceSemantics.Program} {callable : Value}
    {arguments : List Value} {before after : Heap} {result : Value}
    (returns : (applyValue program callable arguments).Returns before result after)
    (context : SourceSemantics.Context) (callerEvidence : EvidenceEnvironment) :
    ∃ invocationEvidence, CallableApplies program context callerEvidence invocationEvidence
      before callable arguments result after := by
  unfold applyValue at returns
  split at returns
  · next function =>
      exact ⟨function.evidence, applyFunction_applies returns context callerEvidence⟩
  · next function =>
      obtain ⟨found, rfl⟩ := applyBuiltin_returns returns
      exact ⟨[], .builtin (builtinValue?_sound found)⟩
  · next function =>
      exact ⟨function.evidence, (closureStep_sound evalFunctionStatements_sound program function
        arguments).1 _ _ _ returns context callerEvidence⟩
  · exact (EvalM.returns_refuse returns).elim

/-- A run of a callable value that stops with a fault: the application faults. -/
theorem applyValue_faults {program : SourceSemantics.Program} {callable : Value}
    {arguments : List Value} {before after : Heap} {reason : SemanticFault}
    (faults : (applyValue program callable arguments).Faults before reason after)
    (context : SourceSemantics.Context) (callerEvidence : EvidenceEnvironment) :
    ∃ invocationEvidence, CallableFaults program context callerEvidence invocationEvidence
      before callable arguments reason after := by
  unfold applyValue at faults
  split at faults
  · next function =>
      exact ⟨function.evidence, applyFunction_faults faults context callerEvidence⟩
  · next function =>
      obtain ⟨found, rfl⟩ := applyBuiltin_faults faults
      exact ⟨[], .builtinFaults (builtinFault?_sound found)⟩
  · next function =>
      exact ⟨function.evidence, (closureStep_sound evalFunctionStatements_sound program function
        arguments).2 _ _ _ faults context callerEvidence⟩
  · exact (EvalM.faults_refuse.mp faults).elim

/-! ## Running with the derivation kept -/

/-- A value and a final heap of an expression occurrence from `before`, with the derivation
that gives them. -/
structure Evaluation (frame : Frame) (id : ExpressionId) (before : Heap) where
  value : Value
  after : Heap
  evaluates : ExpressionEvaluates frame.program frame.context frame.evidence frame.source
    frame.environment before id value after

/-- Run the evaluator, and keep the derivation of what it returns. `none` is a run that
stops or does not end. -/
def evaluate? (frame : Frame) (id : ExpressionId) (before : Heap) :
    Option (Evaluation frame id before) :=
  match run : (evalExpression frame id).outcome before with
  | some (.ok value, after) => some ⟨value, after, evalExpression_evaluates run⟩
  | _ => none

/-- What a body's instance does on argument values from `before`: its result or its fault,
and the final heap, with the derivation. -/
inductive Invocation (program : SourceSemantics.Program) (bodyInstance : BodyInstance)
    (evidence : EvidenceEnvironment) (arguments : List Value) (before : Heap) where
  | returned (result : Value) (after : Heap)
      (invokes : BodyInvokes program bodyInstance evidence before arguments result after)
  | faulted (reason : SemanticFault) (after : Heap)
      (faults : BodyFaults program bodyInstance evidence before arguments reason after)

/-- Run a body's instance, and keep the derivation of its result or of its fault. `none` is
a run that the evaluator refuses or that does not end. -/
def invoke? (program : SourceSemantics.Program) (bodyInstance : BodyInstance)
    (evidence : EvidenceEnvironment) (arguments : List Value) (before : Heap) :
    Option (Invocation program bodyInstance evidence arguments before) :=
  match run : (invokeBody program bodyInstance evidence arguments).outcome before with
  | some (.ok result, after) => some (.returned result after (invokeBody_invokes run))
  | some (.error (.fault reason), after) =>
      some (.faulted reason after (invokeBody_faults run))
  | _ => none

end Solcore.Prove.Eval
