import Solcore.Prove.Eval.Statement

/-!
# The evaluator

`evalExpression`, `evalForm`, `evalExpressions`, `evalStatement`, `evalStatements`,
`evalLoop`, `evalFunctionStatements` and `invokeBody` are one `partial_fixpoint`, each the
step function of `Expression` or `Statement` applied to the others. A closure applies by
`closureStep` on `evalFunctionStatements`. A run that does not end has no outcome.

The equations below are what a proof about a program rewrites with. Each fires on a known
node, a known form or a known list only, so `simp` with them stops; the equations that
`partial_fixpoint` gives (`evalExpression.eq_1` and the like) rewrite under binders without
end. An equation that takes a fact about the program is stated at a frame written out by its
parts, so that the fact alone gives it: `evalExpression_of_lookup lookup_node` fires at every
frame of the source that `lookup_node` speaks of.
-/

set_option autoImplicit false

namespace Solcore.Prove.Eval

open Solcore.Frontend
open Solcore.Frontend.SourceInference
open Solcore.SourceSemantics
open Solcore.SourceSemantics.Dynamic

mutual

/-- The value of an expression occurrence and the heap after it. -/
def evalExpression (frame : Frame) (id : ExpressionId) : EvalM Value :=
  expressionStep frame (evalForm frame) id
partial_fixpoint

/-- The value of an expression form whose node's form owns `owned`. -/
def evalForm (frame : Frame) (owned : List RequirementId) (form : ExpressionForm) :
    EvalM Value :=
  formStep frame (evalExpression frame) (evalExpressions frame) (invokeBody frame.program)
    (closureStep evalFunctionStatements frame.program) owned form
partial_fixpoint

/-- The values of a list of expression occurrences, left to right. -/
def evalExpressions (frame : Frame) (ids : List ExpressionId) : EvalM (List Value) :=
  expressionsStep (evalExpression frame) (evalExpressions frame) ids
partial_fixpoint

/-- The context after a statement occurrence, its control outcome and the heap after it. -/
def evalStatement (frame : Frame) (id : StatementId) : EvalM StatementResult :=
  statementStep frame (evalExpression frame) evalStatements
    (forItemsStep evalExpression frame) evalLoop id
partial_fixpoint

/-- A loop after the initializer of its header: rounds of the condition, the body and the
post items, until the condition is false or the body leaves. -/
def evalLoop (frame : Frame) (condition : ExpressionId) (post : List ForItemForm)
    (body : List StatementId) : EvalM StatementResult :=
  loopStep frame (evalExpression frame) (evalStatements frame)
    (forItemsStep evalExpression frame) (evalLoop frame condition post body) condition post
    body
partial_fixpoint

/-- A list of statements, up to the first that does not fall through. -/
def evalStatements (frame : Frame) (ids : List StatementId) : EvalM StatementResult :=
  statementsStep frame (evalStatement frame) evalStatements ids
partial_fixpoint

/-- The statements of a function, whose last expression without a semicolon is returned. -/
def evalFunctionStatements (frame : Frame) (ids : List StatementId) : EvalM StatementResult :=
  functionStatementsStep frame (evalExpression frame) (evalStatement frame)
    evalFunctionStatements ids
partial_fixpoint

/-- The result of the body of an instance under a dictionary on argument values. -/
def invokeBody (program : SourceSemantics.Program) (bodyInstance : BodyInstance)
    (evidence : EvidenceEnvironment) (arguments : List Value) : EvalM Value :=
  bodyStep evalFunctionStatements program bodyInstance evidence arguments
partial_fixpoint

end

/-- The items of a `for` header under a frame. -/
def evalForItems (frame : Frame) (items : List ForItemForm) : EvalM ItemResult :=
  forItemsStep evalExpression frame items

/-- One item of a `for` header under a frame. -/
def evalForItem (frame : Frame) (item : ForItemForm) : EvalM ItemResult :=
  forItemStep frame (evalExpression frame) item

/-- A statement form under a frame. -/
def evalStatementForm (frame : Frame) (form : StatementForm) : EvalM StatementResult :=
  statementFormStep frame (evalExpression frame) evalStatements (evalForItems frame) evalLoop
    form

/-- The function that an instantiation names, under a dictionary on argument values. -/
def applyFunction (program : SourceSemantics.Program)
    (instantiation : DeclarationInstantiation) (evidence : EvidenceEnvironment)
    (arguments : List Value) : EvalM Value := do
  let bodyInstance ← require (functionInstance? program instantiation)
    (.failed "function instance")
  invokeBody program bodyInstance evidence arguments

/-- A callable value on argument values: a function of the program at its instantiation
under its dictionary, a builtin function, or a closure. -/
def applyValue (program : SourceSemantics.Program) (callable : Value)
    (arguments : List Value) : EvalM Value :=
  match callable with
  | .global function =>
      applyFunction program function.instantiation function.evidence arguments
  | .builtin function => applyBuiltin function.id arguments
  | .closure function => closureStep evalFunctionStatements program function arguments
  | _ => refuse (.notCovered "callable value")

/-! ## Unfolding: expressions -/

theorem evalExpression_of_lookup {program : SourceSemantics.Program}
    {context : SourceSemantics.Context} {evidence : EvidenceEnvironment} {source : TypedSource}
    {environment : Environment}
    {id : ExpressionId} {node : ExpressionNode}
    (found : source.lookupExpression? id = some node) :
    evalExpression ⟨program, context, evidence, source, environment⟩ id = (do
      let owned ← require (ownedRequirements? node.requirements node.coercions)
        (.failed "requirement layout")
      let raw ← evalForm ⟨program, context, evidence, source, environment⟩ owned node.form
      evalCoercions node.coercions raw) := by
  rw [evalExpression.eq_1, expressionStep]
  simp only [found, require_some, pure_bind]

theorem evalForm_literal (frame : Frame) (owned : List RequirementId)
    (literal : Syntax.CoreLiteralValue) :
    evalForm frame owned (.literal literal) = (do
      test owned.isEmpty (.failed "requirement layout")
      require (literalValue? literal) (.failed "literal")) := by
  rw [evalForm.eq_1]
  rfl

theorem evalForm_stringPrim (frame : Frame) (owned : List RequirementId) (op : StringPrim)
    (arguments : List ExpressionId) :
    evalForm frame owned (.stringPrim op arguments) = (do
      test owned.isEmpty (.failed "requirement layout")
      let values ← evalExpressions frame arguments
      applyStringPrim op values) := by
  rw [evalForm.eq_1]
  rfl

/-- Common outcome equation, including inputs outside the primitive's domain. -/
theorem applyStringPrim_outcome (op : StringPrim) (values : List Value) (h : Heap) :
    (applyStringPrim op values).outcome h =
      match (motive := _ → Option (Except Stop Value × Heap))
          Dynamic.StringPrim.run? op values h with
      | some (.value value after) => some (.ok value, after)
      | some (.fault reason after) => some (.error (.fault reason), after)
      | none => some (.error (.refused (.failed "string primitive domain")), h) := by
  simp only [applyStringPrim, EvalM.outcome_bind, EvalM.outcome_get]
  cases Dynamic.StringPrim.run? op values h with
  | some result => cases result <;> rfl
  | none => rfl

theorem applyStringPrim_literal (bytes : Evm.Bytes) :
    applyStringPrim (.literal bytes) [] = pure (.string bytes) := rfl

theorem applyStringPrim_concat (a b : Evm.Bytes) :
    applyStringPrim .concat [.string a, .string b] = pure (.string (a ++ b)) := rfl

theorem applyStringPrim_length (bytes : Evm.Bytes) :
    applyStringPrim .length [.string bytes] = pure (.word (Core.Word.ofNatModulo bytes.length)) := rfl

theorem applyStringPrim_keccak (bytes : Evm.Bytes) :
    applyStringPrim .keccak [.string bytes] = pure (.word (Evm.hashBytes bytes)) := rfl

theorem applyStringPrim_keccakWord (word : Core.Word) :
    applyStringPrim .keccakWord [.word word] = pure (.word (Evm.hashBytes (Evm.wordBytes word))) := rfl

/-- Supply the allocator result from a concrete execution or from `StringMemory.allocationLayout`. -/
theorem applyStringPrim_allocWord (bytes : Evm.Bytes) (h : Heap) :
    (applyStringPrim .allocWord [.string bytes]).outcome h =
      match (motive := _ → Option (Except Stop Value × Heap))
          Evm.StringMemory.allocWord bytes h.evm with
      | .next (some p) state => some (.ok (.word p), {h with evm := state})
      | .halt why state => some (.error (.fault (.halted why)), {h with evm := state})
      | _ => some (.error (.refused (.failed "string primitive domain")), h) := by
  rw [applyStringPrim_outcome, Dynamic.StringPrim.run?]
  cases Evm.StringMemory.allocWord bytes h.evm with
  | next value state => cases value <;> rfl
  | halt | refused => rfl

/-- Revert with the original bytes and the heap after all padded scratch-word stores. -/
theorem applyStringPrim_revert (bytes : Evm.Bytes) (h : Heap) :
    (applyStringPrim .revert [.string bytes]).outcome h =
      if bytes.length < Core.wordModulus then
        some (.error (.fault (.halted (.revert bytes))), {h with evm := Evm.StringMemory.revertState bytes h.evm})
      else some (.error (.refused (.failed "string primitive domain")), h) := by
  rw [applyStringPrim_outcome]
  by_cases fits : bytes.length < Core.wordModulus
  · rw [ite_eq_left fits, Dynamic.StringPrim.revert_halts (Evm.StringMemory.revertBytes?_eq bytes h.evm fits)]
  · rw [ite_eq_right fits, Dynamic.StringPrim.revert_unrepresentable (Nat.le_of_not_lt fits)]

theorem evalForm_integerLiteral (frame : Frame) (owned : List RequirementId)
    (literal : Syntax.CoreLiteralValue) (resolution : IntegerLiteralResolution) :
    evalForm frame owned (.integerLiteral literal resolution) =
      evalIntegerLiteral frame owned literal resolution := by
  rw [evalForm.eq_1]
  rfl

/-- A literal of a type's `fromInteger`: with a constant, the constant; at a builtin integer type,
its value as `integerLiteral` constructs it; otherwise the body of the `fromInteger` its
requirement selects, on the literal's integer. -/
theorem evalForm_fromIntegerLiteral (frame : Frame) (owned : List RequirementId)
    (literal : Syntax.CoreLiteralValue) (resolution : IntegerLiteralResolution) :
    evalForm frame owned (.fromIntegerLiteral literal resolution) =
      (match resolution.constant with
      | some constant => do
          test (decide (owned = [resolution.requirement])) (.failed "requirement layout")
          test (!integerLiteralCarrier resolution.targetType)
            (.failed "a constant at a builtin integer type")
          test (constantHasType frame.context constant resolution.targetType)
            (.failed "a constant of another type")
          pure constant.toValue
      | none =>
      match integerLiteralValue? literal resolution with
      | some _ => evalIntegerLiteral frame owned literal resolution
      | none => do
          test (decide (owned = [resolution.requirement])) (.failed "requirement layout")
          test (!integerLiteralCarrier resolution.targetType)
            (.notCovered "literal outside a builtin integer type")
          let integer ← require (literalInteger? literal resolution.rawValue) (.failed "literal")
          let selected ← require
            (selectFromInteger? frame.program frame.context frame.evidence
              resolution.requirement resolution.targetType)
            (.notCovered "fromInteger selection")
          invokeBody frame.program selected.1 selected.2 [.integer integer]) := by
  rw [evalForm.eq_1]
  rfl

/-- `Int.fromInteger(argument)`: at a builtin integer type, the builtin's conversion of the
argument's integer; otherwise the body of the `fromInteger` its requirement selects, on it. -/
theorem evalForm_fromInteger (frame : Frame) (owned : List RequirementId)
    (argument : ExpressionId) (target : TypeSystem.Ty) :
    evalForm frame owned (.fromInteger argument target) = (do
      let requirement ← require owned.head? (.failed "requirement layout")
      test (decide (owned = [requirement])) (.failed "requirement layout")
      if integerLiteralCarrier target then do
        test (requirementProves frame.context requirement
            (ProgramSignatures.builtinIntPredicate target)) (.failed "Int.fromInteger evidence")
        let value ← evalExpression frame argument
        let integer ← require (integerOf? value) (.failed "the argument of Int.fromInteger")
        require (integerConversion? target integer)
          (.failed "an integer outside the range of Int.fromInteger's type")
      else do
        let value ← evalExpression frame argument
        let integer ← require (integerOf? value) (.failed "the argument of Int.fromInteger")
        let selected ← require
          (selectFromInteger? frame.program frame.context frame.evidence requirement target)
          (.notCovered "fromInteger selection")
        invokeBody frame.program selected.1 selected.2 [.integer integer]) := by
  rw [evalForm.eq_1]
  rfl

theorem evalForm_reference (frame : Frame) (owned : List RequirementId) (name : String)
    (resolution : ReferenceResolution) :
    evalForm frame owned (.reference name resolution) =
      evalReference frame owned resolution := by
  rw [evalForm.eq_1]
  rfl

theorem evalForm_group (frame : Frame) (owned : List RequirementId) (inner : ExpressionId) :
    evalForm frame owned (.group inner) = (do
      test owned.isEmpty (.failed "requirement layout")
      evalExpression frame inner) := by
  rw [evalForm.eq_1]
  rfl

theorem evalForm_tuple (frame : Frame) (owned : List RequirementId)
    (elements : List ExpressionId) :
    evalForm frame owned (.tuple elements) = (do
      test owned.isEmpty (.failed "requirement layout")
      let values ← evalExpressions frame elements
      pure (packValues values)) := by
  rw [evalForm.eq_1]
  rfl

theorem evalForm_unary (frame : Frame) (owned : List RequirementId)
    (operator : Syntax.UnaryOp) (operand : ExpressionId) :
    evalForm frame owned (.unary operator operand) = (do
      test owned.isEmpty (.notCovered "operator method")
      let input ← evalExpression frame operand
      require (unaryValue? (operandType? frame.source operand) operator input)
        (.notCovered "unary operator on this value")) := by
  rw [evalForm.eq_1]
  rfl

theorem evalForm_binary (frame : Frame) (owned : List RequirementId)
    (left : ExpressionId) (operator : Syntax.BinaryOp) (right : ExpressionId) :
    evalForm frame owned (.binary left operator right) = (do
      test owned.isEmpty (.notCovered "operator method")
      let leftValue ← evalExpression frame left
      match shortCircuit? operator leftValue with
      | some result => pure result
      | none => do
          test (evaluatesRight operator leftValue) (.failed "left operand of a lazy operator")
          let rightValue ← evalExpression frame right
          applyBinary (operandType? frame.source left) operator leftValue rightValue) := by
  rw [evalForm.eq_1]
  rfl

theorem evalForm_conditional (frame : Frame) (owned : List RequirementId)
    (condition thenBranch elseBranch : ExpressionId) :
    evalForm frame owned (.conditional condition thenBranch elseBranch) = (do
      test owned.isEmpty (.failed "requirement layout")
      let chosen ← evalExpression frame condition
      match chosen with
      | .bool true => evalExpression frame thenBranch
      | .bool false => evalExpression frame elseBranch
      | _ => refuse (.failed "condition")) := by
  rw [evalForm.eq_1]
  rfl

theorem evalForm_constructor (frame : Frame) (owned : List RequirementId)
    (instantiation : DataConstructorInstantiation) (arguments : List ExpressionId) :
    evalForm frame owned (.constructor instantiation arguments) = (do
      test owned.isEmpty (.failed "requirement layout")
      test (constructorInstantiationValid frame.context instantiation)
        (.failed "constructor instantiation")
      let values ← evalExpressions frame arguments
      pure (.constructed instantiation values)) := by
  rw [evalForm.eq_1]
  rfl

theorem evalForm_member (frame : Frame) (owned : List RequirementId) (base : ExpressionId)
    (name : String) (index : Nat) :
    evalForm frame owned (.member base name index) = (do
      test owned.isEmpty (.failed "requirement layout")
      let value ← evalExpression frame base
      match value with
      | .constructed _ arguments => require arguments[index]? (.failed "member index")
      | _ => refuse (.failed "member base")) := by
  rw [evalForm.eq_1]
  rfl

theorem evalForm_proxy (frame : Frame) (owned : List RequirementId) (inner : TypeSystem.Ty) :
    evalForm frame owned (.proxy inner) = (do
      test owned.isEmpty (.failed "requirement layout")
      pure (.proxy inner)) := by
  rw [evalForm.eq_1]
  rfl

/-- A lambda: a copy of the frame's environment, and the closure that holds it. -/
theorem evalForm_lambda (frame : Frame) (owned : List RequirementId)
    (parameters : List TypedBinder) (returnType : TypeSystem.Ty) (body : List StatementId) :
    evalForm frame owned (.lambda parameters returnType body) = (do
      test owned.isEmpty (.failed "requirement layout")
      let captured ← copyEnvironment frame.source frame.environment
      pure (.closure {
        parameters := parameters, resultType := returnType, body := body, source := frame.source,
        captured := captured, context := frame.context, evidence := frame.evidence })) := by
  rw [evalForm.eq_1]
  rfl

theorem evalForm_builtinCall (frame : Frame) (owned : List RequirementId)
    (callee : ExpressionId) (arguments : List ExpressionId) (function : BuiltinFunctionId) :
    evalForm frame owned (.call callee arguments (.builtinFunction function)) = (do
      test owned.isEmpty (.failed "requirement layout")
      let values ← evalExpressions frame arguments
      applyBuiltin function values) := by
  rw [evalForm.eq_1]
  rfl

/-- Rewrite a direct call at its declaration boundary, before selecting a body. -/
theorem evalForm_directApply {program : SourceSemantics.Program}
    {context : SourceSemantics.Context} {evidence : EvidenceEnvironment} {source : TypedSource}
    {environment : Environment} {owned : List RequirementId} {callee : ExpressionId}
    {arguments : List ExpressionId} {instantiation : DeclarationInstantiation}
    {calleeNode : ExpressionNode} {calleeEvidence : EvidenceEnvironment}
    (found : source.lookupExpression? callee = some calleeNode)
    (direct : directCallee calleeNode instantiation = true)
    (valid : declarationInstantiationValid context instantiation = true)
    (produces : produceEnvironment? context evidence owned instantiation.predicates =
      some calleeEvidence) :
    evalForm ⟨program, context, evidence, source, environment⟩ owned
        (.call callee arguments (.declaration instantiation)) = (do
      let values ← evalExpressions ⟨program, context, evidence, source, environment⟩ arguments
      applyFunction program instantiation calleeEvidence values) := by
  rw [evalForm.eq_1, formStep]
  simp only [found, direct, valid, produces, require_some, test_true, pure_bind, applyFunction]

/-- A direct call whose callee node, dictionary and instance are known: its arguments, then
the body of the instance. -/
theorem evalForm_directCall {program : SourceSemantics.Program}
    {context : SourceSemantics.Context} {evidence : EvidenceEnvironment} {source : TypedSource}
    {environment : Environment}
    {owned : List RequirementId} {callee : ExpressionId} {arguments : List ExpressionId}
    {instantiation : DeclarationInstantiation} {calleeNode : ExpressionNode}
    {calleeEvidence : EvidenceEnvironment} {bodyInstance : BodyInstance}
    (found : source.lookupExpression? callee = some calleeNode)
    (direct : directCallee calleeNode instantiation = true)
    (valid : declarationInstantiationValid context instantiation = true)
    (produces : produceEnvironment? context evidence owned instantiation.predicates =
      some calleeEvidence)
    (instantiates : functionInstance? program instantiation = some bodyInstance) :
    evalForm ⟨program, context, evidence, source, environment⟩ owned
        (.call callee arguments (.declaration instantiation)) = (do
      let values ← evalExpressions ⟨program, context, evidence, source, environment⟩ arguments
      invokeBody program bodyInstance calleeEvidence values) := by
  rw [evalForm_directApply found direct valid produces]
  simp only [applyFunction, instantiates, require_some, pure_bind]

theorem evalForm_indirectCall (frame : Frame) {callee : ExpressionId}
    {arguments : List ExpressionId} {metadata : IndirectCallResolution}
    (noCoercions : metadata.argumentCoercions = [])
    (arity : arguments.length = metadata.argumentCount) :
    evalForm frame [] (.call callee arguments (.indirect metadata)) = (do
      let callable ← evalExpression frame callee
      test (appliedCallable callable) (.notCovered "callable value")
      let values ← evalExpressions frame arguments
      test (decide (values.length = metadata.argumentCount)) (.failed "argument count")
      applyValue frame.program callable values) := by
  rw [evalForm.eq_1, formStep]
  simp only [noCoercions, arity, List.isEmpty_nil, decide_true, test_true, pure_bind]
  rfl

theorem evalForm_methodCall {program : SourceSemantics.Program}
    {context : SourceSemantics.Context} {evidence : EvidenceEnvironment} {source : TypedSource}
    {environment : Environment}
    {owned : List RequirementId} {trait : Resolved.DeclarationId} {method : String}
    {typeArguments : List TypeSystem.Ty} {arguments : List ExpressionId}
    {calleeEvidence : EvidenceEnvironment} {bodyInstance : BodyInstance}
    (selected : selectMethod? program context evidence method typeArguments owned =
      some (bodyInstance, calleeEvidence)) :
    evalForm ⟨program, context, evidence, source, environment⟩ owned
        (.methodCall trait method typeArguments arguments) = (do
      let values ← evalExpressions ⟨program, context, evidence, source, environment⟩ arguments
      invokeBody program bodyInstance calleeEvidence values) := by
  rw [evalForm.eq_1, formStep]
  simp only [selected, require_some, pure_bind]

theorem evalExpressions_nil (frame : Frame) : evalExpressions frame [] = pure [] := by
  rw [evalExpressions.eq_1, expressionsStep]

theorem evalExpressions_cons (frame : Frame) (id : ExpressionId) (rest : List ExpressionId) :
    evalExpressions frame (id :: rest) = (do
      let value ← evalExpression frame id
      let values ← evalExpressions frame rest
      pure (value :: values)) := by
  rw [evalExpressions.eq_1, expressionsStep]

/-! ## Unfolding: statements -/

theorem evalStatement_of_lookup {program : SourceSemantics.Program}
    {context : SourceSemantics.Context} {evidence : EvidenceEnvironment} {source : TypedSource}
    {environment : Environment}
    {id : StatementId} {node : StatementNode}
    (found : source.lookupStatement? id = some node) :
    evalStatement ⟨program, context, evidence, source, environment⟩ id =
      evalStatementForm ⟨program, context, evidence, source, environment⟩ node.form := by
  rw [evalStatement.eq_1, statementStep, evalStatementForm]
  simp only [found, require_some, pure_bind]
  rfl

/-- Rewrite a completed assembly statement using a block equation at any witness fuel. -/
theorem evalStatementForm_assembly_done (frame : Frame) {locals block before locations words
    fuel source state}
    (resolved : assemblyLocals? frame.environment locals = some locations)
    (reads : assemblyReads? before locations = some words)
    (run : block.run fuel (assemblySource words) before.evm = Evm.Yul.Outcome.done source state) :
    (evalStatementForm frame (.assembly locals block)).outcome before =
      some (.ok (frame.context, .fallthrough frame.environment), assemblyAfter reads source state) := by
  rw [evalStatementForm, statementFormStep, EvalM.outcome_bind,
    evalAssembly_done resolved reads run]
  rfl

/-- On a frame-ending block the statement keeps the initial cells and the halted EVM state. -/
theorem evalStatementForm_assembly_halt (frame : Frame) {locals block before locations words
    fuel reason state}
    (resolved : assemblyLocals? frame.environment locals = some locations)
    (reads : assemblyReads? before locations = some words)
    (run : block.run fuel (assemblySource words) before.evm = Evm.Yul.Outcome.halt reason state) :
    (evalStatementForm frame (.assembly locals block)).outcome before =
      some (.error (.fault (.halted reason)), { before with evm := state }) := by
  rw [evalStatementForm, statementFormStep, EvalM.outcome_bind,
    evalAssembly_halt resolved reads run]

/-- A `let` without an initializer, whose extended context is known. -/
theorem evalStatementForm_letUninitialized {program : SourceSemantics.Program}
    {context : SourceSemantics.Context} {evidence : EvidenceEnvironment} {source : TypedSource}
    {environment : Environment}
    {binder : TypedBinder} {extended : SourceSemantics.Context}
    (extends_ : extendBinder? source.owner context binder = some extended) :
    evalStatementForm ⟨program, context, evidence, source, environment⟩ (.letDecl binder none) =
      (do
        let location ← allocate binder.scheme.body none
        pure (extended, .fallthrough ((binder.id, location) :: environment))) := by
  rw [evalStatementForm, statementFormStep]
  simp only [extends_, require_some, pure_bind]

/-- A `let` with an initializer, whose extended context is known. -/
theorem evalStatementForm_letInitialized {program : SourceSemantics.Program}
    {context : SourceSemantics.Context} {evidence : EvidenceEnvironment} {source : TypedSource}
    {environment : Environment}
    {binder : TypedBinder} {initializer : ExpressionId} {extended : SourceSemantics.Context}
    (extends_ : extendBinder? source.owner context binder = some extended) :
    evalStatementForm ⟨program, context, evidence, source, environment⟩
        (.letDecl binder (some initializer)) = (do
      let value ← evalExpression ⟨program, context, evidence, source, environment⟩ initializer
      let location ← allocate binder.scheme.body (some value)
      pure (extended, .fallthrough ((binder.id, location) :: environment))) := by
  rw [evalStatementForm, statementFormStep]
  simp only [extends_, require_some, pure_bind]

theorem evalStatementForm_returnUnit (frame : Frame) :
    evalStatementForm frame (.returnStmt none) = pure (frame.context, .returned .unit) := by
  rw [evalStatementForm, statementFormStep]

theorem evalStatementForm_returnValue (frame : Frame) (expression : ExpressionId) :
    evalStatementForm frame (.returnStmt (some expression)) = (do
      let value ← evalExpression frame expression
      pure (frame.context, .returned value)) := by
  rw [evalStatementForm, statementFormStep]

theorem evalStatementForm_expression (frame : Frame) (expression : ExpressionId)
    (semicolon : Bool) :
    evalStatementForm frame (.expression expression semicolon) = (do
      let _ ← evalExpression frame expression
      pure (frame.context, .fallthrough frame.environment)) := by
  rw [evalStatementForm, statementFormStep]

theorem evalStatementForm_assign (frame : Frame) (assignment : AssignmentResolution)
    (rhs : ExpressionId) :
    evalStatementForm frame (.assignValue assignment .equal rhs) = (do
      let target ← resolveLocal frame assignment.target
      let value ← evalExpression frame rhs
      writeLocal target.1 target.2.type value
      pure (frame.context, .fallthrough frame.environment)) := by
  rw [evalStatementForm, statementFormStep]
  simp only [decide_true, test_true, pure_bind]

theorem evalStatementForm_ifThen (frame : Frame) (condition : ExpressionId)
    (thenBody : List StatementId) (elseBody : Option (List StatementId)) :
    evalStatementForm frame (.ifThen condition thenBody elseBody) = (do
      let chosen ← evalExpression frame condition
      match chosen, elseBody with
      | .bool true, _ => do
          let result ← evalStatements frame thenBody
          pure (leave frame result)
      | .bool false, some body => do
          let result ← evalStatements frame body
          pure (leave frame result)
      | .bool false, none => pure (frame.context, .fallthrough frame.environment)
      | _, _ => refuse (.failed "condition")) := by
  rw [evalStatementForm]
  rfl

theorem evalStatementForm_block (frame : Frame) (body : List StatementId) :
    evalStatementForm frame (.block body) = (do
      let result ← evalStatements frame body
      pure (leave frame result)) := by
  rw [evalStatementForm, statementFormStep]

/-- A `match` whose scrutinee node is known: the scrutinee, its hidden cell, then the branch
that `selectCase?` selects. -/
theorem evalStatementForm_match {program : SourceSemantics.Program}
    {context : SourceSemantics.Context} {evidence : EvidenceEnvironment} {source : TypedSource}
    {environment : Environment}
    {resolution : MatchResolution} {scrutineeNode : ExpressionNode}
    (found : source.lookupExpression? resolution.scrutinee = some scrutineeNode) :
    evalStatementForm ⟨program, context, evidence, source, environment⟩
        (.matchWith resolution) = (do
      let scrutinee ← evalExpression ⟨program, context, evidence, source, environment⟩
        resolution.scrutinee
      let _ ← allocate scrutineeNode.type (some scrutinee)
      match selectCase? context scrutinee resolution.cases resolution.defaultBody with
      | some (.arm body bindings) => do
          let armContext ← require
            (extendBinders? source.owner context (bindings.map Prod.fst))
            (.notCovered "binders of a pattern")
          let armEnvironment ← allocateBinders environment (bindings.map Prod.fst)
            (bindings.map Prod.snd)
          let result ← evalStatements ⟨program, armContext, evidence, source, armEnvironment⟩
            body
          pure (leave ⟨program, context, evidence, source, environment⟩ result)
      | some (.default body) => do
          let result ← evalStatements ⟨program, context, evidence, source, environment⟩ body
          pure (leave ⟨program, context, evidence, source, environment⟩ result)
      | some .noBranch => pure (context, .fallthrough environment)
      | none => refuse (.notCovered "pattern")) := by
  rw [evalStatementForm, statementFormStep]
  simp only [found, require_some, pure_bind]
  rfl

theorem evalStatementForm_forLoop (frame : Frame) (initializer : List ForItemForm)
    (condition : ExpressionId) (post : List ForItemForm) (body : List StatementId) :
    evalStatementForm frame (.forLoop initializer condition post body) = (do
      let loop ← evalForItems frame initializer
      let result ← evalLoop
        ⟨frame.program, loop.1, frame.evidence, frame.source, loop.2⟩ condition post body
      pure (leave frame result)) := by
  rw [evalStatementForm, statementFormStep]

theorem evalStatementForm_whileLoop (frame : Frame) (condition : ExpressionId)
    (body : List StatementId) :
    evalStatementForm frame (.whileLoop condition body) = (do
      let result ← evalLoop frame condition [] body
      pure (leave frame result)) := by
  rw [evalStatementForm, statementFormStep]

theorem evalStatementForm_break (frame : Frame) :
    evalStatementForm frame .breakStmt = pure (frame.context, .breaking frame.environment) := by
  rw [evalStatementForm, statementFormStep]

theorem evalStatementForm_continue (frame : Frame) :
    evalStatementForm frame .continueStmt =
      pure (frame.context, .continuing frame.environment) := by
  rw [evalStatementForm, statementFormStep]

theorem evalStatements_nil (frame : Frame) :
    evalStatements frame [] = pure (frame.context, .fallthrough frame.environment) := by
  rw [evalStatements.eq_1, statementsStep]

theorem evalStatements_cons (frame : Frame) (id : StatementId) (rest : List StatementId) :
    evalStatements frame (id :: rest) = (do
      let result ← evalStatement frame id
      match result.2 with
      | .fallthrough next =>
          evalStatements ⟨frame.program, result.1, frame.evidence, frame.source, next⟩ rest
      | _ => pure result) := by
  rw [evalStatements.eq_1]
  rfl

theorem evalFunctionStatements_nil (frame : Frame) :
    evalFunctionStatements frame [] =
      pure (frame.context, .fallthrough frame.environment) := by
  rw [evalFunctionStatements.eq_1, functionStatementsStep]

/-- The last statement of a function, whose node is known. -/
theorem evalFunctionStatements_last {program : SourceSemantics.Program}
    {context : SourceSemantics.Context} {evidence : EvidenceEnvironment} {source : TypedSource}
    {environment : Environment}
    {id : StatementId} {node : StatementNode}
    (found : source.lookupStatement? id = some node) :
    evalFunctionStatements ⟨program, context, evidence, source, environment⟩ [id] =
      (match node.form with
      | .expression expression false => do
          let value ← evalExpression ⟨program, context, evidence, source, environment⟩
            expression
          pure (context, .returned value)
      | _ => evalStatement ⟨program, context, evidence, source, environment⟩ id) := by
  rw [evalFunctionStatements.eq_1, functionStatementsStep]
  simp only [found, require_some, pure_bind]
  rfl

theorem evalFunctionStatements_cons (frame : Frame) (id following : StatementId)
    (rest : List StatementId) :
    evalFunctionStatements frame (id :: following :: rest) = (do
      let result ← evalStatement frame id
      match result.2 with
      | .fallthrough next =>
          evalFunctionStatements
            ⟨frame.program, result.1, frame.evidence, frame.source, next⟩ (following :: rest)
      | _ => pure result) := by
  rw [evalFunctionStatements.eq_1]
  rfl

/-! ## Unfolding: loops -/

theorem evalForItems_nil (frame : Frame) :
    evalForItems frame [] = pure (frame.context, frame.environment) := by
  rw [evalForItems, forItemsStep]

theorem evalForItems_cons (frame : Frame) (item : ForItemForm) (items : List ForItemForm) :
    evalForItems frame (item :: items) = (do
      let result ← evalForItem frame item
      evalForItems ⟨frame.program, result.1, frame.evidence, frame.source, result.2⟩ items) := by
  rw [evalForItems, forItemsStep]
  rfl

/-- A `let` without an initializer among a header's items, whose extended context is known. -/
theorem evalForItem_letUninitialized {program : SourceSemantics.Program}
    {context : SourceSemantics.Context} {evidence : EvidenceEnvironment} {source : TypedSource}
    {environment : Environment}
    {binder : TypedBinder} {extended : SourceSemantics.Context}
    (extends_ : extendBinder? source.owner context binder = some extended) :
    evalForItem ⟨program, context, evidence, source, environment⟩ (.letDecl binder none) = (do
      let location ← allocate binder.scheme.body none
      pure (extended, (binder.id, location) :: environment)) := by
  rw [evalForItem, forItemStep]
  simp only [extends_, require_some, pure_bind]

/-- A `let` with an initializer among a header's items, whose extended context is known. -/
theorem evalForItem_letInitialized {program : SourceSemantics.Program}
    {context : SourceSemantics.Context} {evidence : EvidenceEnvironment} {source : TypedSource}
    {environment : Environment}
    {binder : TypedBinder} {initializer : ExpressionId} {extended : SourceSemantics.Context}
    (extends_ : extendBinder? source.owner context binder = some extended) :
    evalForItem ⟨program, context, evidence, source, environment⟩
        (.letDecl binder (some initializer)) = (do
      let value ← evalExpression ⟨program, context, evidence, source, environment⟩ initializer
      let location ← allocate binder.scheme.body (some value)
      pure (extended, (binder.id, location) :: environment)) := by
  rw [evalForItem, forItemStep]
  simp only [extends_, require_some, pure_bind]

theorem evalForItem_expression (frame : Frame) (expression : ExpressionId) :
    evalForItem frame (.expression expression) = (do
      let _ ← evalExpression frame expression
      pure (frame.context, frame.environment)) := by
  rw [evalForItem, forItemStep]

theorem evalForItem_assign (frame : Frame) (assignment : AssignmentResolution)
    (rhs : ExpressionId) :
    evalForItem frame (.assignValue assignment .equal rhs) = (do
      let target ← resolveLocal frame assignment.target
      let value ← evalExpression frame rhs
      writeLocal target.1 target.2.type value
      pure (frame.context, frame.environment)) := by
  rw [evalForItem, forItemStep]
  simp only [decide_true, test_true, pure_bind]

/-- One round of a loop: the condition, the body, the post items and the loop again. A proof
rewrites with it once for each round it reasons about; as a `simp` lemma it would unfold the
loop inside its own right side without end. -/
theorem evalLoop_round (frame : Frame) (condition : ExpressionId) (post : List ForItemForm)
    (body : List StatementId) :
    evalLoop frame condition post body = (do
      let chosen ← evalExpression frame condition
      match chosen with
      | .bool false => pure (frame.context, .fallthrough frame.environment)
      | .bool true => do
          let result ← evalStatements frame body
          match result.2 with
          | .fallthrough _ => do
              let _ ← evalForItems frame post
              evalLoop frame condition post body
          | .continuing _ => do
              let _ ← evalForItems frame post
              evalLoop frame condition post body
          | .breaking _ => pure (frame.context, .fallthrough frame.environment)
          | .returned value => pure (frame.context, .returned value)
          | .fault _ => refuse (.failed "outcome of a body")
      | _ => refuse (.failed "condition")) := by
  conv => lhs; rw [evalLoop.eq_1]
  rfl

/-! ## Unfolding: bodies -/

/-- A body whose dictionary covers it and whose roots and context with its parameters are
known: the parameters' cells, then the statements. -/
theorem invokeBody_of_facts {program : SourceSemantics.Program} {bodyInstance : BodyInstance}
    {evidence : EvidenceEnvironment} {arguments : List Value} {roots : List StatementId}
    {lexicalContext : SourceSemantics.Context}
    (covers : evidenceCovers bodyInstance.context evidence = true)
    (rootsFound : statementRoots? bodyInstance.source.roots = some roots)
    (extends_ : extendBinders? bodyInstance.source.owner bodyInstance.context
      bodyInstance.source.inputs = some lexicalContext) :
    invokeBody program bodyInstance evidence arguments = (do
      let environment ← allocateBinders [] bodyInstance.source.inputs arguments
      let result ← evalFunctionStatements
        ⟨program, lexicalContext, evidence, bodyInstance.source, environment⟩ roots
      match result.2 with
      | .returned value => pure value
      | .fallthrough _ => do
          test (decide (bodyInstance.resultType = .unit)) (.failed "result of a body")
          pure .unit
      | _ => refuse (.notCovered "control leaving a body")) := by
  rw [invokeBody.eq_1, bodyStep, covers, rootsFound, extends_]
  simp only [require_some, test_true, pure_bind]
  rfl

/-- A closure whose frame and parameters' context are known: on as many arguments as it has
parameters, a copy of the captured environment, the parameters' cells, then the body. The
closure is written out by its parts, so that the two facts about its lambda give it. The arity
test stays, for a run to decide from the two lists' lengths whatever the arguments hold. -/
theorem closureStep_of_facts {program : SourceSemantics.Program}
    {parameters : List TypedBinder} {resultType : TypeSystem.Ty} {body : List StatementId}
    {source : TypedSource} {captured : Environment} {context : SourceSemantics.Context}
    {evidence : EvidenceEnvironment} {callContext : SourceSemantics.Context}
    {arguments : List Value}
    (frameOK : closureFrameOK program context evidence source.owner = true)
    (extends_ : extendBinders? source.owner context parameters = some callContext) :
    closureStep evalFunctionStatements program
        ⟨parameters, resultType, body, source, captured, context, evidence⟩ arguments =
      if parameters.length = arguments.length then do
        let entry ← copyEnvironment source captured
        let environment ← allocateBinders entry parameters arguments
        let result ← evalFunctionStatements
          ⟨program, callContext, evidence, source, environment⟩ body
        match result.2 with
        | .returned value => pure value
        | .fallthrough _ => do
            test (decide (resultType = .unit)) (.failed "result of a closure")
            pure .unit
        | _ => refuse (.notCovered "control leaving a closure")
      else fault (.argumentArityMismatch parameters.length arguments.length) := by
  simp only [closureStep, frameOK, extends_, require_some, test_true, pure_bind]
  rfl

/-- The function of an instantiation whose instance is known. -/
theorem applyFunction_of_instance {program : SourceSemantics.Program}
    {instantiation : DeclarationInstantiation} {bodyInstance : BodyInstance}
    (instantiates : functionInstance? program instantiation = some bodyInstance)
    (evidence : EvidenceEnvironment) (arguments : List Value) :
    applyFunction program instantiation evidence arguments =
      invokeBody program bodyInstance evidence arguments := by
  rw [applyFunction, instantiates, require_some, pure_bind]

end Solcore.Prove.Eval
