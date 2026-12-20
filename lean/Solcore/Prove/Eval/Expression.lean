import Solcore.Prove.Eval.Monad
import Solcore.Prove.Eval.Evidence
import Solcore.Prove.Eval.Static
import Solcore.Prove.Eval.Primitive
import Solcore.Prove.Eval.Method

/-!
# The steps of expressions

One step of the evaluator at an expression occurrence, at an expression form and at a list of
occurrences, each a function of the evaluator's own functions, which `Evaluator` ties into a
fixed point. Main declarations: `Frame`, `expressionStep`, `formStep`, `expressionsStep`, and
the steps without recursion with what their runs show.

Covered: literals, string primitives, resolved integer literals at the builtin integer types, a
literal at a closed program type as the constant its `fromInteger` gave at compile time and, for a
literal with no constant, its `fromInteger` on the literal's integer (`selectFromInteger?`),
references to locals, declarations and builtins, groups, tuples, unary and binary operators with
their primitive and fixed-width meanings, conditionals, constructors, members, proxies, lambdas,
calls of a builtin function, direct calls of a function, calls of a trait's method by its name
and indirect calls of a function's value, a builtin's or a closure without argument coercions.
Refused with `Refusal.notCovered`: coercions, operator methods, generalized locals, indexing,
memory arrays, a method call whose selection `selectMethod?` does not find, and a literal with no
constant whose `fromInteger` `selectFromInteger?` does not find.

A binary operator can panic, a builtin function can fault, and a string memory operation
can halt with the EVM state it reached.
-/

set_option autoImplicit false

namespace Solcore.Prove.Eval

open Solcore.Frontend
open Solcore.Frontend.SourceInference
open Solcore.SourceSemantics
open Solcore.SourceSemantics.Dynamic

/-- The indices of the expression judgments, apart from the heap. -/
structure Frame where
  program : SourceSemantics.Program
  context : SourceSemantics.Context
  evidence : EvidenceEnvironment
  source : TypedSource
  environment : Environment

/-! ## Steps without recursion -/

/-- Run a node's coercion path on the value of its form. Only the empty path is covered. -/
def evalCoercions (coercions : List CoercionStep) (raw : Value) : EvalM Value :=
  match coercions with
  | [] => pure raw
  | _ :: _ => refuse (.notCovered "coercion")

/-- A reference to a local: its cell's value, or the empty mapping that a mapping's cell
without a value is given at its first use. -/
def evalLocal (frame : Frame) (binder : Resolved.LocalId) : EvalM Value := do
  let location ← require (lookupLocal? frame.environment binder) (.failed "local binding")
  let heap ← get
  let cell ← require (readCell? heap location) (.failed "local cell")
  test cell.generalized.isNone (.notCovered "generalized local")
  match cell.value with
  | some value => pure value
  | none =>
      match cell.type with
      | .mapping keyType valueType => do
          let after ← require
            (writeValue? heap location (some (.mapping keyType valueType [])))
            (.failed "cell write")
          set after
          pure (.mapping keyType valueType [])
      | _ => refuse (.notCovered "local without a value")

/-- A reference, by its resolution. A declaration's value holds the dictionary that its owned
requirements produce. -/
def evalReference (frame : Frame) (owned : List RequirementId) :
    ReferenceResolution → EvalM Value
  | .local binder => do
      test owned.isEmpty (.failed "requirement layout")
      evalLocal frame binder
  | .declaration instantiation => do
      test (declarationInstantiationValid frame.context instantiation)
        (.failed "declaration instantiation")
      let produced ← require
        (produceEnvironment? frame.context frame.evidence owned instantiation.predicates)
        (.failed "declaration evidence")
      pure (.global ⟨instantiation, produced⟩)
  | .builtinFunction function => do
      test owned.isEmpty (.failed "requirement layout")
      pure (.builtin ⟨function⟩)
  | .builtinBoolean value => do
      test owned.isEmpty (.failed "requirement layout")
      pure (.bool value)

/-- A resolved integer literal at a builtin integer type. -/
def evalIntegerLiteral (frame : Frame) (owned : List RequirementId)
    (literal : Syntax.CoreLiteralValue) (resolution : IntegerLiteralResolution) :
    EvalM Value := do
  test (decide (owned = [resolution.requirement])) (.failed "requirement layout")
  test
    (requirementProves frame.context resolution.requirement
      (ProgramSignatures.builtinIntPredicate resolution.targetType))
    (.failed "literal evidence")
  require (integerLiteralValue? literal resolution)
    (.notCovered "literal outside a builtin integer type")

/-- Whether a type is a carrier of an integer literal itself: `word`, `integer` or one of the
fixed-width integer types (`TypeSystem.Ty.IntegerLiteralCarrier`). -/
def integerLiteralCarrier : TypeSystem.Ty → Bool
  | .constructor (.builtin .word) => true
  | .constructor (.builtin .integer) => true
  | .constructor (.builtin (.fixed _)) => true
  | _ => false

theorem integerLiteralCarrier_sound {type : TypeSystem.Ty}
    (refused : integerLiteralCarrier type = false) : ¬ type.IntegerLiteralCarrier := by
  rintro (rfl | rfl | ⟨_, rfl⟩) <;> cases refused

/-- The integer of an `integer` value. -/
def integerOf? : Value → Option Int
  | .integer integer => some integer
  | _ => none

theorem integerOf?_sound {value : Value} {integer : Int}
    (found : integerOf? value = some integer) : value = .integer integer := by
  cases value <;> simp only [integerOf?, Option.some.injEq, reduceCtorEq] at found
  exact congrArg Value.integer found

/-- The integer a numeric literal of either sign denotes at this magnitude, as its type's
`fromInteger` receives it (`SignedLiteralDenotes`). -/
def literalInteger? (literal : Syntax.CoreLiteralValue) (raw : Nat) : Option Int :=
  match numericLiteralValue? literal with
  | some magnitude => if magnitude = raw then some (Int.ofNat raw) else none
  | none =>
      match negativeLiteralMagnitude? literal with
      | some magnitude => if magnitude = raw then some (-(Int.ofNat raw)) else none
      | none => none

theorem literalInteger?_sound {literal : Syntax.CoreLiteralValue} {raw : Nat} {integer : Int}
    (found : literalInteger? literal raw = some integer) :
    SignedLiteralDenotes literal raw integer := by
  unfold literalInteger? at found
  split at found
  · next magnitude decoded =>
      split at found
      · next same =>
          cases same
          cases found
          exact .nonnegative (numericLiteralValue?_sound decoded)
      · cases found
  · split at found
    · next magnitude decoded =>
        split at found
        · next same =>
            cases same
            cases found
            exact .negative (negativeLiteralMagnitude?_sound decoded)
        · cases found
    · cases found

/-- A binary operator on its two values: its value, the fault of its panic, or a refusal
where the operands have no primitive meaning. -/
def applyBinary (operandType : Option TypeSystem.Ty) (operator : Syntax.BinaryOp)
    (left right : Value) : EvalM Value :=
  match binaryValue? operandType operator left right with
  | some result => pure result
  | none =>
      match binaryPanic? operandType operator left right with
      | some code => fault (.panic code)
      | none => refuse (.notCovered "binary operator on these values")

/-- A builtin function on its arguments: its result, its fault, or a refusal. -/
def applyBuiltin (function : BuiltinFunctionId) (arguments : List Value) : EvalM Value :=
  match builtinValue? function arguments with
  | some result => pure result
  | none =>
      match builtinFault? function arguments with
      | some reason => fault reason
      | none => refuse (.notCovered "builtin function on these values")

/-- Run the source primitive at the operand heap. Both kinds of result carry the next heap. -/
def applyStringPrim (op : StringPrim) (values : List Value) : EvalM Value := do
  let heap ← get
  match Dynamic.StringPrim.run? op values heap with
  | some (.value value after) =>
      set after
      pure value
  | some (.fault reason after) =>
      set after
      fault reason
  | none => refuse (.failed "string primitive domain")

/-- The callee of a direct call: a reference to the declaration at the call's instantiation,
with no requirement and no coercion of its own. -/
def directCallee (node : ExpressionNode) (instantiation : DeclarationInstantiation) : Bool :=
  match node.form with
  | .reference _ (.declaration found) =>
      decide (found = instantiation) && node.requirements.isEmpty && node.coercions.isEmpty
  | _ => false

/-- Whether a value is one that an indirect call applies here: a function of the program, a
builtin function or a closure. -/
def appliedCallable (value : Value) : Bool :=
  match value with
  | .global _ | .builtin _ | .closure _ => true
  | _ => false

/-- Copy an environment by value, as `EnvironmentCopies` does, most recent binding first: a
binding of a single monomorphic declaration of the source moves to a fresh copy of its cell,
and every other binding keeps its location. -/
def copyEnvironment (source : TypedSource) : Environment → EvalM Environment
  | [] => pure []
  | (id, location) :: rest =>
      match CaptureBinders.copiedBinder? source id with
      | none => do
          let copies ← copyEnvironment source rest
          pure ((id, location) :: copies)
      | some _ => do
          let heap ← get
          let cell ← require (readCell? heap location) (.failed "captured cell")
          set { heap with cells := heap.cells ++ [cell] }
          let copies ← copyEnvironment source rest
          pure ((id, ⟨heap.cells.length⟩) :: copies)

/-! ## The step functions -/

/-- One occurrence: its node, the requirements its form owns, its form, then its coercions. -/
def expressionStep (frame : Frame)
    (evalForm : List RequirementId → ExpressionForm → EvalM Value) (id : ExpressionId) :
    EvalM Value := do
  let node ← require (frame.source.lookupExpression? id) (.failed "expression occurrence")
  let owned ← require (ownedRequirements? node.requirements node.coercions)
    (.failed "requirement layout")
  let raw ← evalForm owned node.form
  evalCoercions node.coercions raw

/-- One form, given the requirements it owns. A form's static tests come before its
children. `invoke` runs the body of a function's instance under a dictionary, and
`applyClosure` applies a closure. -/
def formStep (frame : Frame) (evalExpression : ExpressionId → EvalM Value)
    (evalExpressions : List ExpressionId → EvalM (List Value))
    (invoke : BodyInstance → EvidenceEnvironment → List Value → EvalM Value)
    (applyClosure : Closure → List Value → EvalM Value)
    (owned : List RequirementId) : ExpressionForm → EvalM Value
  | .literal literal => do
      test owned.isEmpty (.failed "requirement layout")
      require (literalValue? literal) (.failed "literal")
  | .integerLiteral literal resolution => evalIntegerLiteral frame owned literal resolution
  | .stringPrim op arguments => do
      test owned.isEmpty (.failed "requirement layout")
      let values ← evalExpressions arguments
      applyStringPrim op values
  | .reference _ resolution => evalReference frame owned resolution
  | .group inner => do
      test owned.isEmpty (.failed "requirement layout")
      evalExpression inner
  | .tuple elements => do
      test owned.isEmpty (.failed "requirement layout")
      let values ← evalExpressions elements
      pure (packValues values)
  | .unary operator operand => do
      test owned.isEmpty (.notCovered "operator method")
      let input ← evalExpression operand
      require (unaryValue? (operandType? frame.source operand) operator input)
        (.notCovered "unary operator on this value")
  | .binary left operator right => do
      test owned.isEmpty (.notCovered "operator method")
      let leftValue ← evalExpression left
      match shortCircuit? operator leftValue with
      | some result => pure result
      | none => do
          test (evaluatesRight operator leftValue) (.failed "left operand of a lazy operator")
          let rightValue ← evalExpression right
          applyBinary (operandType? frame.source left) operator leftValue rightValue
  | .conditional condition thenBranch elseBranch => do
      test owned.isEmpty (.failed "requirement layout")
      let chosen ← evalExpression condition
      match chosen with
      | .bool true => evalExpression thenBranch
      | .bool false => evalExpression elseBranch
      | _ => refuse (.failed "condition")
  | .constructor instantiation arguments => do
      test owned.isEmpty (.failed "requirement layout")
      test (constructorInstantiationValid frame.context instantiation)
        (.failed "constructor instantiation")
      let values ← evalExpressions arguments
      pure (.constructed instantiation values)
  | .member base _ index => do
      test owned.isEmpty (.failed "requirement layout")
      let value ← evalExpression base
      match value with
      | .constructed _ arguments => require arguments[index]? (.failed "member index")
      | _ => refuse (.failed "member base")
  | .proxy inner => do
      test owned.isEmpty (.failed "requirement layout")
      pure (.proxy inner)
  | .fromIntegerLiteral literal resolution =>
      match resolution.constant with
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
          invoke selected.1 selected.2 [.integer integer]
  | .fromInteger argument target => do
      let requirement ← require owned.head? (.failed "requirement layout")
      test (decide (owned = [requirement])) (.failed "requirement layout")
      if integerLiteralCarrier target then do
        test (requirementProves frame.context requirement
            (ProgramSignatures.builtinIntPredicate target)) (.failed "Int.fromInteger evidence")
        let value ← evalExpression argument
        let integer ← require (integerOf? value) (.failed "the argument of Int.fromInteger")
        require (integerConversion? target integer)
          (.failed "an integer outside the range of Int.fromInteger's type")
      else do
        let value ← evalExpression argument
        let integer ← require (integerOf? value) (.failed "the argument of Int.fromInteger")
        let selected ← require
          (selectFromInteger? frame.program frame.context frame.evidence requirement target)
          (.notCovered "fromInteger selection")
        invoke selected.1 selected.2 [.integer integer]
  | .call _ arguments (.builtinFunction function) => do
      test owned.isEmpty (.failed "requirement layout")
      let values ← evalExpressions arguments
      applyBuiltin function values
  | .call callee arguments (.declaration instantiation) => do
      let calleeNode ← require (frame.source.lookupExpression? callee)
        (.failed "callee occurrence")
      test (directCallee calleeNode instantiation) (.failed "callee of a direct call")
      test (declarationInstantiationValid frame.context instantiation)
        (.failed "declaration instantiation")
      let values ← evalExpressions arguments
      let calleeEvidence ← require
        (produceEnvironment? frame.context frame.evidence owned instantiation.predicates)
        (.failed "declaration evidence")
      let bodyInstance ← require (functionInstance? frame.program instantiation)
        (.failed "function instance")
      invoke bodyInstance calleeEvidence values
  | .call callee arguments (.indirect metadata) => do
      test owned.isEmpty (.failed "requirement layout")
      test metadata.argumentCoercions.isEmpty (.notCovered "coercion")
      test (decide (arguments.length = metadata.argumentCount)) (.failed "argument count")
      let callable ← evalExpression callee
      test (appliedCallable callable) (.notCovered "callable value")
      let values ← evalExpressions arguments
      test (decide (values.length = metadata.argumentCount)) (.failed "argument count")
      match callable with
      | .global function => do
          let bodyInstance ← require (functionInstance? frame.program function.instantiation)
            (.failed "function instance")
          invoke bodyInstance function.evidence values
      | .builtin function => applyBuiltin function.id values
      | .closure function => applyClosure function values
      | _ => refuse (.notCovered "callable value")
  | .lambda parameters returnType body => do
      test owned.isEmpty (.failed "requirement layout")
      let captured ← copyEnvironment frame.source frame.environment
      pure (.closure {
        parameters := parameters, resultType := returnType, body := body, source := frame.source,
        captured := captured, context := frame.context, evidence := frame.evidence })
  | .index _ _ => refuse (.notCovered "index")
  | .newArray _ _ => refuse (.notCovered "memory array")
  | .arrayLength _ => refuse (.notCovered "memory array")
  | .arrayIndex _ _ => refuse (.notCovered "memory array")
  | .arrayLiteral _ _ => refuse (.notCovered "memory array")
  | .arraySlice _ _ _ => refuse (.notCovered "memory array")
  | .toArray _ _ => refuse (.notCovered "memory array")
  | .elementRef _ _ => refuse (.notCovered "memory array")
  | .memrefLoad _ => refuse (.notCovered "memory array")
  | .memrefStore _ _ => refuse (.notCovered "memory array")
  | .methodCall _ method typeArguments arguments => do
      let values ← evalExpressions arguments
      let selected ← require
        (selectMethod? frame.program frame.context frame.evidence method typeArguments owned)
        (.notCovered "method selection")
      invoke selected.1 selected.2 values

/-- A list of occurrences, left to right. -/
def expressionsStep (evalExpression : ExpressionId → EvalM Value)
    (evalExpressions : List ExpressionId → EvalM (List Value)) :
    List ExpressionId → EvalM (List Value)
  | [] => pure []
  | id :: rest => do
      let value ← evalExpression id
      let values ← evalExpressions rest
      pure (value :: values)

open Lean.Order in
@[partial_fixpoint_monotone]
theorem monotone_expressionStep {γ : Type} [PartialOrder γ] (frame : Frame)
    (id : ExpressionId) (evalForm : γ → List RequirementId → ExpressionForm → EvalM Value)
    (formMonotone : monotone evalForm) :
    monotone (fun recursion => expressionStep frame (evalForm recursion) id) := by
  unfold expressionStep
  repeat' first
    | exact monotone_apply _ _ (monotone_apply _ _ formMonotone)
    | monotonicity

open Lean.Order in
@[partial_fixpoint_monotone]
theorem monotone_formStep {γ : Type} [PartialOrder γ] (frame : Frame)
    (owned : List RequirementId) (form : ExpressionForm)
    (evalExpression : γ → ExpressionId → EvalM Value)
    (evalExpressions : γ → List ExpressionId → EvalM (List Value))
    (invoke : γ → BodyInstance → EvidenceEnvironment → List Value → EvalM Value)
    (applyClosure : γ → Closure → List Value → EvalM Value)
    (expressionMonotone : monotone evalExpression)
    (expressionsMonotone : monotone evalExpressions) (invokeMonotone : monotone invoke)
    (closureMonotone : monotone applyClosure) :
    monotone (fun recursion =>
      formStep frame (evalExpression recursion) (evalExpressions recursion) (invoke recursion)
        (applyClosure recursion) owned form) := by
  unfold formStep
  repeat' first
    | exact monotone_apply _ _ expressionMonotone
    | exact monotone_apply _ _ expressionsMonotone
    | exact monotone_apply _ _ (monotone_apply _ _ (monotone_apply _ _ invokeMonotone))
    | exact monotone_apply _ _ (monotone_apply _ _ closureMonotone)
    | monotonicity

open Lean.Order in
@[partial_fixpoint_monotone]
theorem monotone_expressionsStep {γ : Type} [PartialOrder γ] (ids : List ExpressionId)
    (evalExpression : γ → ExpressionId → EvalM Value)
    (evalExpressions : γ → List ExpressionId → EvalM (List Value))
    (expressionMonotone : monotone evalExpression)
    (expressionsMonotone : monotone evalExpressions) :
    monotone (fun recursion =>
      expressionsStep (evalExpression recursion) (evalExpressions recursion) ids) := by
  unfold expressionsStep
  repeat' first
    | exact monotone_apply _ _ expressionMonotone
    | exact monotone_apply _ _ expressionsMonotone
    | monotonicity

/-! ## Soundness of the steps without recursion -/

theorem evalCoercions_sound {frame : Frame} {coercions : List CoercionStep}
    {raw value : Value} {before after : Heap}
    (returns : (evalCoercions coercions raw).Returns before value after) :
    CoercionPathExecutes frame.program frame.context frame.evidence before coercions raw
      value after := by
  unfold evalCoercions at returns
  split at returns
  · obtain ⟨rfl, rfl⟩ := EvalM.returns_pure.mp returns
    exact .nil
  · exact (EvalM.returns_refuse returns).elim

theorem evalLocal_sound {frame : Frame} {binder : Resolved.LocalId} {name : String}
    {requirements : List RequirementId} {coercions : List CoercionStep}
    {before after : Heap} {value : Value}
    (layout : OrdinaryRequirementLayout requirements coercions [])
    (returns : (evalLocal frame binder).Returns before value after) :
    ExpressionFormEvaluates frame.program frame.context frame.evidence frame.source
      frame.environment before (.reference name (.local binder)) requirements coercions
      value after := by
  unfold evalLocal at returns
  simp only [EvalM.returns_bind, EvalM.returns_require, EvalM.returns_get,
    EvalM.returns_test] at returns
  obtain ⟨location, _, ⟨lookup, rfl⟩, heap, _, ⟨rfl, rfl⟩, cell, _, ⟨read, rfl⟩, _, _,
    ⟨noDescriptor, rfl⟩, returns⟩ := returns
  have descriptor : cell.generalized = none := Option.isNone_iff_eq_none.mp noDescriptor
  split at returns
  · next initialized =>
      obtain ⟨rfl, rfl⟩ := EvalM.returns_pure.mp returns
      exact .local layout (lookupLocal?_sound lookup) (readCell?_sound read) descriptor
        initialized
  · next empty =>
      split at returns
      · next keyType valueType typeEq =>
          simp only [EvalM.returns_bind, EvalM.returns_require, EvalM.returns_set] at returns
          obtain ⟨written, _, ⟨write, rfl⟩, _, _, rfl, returns⟩ := returns
          obtain ⟨rfl, rfl⟩ := EvalM.returns_pure.mp returns
          exact .localEmptyMapping layout (lookupLocal?_sound lookup) (readCell?_sound read)
            descriptor typeEq empty (writeValue?_sound write)
      · exact (EvalM.returns_refuse returns).elim

theorem evalReference_sound {frame : Frame} {owned : List RequirementId} {name : String}
    {resolution : ReferenceResolution} {requirements : List RequirementId}
    {coercions : List CoercionStep} {before after : Heap} {value : Value}
    (layout : OrdinaryRequirementLayout requirements coercions owned)
    (returns : (evalReference frame owned resolution).Returns before value after) :
    ExpressionFormEvaluates frame.program frame.context frame.evidence frame.source
      frame.environment before (.reference name resolution) requirements coercions
      value after := by
  cases resolution with
  | «local» binder =>
      simp only [evalReference, EvalM.returns_bind, EvalM.returns_test] at returns
      obtain ⟨_, _, ⟨empty, rfl⟩, returns⟩ := returns
      cases List.isEmpty_iff.mp empty
      exact evalLocal_sound layout returns
  | declaration instantiation =>
      simp only [evalReference, EvalM.returns_bind, EvalM.returns_test,
        EvalM.returns_require] at returns
      obtain ⟨_, _, ⟨valid, rfl⟩, produced, _, ⟨produces, rfl⟩, returns⟩ := returns
      obtain ⟨rfl, rfl⟩ := EvalM.returns_pure.mp returns
      exact .declaration layout (declarationInstantiationValid_sound valid)
        (produceEnvironment?_sound produces)
  | builtinFunction function =>
      simp only [evalReference, EvalM.returns_bind, EvalM.returns_test] at returns
      obtain ⟨_, _, ⟨empty, rfl⟩, returns⟩ := returns
      cases List.isEmpty_iff.mp empty
      obtain ⟨rfl, rfl⟩ := EvalM.returns_pure.mp returns
      exact .builtinFunction layout
  | builtinBoolean flag =>
      simp only [evalReference, EvalM.returns_bind, EvalM.returns_test] at returns
      obtain ⟨_, _, ⟨empty, rfl⟩, returns⟩ := returns
      cases List.isEmpty_iff.mp empty
      obtain ⟨rfl, rfl⟩ := EvalM.returns_pure.mp returns
      exact .builtinBoolean layout

theorem evalIntegerLiteral_sound {frame : Frame} {owned : List RequirementId}
    {literal : Syntax.CoreLiteralValue} {resolution : IntegerLiteralResolution}
    {before after : Heap} {value : Value}
    (returns : (evalIntegerLiteral frame owned literal resolution).Returns before value
      after) :
    owned = [resolution.requirement] ∧ after = before ∧
      ResolvedIntegerLiteralConstructs frame.context literal resolution value := by
  unfold evalIntegerLiteral at returns
  simp only [EvalM.returns_bind, EvalM.returns_test, EvalM.returns_require,
    decide_eq_true_eq] at returns
  obtain ⟨_, _, ⟨layout, rfl⟩, _, _, ⟨proves, rfl⟩, found, rfl⟩ := returns
  exact ⟨layout, rfl, integerLiteralValue?_sound found (requirementProves_sound proves)⟩

/-! ## Steps that do not fault, and the two that do -/

theorem evalCoercions_faults {coercions : List CoercionStep} {raw : Value}
    {before after : Heap} {reason : SemanticFault} :
    (evalCoercions coercions raw).Faults before reason after ↔ False := by
  unfold evalCoercions
  split
  · exact EvalM.faults_pure
  · exact EvalM.faults_refuse

theorem evalLocal_faults {frame : Frame} {binder : Resolved.LocalId} {before after : Heap}
    {reason : SemanticFault} : (evalLocal frame binder).Faults before reason after ↔ False := by
  refine iff_false_intro fun faults => ?_
  unfold evalLocal at faults
  simp only [EvalM.faults_bind, EvalM.faults_require, EvalM.faults_get, EvalM.faults_test,
    EvalM.returns_require, EvalM.returns_get, EvalM.returns_test, false_or] at faults
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, faults⟩ := faults
  split at faults
  · exact EvalM.faults_pure.mp faults
  · split at faults
    · simp only [EvalM.faults_bind, EvalM.faults_require, EvalM.faults_set, EvalM.faults_pure,
        false_or, and_false, exists_false] at faults
    · exact EvalM.faults_refuse.mp faults

theorem evalReference_faults {frame : Frame} {owned : List RequirementId}
    {resolution : ReferenceResolution} {before after : Heap} {reason : SemanticFault} :
    (evalReference frame owned resolution).Faults before reason after ↔ False := by
  refine iff_false_intro fun faults => ?_
  cases resolution <;>
    simp only [evalReference, EvalM.faults_bind, EvalM.faults_require, EvalM.faults_test,
      EvalM.faults_pure, evalLocal_faults, false_or, and_false, exists_false] at faults

theorem evalIntegerLiteral_faults {frame : Frame} {owned : List RequirementId}
    {literal : Syntax.CoreLiteralValue} {resolution : IntegerLiteralResolution}
    {before after : Heap} {reason : SemanticFault} :
    (evalIntegerLiteral frame owned literal resolution).Faults before reason after ↔ False := by
  refine iff_false_intro fun faults => ?_
  simp only [evalIntegerLiteral, EvalM.faults_bind, EvalM.faults_require, EvalM.faults_test,
    false_or, and_false, exists_false] at faults

theorem applyBinary_returns {operandType : Option TypeSystem.Ty} {operator : Syntax.BinaryOp}
    {left right value : Value} {before after : Heap}
    (returns : (applyBinary operandType operator left right).Returns before value after) :
    binaryValue? operandType operator left right = some value ∧ after = before := by
  unfold applyBinary at returns
  split at returns
  · next found =>
      obtain ⟨rfl, rfl⟩ := EvalM.returns_pure.mp returns
      exact ⟨found, rfl⟩
  · split at returns
    · exact (EvalM.returns_fault.mp returns).elim
    · exact (EvalM.returns_refuse returns).elim

theorem applyBinary_faults {operandType : Option TypeSystem.Ty} {operator : Syntax.BinaryOp}
    {left right : Value} {before after : Heap} {reason : SemanticFault}
    (faults : (applyBinary operandType operator left right).Faults before reason after) :
    ∃ code, binaryPanic? operandType operator left right = some code ∧
      reason = .panic code ∧ after = before := by
  unfold applyBinary at faults
  split at faults
  · exact (EvalM.faults_pure.mp faults).elim
  · split at faults
    · next code found =>
        obtain ⟨rfl, rfl⟩ := EvalM.faults_fault.mp faults
        exact ⟨code, found, rfl, rfl⟩
    · exact (EvalM.faults_refuse.mp faults).elim

theorem applyBuiltin_returns {function : BuiltinFunctionId} {arguments : List Value}
    {value : Value} {before after : Heap}
    (returns : (applyBuiltin function arguments).Returns before value after) :
    builtinValue? function arguments = some value ∧ after = before := by
  unfold applyBuiltin at returns
  split at returns
  · next found =>
      obtain ⟨rfl, rfl⟩ := EvalM.returns_pure.mp returns
      exact ⟨found, rfl⟩
  · split at returns
    · exact (EvalM.returns_fault.mp returns).elim
    · exact (EvalM.returns_refuse returns).elim

theorem applyBuiltin_faults {function : BuiltinFunctionId} {arguments : List Value}
    {before after : Heap} {reason : SemanticFault}
    (faults : (applyBuiltin function arguments).Faults before reason after) :
    builtinFault? function arguments = some reason ∧ after = before := by
  unfold applyBuiltin at faults
  split at faults
  · exact (EvalM.faults_pure.mp faults).elim
  · split at faults
    · next raised found =>
        obtain ⟨rfl, rfl⟩ := EvalM.faults_fault.mp faults
        exact ⟨found, rfl⟩
    · exact (EvalM.faults_refuse.mp faults).elim

theorem directCallee_sound {node : ExpressionNode} {instantiation : DeclarationInstantiation}
    (accepted : directCallee node instantiation = true) :
    (∃ name, node.form = .reference name (.declaration instantiation)) ∧
      node.requirements = [] ∧ node.coercions = [] := by
  unfold directCallee at accepted
  split at accepted
  · next name found formEq =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at accepted
      obtain ⟨⟨rfl, requirements⟩, coercions⟩ := accepted
      exact ⟨⟨name, formEq⟩, requirements, coercions⟩
  · cases accepted

theorem copyEnvironment_sound {source : TypedSource} :
    ∀ {environment copies : Environment} {before after : Heap},
      (copyEnvironment source environment).Returns before copies after →
        EnvironmentCopies source environment before copies after
  | [], _, _, _, returns => by
      simp only [copyEnvironment] at returns
      obtain ⟨rfl, rfl⟩ := EvalM.returns_pure.mp returns
      exact .nil _
  | (id, location) :: rest, _, _, _, returns => by
      simp only [copyEnvironment] at returns
      split at returns
      · next uncopied =>
          simp only [EvalM.returns_bind] at returns
          obtain ⟨copies, middle, tail, returns⟩ := returns
          obtain ⟨rfl, rfl⟩ := EvalM.returns_pure.mp returns
          exact .shared uncopied (copyEnvironment_sound tail)
      · next binder copied =>
          simp only [EvalM.returns_bind, EvalM.returns_get, EvalM.returns_require,
            EvalM.returns_set] at returns
          obtain ⟨heap, _, ⟨rfl, rfl⟩, cell, _, ⟨read, rfl⟩, _, _, rfl, copies, middle, tail,
            returns⟩ := returns
          obtain ⟨rfl, rfl⟩ := EvalM.returns_pure.mp returns
          exact .copied copied (readCell?_sound read) .append (copyEnvironment_sound tail)

theorem copyEnvironment_never_faults {source : TypedSource} :
    ∀ {environment : Environment} {before after : Heap} {reason : SemanticFault},
      ¬ (copyEnvironment source environment).Faults before reason after
  | [], _, _, _, faults => by
      simp only [copyEnvironment] at faults
      exact EvalM.faults_pure.mp faults
  | (id, location) :: rest, _, _, _, faults => by
      simp only [copyEnvironment] at faults
      split at faults
      · simp only [EvalM.faults_bind, EvalM.faults_pure, and_false, exists_false,
          or_false] at faults
        exact copyEnvironment_never_faults faults
      · simp only [EvalM.faults_bind, EvalM.faults_get, EvalM.faults_require,
          EvalM.faults_set, EvalM.faults_pure, false_or, and_false, exists_false,
          or_false] at faults
        obtain ⟨_, _, _, _, _, _, _, _, _, faults⟩ := faults
        exact copyEnvironment_never_faults faults

theorem copyEnvironment_faults {source : TypedSource} {environment : Environment}
    {before after : Heap} {reason : SemanticFault} :
    (copyEnvironment source environment).Faults before reason after ↔ False :=
  iff_false_intro copyEnvironment_never_faults

/-! ## The frame of a function's body -/

/-- The frame of a body's instance under a dictionary and an environment. -/
def bodyFrame (program : SourceSemantics.Program) (bodyInstance : BodyInstance)
    (evidence : EvidenceEnvironment) (environment : Environment) : Frame :=
  ⟨program, bodyInstance.context, evidence, bodyInstance.source, environment⟩

end Solcore.Prove.Eval
