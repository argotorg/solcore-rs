import Solcore.Prove.Eval.Monad
import Solcore.Prove.Eval.Evidence
import Solcore.Prove.Eval.Static
import Solcore.Prove.Eval.Primitive

/-!
# The evaluator of pure expressions

`evalExpression` runs an expression occurrence of a typed source, and
`evalExpression_evaluates` says that a run that returns is a derivation of
`ExpressionEvaluates`. Main declarations: `Frame`, `evalExpression`, `evalForm`,
`evalExpressions`, their step functions `expressionStep`, `formStep` and `expressionsStep`,
and `evalExpression_evaluates`.

Covered: literals, resolved integer literals at the builtin integer types, references to
locals, declarations and builtins, groups, tuples, unary and binary operators with their
primitive and fixed-width meanings, conditionals, constructors, members and proxies. Refused
with `Refusal.notCovered`: coercions, operator methods, generalized locals, lambdas, calls,
indexing, memory arrays, method calls and literals at a program's type.

The three functions are a `partial_fixpoint`, each the step function applied to the others,
so that a proof unfolds one occurrence at a time: `evalExpression.eq_1`, `expressionStep`,
`evalForm.eq_1`, the equations of `formStep`, `evalExpressions.eq_1` and those of
`expressionsStep`.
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
children. -/
def formStep (frame : Frame) (evalExpression : ExpressionId → EvalM Value)
    (evalExpressions : List ExpressionId → EvalM (List Value))
    (owned : List RequirementId) : ExpressionForm → EvalM Value
  | .literal literal => do
      test owned.isEmpty (.failed "requirement layout")
      require (literalValue? literal) (.failed "literal")
  | .integerLiteral literal resolution => evalIntegerLiteral frame owned literal resolution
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
          require
            (binaryValue? (operandType? frame.source left) operator leftValue rightValue)
            (.notCovered "binary operator on these values")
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
      evalIntegerLiteral frame owned literal resolution
  | .lambda _ _ _ => refuse (.notCovered "lambda")
  | .call _ _ _ => refuse (.notCovered "call")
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
  | .methodCall _ _ _ _ => refuse (.notCovered "method call")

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
    (expressionMonotone : monotone evalExpression)
    (expressionsMonotone : monotone evalExpressions) :
    monotone (fun recursion =>
      formStep frame (evalExpression recursion) (evalExpressions recursion) owned form) := by
  unfold formStep
  repeat' first
    | exact monotone_apply _ _ expressionMonotone
    | exact monotone_apply _ _ expressionsMonotone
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

/-! ## The evaluator -/

mutual

/-- The value of an expression occurrence and the heap after it. -/
def evalExpression (frame : Frame) (id : ExpressionId) : EvalM Value :=
  expressionStep frame (evalForm frame) id
partial_fixpoint

/-- The value of an expression form whose node's form owns `owned`. -/
def evalForm (frame : Frame) (owned : List RequirementId) (form : ExpressionForm) :
    EvalM Value :=
  formStep frame (evalExpression frame) (evalExpressions frame) owned form
partial_fixpoint

/-- The values of a list of expression occurrences, left to right. -/
def evalExpressions (frame : Frame) (ids : List ExpressionId) : EvalM (List Value) :=
  expressionsStep (evalExpression frame) (evalExpressions frame) ids
partial_fixpoint

end

/-! ## Unfolding

The equations a proof about a program rewrites with. Each fires on a known node or a known
form only, so `simp` with them stops; `evalExpression.eq_1` and `evalForm.eq_1` themselves
rewrite under binders without end. -/

theorem evalExpression_of_lookup {frame : Frame} {id : ExpressionId} {node : ExpressionNode}
    (found : frame.source.lookupExpression? id = some node) :
    evalExpression frame id = (do
      let owned ← require (ownedRequirements? node.requirements node.coercions)
        (.failed "requirement layout")
      let raw ← evalForm frame owned node.form
      evalCoercions node.coercions raw) := by
  rw [evalExpression.eq_1, expressionStep, found, require_some, pure_bind]

theorem evalForm_literal (frame : Frame) (owned : List RequirementId)
    (literal : Syntax.CoreLiteralValue) :
    evalForm frame owned (.literal literal) = (do
      test owned.isEmpty (.failed "requirement layout")
      require (literalValue? literal) (.failed "literal")) := by
  rw [evalForm.eq_1, formStep]

theorem evalForm_integerLiteral (frame : Frame) (owned : List RequirementId)
    (literal : Syntax.CoreLiteralValue) (resolution : IntegerLiteralResolution) :
    evalForm frame owned (.integerLiteral literal resolution) =
      evalIntegerLiteral frame owned literal resolution := by
  rw [evalForm.eq_1, formStep]

theorem evalForm_fromIntegerLiteral (frame : Frame) (owned : List RequirementId)
    (literal : Syntax.CoreLiteralValue) (resolution : IntegerLiteralResolution) :
    evalForm frame owned (.fromIntegerLiteral literal resolution) =
      evalIntegerLiteral frame owned literal resolution := by
  rw [evalForm.eq_1, formStep]

theorem evalForm_reference (frame : Frame) (owned : List RequirementId) (name : String)
    (resolution : ReferenceResolution) :
    evalForm frame owned (.reference name resolution) =
      evalReference frame owned resolution := by
  rw [evalForm.eq_1, formStep]

theorem evalForm_group (frame : Frame) (owned : List RequirementId) (inner : ExpressionId) :
    evalForm frame owned (.group inner) = (do
      test owned.isEmpty (.failed "requirement layout")
      evalExpression frame inner) := by
  rw [evalForm.eq_1, formStep]

theorem evalForm_tuple (frame : Frame) (owned : List RequirementId)
    (elements : List ExpressionId) :
    evalForm frame owned (.tuple elements) = (do
      test owned.isEmpty (.failed "requirement layout")
      let values ← evalExpressions frame elements
      pure (packValues values)) := by
  rw [evalForm.eq_1, formStep]

theorem evalForm_unary (frame : Frame) (owned : List RequirementId)
    (operator : Syntax.UnaryOp) (operand : ExpressionId) :
    evalForm frame owned (.unary operator operand) = (do
      test owned.isEmpty (.notCovered "operator method")
      let input ← evalExpression frame operand
      require (unaryValue? (operandType? frame.source operand) operator input)
        (.notCovered "unary operator on this value")) := by
  rw [evalForm.eq_1, formStep]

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
          require
            (binaryValue? (operandType? frame.source left) operator leftValue rightValue)
            (.notCovered "binary operator on these values")) := by
  rw [evalForm.eq_1, formStep]

theorem evalForm_conditional (frame : Frame) (owned : List RequirementId)
    (condition thenBranch elseBranch : ExpressionId) :
    evalForm frame owned (.conditional condition thenBranch elseBranch) = (do
      test owned.isEmpty (.failed "requirement layout")
      let chosen ← evalExpression frame condition
      match chosen with
      | .bool true => evalExpression frame thenBranch
      | .bool false => evalExpression frame elseBranch
      | _ => refuse (.failed "condition")) := by
  rw [evalForm.eq_1, formStep]

theorem evalForm_constructor (frame : Frame) (owned : List RequirementId)
    (instantiation : DataConstructorInstantiation) (arguments : List ExpressionId) :
    evalForm frame owned (.constructor instantiation arguments) = (do
      test owned.isEmpty (.failed "requirement layout")
      test (constructorInstantiationValid frame.context instantiation)
        (.failed "constructor instantiation")
      let values ← evalExpressions frame arguments
      pure (.constructed instantiation values)) := by
  rw [evalForm.eq_1, formStep]

theorem evalForm_member (frame : Frame) (owned : List RequirementId) (base : ExpressionId)
    (name : String) (index : Nat) :
    evalForm frame owned (.member base name index) = (do
      test owned.isEmpty (.failed "requirement layout")
      let value ← evalExpression frame base
      match value with
      | .constructed _ arguments => require arguments[index]? (.failed "member index")
      | _ => refuse (.failed "member base")) := by
  rw [evalForm.eq_1, formStep]

theorem evalForm_proxy (frame : Frame) (owned : List RequirementId) (inner : TypeSystem.Ty) :
    evalForm frame owned (.proxy inner) = (do
      test owned.isEmpty (.failed "requirement layout")
      pure (.proxy inner)) := by
  rw [evalForm.eq_1, formStep]

theorem evalExpressions_nil (frame : Frame) : evalExpressions frame [] = pure [] := by
  rw [evalExpressions.eq_1, expressionsStep]

theorem evalExpressions_cons (frame : Frame) (id : ExpressionId) (rest : List ExpressionId) :
    evalExpressions frame (id :: rest) = (do
      let value ← evalExpression frame id
      let values ← evalExpressions frame rest
      pure (value :: values)) := by
  rw [evalExpressions.eq_1, expressionsStep]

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

/-! ## Soundness -/

/-- Every run of an occurrence that returns is a derivation of `ExpressionEvaluates`. -/
def ExpressionSound (frame : Frame) (eval : ExpressionId → EvalM Value) : Prop :=
  ∀ id before value after, (eval id).Returns before value after →
    ExpressionEvaluates frame.program frame.context frame.evidence frame.source
      frame.environment before id value after

/-- Every run of a form that returns is a derivation of `ExpressionFormEvaluates`, at every
node whose form owns the requirements the run was given. -/
def FormSound (frame : Frame)
    (eval : List RequirementId → ExpressionForm → EvalM Value) : Prop :=
  ∀ owned form before value after, (eval owned form).Returns before value after →
    ∀ requirements coercions, OrdinaryRequirementLayout requirements coercions owned →
      ExpressionFormEvaluates frame.program frame.context frame.evidence frame.source
        frame.environment before form requirements coercions value after

/-- Every run of a list of occurrences that returns is a derivation of
`ExpressionsEvaluate`. -/
def ExpressionsSound (frame : Frame) (eval : List ExpressionId → EvalM (List Value)) : Prop :=
  ∀ ids before values after, (eval ids).Returns before values after →
    ExpressionsEvaluate frame.program frame.context frame.evidence frame.source
      frame.environment before ids values after

theorem expressionStep_sound {frame : Frame}
    {evalForm : List RequirementId → ExpressionForm → EvalM Value}
    (formSound : FormSound frame evalForm) :
    ExpressionSound frame (expressionStep frame evalForm) := by
  intro id before value after returns
  simp only [expressionStep, EvalM.returns_bind, EvalM.returns_require] at returns
  obtain ⟨node, _, ⟨found, rfl⟩, owned, _, ⟨layout, rfl⟩, raw, middle, formReturns,
    coercionReturns⟩ := returns
  exact .intro (lookupExpression?_sound found)
    (formSound _ _ _ _ _ formReturns _ _ (ownedRequirements?_sound layout))
    (evalCoercions_sound coercionReturns)

theorem expressionsStep_sound {frame : Frame} {evalExpression : ExpressionId → EvalM Value}
    {evalExpressions : List ExpressionId → EvalM (List Value)}
    (expressionSound : ExpressionSound frame evalExpression)
    (expressionsSound : ExpressionsSound frame evalExpressions) :
    ExpressionsSound frame (expressionsStep evalExpression evalExpressions) := by
  intro ids before values after returns
  cases ids with
  | nil =>
      simp only [expressionsStep] at returns
      obtain ⟨rfl, rfl⟩ := EvalM.returns_pure.mp returns
      exact .nil
  | cons id rest =>
      simp only [expressionsStep, EvalM.returns_bind] at returns
      obtain ⟨value, middle, headReturns, tailValues, _, tailReturns, returns⟩ := returns
      obtain ⟨rfl, rfl⟩ := EvalM.returns_pure.mp returns
      exact .cons (expressionSound _ _ _ _ headReturns) (expressionsSound _ _ _ _ tailReturns)

theorem formStep_sound {frame : Frame} {evalExpression : ExpressionId → EvalM Value}
    {evalExpressions : List ExpressionId → EvalM (List Value)}
    (expressionSound : ExpressionSound frame evalExpression)
    (expressionsSound : ExpressionsSound frame evalExpressions) :
    FormSound frame (formStep frame evalExpression evalExpressions) := by
  intro owned form before value after returns requirements coercions layout
  cases form
  case literal literal =>
    simp only [formStep, EvalM.returns_bind, EvalM.returns_test,
      EvalM.returns_require] at returns
    obtain ⟨_, _, ⟨empty, rfl⟩, found, rfl⟩ := returns
    cases List.isEmpty_iff.mp empty
    exact .literal layout (literalValue?_sound found)
  case integerLiteral literal resolution =>
    simp only [formStep] at returns
    obtain ⟨rfl, rfl, constructs⟩ := evalIntegerLiteral_sound returns
    exact .integerLiteral layout constructs
  case fromIntegerLiteral literal resolution =>
    simp only [formStep] at returns
    obtain ⟨rfl, rfl, constructs⟩ := evalIntegerLiteral_sound returns
    exact .fromIntegerLiteralBuiltin layout constructs
  case reference name resolution =>
    simp only [formStep] at returns
    exact evalReference_sound layout returns
  case group inner =>
    simp only [formStep, EvalM.returns_bind, EvalM.returns_test] at returns
    obtain ⟨_, _, ⟨empty, rfl⟩, returns⟩ := returns
    cases List.isEmpty_iff.mp empty
    exact .group layout (expressionSound _ _ _ _ returns)
  case tuple elements =>
    simp only [formStep, EvalM.returns_bind, EvalM.returns_test] at returns
    obtain ⟨_, _, ⟨empty, rfl⟩, values, _, elementsReturn, returns⟩ := returns
    cases List.isEmpty_iff.mp empty
    obtain ⟨rfl, rfl⟩ := EvalM.returns_pure.mp returns
    exact .tuple layout (expressionsSound _ _ _ _ elementsReturn) (packValues_packs values)
  case unary operator operand =>
    simp only [formStep, EvalM.returns_bind, EvalM.returns_test,
      EvalM.returns_require] at returns
    obtain ⟨_, _, ⟨empty, rfl⟩, input, middle, operandReturns, found, rfl⟩ := returns
    cases List.isEmpty_iff.mp empty
    exact .unary layout (expressionSound _ _ _ _ operandReturns)
      (.primitive (unaryValue?_sound found))
  case binary left operator right =>
    simp only [formStep, EvalM.returns_bind, EvalM.returns_test] at returns
    obtain ⟨_, _, ⟨empty, rfl⟩, leftValue, leftHeap, leftReturns, returns⟩ := returns
    cases List.isEmpty_iff.mp empty
    split at returns
    · next result circuit =>
        obtain ⟨rfl, rfl⟩ := EvalM.returns_pure.mp returns
        exact .binaryShortCircuit layout (expressionSound _ _ _ _ leftReturns)
          (shortCircuit?_sound circuit) rfl
    · simp only [EvalM.returns_bind, EvalM.returns_test, EvalM.returns_require] at returns
      obtain ⟨_, _, ⟨evaluates, rfl⟩, rightValue, rightHeap, rightReturns, found, rfl⟩ :=
        returns
      exact .binaryEvaluateRight layout (expressionSound _ _ _ _ leftReturns)
        (evaluatesRight_sound evaluates) (expressionSound _ _ _ _ rightReturns)
        (.primitive (binaryValue?_sound found))
  case conditional condition thenBranch elseBranch =>
    simp only [formStep, EvalM.returns_bind, EvalM.returns_test] at returns
    obtain ⟨_, _, ⟨empty, rfl⟩, chosen, middle, conditionReturns, returns⟩ := returns
    cases List.isEmpty_iff.mp empty
    split at returns
    · exact .conditionalTrue layout (expressionSound _ _ _ _ conditionReturns)
        (expressionSound _ _ _ _ returns)
    · exact .conditionalFalse layout (expressionSound _ _ _ _ conditionReturns)
        (expressionSound _ _ _ _ returns)
    · exact (EvalM.returns_refuse returns).elim
  case constructor instantiation arguments =>
    simp only [formStep, EvalM.returns_bind, EvalM.returns_test] at returns
    obtain ⟨_, _, ⟨empty, rfl⟩, _, _, ⟨valid, rfl⟩, values, _, argumentsReturn, returns⟩ :=
      returns
    cases List.isEmpty_iff.mp empty
    obtain ⟨rfl, rfl⟩ := EvalM.returns_pure.mp returns
    exact .constructor layout (constructorInstantiationValid_sound valid)
      (expressionsSound _ _ _ _ argumentsReturn)
  case member base name index =>
    simp only [formStep, EvalM.returns_bind, EvalM.returns_test] at returns
    obtain ⟨_, _, ⟨empty, rfl⟩, baseValue, baseHeap, baseReturns, returns⟩ := returns
    cases List.isEmpty_iff.mp empty
    split at returns
    · obtain ⟨found, rfl⟩ := EvalM.returns_require.mp returns
      exact .member layout (expressionSound _ _ _ _ baseReturns) (valueAt_of_getElem? found)
    · exact (EvalM.returns_refuse returns).elim
  case proxy inner =>
    simp only [formStep, EvalM.returns_bind, EvalM.returns_test] at returns
    obtain ⟨_, _, ⟨empty, rfl⟩, returns⟩ := returns
    cases List.isEmpty_iff.mp empty
    obtain ⟨rfl, rfl⟩ := EvalM.returns_pure.mp returns
    exact .proxy layout
  all_goals
    simp only [formStep] at returns
    exact (EvalM.returns_refuse returns).elim

open Lean.Order in
theorem admissible_expressionSound (frame : Frame) : admissible (ExpressionSound frame) :=
  admissible_returns _

open Lean.Order in
theorem admissible_formSound (frame : Frame) : admissible (FormSound frame) :=
  admissible_returns₂ _

open Lean.Order in
theorem admissible_expressionsSound (frame : Frame) : admissible (ExpressionsSound frame) :=
  admissible_returns _

/-- The evaluator is sound for expression occurrences. -/
theorem evalExpression_sound (frame : Frame) : ExpressionSound frame (evalExpression frame) :=
  evalExpression.fixpoint_induct frame (ExpressionSound frame) (FormSound frame)
    (ExpressionsSound frame) (admissible_expressionSound frame) (admissible_formSound frame)
    (admissible_expressionsSound frame)
    (fun _ formSound => expressionStep_sound formSound)
    (fun _ _ expressionSound expressionsSound =>
      formStep_sound expressionSound expressionsSound)
    (fun _ _ expressionSound expressionsSound =>
      expressionsStep_sound expressionSound expressionsSound)

/-- The evaluator is sound for lists of expression occurrences. -/
theorem evalExpressions_sound (frame : Frame) :
    ExpressionsSound frame (evalExpressions frame) :=
  evalExpressions.fixpoint_induct frame (ExpressionSound frame) (FormSound frame)
    (ExpressionsSound frame) (admissible_expressionSound frame) (admissible_formSound frame)
    (admissible_expressionsSound frame)
    (fun _ formSound => expressionStep_sound formSound)
    (fun _ _ expressionSound expressionsSound =>
      formStep_sound expressionSound expressionsSound)
    (fun _ _ expressionSound expressionsSound =>
      expressionsStep_sound expressionSound expressionsSound)

/-- A run of the evaluator on an expression occurrence that returns `value` in `after` is a
derivation: the expression evaluates to `value` from `before`, leaving `after`. There is no
premise about the program. -/
theorem evalExpression_evaluates {frame : Frame} {id : ExpressionId} {before after : Heap}
    {value : Value}
    (returns : (evalExpression frame id).Returns before value after) :
    ExpressionEvaluates frame.program frame.context frame.evidence frame.source
      frame.environment before id value after :=
  evalExpression_sound frame id before value after returns

/-- `evalExpression_evaluates` for a list of occurrences. -/
theorem evalExpressions_evaluate {frame : Frame} {ids : List ExpressionId}
    {before after : Heap} {values : List Value}
    (returns : (evalExpressions frame ids).Returns before values after) :
    ExpressionsEvaluate frame.program frame.context frame.evidence frame.source
      frame.environment before ids values after :=
  evalExpressions_sound frame ids before values after returns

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

/-! ## The frame of a function's body -/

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

/-- The frame of a body's instance under a dictionary and an environment. -/
def bodyFrame (program : SourceSemantics.Program) (bodyInstance : BodyInstance)
    (evidence : EvidenceEnvironment) (environment : Environment) : Frame :=
  ⟨program, bodyInstance.context, evidence, bodyInstance.source, environment⟩

end Solcore.Prove.Eval
