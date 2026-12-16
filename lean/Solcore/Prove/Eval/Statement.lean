import Solcore.Prove.Eval.Assembly
import Solcore.Prove.Eval.Expression
import Solcore.Prove.Eval.Pattern
import Solcore.Prove.Eval.SignatureEquality

/-!
# The steps of statements and bodies

One step of the evaluator at a statement occurrence, at a list of statements, at the
statements of a function and at a body's instance, each a function of the evaluator's own
functions, which `Evaluator` ties into a fixed point. Main declarations: `statementStep`,
`statementFormStep`, `statementsStep`, `functionStatementsStep`, `loopStep`, `forItemsStep`,
`bodyStep`, `closureStep`, and the steps without recursion with what their runs show.

Covered: `let` of a monomorphic binder with and without an initializer, `return`, an
expression statement, `=` to a local, `if`, a block, `match` of one scrutinee over
constructor, tuple, Boolean, integer, binder and wildcard patterns, `for` with header items
that are a `let`, an expression or `=` to a local, `while`, `break`, `continue` and `assembly`. Refused
with `Refusal.notCovered`: a generalized binder, a compound assignment, an assignment to a
projection and `~=`.

A statement's result is the context after it and the control outcome of the semantics.
A frame-ending assembly block raises the source fault `halted`.
-/

set_option autoImplicit false

namespace Solcore.Prove.Eval

open Solcore.Frontend
open Solcore.Frontend.SourceInference
open Solcore.SourceSemantics
open Solcore.SourceSemantics.Dynamic

/-- The context after a statement, and its control outcome. -/
abbrev StatementResult := SourceSemantics.Context × ControlOutcome

/-- The context and the environment after an item of a loop's header. -/
abbrev ItemResult := SourceSemantics.Context × Environment

/-! ## Steps without recursion -/

/-- A new cell of a type with an optional value, and its location. -/
def allocate (type : TypeSystem.Ty) (value : Option Value) : EvalM Location := do
  let heap ← get
  set (allocateCell heap type value).2
  pure (allocateCell heap type value).1

/-- A cell for each binder with its value, left to right, the latest binder first in the
environment. -/
def allocateBinders : Environment → List TypedBinder → List Value → EvalM Environment
  | environment, [], [] => pure environment
  | environment, binder :: binders, value :: values => do
      let location ← allocate binder.scheme.body (some value)
      allocateBinders ((binder.id, location) :: environment) binders values
  | _, _ :: _, [] => refuse (.failed "binder arity")
  | _, [], _ :: _ => refuse (.failed "binder arity")

/-- The location and the cell of a place that is a local without projections. -/
def resolveLocal (frame : Frame) (place : PlaceResolution) : EvalM (Location × Cell) := do
  test place.projections.isEmpty (.notCovered "assignment to a projection")
  let location ← require (lookupLocal? frame.environment place.root) (.failed "local binding")
  let heap ← get
  let cell ← require (readCell? heap location) (.failed "local cell")
  test (rootInitial? cell).isSome (.notCovered "assignment to a generalized local")
  pure (location, cell)

/-- Write a value to the cell of a local whose type is still the one its place was resolved
at. -/
def writeLocal (location : Location) (rootType : TypeSystem.Ty) (value : Value) : EvalM Unit := do
  let heap ← get
  let cell ← require (readCell? heap location) (.failed "local cell")
  test (decide (cell.type = rootType)) (.failed "root type")
  test (rootInitial? cell).isSome (.notCovered "assignment to a generalized local")
  let written ← require (writeValue? heap location (some value)) (.failed "cell write")
  set written

/-- The frame of a closure's application, as `ClosureFrame` states it, from the closure's
context, its dictionary and its source's owner: the context is at the program's signatures and
at the owner, its requirement ledger has unique ids, and the dictionary covers it. The captured
environment, the parameters and the body are not read, so one fact about a lambda covers every
closure that it makes. -/
def closureFrameOK (program : SourceSemantics.Program) (context : SourceSemantics.Context)
    (evidence : EvidenceEnvironment) (owner : Resolved.DeclarationId) : Bool :=
  decide (context.signatures = program.signatures) &&
    decide (context.currentDeclaration = some owner) &&
    decide ((context.solvedRequirements.map (·.id)).Nodup) &&
    evidenceCovers context evidence

/-- The result of a statement that ran a nested list of statements: the statement's own
context, and the list's outcome with the environment as it was before the statement. -/
def leave (frame : Frame) (result : StatementResult) : StatementResult :=
  (frame.context, restoreControl frame.environment result.2)

/-! ## The step functions -/

/-- One item of a `for` header. -/
def forItemStep (frame : Frame) (evalExpression : ExpressionId → EvalM Value) :
    ForItemForm → EvalM ItemResult
  | .letDecl binder none => do
      let extended ← require (extendBinder? frame.source.owner frame.context binder)
        (.notCovered "binder of a let")
      let location ← allocate binder.scheme.body none
      pure (extended, (binder.id, location) :: frame.environment)
  | .letDecl binder (some initializer) => do
      let extended ← require (extendBinder? frame.source.owner frame.context binder)
        (.notCovered "binder of a let")
      let value ← evalExpression initializer
      let location ← allocate binder.scheme.body (some value)
      pure (extended, (binder.id, location) :: frame.environment)
  | .expression expression => do
      let _ ← evalExpression expression
      pure (frame.context, frame.environment)
  | .assignValue assignment operator rhs => do
      test (decide (operator = .equal)) (.notCovered "compound assignment")
      let target ← resolveLocal frame assignment.target
      let value ← evalExpression rhs
      writeLocal target.1 target.2.type value
      pure (frame.context, frame.environment)
  | .assignBitNot _ => refuse (.notCovered "bitwise-not assignment")

/-- The items of a `for` header, left to right, each under the context and the environment
that the one before leaves. -/
def forItemsStep (evalExpression : Frame → ExpressionId → EvalM Value) :
    Frame → List ForItemForm → EvalM ItemResult
  | frame, [] => pure (frame.context, frame.environment)
  | frame, item :: items => do
      let result ← forItemStep frame (evalExpression frame) item
      forItemsStep evalExpression
        ⟨frame.program, result.1, frame.evidence, frame.source, result.2⟩ items

/-- One round of a loop: the condition, the body, the post items of the header, and the loop
again. The post items run under the loop's own frame, and what they bind is dropped. -/
def loopStep (frame : Frame) (evalExpression : ExpressionId → EvalM Value)
    (evalStatements : List StatementId → EvalM StatementResult)
    (evalItems : List ForItemForm → EvalM ItemResult) (again : EvalM StatementResult)
    (condition : ExpressionId) (post : List ForItemForm) (body : List StatementId) :
    EvalM StatementResult := do
  let chosen ← evalExpression condition
  match chosen with
  | .bool false => pure (frame.context, .fallthrough frame.environment)
  | .bool true => do
      let result ← evalStatements body
      match result.2 with
      | .fallthrough _ => do
          let _ ← evalItems post
          again
      | .continuing _ => do
          let _ ← evalItems post
          again
      | .breaking _ => pure (frame.context, .fallthrough frame.environment)
      | .returned value => pure (frame.context, .returned value)
      | .fault _ => refuse (.failed "outcome of a body")
  | _ => refuse (.failed "condition")

/-- One statement form. A nested list of statements runs at the frame it is given, which for
the arm of a `match` holds the pattern's binders, and a `for` loop at the frame that the
initializer of its header leaves. A `while` loop is the loop without post items. -/
def statementFormStep (frame : Frame) (evalExpression : ExpressionId → EvalM Value)
    (evalStatements : Frame → List StatementId → EvalM StatementResult)
    (evalItems : List ForItemForm → EvalM ItemResult)
    (evalLoop : Frame → ExpressionId → List ForItemForm → List StatementId →
      EvalM StatementResult) :
    StatementForm → EvalM StatementResult
  | .letDecl binder none => do
      let extended ← require (extendBinder? frame.source.owner frame.context binder)
        (.notCovered "binder of a let")
      let location ← allocate binder.scheme.body none
      pure (extended, .fallthrough ((binder.id, location) :: frame.environment))
  | .letDecl binder (some initializer) => do
      let extended ← require (extendBinder? frame.source.owner frame.context binder)
        (.notCovered "binder of a let")
      let value ← evalExpression initializer
      let location ← allocate binder.scheme.body (some value)
      pure (extended, .fallthrough ((binder.id, location) :: frame.environment))
  | .returnStmt none => pure (frame.context, .returned .unit)
  | .returnStmt (some expression) => do
      let value ← evalExpression expression
      pure (frame.context, .returned value)
  | .expression expression _ => do
      let _ ← evalExpression expression
      pure (frame.context, .fallthrough frame.environment)
  | .assignValue assignment operator rhs => do
      test (decide (operator = .equal)) (.notCovered "compound assignment")
      let target ← resolveLocal frame assignment.target
      let value ← evalExpression rhs
      writeLocal target.1 target.2.type value
      pure (frame.context, .fallthrough frame.environment)
  | .ifThen condition thenBody elseBody => do
      let chosen ← evalExpression condition
      match chosen, elseBody with
      | .bool true, _ => do
          let result ← evalStatements frame thenBody
          pure (leave frame result)
      | .bool false, some body => do
          let result ← evalStatements frame body
          pure (leave frame result)
      | .bool false, none => pure (frame.context, .fallthrough frame.environment)
      | _, _ => refuse (.failed "condition")
  | .block body => do
      let result ← evalStatements frame body
      pure (leave frame result)
  | .matchWith resolution => do
      let scrutineeNode ← require (frame.source.lookupExpression? resolution.scrutinee)
        (.failed "scrutinee occurrence")
      let scrutinee ← evalExpression resolution.scrutinee
      let _ ← allocate scrutineeNode.type (some scrutinee)
      match selectCase? frame.context scrutinee resolution.cases resolution.defaultBody with
      | some (.arm body bindings) => do
          let armContext ← require
            (extendBinders? frame.source.owner frame.context (bindings.map Prod.fst))
            (.notCovered "binders of a pattern")
          let armEnvironment ← allocateBinders frame.environment (bindings.map Prod.fst)
            (bindings.map Prod.snd)
          let result ← evalStatements
            ⟨frame.program, armContext, frame.evidence, frame.source, armEnvironment⟩ body
          pure (leave frame result)
      | some (.default body) => do
          let result ← evalStatements frame body
          pure (leave frame result)
      | some .noBranch => pure (frame.context, .fallthrough frame.environment)
      | none => refuse (.notCovered "pattern")
  | .assignBitNot _ => refuse (.notCovered "bitwise-not assignment")
  | .forLoop initializer condition post body => do
      let loop ← evalItems initializer
      let result ← evalLoop
        ⟨frame.program, loop.1, frame.evidence, frame.source, loop.2⟩ condition post body
      pure (leave frame result)
  | .whileLoop condition body => do
      let result ← evalLoop frame condition [] body
      pure (leave frame result)
  | .breakStmt => pure (frame.context, .breaking frame.environment)
  | .continueStmt => pure (frame.context, .continuing frame.environment)
  | .assembly locals block => do
      evalAssembly frame.environment locals block
      pure (frame.context, .fallthrough frame.environment)

/-- One statement occurrence: its node, then its form. -/
def statementStep (frame : Frame) (evalExpression : ExpressionId → EvalM Value)
    (evalStatements : Frame → List StatementId → EvalM StatementResult)
    (evalItems : List ForItemForm → EvalM ItemResult)
    (evalLoop : Frame → ExpressionId → List ForItemForm → List StatementId →
      EvalM StatementResult) (id : StatementId) :
    EvalM StatementResult := do
  let node ← require (frame.source.lookupStatement? id) (.failed "statement occurrence")
  statementFormStep frame evalExpression evalStatements evalItems evalLoop node.form

/-- A list of statements: the rest runs under the context and the environment that the first
leaves, and only if the first falls through. -/
def statementsStep (frame : Frame) (evalStatement : StatementId → EvalM StatementResult)
    (evalStatements : Frame → List StatementId → EvalM StatementResult) :
    List StatementId → EvalM StatementResult
  | [] => pure (frame.context, .fallthrough frame.environment)
  | id :: rest => do
      let result ← evalStatement id
      match result.2 with
      | .fallthrough next =>
          evalStatements ⟨frame.program, result.1, frame.evidence, frame.source, next⟩ rest
      | _ => pure result

/-- The statements of a function: as a list, but a last expression statement without a
semicolon is what the function returns. -/
def functionStatementsStep (frame : Frame) (evalExpression : ExpressionId → EvalM Value)
    (evalStatement : StatementId → EvalM StatementResult)
    (evalFunctionStatements : Frame → List StatementId → EvalM StatementResult) :
    List StatementId → EvalM StatementResult
  | [] => pure (frame.context, .fallthrough frame.environment)
  | [id] => do
      let node ← require (frame.source.lookupStatement? id) (.failed "statement occurrence")
      match node.form with
      | .expression expression false => do
          let value ← evalExpression expression
          pure (frame.context, .returned value)
      | _ => evalStatement id
  | id :: following :: rest => do
      let result ← evalStatement id
      match result.2 with
      | .fallthrough next =>
          evalFunctionStatements
            ⟨frame.program, result.1, frame.evidence, frame.source, next⟩ (following :: rest)
      | _ => pure result

/-- Why a dictionary is not a body's: it holds one goal with two different evidences, which
`lookupEvidence?` does not choose between, or it does not cover the body's context. -/
def dictionaryRefusal (evidence : EvidenceEnvironment) : Refusal :=
  if evidence.any fun entry => evidence.any fun other =>
      decide (other.1 = entry.1) && !evidenceSame other.2 entry.2 then
    .failed "a goal with two evidences in a dictionary"
  else .failed "dictionary of a body"

/-- The body of an instance under a dictionary on argument values: the dictionary covers the
instance's context, the parameters get their cells, and the statements run from an environment
of the parameters alone. A body that falls through returns unit. -/
def bodyStep
    (evalFunctionStatements : Frame → List StatementId → EvalM StatementResult)
    (program : SourceSemantics.Program) (bodyInstance : BodyInstance)
    (evidence : EvidenceEnvironment) (arguments : List Value) : EvalM Value := do
  test (evidenceCovers bodyInstance.context evidence) (dictionaryRefusal evidence)
  let roots ← require (statementRoots? bodyInstance.source.roots)
    (.notCovered "expression root")
  let lexicalContext ← require
    (extendBinders? bodyInstance.source.owner bodyInstance.context bodyInstance.source.inputs)
    (.notCovered "parameters of a body")
  let environment ← allocateBinders [] bodyInstance.source.inputs arguments
  let result ← evalFunctionStatements
    ⟨program, lexicalContext, evidence, bodyInstance.source, environment⟩ roots
  match result.2 with
  | .returned value => pure value
  | .fallthrough _ => do
      test (decide (bodyInstance.resultType = .unit)) (.failed "result of a body")
      pure .unit
  | _ => refuse (.notCovered "control leaving a body")

/-- A closure on argument values, as the closure rules apply it: the arity, the frame, the
parameters' context, a copy of the captured environment with a cell for each parameter on top,
then the body's statements under the closure's dictionary. A body that falls through returns
unit. -/
def closureStep
    (evalFunctionStatements : Frame → List StatementId → EvalM StatementResult)
    (program : SourceSemantics.Program) (function : Closure) (arguments : List Value) :
    EvalM Value :=
  if function.parameters.length = arguments.length then do
    test (closureFrameOK program function.context function.evidence function.source.owner)
      (.failed "frame of a closure")
    let callContext ← require
      (extendBinders? function.source.owner function.context function.parameters)
      (.notCovered "parameters of a closure")
    let entry ← copyEnvironment function.source function.captured
    let environment ← allocateBinders entry function.parameters arguments
    let result ← evalFunctionStatements
      ⟨program, callContext, function.evidence, function.source, environment⟩ function.body
    match result.2 with
    | .returned value => pure value
    | .fallthrough _ => do
        test (decide (function.resultType = .unit)) (.failed "result of a closure")
        pure .unit
    | _ => refuse (.notCovered "control leaving a closure")
  else
    fault (.argumentArityMismatch function.parameters.length arguments.length)

open Lean.Order in
@[partial_fixpoint_monotone]
theorem monotone_forItemStep {γ : Type} [PartialOrder γ] (frame : Frame) (item : ForItemForm)
    (evalExpression : γ → ExpressionId → EvalM Value)
    (expressionMonotone : monotone evalExpression) :
    monotone (fun recursion => forItemStep frame (evalExpression recursion) item) := by
  unfold forItemStep
  repeat' first
    | exact monotone_apply _ _ expressionMonotone
    | monotonicity

open Lean.Order in
theorem monotone_forItemsStep_at {γ : Type} [PartialOrder γ]
    (evalExpression : γ → Frame → ExpressionId → EvalM Value)
    (expressionMonotone : monotone evalExpression) (items : List ForItemForm) :
    ∀ frame : Frame,
      monotone (fun recursion => forItemsStep (evalExpression recursion) frame items) := by
  induction items with
  | nil =>
      intro frame
      unfold forItemsStep
      monotonicity
  | cons item items ih =>
      intro frame
      unfold forItemsStep
      repeat' first
        | exact ih _
        | exact monotone_forItemStep _ _ _ (monotone_apply _ _ expressionMonotone)
        | monotonicity

open Lean.Order in
@[partial_fixpoint_monotone]
theorem monotone_forItemsStep {γ : Type} [PartialOrder γ]
    (evalExpression : γ → Frame → ExpressionId → EvalM Value)
    (expressionMonotone : monotone evalExpression) (frame : Frame) :
    monotone (fun recursion => forItemsStep (evalExpression recursion) frame) :=
  monotone_of_monotone_apply _ fun items =>
    monotone_forItemsStep_at evalExpression expressionMonotone items frame

open Lean.Order in
@[partial_fixpoint_monotone]
theorem monotone_loopStep {γ : Type} [PartialOrder γ] (frame : Frame)
    (condition : ExpressionId) (post : List ForItemForm) (body : List StatementId)
    (evalExpression : γ → ExpressionId → EvalM Value)
    (evalStatements : γ → List StatementId → EvalM StatementResult)
    (evalItems : γ → List ForItemForm → EvalM ItemResult) (again : γ → EvalM StatementResult)
    (expressionMonotone : monotone evalExpression)
    (statementsMonotone : monotone evalStatements) (itemsMonotone : monotone evalItems)
    (againMonotone : monotone again) :
    monotone (fun recursion =>
      loopStep frame (evalExpression recursion) (evalStatements recursion)
        (evalItems recursion) (again recursion) condition post body) := by
  unfold loopStep
  repeat' first
    | exact monotone_apply _ _ expressionMonotone
    | exact monotone_apply _ _ statementsMonotone
    | exact monotone_apply _ _ itemsMonotone
    | exact againMonotone
    | monotonicity

open Lean.Order in
@[partial_fixpoint_monotone]
theorem monotone_statementFormStep {γ : Type} [PartialOrder γ] (frame : Frame)
    (form : StatementForm) (evalExpression : γ → ExpressionId → EvalM Value)
    (evalStatements : γ → Frame → List StatementId → EvalM StatementResult)
    (evalItems : γ → List ForItemForm → EvalM ItemResult)
    (evalLoop : γ → Frame → ExpressionId → List ForItemForm → List StatementId →
      EvalM StatementResult)
    (expressionMonotone : monotone evalExpression)
    (statementsMonotone : monotone evalStatements) (itemsMonotone : monotone evalItems)
    (loopMonotone : monotone evalLoop) :
    monotone (fun recursion =>
      statementFormStep frame (evalExpression recursion) (evalStatements recursion)
        (evalItems recursion) (evalLoop recursion) form) := by
  unfold statementFormStep
  repeat' first
    | exact monotone_apply _ _ expressionMonotone
    | exact monotone_apply _ _ (monotone_apply _ _ statementsMonotone)
    | exact monotone_apply _ _ itemsMonotone
    | exact monotone_apply _ _
        (monotone_apply _ _ (monotone_apply _ _ (monotone_apply _ _ loopMonotone)))
    | monotonicity

open Lean.Order in
@[partial_fixpoint_monotone]
theorem monotone_statementStep {γ : Type} [PartialOrder γ] (frame : Frame) (id : StatementId)
    (evalExpression : γ → ExpressionId → EvalM Value)
    (evalStatements : γ → Frame → List StatementId → EvalM StatementResult)
    (evalItems : γ → List ForItemForm → EvalM ItemResult)
    (evalLoop : γ → Frame → ExpressionId → List ForItemForm → List StatementId →
      EvalM StatementResult)
    (expressionMonotone : monotone evalExpression)
    (statementsMonotone : monotone evalStatements) (itemsMonotone : monotone evalItems)
    (loopMonotone : monotone evalLoop) :
    monotone (fun recursion =>
      statementStep frame (evalExpression recursion) (evalStatements recursion)
        (evalItems recursion) (evalLoop recursion) id) := by
  unfold statementStep
  repeat' first
    | exact monotone_statementFormStep _ _ _ _ _ _ expressionMonotone statementsMonotone
        itemsMonotone loopMonotone
    | monotonicity

open Lean.Order in
@[partial_fixpoint_monotone]
theorem monotone_statementsStep {γ : Type} [PartialOrder γ] (frame : Frame)
    (ids : List StatementId) (evalStatement : γ → StatementId → EvalM StatementResult)
    (evalStatements : γ → Frame → List StatementId → EvalM StatementResult)
    (statementMonotone : monotone evalStatement)
    (statementsMonotone : monotone evalStatements) :
    monotone (fun recursion =>
      statementsStep frame (evalStatement recursion) (evalStatements recursion) ids) := by
  unfold statementsStep
  repeat' first
    | exact monotone_apply _ _ statementMonotone
    | exact monotone_apply _ _ (monotone_apply _ _ statementsMonotone)
    | monotonicity

open Lean.Order in
@[partial_fixpoint_monotone]
theorem monotone_functionStatementsStep {γ : Type} [PartialOrder γ] (frame : Frame)
    (ids : List StatementId) (evalExpression : γ → ExpressionId → EvalM Value)
    (evalStatement : γ → StatementId → EvalM StatementResult)
    (evalFunctionStatements : γ → Frame → List StatementId → EvalM StatementResult)
    (expressionMonotone : monotone evalExpression) (statementMonotone : monotone evalStatement)
    (functionStatementsMonotone : monotone evalFunctionStatements) :
    monotone (fun recursion =>
      functionStatementsStep frame (evalExpression recursion) (evalStatement recursion)
        (evalFunctionStatements recursion) ids) := by
  unfold functionStatementsStep
  repeat' first
    | exact monotone_apply _ _ expressionMonotone
    | exact monotone_apply _ _ statementMonotone
    | exact monotone_apply _ _ (monotone_apply _ _ functionStatementsMonotone)
    | monotonicity

open Lean.Order in
@[partial_fixpoint_monotone]
theorem monotone_bodyStep {γ : Type} [PartialOrder γ] (program : SourceSemantics.Program)
    (bodyInstance : BodyInstance) (evidence : EvidenceEnvironment) (arguments : List Value)
    (evalFunctionStatements : γ → Frame → List StatementId → EvalM StatementResult)
    (functionStatementsMonotone : monotone evalFunctionStatements) :
    monotone (fun recursion =>
      bodyStep (evalFunctionStatements recursion) program bodyInstance evidence arguments) := by
  unfold bodyStep
  repeat' first
    | exact monotone_apply _ _ (monotone_apply _ _ functionStatementsMonotone)
    | monotonicity

open Lean.Order in
@[partial_fixpoint_monotone]
theorem monotone_closureStep {γ : Type} [PartialOrder γ] (program : SourceSemantics.Program)
    (evalFunctionStatements : γ → Frame → List StatementId → EvalM StatementResult)
    (functionStatementsMonotone : monotone evalFunctionStatements) :
    monotone (fun recursion => closureStep (evalFunctionStatements recursion) program) := by
  apply monotone_of_monotone_apply
  intro function
  apply monotone_of_monotone_apply
  intro arguments
  unfold closureStep
  repeat' first
    | exact monotone_apply _ _ (monotone_apply _ _ functionStatementsMonotone)
    | monotonicity

/-! ## What the steps without recursion show -/

/-- A closure's frame, from its test. -/
theorem closureFrameOK_sound {program : SourceSemantics.Program} {function : Closure}
    (accepted : closureFrameOK program function.context function.evidence
      function.source.owner = true) :
    ClosureFrame program function := by
  simp only [closureFrameOK, Bool.and_eq_true, decide_eq_true_eq] at accepted
  obtain ⟨⟨⟨signatures, owner⟩, requirements⟩, covers⟩ := accepted
  exact ⟨signatures, owner, requirements, evidenceCovers_sound covers⟩

/-- The test of a closure's frame from its four facts. A proof about a program states the
signatures by `rfl`, so that no equality of signatures is decided. -/
theorem closureFrameOK_of {program : SourceSemantics.Program} {context : SourceSemantics.Context}
    {evidence : EvidenceEnvironment} {owner : Resolved.DeclarationId}
    (signatures : context.signatures = program.signatures)
    (owned : context.currentDeclaration = some owner)
    (ledger : (context.solvedRequirements.map (·.id)).Nodup)
    (covers : evidenceCovers context evidence = true) :
    closureFrameOK program context evidence owner = true := by
  simp only [closureFrameOK, signatures, owned, ledger, covers, decide_true, Bool.and_self]

theorem allocate_sound {type : TypeSystem.Ty} {value : Option Value} {before after : Heap}
    {location : Location} (returns : (allocate type value).Returns before location after) :
    Heap.Allocates before type value location after := by
  simp only [allocate, EvalM.returns_bind, EvalM.returns_get, EvalM.returns_set] at returns
  obtain ⟨heap, _, ⟨rfl, rfl⟩, _, _, rfl, returns⟩ := returns
  obtain ⟨rfl, rfl⟩ := EvalM.returns_pure.mp returns
  exact allocateCell_allocates _ _ _

theorem allocate_faults {type : TypeSystem.Ty} {value : Option Value} {before after : Heap}
    {reason : SemanticFault} : (allocate type value).Faults before reason after ↔ False := by
  simp only [allocate, EvalM.faults_bind, EvalM.faults_get, EvalM.faults_set,
    EvalM.faults_pure, false_or, and_false, exists_false]

theorem allocateBinders_sound :
    ∀ {environment final : Environment} {binders : List TypedBinder} {values : List Value}
      {before after : Heap},
      (allocateBinders environment binders values).Returns before final after →
        BindersAllocate environment before binders values final after
  | _, _, [], [], _, _, returns => by
      simp only [allocateBinders] at returns
      obtain ⟨rfl, rfl⟩ := EvalM.returns_pure.mp returns
      exact .nil _ _
  | _, _, _ :: _, _ :: _, _, _, returns => by
      simp only [allocateBinders, EvalM.returns_bind] at returns
      obtain ⟨location, middle, allocates, tail⟩ := returns
      exact .cons (allocate_sound allocates) (allocateBinders_sound tail)
  | _, _, _ :: _, [], _, _, returns => by
      simp only [allocateBinders] at returns
      exact (EvalM.returns_refuse returns).elim
  | _, _, [], _ :: _, _, _, returns => by
      simp only [allocateBinders] at returns
      exact (EvalM.returns_refuse returns).elim

theorem allocateBinders_never_faults :
    ∀ {environment : Environment} {binders : List TypedBinder} {values : List Value}
      {before after : Heap} {reason : SemanticFault},
      ¬ (allocateBinders environment binders values).Faults before reason after
  | _, [], [], _, _, _, faults => by
      simp only [allocateBinders] at faults
      exact EvalM.faults_pure.mp faults
  | _, _ :: _, _ :: _, _, _, _, faults => by
      simp only [allocateBinders, EvalM.faults_bind, allocate_faults, false_or] at faults
      obtain ⟨_, _, _, tail⟩ := faults
      exact allocateBinders_never_faults tail
  | _, _ :: _, [], _, _, _, faults => by
      simp only [allocateBinders] at faults
      exact EvalM.faults_refuse.mp faults
  | _, [], _ :: _, _, _, _, faults => by
      simp only [allocateBinders] at faults
      exact EvalM.faults_refuse.mp faults

theorem allocateBinders_faults {environment : Environment} {binders : List TypedBinder}
    {values : List Value} {before after : Heap} {reason : SemanticFault} :
    (allocateBinders environment binders values).Faults before reason after ↔ False :=
  iff_false_intro allocateBinders_never_faults

/-- A run of `resolveLocal` leaves the heap as it was and resolves the place at its cell, with
no projection. -/
theorem resolveLocal_sound {frame : Frame} {place : PlaceResolution} {before after : Heap}
    {target : Location × Cell}
    (returns : (resolveLocal frame place).Returns before target after) :
    after = before ∧ ∃ initial,
      SourcePlaceResolves frame.program frame.context frame.evidence frame.source
        frame.environment before place
        { location := target.1, rootType := target.2.type, valueType := place.type,
          projections := [], selected := initial } before := by
  simp only [resolveLocal, EvalM.returns_bind, EvalM.returns_test, EvalM.returns_require,
    EvalM.returns_get] at returns
  obtain ⟨_, _, ⟨plain, rfl⟩, location, _, ⟨lookup, rfl⟩, heap, _, ⟨rfl, rfl⟩, cell, _,
    ⟨read, rfl⟩, _, _, ⟨known, rfl⟩, returns⟩ := returns
  obtain ⟨rfl, rfl⟩ := EvalM.returns_pure.mp returns
  obtain ⟨initial, initialEq⟩ := Option.isSome_iff_exists.mp known
  refine ⟨rfl, initial,
    .intro (lookupLocal?_sound lookup) (readCell?_sound read) ?_ (readCell?_sound read)
      (rootInitial?_sound initialEq) .nil⟩
  rw [List.isEmpty_iff.mp plain]
  exact .nil

theorem resolveLocal_faults {frame : Frame} {place : PlaceResolution} {before after : Heap}
    {reason : SemanticFault} :
    (resolveLocal frame place).Faults before reason after ↔ False := by
  simp only [resolveLocal, EvalM.faults_bind, EvalM.faults_test, EvalM.faults_require,
    EvalM.faults_get, EvalM.faults_pure, false_or, and_false, exists_false]

/-- A run of `writeLocal` writes a resolved place without projections, for every modification
that the written value satisfies. -/
theorem writeLocal_sound {location : Location} {rootType : TypeSystem.Ty} {value : Value}
    {before after : Heap} {done : Unit}
    (returns : (writeLocal location rootType value).Returns before done after)
    {Modify : Option Value → Value → Prop} (modified : ∀ current, Modify current value)
    (valueType : TypeSystem.Ty) (selected : Option Value) :
    ResolvedPlaceWrites Modify before
      { location := location, rootType := rootType, valueType := valueType,
        projections := [], selected := selected } value after := by
  simp only [writeLocal, EvalM.returns_bind, EvalM.returns_test, EvalM.returns_require,
    EvalM.returns_get, EvalM.returns_set, decide_eq_true_eq] at returns
  obtain ⟨heap, _, ⟨rfl, rfl⟩, cell, _, ⟨read, rfl⟩, _, _, ⟨typeEq, rfl⟩, _, _,
    ⟨known, rfl⟩, written, _, ⟨write, rfl⟩, rfl⟩ := returns
  obtain ⟨initial, initialEq⟩ := Option.isSome_iff_exists.mp known
  exact .intro (readCell?_sound read) typeEq (rootInitial?_sound initialEq)
    (.leaf (modified initial)) (writeValue?_sound write)

theorem writeLocal_faults {location : Location} {rootType : TypeSystem.Ty} {value : Value}
    {before after : Heap} {reason : SemanticFault} :
    (writeLocal location rootType value).Faults before reason after ↔ False := by
  simp only [writeLocal, EvalM.faults_bind, EvalM.faults_test, EvalM.faults_require,
    EvalM.faults_get, EvalM.faults_set, false_or, and_false, exists_false]

/-- An outcome that is no fall-through ends a list of statements. -/
theorem terminal_of_not_fallthrough {outcome : ControlOutcome}
    (terminal : ∀ environment, outcome = .fallthrough environment → False) :
    TerminalControl outcome := by
  cases outcome with
  | «fallthrough» environment => exact (terminal environment rfl).elim
  | returned value => exact .returned value
  | breaking environment => exact .breaking environment
  | continuing environment => exact .continuing environment
  | fault reason => exact .fault reason

end Solcore.Prove.Eval
