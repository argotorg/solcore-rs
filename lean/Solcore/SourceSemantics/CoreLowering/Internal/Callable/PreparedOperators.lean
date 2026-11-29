import Solcore.SourceSemantics.CoreLowering.Internal.Callable.PreparedMethods
import Solcore.SourceSemantics.CoreLowering.Internal.Callable.CallEvidence
import Solcore.SourceSemantics.CoreLowering.Internal.Callable.CoercionMethods
import Solcore.SourceSemantics.CoreLowering.Internal.Callable.CoercionSourceSelection

/-!
# Prepared operators

Source bounds and meaning of prepared operators.
-/

section
-- leanmerge: from Solcore.SourceSemantics.CoreLowering.CallablePreparedOperatorSourceBounds
/-! Original source children of prepared operators retain their own sizes,
ordered intermediate heaps and independently selected method dictionary.
The ordered view below stores each original child. It does not identify the
size of a synthetic argument-list derivation with the raw operator size. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Solcore.SourceSemantics.CoreLowering.CallablePreparedOperatorSourceBounds
open Core Frontend SourceInference

/-- The original raw form judgment, before the original output-coercion path. -/
def RawOutcomeAt (program : Program) (size : Nat) (context : SourceSemantics.Context)
    (evidence : Dynamic.EvidenceEnvironment) (source : TypedSource) (environment : Dynamic.Environment)
    (before : Dynamic.Heap) (node : ExpressionNode) (outcome : Dynamic.ExpressionOutcome) (after : Dynamic.Heap) : Prop :=
  match outcome with
  | .value value => SourceExecutionSize.ExpressionFormEvaluates program size context evidence source environment before
      node.form node.requirements node.coercions value after
  | .fault reason => SourceExecutionSize.ExpressionFormFaults program size context evidence source environment before
      node.form node.requirements node.coercions reason after

def PathAt (program : Program) (size : Nat) (context : SourceSemantics.Context)
    (evidence : Dynamic.EvidenceEnvironment) (before : Dynamic.Heap) (steps : List CoercionStep)
    (value : Dynamic.Value) (outcome : Dynamic.ExpressionOutcome) (after : Dynamic.Heap) : Prop :=
  match outcome with
  | .value result => SourceExecutionSize.CoercionPathExecutes program size context evidence before steps value result after
  | .fault reason => SourceExecutionSize.CoercionPathFaults program size context evidence before steps value reason after

theorem RawOutcomeAt.sound {program size context evidence source environment before node outcome after}
    (raw : RawOutcomeAt program size context evidence source environment before node outcome after) :
    CallableCoercionExpressionMeaning.RawOutcome program context evidence source environment before node outcome after := by
  cases outcome with
  | value value => exact SourceExecutionSize.ExpressionFormEvaluates.sound raw
  | fault reason => exact SourceExecutionSize.ExpressionFormFaults.sound raw

theorem PathAt.sound {program size context evidence before steps value outcome after}
    (path : PathAt program size context evidence before steps value outcome after) :
    CallableCoercionExpressionMeaning.Path program context evidence before steps value outcome after := by
  cases outcome with
  | value result => exact SourceExecutionSize.CoercionPathExecutes.sound path
  | fault reason => exact SourceExecutionSize.CoercionPathFaults.sound path

/-- Each leaf is the original operand derivation, with its own strict bound. -/
inductive ArgumentsAt (program : Program) (budget : Nat) (context : SourceSemantics.Context)
    (evidence : Dynamic.EvidenceEnvironment) (source : TypedSource) (environment : Dynamic.Environment) :
    Dynamic.Heap → List ExpressionId → List Dynamic.Value → Dynamic.Heap → Prop where
  | nil {heap} : ArgumentsAt program budget context evidence source environment heap [] [] heap
  | cons {size before middle after id ids value values}
      (head : SourceExecutionSize.ExpressionEvaluates program size context evidence source environment before id value middle)
      (strict : size < budget)
      (tail : ArgumentsAt program budget context evidence source environment middle ids values after) :
      ArgumentsAt program budget context evidence source environment before (id :: ids) (value :: values) after

inductive ArgumentsFaultAt (program : Program) (budget : Nat) (context : SourceSemantics.Context)
    (evidence : Dynamic.EvidenceEnvironment) (source : TypedSource) (environment : Dynamic.Environment) :
    Dynamic.Heap → List ExpressionId → Dynamic.SemanticFault → Dynamic.Heap → Prop where
  | head {size before after id ids reason}
      (failed : SourceExecutionSize.ExpressionFaults program size context evidence source environment before id reason after)
      (strict : size < budget) : ArgumentsFaultAt program budget context evidence source environment before (id :: ids) reason after
  | tail {size before middle after id ids value reason}
      (head : SourceExecutionSize.ExpressionEvaluates program size context evidence source environment before id value middle)
      (strict : size < budget)
      (tail : ArgumentsFaultAt program budget context evidence source environment middle ids reason after) :
      ArgumentsFaultAt program budget context evidence source environment before (id :: ids) reason after

/-- The body uses the source-selected dictionary at the original body size. -/
inductive RawTraceAt (program : Program) (budget : Nat) (context : SourceSemantics.Context)
    (caller invocation : Dynamic.EvidenceEnvironment) (source : TypedSource) (environment : Dynamic.Environment)
    (before : Dynamic.Heap) (ids : List ExpressionId) (body : Dynamic.BodyInstance) :
    Dynamic.ExpressionOutcome → Dynamic.Heap → Prop where
  | argumentFault {reason after}
      (failed : ArgumentsFaultAt program budget context caller source environment before ids reason after) :
      RawTraceAt program budget context caller invocation source environment before ids body (.fault reason) after
  | apply {bodySize arguments middle outcome after}
      (argumentsEvaluated : ArgumentsAt program budget context caller source environment before ids arguments middle)
      (called : RecursiveNamedCallBounds.BodyOutcome program bodySize body invocation middle arguments outcome after)
      (bodyStrict : bodySize < budget) :
      RawTraceAt program budget context caller invocation source environment before ids body outcome after

theorem ArgumentsAt.sound {program budget context evidence source environment before ids values after}
    (trace : ArgumentsAt program budget context evidence source environment before ids values after) :
    Dynamic.ExpressionsEvaluate program context evidence source environment before ids values after := by
  induction trace with
  | nil => exact .nil
  | cons head _ _ ih => exact .cons head.sound ih

theorem ArgumentsFaultAt.sound {program budget context evidence source environment before ids reason after}
    (trace : ArgumentsFaultAt program budget context evidence source environment before ids reason after) :
    Dynamic.ExpressionsFault program context evidence source environment before ids reason after := by
  induction trace with
  | head failed _ => exact .head failed.sound
  | tail head _ _ ih => exact .tail head.sound ih

theorem RawTraceAt.sound {program budget context caller invocation source environment before ids body outcome after}
    (trace : RawTraceAt program budget context caller invocation source environment before ids body outcome after) :
    NamedCalls.Arguments.Trace program context caller invocation source environment before ids body outcome after := by
  cases trace with
  | argumentFault failed => exact .argumentFault failed.sound
  | apply arguments called _ =>
    cases called with
    | value invoked => exact .apply arguments.sound (.value invoked.sound)
    | fault failed => exact .apply arguments.sound (.fault failed.sound)

/-- A sized argument vector below the budget gives each argument below it. -/
theorem ArgumentsAt.of_sized {program budget context evidence source environment before ids values after size}
    (trace : SourceExecutionSize.ExpressionsEvaluate program size context evidence source environment before ids values after)
    (within : size < budget) :
    ArgumentsAt program budget context evidence source environment before ids values after := by
  induction ids generalizing size before values with
  | nil => cases trace; exact .nil
  | cons id ids ih =>
    cases trace with
    | cons head tail =>
      simp only [SourceExecutionSize.stepSize, List.sum_cons, List.sum_nil] at within
      exact .cons head (by omega) (ih tail (by omega))

/-- A sized argument fault below the budget, argument by argument. -/
theorem ArgumentsFaultAt.of_sized {program budget context evidence source environment before ids reason after size}
    (trace : SourceExecutionSize.ExpressionsFault program size context evidence source environment before ids reason after)
    (within : size < budget) :
    ArgumentsFaultAt program budget context evidence source environment before ids reason after := by
  induction ids generalizing size before with
  | nil => cases trace
  | cons id ids ih =>
    cases trace with
    | head failed =>
      simp only [SourceExecutionSize.stepSize, List.sum_cons, List.sum_nil] at within
      exact .head failed (by omega)
    | tail head tail =>
      simp only [SourceExecutionSize.stepSize, List.sum_cons, List.sum_nil] at within
      exact .tail head (by omega) (ih tail (by omega))

/-- Raw and suffix children are bounded by the same original whole judgment.
The intermediate value and heap remain distinct from the final result. -/
inductive TraceForAt (raw : Nat → Dynamic.ExpressionOutcome → Dynamic.Heap → Prop)
    (path : Nat → Dynamic.Heap → Dynamic.Value → Dynamic.ExpressionOutcome → Dynamic.Heap → Prop)
    (budget : Nat) : Dynamic.ExpressionOutcome → Dynamic.Heap → Prop where
  | rawFault {rawSize reason after} (trace : raw rawSize (.fault reason) after) (strict : rawSize < budget) :
      TraceForAt raw path budget (.fault reason) after
  | path {rawSize pathSize value middle outcome after}
      (rawTrace : raw rawSize (.value value) middle) (suffix : path pathSize middle value outcome after)
      (rawStrict : rawSize < budget) (pathStrict : pathSize < budget) : TraceForAt raw path budget outcome after

theorem TraceForAt.forget
    {raw : Nat → Dynamic.ExpressionOutcome → Dynamic.Heap → Prop}
    {path : Nat → Dynamic.Heap → Dynamic.Value → Dynamic.ExpressionOutcome → Dynamic.Heap → Prop}
    {plainRaw : Dynamic.ExpressionOutcome → Dynamic.Heap → Prop}
    {plainPath : Dynamic.Heap → Dynamic.Value → Dynamic.ExpressionOutcome → Dynamic.Heap → Prop}
    {budget outcome after}
    (rawSound : ∀ {size outcome after}, raw size outcome after → plainRaw outcome after)
    (pathSound : ∀ {size heap value outcome after}, path size heap value outcome after → plainPath heap value outcome after)
    (trace : TraceForAt raw path budget outcome after) :
    CallableCoercionExpressionMeaning.TraceFor plainRaw plainPath outcome after := by
  cases trace with
  | rawFault raw _ => exact .rawFault (rawSound raw)
  | path raw path _ _ => exact .path (rawSound raw) (pathSound path)

private theorem contains_unique {source : TypedSource} {id : ExpressionId} {left right : ExpressionNode}
    (unique : NodeOccurrencesUnique source) (first : ContainsExpression source id left)
    (second : ContainsExpression source id right) : left = right :=
  Option.some.inj ((lookupExpression?_complete unique first).symm.trans (lookupExpression?_complete unique second))

/-- Split the original whole witness without assigning new sizes to either
child. Missing and generalized-local cases are excluded by the actual node. -/
theorem raw_source_inv_sized {program : Program} {context : SourceSemantics.Context}
    {evidence : Dynamic.EvidenceEnvironment} {source : TypedSource} {environment : Dynamic.Environment}
    {before after : Dynamic.Heap} {id : ExpressionId} {node : ExpressionNode}
    {outcome : Dynamic.ExpressionOutcome} {size : Nat}
    (found : source.lookupExpression? id = some node) (unique : NodeOccurrencesUnique source)
    (notLocal : ∀ name binder, node.form ≠ .reference name (.local binder))
    (trace : RecursiveNamedCallBounds.ExpressionOutcome program size context evidence source environment before id outcome after) :
    TraceForAt (fun child => RawOutcomeAt program child context evidence source environment before node)
      (fun child heap value => PathAt program child context evidence heap node.coercions value) size outcome after := by
  have contains := lookupExpression?_sound found
  cases trace with
  | value evaluated =>
    cases evaluated with
    | intro other raw path =>
      have same := contains_unique unique other contains
      subst same
      exact .path raw path (SourceExecutionSize.child_lt_stepSize (by simp))
        (SourceExecutionSize.child_lt_stepSize (by simp))
    | generalizedLocal other form _ _ _ _ _ _ _ =>
      have same := contains_unique unique other contains
      subst same
      exact False.elim (notLocal _ _ form)
  | fault failed =>
    cases failed with
    | missing absent => exact False.elim (Dynamic.ExpressionAbsentIn.excludes_contains absent contains)
    | form other raw =>
      exact .rawFault (contains_unique unique other contains ▸ raw) (SourceExecutionSize.child_lt_stepSize (by simp))
    | coercion other raw failed =>
      have same := contains_unique unique other contains
      subst same
      exact .path raw failed (SourceExecutionSize.child_lt_stepSize (by simp))
        (SourceExecutionSize.child_lt_stepSize (by simp))
    | generalizedLocalRequirement other form _ _ _ _ _ _ _ | generalizedLocalCoercion other form _ _ _ _ _ _ _ =>
      have same := contains_unique unique other contains
      subst same
      exact False.elim (notLocal _ _ form)

section SourceInversion
open Core Frontend SourceInference GeneralHeap ReadOnly CompatiblePayload
open CallablePreparedMethodSelection CallablePreparedMethodRuntimeMeaning
open CallableCoercionExpressionCertificates (Projector Specialized Lowered)

theorem unary_dispatch_unique {operator : Syntax.UnaryOp}
    {leftTrait leftMethod rightTrait rightMethod : String}
    (left : UnaryTraitDispatch operator leftTrait leftMethod)
    (right : UnaryTraitDispatch operator rightTrait rightMethod) :
    leftTrait = rightTrait ∧ leftMethod = rightMethod := by
  cases left <;> cases right
  exact ⟨rfl, rfl⟩

theorem binary_dispatch_valid_left {operator : Syntax.BinaryOp}
    {traitName methodName : String} {value : Dynamic.Value}
    (dispatch : BinaryTraitDispatch operator traitName methodName)
    (invalid : Dynamic.BinaryLeftOperandInvalid operator value) : False := by
  cases dispatch <;> cases invalid

theorem binary_dispatch_unique {operator : Syntax.BinaryOp}
    {leftTrait leftMethod rightTrait rightMethod : String}
    (left : BinaryTraitDispatch operator leftTrait leftMethod)
    (right : BinaryTraitDispatch operator rightTrait rightMethod) :
    leftTrait = rightTrait ∧ leftMethod = rightMethod := by
  cases left <;> cases right <;> exact ⟨rfl, rfl⟩

variable {checkedProgram : CheckedProgram} {project : Projector} {caller : Specialized}
  {compilation : SourceCoreFunctions.Context} {child : SourceCoreEvidence.Child} {fuel : Nat}
  {source : TypedSource} {scope : SourceCoreLocalCell.Scope} {id : ExpressionId}
  {reasonAt : ExpressionId → Word} {policy : SourceCoreFunctions.CallablePolicy}
  {node : ExpressionNode} {output : Lowered}
  {receipt : Operator checkedProgram project caller compilation child fuel source scope id reasonAt policy node output}
  (selected : OperatorSource receipt)
  {program : Program} {context : SourceSemantics.Context} {evidence dictionary : Dynamic.EvidenceEnvironment}
  {sourceBody : Dynamic.BodyInstance}
  (catalog : CallableCoercionSelectionIdentity.Catalog program)
  (ledger : context.solvedRequirements = caller.function.solvedRequirements)
  (selection : Dynamic.OperatorMethodSelected program context evidence selected.traitName selected.methodName
    receipt.requirements sourceBody dictionary)

theorem owned_eq {owned : List RequirementId}
    (layout : Dynamic.OrdinaryRequirementLayout node.requirements node.coercions owned) :
    owned = receipt.requirements := by
  have original := CallableCallRequirementLayouts.ordinary_owned receipt.ordinary
  exact List.append_cancel_right (layout.symm.trans original)

include selected catalog ledger selection in
theorem same_body {otherBody : Dynamic.BodyInstance} {otherDictionary : Dynamic.EvidenceEnvironment}
    (actual : Dynamic.OperatorMethodSelected program context evidence selected.traitName selected.methodName
      receipt.requirements otherBody otherDictionary) : otherBody = sourceBody := by
  have unique := CallableCoercionSelectionIdentity.primary_unique ledger selected.certificate.roots.primarySelected
  apply CallableCoercionSelectionIdentity.body_eq catalog unique
  · simpa only [selected.requirements] using actual
  · simpa only [selected.requirements] using selection

include selected ledger selection in
theorem requirement_safe {failed : RequirementId}
    (fault : Dynamic.RequirementListFaults context evidence receipt.requirements failed) : False := by
  apply CallableCoercionRequirementSafety.selected_safe_for ledger selected.certificate.roots
  · simpa only [selected.requirements] using selection
  · simpa only [selected.requirements] using fault

include selected catalog ledger selection in
/-- Reverse the original raw source outcome, preserving each actual source
dictionary. An argument fault retains the anchor selection without invoking it. -/
theorem OperatorSource.raw_inv_sized {size : Nat} {environment : Dynamic.Environment} {before after : Dynamic.Heap}
    {outcome : Dynamic.ExpressionOutcome}
    (raw : RawOutcomeAt program size context evidence source environment before node outcome after) :
    ∃ actualDictionary,
      Dynamic.OperatorMethodSelected program context evidence selected.traitName selected.methodName
        receipt.requirements sourceBody actualDictionary ∧
      RawTraceAt program size context evidence actualDictionary source environment before
        receipt.arguments sourceBody outcome after := by
  have dispatch := selected.dispatch
  rcases receipt.form with ⟨operator, operand, form, arguments⟩ | ⟨operator, left, right, form, arguments⟩
  · simp only [form] at dispatch
    rw [arguments]
    cases outcome with
    | value value =>
      change SourceExecutionSize.ExpressionFormEvaluates _ _ _ _ _ _ _ _ _ _ _ _ at raw
      rw [form] at raw
      cases raw with
      | unary layout operandEvaluated applied =>
        rw [owned_eq (receipt := receipt) layout] at applied
        rw [selected.requirements] at applied
        cases applied with
        | method actualDispatch actual invoked =>
          rw [← selected.requirements] at actual
          obtain ⟨sameTrait, sameMethod⟩ := unary_dispatch_unique dispatch actualDispatch
          cases sameTrait
          cases sameMethod
          cases same_body selected catalog ledger selection actual
          refine ⟨_, actual, .apply (.cons operandEvaluated ?_ .nil) (.value invoked) ?_⟩
          all_goals (simp only [SourceExecutionSize.stepSize, List.sum_cons, List.sum_nil]; omega)
    | fault reason =>
      change SourceExecutionSize.ExpressionFormFaults _ _ _ _ _ _ _ _ _ _ _ _ at raw
      rw [form] at raw
      cases raw with
      | unaryOperand _ failed =>
        refine ⟨_, selection, .argumentFault (.head failed ?_)⟩
        all_goals (simp only [SourceExecutionSize.stepSize, List.sum_cons, List.sum_nil]; omega)
      | unaryApply layout operandEvaluated failed =>
        rw [owned_eq (receipt := receipt) layout] at failed
        rw [selected.requirements] at failed
        cases failed with
        | requirement fault => exact False.elim (requirement_safe selected ledger selection (by simpa only [selected.requirements] using fault))
        | method actualDispatch actual failed =>
          rw [← selected.requirements] at actual
          obtain ⟨sameTrait, sameMethod⟩ := unary_dispatch_unique dispatch actualDispatch
          cases sameTrait
          cases sameMethod
          cases same_body selected catalog ledger selection actual
          refine ⟨_, actual, .apply (.cons operandEvaluated ?_ .nil) (.fault failed) ?_⟩
          all_goals (simp only [SourceExecutionSize.stepSize, List.sum_cons, List.sum_nil]; omega)
  · simp only [form] at dispatch
    rw [arguments]
    cases outcome with
    | value value =>
      change SourceExecutionSize.ExpressionFormEvaluates _ _ _ _ _ _ _ _ _ _ _ _ at raw
      rw [form] at raw
      cases raw with
      | binaryShortCircuit layout _ _ empty =>
        exact False.elim (receipt.nonempty ((owned_eq (receipt := receipt) layout).symm.trans empty))
      | binaryEvaluateRight layout leftEvaluated _ rightEvaluated applied =>
        rw [owned_eq (receipt := receipt) layout] at applied
        rw [selected.requirements] at applied
        cases applied with
        | method actualDispatch actual invoked =>
          rw [← selected.requirements] at actual
          obtain ⟨sameTrait, sameMethod⟩ := binary_dispatch_unique dispatch actualDispatch
          cases sameTrait
          cases sameMethod
          cases same_body selected catalog ledger selection actual
          refine ⟨_, actual, .apply (.cons leftEvaluated ?_ (.cons rightEvaluated ?_ .nil)) (.value invoked) ?_⟩
          all_goals (simp only [SourceExecutionSize.stepSize, List.sum_cons, List.sum_nil]; omega)
    | fault reason =>
      change SourceExecutionSize.ExpressionFormFaults _ _ _ _ _ _ _ _ _ _ _ _ at raw
      rw [form] at raw
      cases raw with
      | binaryLeft _ failed =>
        refine ⟨_, selection, .argumentFault (.head failed ?_)⟩
        all_goals (simp only [SourceExecutionSize.stepSize, List.sum_cons, List.sum_nil]; omega)
      | binaryLeftOperand _ _ invalid => exact False.elim (binary_dispatch_valid_left dispatch invalid)
      | binaryRight _ leftEvaluated _ failed =>
        refine ⟨_, selection, .argumentFault (.tail leftEvaluated ?_ (.head failed ?_))⟩
        all_goals (simp only [SourceExecutionSize.stepSize, List.sum_cons, List.sum_nil]; omega)
      | binaryApply layout leftEvaluated _ rightEvaluated failed =>
        rw [owned_eq (receipt := receipt) layout] at failed
        rw [selected.requirements] at failed
        cases failed with
        | requirement fault => exact False.elim (requirement_safe selected ledger selection (by simpa only [selected.requirements] using fault))
        | method actualDispatch actual failed =>
          rw [← selected.requirements] at actual
          obtain ⟨sameTrait, sameMethod⟩ := binary_dispatch_unique dispatch actualDispatch
          cases sameTrait
          cases sameMethod
          cases same_body selected catalog ledger selection actual
          refine ⟨_, actual, .apply (.cons leftEvaluated ?_ (.cons rightEvaluated ?_ .nil)) (.fault failed) ?_⟩
          all_goals (simp only [SourceExecutionSize.stepSize, List.sum_cons, List.sum_nil]; omega)


end SourceInversion

section MethodCallInversion
open CallablePreparedMethodSelection
open CallableCoercionExpressionCertificates (Projector Specialized Lowered)

variable {checkedProgram : CheckedProgram} {project : Projector} {caller : Specialized}
  {compilation : SourceCoreFunctions.Context} {child : SourceCoreEvidence.Child} {fuel : Nat}
  {source : TypedSource} {scope : SourceCoreLocalCell.Scope} {id : ExpressionId}
  {reasonAt : ExpressionId → Word} {policy : SourceCoreFunctions.CallablePolicy}
  {node : ExpressionNode} {output : Lowered}
  {receipt : MethodCall checkedProgram project caller compilation child fuel source scope id reasonAt policy node output}
  (selected : MethodCallReceipt receipt)
  {program : Program} {context : SourceSemantics.Context} {evidence dictionary : Dynamic.EvidenceEnvironment}
  {sourceBody : Dynamic.BodyInstance}
  (catalog : CallableCoercionSelectionIdentity.Catalog program)
  (ledger : context.solvedRequirements = caller.function.solvedRequirements)
  (selection : Dynamic.OperatorMethodSelected program context evidence selected.signature.name receipt.methodName
    receipt.requirements sourceBody dictionary)

theorem methodCall_owned_eq {owned : List RequirementId}
    (layout : Dynamic.OrdinaryRequirementLayout node.requirements node.coercions owned) :
    owned = receipt.requirements := by
  have original := CallableCallRequirementLayouts.ordinary_owned receipt.ordinary
  exact List.append_cancel_right (layout.symm.trans original)

include selected catalog ledger selection in
/-- Any source selection at the call's requirements is at its trait's name and
selects the same body. -/
theorem methodCall_same {traitName : String} {otherBody : Dynamic.BodyInstance}
    {otherDictionary : Dynamic.EvidenceEnvironment}
    (actual : Dynamic.OperatorMethodSelected program context evidence traitName receipt.methodName
      receipt.requirements otherBody otherDictionary) :
    traitName = selected.signature.name ∧ otherBody = sourceBody := by
  have unique := CallableCoercionSelectionIdentity.primary_unique ledger selected.certificate.roots.primarySelected
  have name : traitName = selected.signature.name :=
    CallableCoercionSelectionIdentity.traitName_eq catalog unique
      (by simpa only [selected.requirements] using actual)
      (by simpa only [selected.requirements] using selection)
  subst name
  refine ⟨rfl, ?_⟩
  apply CallableCoercionSelectionIdentity.body_eq catalog unique
  · simpa only [selected.requirements] using actual
  · simpa only [selected.requirements] using selection

include selected ledger selection in
theorem methodCall_requirement_safe {failed : RequirementId}
    (fault : Dynamic.RequirementListFaults context evidence receipt.requirements failed) : False := by
  apply CallableCoercionRequirementSafety.selected_safe_for ledger selected.certificate.roots
  · simpa only [selected.requirements] using selection
  · simpa only [selected.requirements] using fault

include selected catalog ledger selection in
/-- Reverse the original raw source outcome of a trait method called by its
name, preserving each actual source dictionary. -/
theorem methodCall_raw_inv_sized {size : Nat} {environment : Dynamic.Environment} {before after : Dynamic.Heap}
    {outcome : Dynamic.ExpressionOutcome}
    (raw : RawOutcomeAt program size context evidence source environment before node outcome after) :
    ∃ actualDictionary,
      Dynamic.OperatorMethodSelected program context evidence selected.signature.name receipt.methodName
        receipt.requirements sourceBody actualDictionary ∧
      RawTraceAt program size context evidence actualDictionary source environment before
        receipt.arguments sourceBody outcome after := by
  cases outcome with
  | value value =>
    change SourceExecutionSize.ExpressionFormEvaluates _ _ _ _ _ _ _ _ _ _ _ _ at raw
    rw [receipt.form, receipt.typeArguments_nil] at raw
    cases raw with
    | methodCall layout argumentsEvaluated actual invoked =>
      rw [methodCall_owned_eq (receipt := receipt) layout] at actual
      obtain ⟨name, body⟩ := methodCall_same selected catalog ledger selection actual
      cases name
      cases body
      refine ⟨_, actual, .apply (ArgumentsAt.of_sized argumentsEvaluated ?_) (.value invoked) ?_⟩
      all_goals (simp only [SourceExecutionSize.stepSize, List.sum_cons, List.sum_nil]; omega)
  | fault reason =>
    change SourceExecutionSize.ExpressionFormFaults _ _ _ _ _ _ _ _ _ _ _ _ at raw
    rw [receipt.form, receipt.typeArguments_nil] at raw
    cases raw with
    | methodCallArguments _ failed =>
      refine ⟨_, selection, .argumentFault (ArgumentsFaultAt.of_sized failed ?_)⟩
      simp only [SourceExecutionSize.stepSize, List.sum_cons, List.sum_nil]; omega
    | methodCallRequirement layout _ failed =>
      rw [methodCall_owned_eq (receipt := receipt) layout] at failed
      exact False.elim (methodCall_requirement_safe selected ledger selection failed)
    | methodCallBody layout argumentsEvaluated actual failed =>
      rw [methodCall_owned_eq (receipt := receipt) layout] at actual
      obtain ⟨name, body⟩ := methodCall_same selected catalog ledger selection actual
      cases name
      cases body
      refine ⟨_, actual, .apply (ArgumentsAt.of_sized argumentsEvaluated ?_) (.fault failed) ?_⟩
      all_goals (simp only [SourceExecutionSize.stepSize, List.sum_cons, List.sum_nil]; omega)

include selected catalog ledger selection in
/-- The whole source outcome of a trait method called by its name: its raw
outcome and its original output-coercion path, each with its own size. -/
theorem methodCall_source_inv_sized {environment : Dynamic.Environment} {before after : Dynamic.Heap}
    {outcome : Dynamic.ExpressionOutcome} {size : Nat}
    (unique : NodeOccurrencesUnique source)
    (trace : RecursiveNamedCallBounds.ExpressionOutcome program size context evidence source environment before id outcome after) :
    TraceForAt
      (fun rawSize rawOutcome rawHeap => ∃ actualDictionary,
        Dynamic.OperatorMethodSelected program context evidence selected.signature.name receipt.methodName
          receipt.requirements sourceBody actualDictionary ∧
        RawTraceAt program rawSize context evidence actualDictionary source environment before
          receipt.arguments sourceBody rawOutcome rawHeap)
      (fun pathSize heap value => PathAt program pathSize context evidence heap node.coercions value)
      size outcome after := by
  have notLocal : ∀ name binder, node.form ≠ .reference name (.local binder) := by
    intro name binder impossible
    rw [receipt.form] at impossible
    cases impossible
  cases raw_source_inv_sized receipt.found unique notLocal trace with
  | rawFault raw strict => exact .rawFault (methodCall_raw_inv_sized selected catalog ledger selection raw) strict
  | path raw path rawStrict pathStrict =>
    exact .path (methodCall_raw_inv_sized selected catalog ledger selection raw) path rawStrict pathStrict

end MethodCallInversion

section SelectedWhole
open CallablePreparedMethodSelection CallablePreparedMethodRuntimeMeaning
open CallableCoercionExpressionCertificates (Projector Specialized Lowered)
variable {checkedProgram : CheckedProgram} {project : Projector} {caller : Specialized}
  {compilation : SourceCoreFunctions.Context} {child : SourceCoreEvidence.Child} {fuel : Nat}
  {source : TypedSource} {scope : SourceCoreLocalCell.Scope} {id : ExpressionId}
  {reasonAt : ExpressionId → Word} {policy : SourceCoreFunctions.CallablePolicy}
  {node : ExpressionNode} {output : Lowered}
  {receipt : Operator checkedProgram project caller compilation child fuel source scope id reasonAt policy node output}
  (selected : OperatorSource receipt)
  {program : Program} {context : SourceSemantics.Context} {evidence dictionary : Dynamic.EvidenceEnvironment}
  {sourceBody : Dynamic.BodyInstance}
  (catalog : CallableCoercionSelectionIdentity.Catalog program)
  (ledger : context.solvedRequirements = caller.function.solvedRequirements)
  (selection : Dynamic.OperatorMethodSelected program context evidence selected.traitName selected.methodName
    receipt.requirements sourceBody dictionary)

include selected catalog ledger selection in
/-- The same selected body retains the source's actual dictionary, each original
operand/body child, and the original output-coercion path with its own size. -/
theorem OperatorSource.source_inv_sized {environment : Dynamic.Environment} {before after : Dynamic.Heap}
    {outcome : Dynamic.ExpressionOutcome} {size : Nat}
    (unique : NodeOccurrencesUnique source)
    (trace : RecursiveNamedCallBounds.ExpressionOutcome program size context evidence source environment before id outcome after) :
    TraceForAt
      (fun rawSize rawOutcome rawHeap => ∃ actualDictionary,
        Dynamic.OperatorMethodSelected program context evidence selected.traitName selected.methodName
          receipt.requirements sourceBody actualDictionary ∧
        RawTraceAt program rawSize context evidence actualDictionary source environment before
          receipt.arguments sourceBody rawOutcome rawHeap)
      (fun pathSize heap value => PathAt program pathSize context evidence heap node.coercions value)
      size outcome after := by
  have notLocal : ∀ name binder, node.form ≠ .reference name (.local binder) := by
    intro name binder impossible
    rcases receipt.form with ⟨_, _, form, _⟩ | ⟨_, _, _, form, _⟩ <;> rw [form] at impossible <;> cases impossible
  cases raw_source_inv_sized receipt.found unique notLocal trace with
  | rawFault raw strict => exact .rawFault (OperatorSource.raw_inv_sized selected catalog ledger selection raw) strict
  | path raw path rawStrict pathStrict =>
    exact .path (OperatorSource.raw_inv_sized selected catalog ledger selection raw) path rawStrict pathStrict

end SelectedWhole

end Solcore.SourceSemantics.CoreLowering.CallablePreparedOperatorSourceBounds
end

section
-- leanmerge: from Solcore.SourceSemantics.CoreLowering.CallablePreparedOperatorSuffixMeaning
/-! Runtime method bodies for the actual ordered output-coercion suffix.
Preservation consumes the raw operator's selected argument trace and the same
selected suffix dictionaries. It does not identify arbitrary source method
selections from native signatures. -/
set_option autoImplicit false
namespace Solcore.SourceSemantics.CoreLowering.CallablePreparedOperatorSuffixMeaning
open Core CoreProof Frontend SourceInference GeneralHeap ReadOnly CompatiblePayload CallableIndexedHistory
open SourceCoreCallableIndexedFrames CallableIndexedParameterMeaning
open CallableCoercionPathMeaning

/-- The full static runtime profile belongs to the actual selected method row.
Raw endpoints and the singleton input layout are independent of projection. -/
structure Method {checked : SourceCoreCompatibleCatalog.Checked}
    (prepared : SourceCoreCallableIndexedPrograms.Prepared checked)
    (values : SourceCoreCompatibleValues.Context) (ambient : AmbientDefinitions values.checked.catalog.definitions)
    (registry : SourceCoreRawMetadata.Registry) (faults : FunctionCalls.FaultRep)
    (program : Program) (context : SourceSemantics.Context) (evidence : Dynamic.EvidenceEnvironment) where
  step : CoercionStep
  call : CallableCoercionSpine.Call
  named : SourceCoreGeneralFunctions.Function
  diagnostics : SourceCoreDataPlaceFaultSites.Program
  code : Expr
  compiled : CallableIndexedNamedGeneration.Compilation prepared named diagnostics code
  signature : named.signature = call.signature
  sourceBody : Dynamic.BodyInstance
  dictionary : Dynamic.EvidenceEnvironment
  selected : Dynamic.OperatorMethodSelected program context evidence "Coerce" "coerce"
    step.requirements sourceBody dictionary
  administrative : Core.Context
  profile : CallablePreparedMethodRuntimeMeaning.Profile compiled values ambient sourceBody dictionary administrative registry faults
  input : TypedBinder
  bindings : named.inputs = [(input, call.signature.parameterType)]
  inputType : input.scheme.body = step.source
  result : sourceBody.resultType = step.target

section Rows

variable {checked : SourceCoreCompatibleCatalog.Checked}
  {prepared : SourceCoreCallableIndexedPrograms.Prepared checked}
  {values : SourceCoreCompatibleValues.Context} {ambient : AmbientDefinitions values.checked.catalog.definitions}
  {registry : SourceCoreRawMetadata.Registry} {faults : FunctionCalls.FaultRep}
  {program : Program} {context : SourceSemantics.Context} {evidence : Dynamic.EvidenceEnvironment}
abbrev Methods := List (Method prepared values ambient registry faults program context evidence)

def Method.row (method : Method prepared values ambient registry faults program context evidence) : Row :=
  ⟨method.step, method.call, method.sourceBody, method.dictionary⟩

/-- The saved native closure and physical global slot are observations of the
same actual caller state. No runtime body law is stored in this receipt. -/
structure Capture (method : Method prepared values ambient registry faults program context evidence)
    (functions : FunctionModel values.checked.catalog ambient)
    (caller : Environment) (mapping : LocationMap) (world : StoreTyping) (heap : Dynamic.Heap) (store : Store) where
  installed : CallablePreparedMethodRuntimeMeaning.Installed method.compiled (sourceBody := method.sourceBody)
    (administrative := method.administrative) functions mapping world heap store caller
  index : installed.globalIndex = method.call.index

structure Entry (methods : Methods (prepared := prepared) (values := values) (ambient := ambient)
    (registry := registry) (faults := faults) (program := program) (context := context) (evidence := evidence))
    (functions : FunctionModel values.checked.catalog ambient)
    (caller : Environment) (mapping : LocationMap) (world : StoreTyping) (heap : Dynamic.Heap) (store : Store) : Type where
  captures : ∀ method ∈ methods, Nonempty (Capture method functions caller mapping world heap store)

variable {methods : Methods (prepared := prepared) (values := values) (ambient := ambient)
    (registry := registry) (faults := faults) (program := program) (context := context) (evidence := evidence)}
  {functions : FunctionModel values.checked.catalog ambient} {caller : Environment}
  {mapping nextMap : LocationMap} {world nextWorld : StoreTyping}
  {before after : Dynamic.Heap} {store finalStore : Store}

def Entry.extend (entry : Entry methods functions caller mapping world before store)
    (maps : LocationMap.Extends mapping nextMap) (worlds : WorldExtends world nextWorld)
    (frame : AdministrativePreserved mapping store nextMap finalStore)
    (metadata : Dynamic.HeapMetadataExtend before after) :
    Entry methods functions caller nextMap nextWorld after finalStore := by
  constructor
  intro method member
  obtain ⟨capture⟩ := entry.captures method member
  exact ⟨⟨capture.installed.extend maps worlds frame metadata, capture.index⟩⟩

variable (functions : FunctionModel values.checked.catalog ambient)
  (extension : SourceCoreRawMetadata.Extends values.registry registry)
  {identities : Dynamic.Value → Word → Prop} (faithful : DataEquality.IdentityFaithful identities)
  (observations : CompatibleEquality.FunctionObservations values.checked.catalog functions identities)
  (runtimeViews : FunctionRuntimeViews functions)
  (uninitialized : ∀ method ∈ methods, ∀ id location,
    faults (.uninitializedLocation location) (method.diagnostics.reasonAt method.named.signature.key id))
  (missing : ∀ method ∈ methods, ∀ id key value tag, MetadataRep registry (.mapping key value) tag →
    faults (.missingMappingDefault value) ((method.diagnostics.reasonAt method.named.signature.key id).add tag))
  (escaped : ∀ method ∈ methods, faults .controlEscapedFunction method.compiled.own.table.escapedReason)

private theorem arguments {method : Method prepared values ambient registry faults program context evidence}
    {input : Dynamic.Value} {native : Value}
    (represented : ValueRep values.checked registry functions mapping world method.step.source input native
      method.call.signature.parameterType) :
    Arguments (CompatibleAmbientHeap.payloadModel values.checked registry functions) mapping world
      method.named.inputs [input] [native] := by
  rw [method.bindings]
  apply Arguments.cons _ Arguments.nil
  change ValueRep _ _ _ _ _ method.input.scheme.body _ _ _
  simpa only [method.inputType] using represented

include extension faithful observations runtimeViews uninitialized missing escaped in
theorem method_preserves [FunctionCalls.FaultTokens faults] {method : Method prepared values ambient registry faults program context evidence}
    (member : method ∈ methods) {input : Dynamic.Value} {native : Value} {outcome : Dynamic.ExpressionOutcome}
    (entry : Entry methods functions caller mapping world before store)
    (heaps : CompatibleAmbientHeap.HeapRepresents values.checked registry functions mapping world before store)
    (represented : ValueRep values.checked registry functions mapping world method.step.source input native
      method.call.signature.parameterType)
    (trace : NamedCalls.BodyOutcome program method.sourceBody method.dictionary before [input] outcome after)
    (reason : Word) :
    ∃ value finalStore finalMap finalWorld,
      CallableCoercionSpine.Invoke caller reason method.call store (.inRight .word native) value finalStore ∧
      FunctionCalls.ResultRepresents (CompatibleAmbientHeap.payloadModel values.checked registry functions) finalMap finalWorld
        method.step.target method.call.signature.resultType faults outcome value ∧
      CompatibleAmbientHeap.HeapRepresents values.checked registry functions finalMap finalWorld after finalStore ∧
      LocationMap.Extends mapping finalMap ∧ WorldExtends world finalWorld ∧
      AdministrativePreserved mapping store finalMap finalStore ∧ Dynamic.HeapMetadataExtend before after ∧
      Nonempty (Entry methods functions caller finalMap finalWorld after finalStore) := by
  obtain ⟨capture⟩ := entry.captures method member
  obtain ⟨value, finalStore, finalMap, finalWorld, evaluated, related, finalHeaps, maps, worlds, frame, metadata, _, _⟩ :=
    method.profile.preserves method.compiled functions extension program faithful observations runtimeViews
      (uninitialized method member) (missing method member) (escaped method member)
      capture.installed (arguments functions represented) heaps trace
  have reference := capture.installed.globalReference
  rw [capture.index] at reference
  exact ⟨value, finalStore, finalMap, finalWorld,
    .applied reference capture.installed.globalRead evaluated,
    by simpa only [method.result, method.signature] using related,
    finalHeaps, maps, worlds, frame, metadata, ⟨entry.extend maps worlds frame metadata⟩⟩

/-- The same physical cell observation identifies the original measured body
child. It does not obtain a fresh measurement from an erased completion. -/
theorem Capture.completed_sized {method : Method prepared values ambient registry faults program context evidence}
    {budget : Nat} {input value : Value} {reason : Word}
    (capture : Capture method functions caller mapping world before store)
    (completed : CallableCoercionSpine.InvokeSized budget caller reason method.call store (.inRight .word input) value finalStore) :
    ∃ size, size < budget ∧ EvaluationSize size (input :: capture.installed.captured) store
      (method.compiled.output.rename capture.installed.embedding.lift) value finalStore := by
  have reference := capture.installed.globalReference
  rw [capture.index] at reference
  cases completed with
  | absent actual read =>
    have same := Option.some.inj (actual.symm.trans reference)
    cases same
    have impossible := Option.some.inj (read.symm.trans capture.installed.globalRead)
    cases impossible
  | applied actual read body smaller =>
    have same := Option.some.inj (actual.symm.trans reference)
    cases same
    have same := Option.some.inj (read.symm.trans capture.installed.globalRead)
    cases same
    exact ⟨_, smaller, body⟩

include extension faithful observations runtimeViews uninitialized missing escaped in
theorem method_reflects [FunctionCalls.FaultTokens faults] {method : Method prepared values ambient registry faults program context evidence}
    (member : method ∈ methods) {input : Dynamic.Value} {native value : Value} {budget : Nat} {reason : Word}
    (entry : Entry methods functions caller mapping world before store)
    (heaps : CompatibleAmbientHeap.HeapRepresents values.checked registry functions mapping world before store)
    (represented : ValueRep values.checked registry functions mapping world method.step.source input native
      method.call.signature.parameterType)
    (completed : CallableCoercionSpine.InvokeSized budget caller reason method.call store (.inRight .word native) value finalStore) :
    ∃ outcome after finalMap finalWorld,
      NamedCalls.BodyOutcome program method.sourceBody method.dictionary before [input] outcome after ∧
      FunctionCalls.ResultRepresents (CompatibleAmbientHeap.payloadModel values.checked registry functions) finalMap finalWorld
        method.step.target method.call.signature.resultType faults outcome value ∧
      CompatibleAmbientHeap.HeapRepresents values.checked registry functions finalMap finalWorld after finalStore ∧
      LocationMap.Extends mapping finalMap ∧ WorldExtends world finalWorld ∧
      AdministrativePreserved mapping store finalMap finalStore ∧ Dynamic.HeapMetadataExtend before after ∧
      Nonempty (Entry methods functions caller finalMap finalWorld after finalStore) := by
  obtain ⟨capture⟩ := entry.captures method member
  obtain ⟨size, _smaller, evaluated⟩ := capture.completed_sized functions completed
  obtain ⟨outcome, after, finalMap, finalWorld, trace, related, finalHeaps, maps, worlds, frame, metadata, _, _⟩ :=
    method.profile.reflects_sized method.compiled functions extension program faithful observations runtimeViews
      (uninitialized method member) (missing method member) (escaped method member)
      capture.installed (arguments functions represented) heaps evaluated
  exact ⟨outcome, after, finalMap, finalWorld, trace,
    by simpa only [method.result, method.signature] using related,
    finalHeaps, maps, worlds, frame, metadata, ⟨entry.extend maps worlds frame metadata⟩⟩

include extension faithful observations runtimeViews uninitialized missing escaped in
theorem path_preserves [FunctionCalls.FaultTokens faults] {source target : TypeSystem.Ty} {inputType outputType : Ty}
    (chain : ChainFor Method.row source inputType methods target outputType)
    {input : Dynamic.Value} {native : Value} {outcome : Dynamic.ExpressionOutcome}
    (entry : Entry methods functions caller mapping world before store)
    (heaps : CompatibleAmbientHeap.HeapRepresents values.checked registry functions mapping world before store)
    (represented : ValueRep values.checked registry functions mapping world source input native inputType)
    (trace : SelectedTraceFor Method.row program methods before input outcome after) (reason : Word) :
    ∃ value finalStore finalMap finalWorld,
      CallableCoercionSpine.Runs caller reason store (.inRight .word native) (methods.map (·.call)) value finalStore ∧
      FunctionCalls.ResultRepresents (CompatibleAmbientHeap.payloadModel values.checked registry functions) finalMap finalWorld
        target outputType faults outcome value ∧
      CompatibleAmbientHeap.HeapRepresents values.checked registry functions finalMap finalWorld after finalStore ∧
      LocationMap.Extends mapping finalMap ∧ WorldExtends world finalWorld ∧
      AdministrativePreserved mapping store finalMap finalStore ∧ Dynamic.HeapMetadataExtend before after ∧
      Nonempty (Entry methods functions caller finalMap finalWorld after finalStore) :=
  CallableCoercionPathMeaning.preserves_for (functions := functions)
    (State := Entry methods functions caller)
    (fun entry maps worlds frame metadata => entry.extend maps worlds frame metadata)
    (fun member entry heaps represented trace => method_preserves functions extension faithful observations runtimeViews
      uninitialized missing escaped member entry heaps represented trace reason)
    chain entry heaps represented trace

include extension faithful observations runtimeViews uninitialized missing escaped in
theorem path_reflects [FunctionCalls.FaultTokens faults] {source target : TypeSystem.Ty} {inputType outputType : Ty}
    (chain : ChainFor Method.row source inputType methods target outputType)
    {input : Dynamic.Value} {native value : Value} {budget : Nat} {reason : Word}
    (entry : Entry methods functions caller mapping world before store)
    (heaps : CompatibleAmbientHeap.HeapRepresents values.checked registry functions mapping world before store)
    (represented : ValueRep values.checked registry functions mapping world source input native inputType)
    (runs : CallableCoercionSpine.RunsFor (CallableCoercionSpine.InvokeSized budget caller reason)
      store (.inRight .word native) (methods.map (·.call)) value finalStore) :
    ∃ outcome after finalMap finalWorld,
      SelectedTraceFor Method.row program methods before input outcome after ∧
      FunctionCalls.ResultRepresents (CompatibleAmbientHeap.payloadModel values.checked registry functions) finalMap finalWorld
        target outputType faults outcome value ∧
      CompatibleAmbientHeap.HeapRepresents values.checked registry functions finalMap finalWorld after finalStore ∧
      LocationMap.Extends mapping finalMap ∧ WorldExtends world finalWorld ∧
      AdministrativePreserved mapping store finalMap finalStore ∧ Dynamic.HeapMetadataExtend before after ∧
      Nonempty (Entry methods functions caller finalMap finalWorld after finalStore) :=
  CallableCoercionPathMeaning.reflects_for (functions := functions)
    (State := Entry methods functions caller) (fun invoked => invoked.forget)
    (fun entry maps worlds frame metadata => entry.extend maps worlds frame metadata)
    (fun member entry heaps represented completed => method_reflects functions extension faithful observations runtimeViews
      uninitialized missing escaped member entry heaps represented completed)
    chain entry heaps represented runs

/-- Erasure retains the real selected Coerce judgment and all ordered heaps. -/
theorem path_source {input : Dynamic.Value} {outcome : Dynamic.ExpressionOutcome}
    (trace : SelectedTraceFor Method.row program methods before input outcome after) :
    CallableCoercionExpressionMeaning.Path program context evidence before (methods.map (·.step)) input outcome after := by
  induction trace with
  | nil => exact .nil
  | @cons method methods before middle after input value outcome invoked tail ih =>
    cases outcome with
    | value result => exact .cons (.method method.selected invoked) ih
    | fault reason => exact .tail (.method method.selected invoked) ih
  | @fault method methods before after input reason failed => exact .head (.method method.selected failed)

section Emission
variable {compilerProgram : CheckedProgram} {project : SourceCoreEvidence.Projector}
  {compilation : SourceCoreFunctions.Context} {callerFunction : SourceSpecialization.SpecializedFunction}
  {available : SourceCompilationPlan.EvidenceEnvironment} {scope : SourceCoreBasic.Scope}
  {node : ExpressionNode} {policy : SourceCoreFunctions.CallablePolicy} {ξ : Renaming}

/-- Each row retains the actual output compiler step, full selected record and
ordered dictionary. The body profile's source and saved captures are separate
from the renamed caller slot. -/
inductive Emitted (compilerProgram : CheckedProgram) (project : SourceCoreEvidence.Projector)
    (compilation : SourceCoreFunctions.Context) (callerFunction : SourceSpecialization.SpecializedFunction)
    (available : SourceCompilationPlan.EvidenceEnvironment) (scope : SourceCoreBasic.Scope)
    (node : ExpressionNode) (policy : SourceCoreFunctions.CallablePolicy) (ξ : Renaming) :
    SourceCoreBasic.LoweredExpr → Methods (prepared := prepared) (values := values) (ambient := ambient)
      (registry := registry) (faults := faults) (program := program) (context := context) (evidence := evidence) →
    SourceCoreBasic.LoweredExpr → List CallableCoercionSpine.Call → Prop where
  | nil {input} : Emitted compilerProgram project compilation callerFunction available scope node policy ξ input [] input []
  | cons {input middle output call calls method methods}
      (step : CallableCoercionSpine.Step compilerProgram project compilation callerFunction available scope node policy input method.step middle call)
      (slot : method.call = call.rename ξ)
      (completeRecord : method.named.specialized = step.specialized)
      (dictionary : method.dictionary = CallableNamedMetadata.environment step.dictionary)
      (tail : Emitted compilerProgram project compilation callerFunction available scope node policy ξ middle methods output calls) :
      Emitted compilerProgram project compilation callerFunction available scope node policy ξ input (method :: methods) output (call :: calls)

variable {input output : SourceCoreBasic.LoweredExpr} {calls : List CallableCoercionSpine.Call}

theorem Emitted.spine
    (emitted : Emitted compilerProgram project compilation callerFunction available scope node policy ξ input methods output calls) :
    CallableCoercionSpine.Spine compilerProgram project compilation callerFunction available scope node policy
      input (methods.map (·.step)) output calls := by
  induction emitted with
  | nil => exact .nil
  | cons step _ _ _ tail ih => exact .cons step ih

theorem Emitted.calls_eq
    (emitted : Emitted compilerProgram project compilation callerFunction available scope node policy ξ input methods output calls) :
    methods.map (·.call) = calls.map (CallableCoercionSpine.Call.rename ξ) := by
  induction emitted with
  | nil => rfl
  | cons step slot _ _ tail ih => simp only [List.map_cons, slot, ih]

/-- The actual compiler success supplies its ordered native spine before any
source body profiles are chosen. This reuses the existing compiler extractor. -/
theorem actual_suffix
    (accepted : SourceCoreEvidence.applyCoercions compilerProgram project compilation callerFunction available
      scope node policy input node.coercions = .ok output) :
    ∃ calls, CallableCoercionSpine.Spine compilerProgram project compilation callerFunction available scope node policy
      input node.coercions output calls :=
  CallableCoercionSpine.of_accepted accepted

end Emission

end Rows

section Operator
open CallablePreparedMethodRuntimeMeaning

variable {checked : SourceCoreCompatibleCatalog.Checked} {prepared : SourceCoreCallableIndexedPrograms.Prepared checked}
  {named : SourceCoreGeneralFunctions.Function} {diagnostics : SourceCoreDataPlaceFaultSites.Program} {code : Expr}
  {compiled : CallableIndexedNamedGeneration.Compilation prepared named diagnostics code}
  {values : SourceCoreCompatibleValues.Context} {ambient : AmbientDefinitions values.checked.catalog.definitions}
  {sourceBody : Dynamic.BodyInstance} {dictionary : Dynamic.EvidenceEnvironment}
  {administrative : Core.Context} {registry : SourceCoreRawMetadata.Registry} {faults : FunctionCalls.FaultRep}

variable (compiled : CallableIndexedNamedGeneration.Compilation prepared named diagnostics code)
  (profile : CallablePreparedMethodRuntimeMeaning.Profile compiled values ambient sourceBody dictionary administrative registry faults)
  (functions : FunctionModel values.checked.catalog ambient)
  (extension : SourceCoreRawMetadata.Extends values.registry registry)
  (program : Program) {identities : Dynamic.Value → Word → Prop}
  (faithful : DataEquality.IdentityFaithful identities)
  (observations : CompatibleEquality.FunctionObservations values.checked.catalog functions identities)
  (functionTypes : FunctionRuntimeViews functions)
  (uninitialized : ∀ id location, faults (.uninitializedLocation location) (diagnostics.reasonAt named.signature.key id))
  (missing : ∀ id key value tag, MetadataRep registry (.mapping key value) tag →
    faults (.missingMappingDefault value) ((diagnostics.reasonAt named.signature.key id).add tag))
  (escaped : faults .controlEscapedFunction compiled.own.table.escapedReason)
  {callerSource : TypedSource} {callerContext : SourceSemantics.Context}
  {callerEvidence : Dynamic.EvidenceEnvironment} {callerSolved : List SolvedRequirement}
  {callerReasonAt : ExpressionId → Word} {readFuel : Nat}
  (callerValid : CompatibleRuntimeContextValidity.Valid callerSolved callerContext callerEvidence)
  (callerUninitialized : ∀ id location, faults (.uninitializedLocation location) (callerReasonAt id))
  (callerMissing : ∀ id key value tag, MetadataRep registry (.mapping key value) tag →
    faults (.missingMappingDefault value) ((callerReasonAt id).add tag))
  {checkedProgram : CheckedProgram} {project : CallableCoercionExpressionCertificates.Projector}
  {caller : SourceSpecialization.SpecializedFunction} {compilation : SourceCoreFunctions.Context}
  {child : SourceCoreEvidence.Child} {fuel : Nat} {scope : SourceCoreLocalCell.Scope} {id : ExpressionId}
  {policy : SourceCoreFunctions.CallablePolicy} {node : ExpressionNode} {output : SourceCoreBasic.LoweredExpr}
  (receipt : CallablePreparedMethodSelection.Operator checkedProgram project caller compilation child fuel
    callerSource scope id callerReasonAt policy node output)

variable (alignment : OperatorAlignment (named := named) (sourceBody := sourceBody) (dictionary := dictionary) receipt)
  (selected : OperatorSource receipt)
  (selection : Dynamic.OperatorMethodSelected program callerContext callerEvidence selected.traitName selected.methodName
    receipt.requirements sourceBody dictionary)
  (children : DataExpressionSequence.Tree callerSource
    (CompatibleExpressionBuiltinRuntime.Certificate readFuel values callerSource callerContext callerSolved callerReasonAt)
    scope receipt.arguments (named.inputs.map (fun binding => binding.1.scheme.body)) receipt.loweredArguments)
  (nativeTypes : receipt.loweredArguments.map (·.type) = named.inputs.map Prod.snd)


variable {methods : Methods (prepared := prepared) (values := values) (ambient := ambient)
    (registry := registry) (faults := faults) (program := program) (context := callerContext) (evidence := callerEvidence)}
  (suffixUninitialized : ∀ method ∈ methods, ∀ id location,
    faults (.uninitializedLocation location) (method.diagnostics.reasonAt method.named.signature.key id))
  (suffixMissing : ∀ method ∈ methods, ∀ id key value tag, MetadataRep registry (.mapping key value) tag →
    faults (.missingMappingDefault value) ((method.diagnostics.reasonAt method.named.signature.key id).add tag))
  (suffixEscaped : ∀ method ∈ methods, faults .controlEscapedFunction method.compiled.own.table.escapedReason)
  {ξ : Renaming} {calls : List CallableCoercionSpine.Call}
  (emitted : Emitted checkedProgram project compilation caller receipt.available scope node policy ξ receipt.operand methods output calls)
  (steps : methods.map (·.step) = node.coercions)
  (chain : ChainFor Method.row sourceBody.resultType receipt.operand.type methods node.type output.type)

/-- Preservation is deliberately restricted to the raw operator's actual
selected argument/body trace and the same ordered suffix dictionaries. -/
abbrev Trace (sourceEnvironment : Dynamic.Environment) (before : Dynamic.Heap) :=
  CallableCoercionExpressionMeaning.TraceFor
    (NamedCalls.Arguments.Trace program callerContext callerEvidence dictionary callerSource sourceEnvironment
      before receipt.arguments sourceBody)
    (SelectedTraceFor Method.row program methods)

include selected selection steps in
theorem Trace.source {sourceEnvironment : Dynamic.Environment} {before after : Dynamic.Heap}
    {outcome : Dynamic.ExpressionOutcome}
    (trace : Trace (sourceBody := sourceBody) (dictionary := dictionary) (program := program) (receipt := receipt) (methods := methods) sourceEnvironment before outcome after) :
    Dynamic.ExpressionEvaluatesOutcome program callerContext callerEvidence callerSource sourceEnvironment before id outcome after := by
  apply CallableCoercionExpressionMeaning.Trace.source receipt.found
  cases trace with
  | rawFault raw => exact .rawFault (selected.raw selection raw)
  | path raw path =>
    refine .path (selected.raw selection raw) ?_
    have actual := path_source path
    simpa only [steps] using actual

include alignment in
private theorem operand_type : receipt.operand.type = named.signature.resultType := by
  simpa only [alignment.signature] using congrArg SourceCoreBasic.LoweredExpr.type receipt.native.emitted

include extension faithful observations functionTypes uninitialized missing escaped callerValid callerUninitialized callerMissing
  children nativeTypes profile alignment selected selection suffixUninitialized suffixMissing suffixEscaped emitted steps chain in
/-- The original raw operator and every selected output conversion are closed
by their actual runtime trees. No child or body execution law is an input. -/
theorem preserves [FunctionCalls.FaultTokens faults] {mapping : LocationMap} {world : StoreTyping} {before after : Dynamic.Heap}
    {store : Store} {callerEnvironment canonical : Environment}
    {callerAdministrative actualContext : Core.Context} {sourceEnvironment : Dynamic.Environment}
    {outcome : Dynamic.ExpressionOutcome}
    (installed : CallablePreparedMethodRuntimeMeaning.Installed compiled (sourceBody := sourceBody) (administrative := administrative)
      functions mapping world before store callerEnvironment)
    (located : installed.globalIndex = ξ (scope.length + compilation.administrativePrefix + receipt.native.index))
    (suffixEntry : Entry methods functions callerEnvironment mapping world before store)
    (environments : DataHeap.EnvRepresents (CompatibleEquality.storageCatalog values.checked.catalog) mapping world
      callerAdministrative scope sourceEnvironment canonical ambient.definitions)
    (heaps : CompatibleAmbientHeap.HeapRepresents values.checked registry functions mapping world before store)
    (locals : Dynamic.EnvironmentAgrees before callerContext.locals sourceEnvironment)
    (layout : EnvironmentsAgree ξ canonical callerEnvironment)
    (actualTyped : RuntimeEnvironmentHasTypes world callerEnvironment actualContext ambient.definitions)
    (unique : NodeOccurrencesUnique callerSource)
    (execution : Trace (sourceBody := sourceBody) (dictionary := dictionary) (program := program) (receipt := receipt) (methods := methods) sourceEnvironment before outcome after) :
    ∃ value finalStore finalMap finalWorld,
      Dynamic.ExpressionEvaluatesOutcome program callerContext callerEvidence callerSource sourceEnvironment before id outcome after ∧
      Evaluates callerEnvironment store (output.expression.rename ξ) value finalStore ∧
      FunctionCalls.ResultRepresents (CompatibleAmbientHeap.payloadModel values.checked registry functions)
        finalMap finalWorld node.type output.type faults outcome value ∧
      CompatibleAmbientHeap.HeapRepresents values.checked registry functions finalMap finalWorld after finalStore ∧
      LocationMap.Extends mapping finalMap ∧ WorldExtends world finalWorld ∧
      AdministrativePreserved mapping store finalMap finalStore ∧ Dynamic.HeapMetadataExtend before after ∧
      Nonempty (Entry methods functions callerEnvironment finalMap finalWorld after finalStore) ∧
      CellState prepared.ancestry.graph.inputs prepared.ancestry.graph.table prepared.ancestry.layout.frame
        installed.frameLocation installed.current installed.currentGhost finalStore ∧
      CallableIndexedSnapshots.All prepared.ancestry.graph.inputs prepared.ancestry.graph.table
        prepared.ancestry.layout.frame finalMap finalStore installed.records := by
  have packedType : named.signature.parameterType = (SourceCoreCalls.packArguments receipt.loweredArguments).type := by
    simpa only [alignment.signature] using receipt.native.inputType
  have operandCode := alignment.operand_emitted receipt ξ
  rw [← located] at operandCode
  have wholeCode : output.expression.rename ξ = CallableCoercionSpine.emit compilation.internalReason
      (receipt.operand.expression.rename ξ) (methods.map (·.call)) := by
    rw [emitted.spine.code, CallableCoercionSpine.emit_rename, ← emitted.calls_eq]
  obtain ⟨value, finalStore, finalMap, finalWorld, evaluated, related, finalHeaps, maps, worlds, frame, metadata, next⟩ :=
    CallableCoercionExpressionMeaning.preserves_for functions
      (State := Entry methods functions callerEnvironment)
      (fun entry maps worlds frame metadata => entry.extend maps worlds frame metadata)
      chain.final_type suffixEntry wholeCode
      (fun raw => by
        obtain ⟨value, finalStore, finalMap, finalWorld, evaluated, related, finalHeaps, maps, worlds, frame, metadata, _, _⟩ :=
          call_preserves compiled profile functions extension program faithful observations functionTypes uninitialized missing escaped
            callerValid callerUninitialized callerMissing children nativeTypes packedType
            installed environments heaps locals layout actualTyped unique raw
        exact ⟨value, finalStore, finalMap, finalWorld, operandCode.symm ▸ evaluated,
          by simpa only [operand_type receipt alignment] using related,
          finalHeaps, maps, worlds, frame, metadata⟩)
      (fun entry heaps represented trace => path_preserves functions extension faithful observations functionTypes
        suffixUninitialized suffixMissing suffixEscaped chain entry heaps represented trace compilation.internalReason)
      execution
  let original := installed.extend maps worlds frame metadata
  exact ⟨value, finalStore, finalMap, finalWorld, Trace.source (program := program) (receipt := receipt) (selected := selected) (selection := selection) (steps := steps) execution,
    evaluated, related, finalHeaps, maps, worlds, frame, metadata, next, original.caller, original.snapshots⟩

include extension faithful observations functionTypes uninitialized missing escaped callerValid callerUninitialized callerMissing
  children nativeTypes profile alignment selected selection suffixUninitialized suffixMissing suffixEscaped emitted steps chain in
/-- Completed output code supplies the original measured operand and each
actual suffix body. Reflection does not require a source completion. -/
theorem reflects_sized [FunctionCalls.FaultTokens faults] {mapping : LocationMap} {world : StoreTyping} {before : Dynamic.Heap}
    {store finalStore : Store} {callerEnvironment canonical : Environment}
    {callerAdministrative actualContext : Core.Context} {sourceEnvironment : Dynamic.Environment}
    {value : Value} {size : Nat}
    (installed : CallablePreparedMethodRuntimeMeaning.Installed compiled (sourceBody := sourceBody) (administrative := administrative)
      functions mapping world before store callerEnvironment)
    (located : installed.globalIndex = ξ (scope.length + compilation.administrativePrefix + receipt.native.index))
    (suffixEntry : Entry methods functions callerEnvironment mapping world before store)
    (environments : DataHeap.EnvRepresents (CompatibleEquality.storageCatalog values.checked.catalog) mapping world
      callerAdministrative scope sourceEnvironment canonical ambient.definitions)
    (heaps : CompatibleAmbientHeap.HeapRepresents values.checked registry functions mapping world before store)
    (locals : Dynamic.EnvironmentAgrees before callerContext.locals sourceEnvironment)
    (layout : EnvironmentsAgree ξ canonical callerEnvironment)
    (actualTyped : RuntimeEnvironmentHasTypes world callerEnvironment actualContext ambient.definitions)
    (completed : EvaluationSize size callerEnvironment store (output.expression.rename ξ) value finalStore) :
    ∃ outcome after finalMap finalWorld,
      Dynamic.ExpressionEvaluatesOutcome program callerContext callerEvidence callerSource sourceEnvironment before id outcome after ∧
      FunctionCalls.ResultRepresents (CompatibleAmbientHeap.payloadModel values.checked registry functions)
        finalMap finalWorld node.type output.type faults outcome value ∧
      CompatibleAmbientHeap.HeapRepresents values.checked registry functions finalMap finalWorld after finalStore ∧
      LocationMap.Extends mapping finalMap ∧ WorldExtends world finalWorld ∧
      AdministrativePreserved mapping store finalMap finalStore ∧ Dynamic.HeapMetadataExtend before after ∧
      Nonempty (Entry methods functions callerEnvironment finalMap finalWorld after finalStore) ∧
      CellState prepared.ancestry.graph.inputs prepared.ancestry.graph.table prepared.ancestry.layout.frame
        installed.frameLocation installed.current installed.currentGhost finalStore ∧
      CallableIndexedSnapshots.All prepared.ancestry.graph.inputs prepared.ancestry.graph.table
        prepared.ancestry.layout.frame finalMap finalStore installed.records := by
  have packedType : named.signature.parameterType = (SourceCoreCalls.packArguments receipt.loweredArguments).type := by
    simpa only [alignment.signature] using receipt.native.inputType
  have operandCode := alignment.operand_emitted receipt ξ
  rw [← located] at operandCode
  let E := fun native middleStore => ∃ child, child ≤ size ∧
    EvaluationSize child callerEnvironment store (receipt.operand.expression.rename ξ) native middleStore
  have completedPrefix : ∃ native middleStore, E native middleStore ∧
      CallableCoercionSpine.RunsFor (CallableCoercionSpine.InvokeSized size callerEnvironment compilation.internalReason)
        middleStore native (methods.map (·.call)) value finalStore := by
    obtain ⟨child, native, middleStore, within, _strict, operand, runs⟩ := emitted.spine.renamed_completed_sized ξ completed
    exact ⟨native, middleStore, ⟨child, within, operand⟩, emitted.calls_eq.symm ▸ runs⟩
  obtain ⟨outcome, after, finalMap, finalWorld, execution, related, finalHeaps, maps, worlds, frame, metadata, next⟩ :=
    CallableCoercionExpressionMeaning.reflects_for functions
      (State := Entry methods functions callerEnvironment)
      (rawTrace := NamedCalls.Arguments.Trace program callerContext callerEvidence dictionary callerSource sourceEnvironment
        before receipt.arguments sourceBody)
      (pathTrace := SelectedTraceFor Method.row program methods)
      (fun entry maps worlds frame metadata => entry.extend maps worlds frame metadata)
      chain.final_type suffixEntry (fun invoked => invoked.forget)
      (fun original => by
        obtain ⟨child, _within, operand⟩ := original
        rw [operandCode] at operand
        obtain ⟨outcome, after, finalMap, finalWorld, raw, related, finalHeaps, maps, worlds, frame, metadata, _, _⟩ :=
          call_reflects_sized compiled profile functions extension program faithful observations functionTypes uninitialized missing escaped
            callerValid callerUninitialized callerMissing children nativeTypes packedType
            installed environments heaps locals layout actualTyped operand
        exact ⟨outcome, after, finalMap, finalWorld, raw,
          by simpa only [operand_type receipt alignment] using related,
          finalHeaps, maps, worlds, frame, metadata⟩)
      (fun entry heaps represented runs => path_reflects functions extension faithful observations functionTypes
        suffixUninitialized suffixMissing suffixEscaped chain entry heaps represented runs)
      completedPrefix
  let original := installed.extend maps worlds frame metadata
  exact ⟨outcome, after, finalMap, finalWorld, Trace.source (program := program) (receipt := receipt) (selected := selected) (selection := selection) (steps := steps) execution,
    related, finalHeaps, maps, worlds, frame, metadata, next, original.caller, original.snapshots⟩

end Operator

end Solcore.SourceSemantics.CoreLowering.CallablePreparedOperatorSuffixMeaning
end

section
-- leanmerge: from Solcore.SourceSemantics.CoreLowering.CallablePreparedOperatorSourceMeaning
/-! Independently evaluated source operators retain their own dictionaries.
Actual selection identifies the full body, while coverage reindexes only the
static evidence view. Native code, captures, histories and ordered suffix rows
remain those of the original compilation. -/
set_option autoImplicit false
namespace Solcore.SourceSemantics.CoreLowering.CallablePreparedMethodRuntimeMeaning
open Core Frontend SourceInference GeneralHeap ReadOnly CompatiblePayload CallableIndexedHistory

/-- Coverage changes the source evidence index while preserving the complete
runtime ledger, actual flow/tree/sites, emitted body and parameter context. -/
def Profile.with_evidence
    {checked : SourceCoreCompatibleCatalog.Checked} {prepared : SourceCoreCallableIndexedPrograms.Prepared checked}
    {named : SourceCoreGeneralFunctions.Function} {diagnostics : SourceCoreDataPlaceFaultSites.Program} {code : Expr}
    {compiled : CallableIndexedNamedGeneration.Compilation prepared named diagnostics code}
    {values : SourceCoreCompatibleValues.Context} {ambient : AmbientDefinitions values.checked.catalog.definitions}
    {body : Dynamic.BodyInstance} {oldDictionary : Dynamic.EvidenceEnvironment}
    {administrative : Core.Context} {registry : SourceCoreRawMetadata.Registry} {faults : FunctionCalls.FaultRep}
    (profile : Profile compiled values ambient body oldDictionary administrative registry faults)
    (dictionary : Dynamic.EvidenceEnvironment) (covers : dictionary.Covers body.context) :
    Profile compiled values ambient body dictionary administrative registry faults :=
  { profile with
    sourceFrame := { profile.sourceFrame with covers }
    body := profile.body.with_evidence dictionary
      ((RecursiveNamedInitialContextValidity.mono_fields profile.extended).covers covers) }

end Solcore.SourceSemantics.CoreLowering.CallablePreparedMethodRuntimeMeaning

namespace Solcore.SourceSemantics.CoreLowering.CallablePreparedOperatorSourceMeaning
open Core CoreProof Frontend SourceInference GeneralHeap ReadOnly CompatiblePayload CallableIndexedHistory
open SourceCoreCallableIndexedFrames CallableIndexedParameterMeaning
open CallableCoercionPathMeaning CallablePreparedOperatorSuffixMeaning

section Rows
variable {checked : SourceCoreCompatibleCatalog.Checked} {prepared : SourceCoreCallableIndexedPrograms.Prepared checked}
  {values : SourceCoreCompatibleValues.Context} {ambient : AmbientDefinitions values.checked.catalog.definitions}
  {registry : SourceCoreRawMetadata.Registry} {faults : FunctionCalls.FaultRep}
  {program : Program} {context : SourceSemantics.Context} {evidence : Dynamic.EvidenceEnvironment}

/-- This is a static source-evidence view of the same compiled method. Its
new dictionary is not asserted equal to the compiler's retained annotation. -/
def method_with_evidence (method : Method prepared values ambient registry faults program context evidence)
    (dictionary : Dynamic.EvidenceEnvironment)
    (selected : Dynamic.OperatorMethodSelected program context evidence "Coerce" "coerce"
      method.step.requirements method.sourceBody dictionary) :
    Method prepared values ambient registry faults program context evidence :=
  { method with
    dictionary := dictionary
    selected := selected
    profile := method.profile.with_evidence dictionary (by
      cases selected with | intro _ _ _ _ _ _ _ _ _ _ _ _ _ covers => exact covers) }

variable {methods : Methods (prepared := prepared) (values := values) (ambient := ambient)
    (registry := registry) (faults := faults) (program := program) (context := context) (evidence := evidence)}
  {caller : Environment} {mapping : LocationMap} {world : StoreTyping} {before after : Dynamic.Heap} {store : Store}
  (functions : FunctionModel values.checked.catalog ambient)
  (extension : SourceCoreRawMetadata.Extends values.registry registry)
  {identities : Dynamic.Value → Word → Prop} (faithful : DataEquality.IdentityFaithful identities)
  (observations : CompatibleEquality.FunctionObservations values.checked.catalog functions identities)
  (runtimeViews : FunctionRuntimeViews functions)
  (uninitialized : ∀ method ∈ methods, ∀ id location,
    faults (.uninitializedLocation location) (method.diagnostics.reasonAt method.named.signature.key id))
  (missing : ∀ method ∈ methods, ∀ id key value tag, MetadataRep registry (.mapping key value) tag →
    faults (.missingMappingDefault value) ((method.diagnostics.reasonAt method.named.signature.key id).add tag))
  (escaped : ∀ method ∈ methods, faults .controlEscapedFunction method.compiled.own.table.escapedReason)

include extension faithful observations runtimeViews uninitialized missing escaped in
/-- The concrete body is evaluated at the independent source dictionary. Its
saved closure, original physical slot and every future suffix capture stay fixed. -/
theorem method_preserves_at_source [FunctionCalls.FaultTokens faults] {method : Method prepared values ambient registry faults program context evidence}
    (member : method ∈ methods) {input : Dynamic.Value} {native : Value} {outcome : Dynamic.ExpressionOutcome}
    (entry : Entry methods functions caller mapping world before store)
    (heaps : CompatibleAmbientHeap.HeapRepresents values.checked registry functions mapping world before store)
    (represented : ValueRep values.checked registry functions mapping world method.step.source input native method.call.signature.parameterType)
    {dictionary : Dynamic.EvidenceEnvironment}
    (selected : Dynamic.OperatorMethodSelected program context evidence "Coerce" "coerce"
      method.step.requirements method.sourceBody dictionary)
    (trace : NamedCalls.BodyOutcome program method.sourceBody dictionary before [input] outcome after)
    (reason : Word) :
    ∃ value finalStore finalMap finalWorld,
      CallableCoercionSpine.Invoke caller reason method.call store (.inRight .word native) value finalStore ∧
      FunctionCalls.ResultRepresents (CompatibleAmbientHeap.payloadModel values.checked registry functions) finalMap finalWorld
        method.step.target method.call.signature.resultType faults outcome value ∧
      CompatibleAmbientHeap.HeapRepresents values.checked registry functions finalMap finalWorld after finalStore ∧
      LocationMap.Extends mapping finalMap ∧ WorldExtends world finalWorld ∧
      AdministrativePreserved mapping store finalMap finalStore ∧ Dynamic.HeapMetadataExtend before after ∧
      Nonempty (Entry methods functions caller finalMap finalWorld after finalStore) := by
  let viewed := method_with_evidence method dictionary selected
  obtain ⟨capture⟩ := entry.captures method member
  have viewedEntry : Entry [viewed] functions caller mapping world before store :=
    ⟨fun other member => by
      have same := List.mem_singleton.mp member
      subst other
      exact ⟨⟨capture.installed, capture.index⟩⟩⟩
  obtain ⟨value, finalStore, finalMap, finalWorld, invoked, related, finalHeaps, maps, worlds, frame, metadata, _⟩ :=
    CallablePreparedOperatorSuffixMeaning.method_preserves functions extension faithful observations runtimeViews
      (fun other singleMember => by cases List.mem_singleton.mp singleMember; exact uninitialized method member)
      (fun other singleMember => by cases List.mem_singleton.mp singleMember; exact missing method member)
      (fun other singleMember => by cases List.mem_singleton.mp singleMember; exact escaped method member)
      (List.mem_singleton_self viewed) viewedEntry heaps represented trace reason
  exact ⟨value, finalStore, finalMap, finalWorld, invoked, related, finalHeaps, maps, worlds, frame, metadata,
    ⟨entry.extend maps worlds frame metadata⟩⟩

section Emission
variable {compilerProgram : CheckedProgram} {project : SourceCoreEvidence.Projector}
  {compilation : SourceCoreFunctions.Context} {callerFunction : SourceSpecialization.SpecializedFunction}
  {available : SourceCompilationPlan.EvidenceEnvironment} {scope : SourceCoreBasic.Scope}
  {node : ExpressionNode} {policy : SourceCoreFunctions.CallablePolicy} {ξ : Renaming}
  {inputCode outputCode : SourceCoreBasic.LoweredExpr} {calls : List CallableCoercionSpine.Call}

private theorem emitted_selection
    (emitted : Emitted compilerProgram project compilation callerFunction available scope node policy ξ inputCode methods outputCode calls)
    {method : Method prepared values ambient registry faults program context evidence} (member : method ∈ methods) :
    ∃ selected, SourceCompilationPlan.checkedCoercionMethod compilerProgram callerFunction node available method.step = .ok selected := by
  induction emitted with
  | nil => cases member
  | cons actual _ _ _ tail ih =>
    rcases List.mem_cons.mp member with rfl | member
    · exact ⟨_, actual.selectedMethod⟩
    · exact ih member

variable (catalog : CallableCoercionSelectionIdentity.Catalog program)
  (ledger : context.solvedRequirements = callerFunction.function.solvedRequirements)

include extension faithful observations runtimeViews uninitialized missing escaped catalog ledger in
/-- An independently evaluated path keeps each source-selected dictionary.
The real compiler rows fix only its complete body and reached requirement rows. -/
theorem path_preserves_source [FunctionCalls.FaultTokens faults]
    (emitted : Emitted compilerProgram project compilation callerFunction available scope node policy ξ inputCode methods outputCode calls)
    {source target : TypeSystem.Ty} {inputType outputType : Ty}
    (chain : ChainFor Method.row source inputType methods target outputType)
    {input : Dynamic.Value} {native : Value} {outcome : Dynamic.ExpressionOutcome}
    (entry : Entry methods functions caller mapping world before store)
    (heaps : CompatibleAmbientHeap.HeapRepresents values.checked registry functions mapping world before store)
    (represented : ValueRep values.checked registry functions mapping world source input native inputType)
    (trace : CallableCoercionSourcePathMeaning.PathFor Method.row program context evidence methods before input outcome after)
    (reason : Word) :
    ∃ value finalStore finalMap finalWorld,
      CallableCoercionSpine.Runs caller reason store (.inRight .word native) (methods.map (·.call)) value finalStore ∧
      FunctionCalls.ResultRepresents (CompatibleAmbientHeap.payloadModel values.checked registry functions) finalMap finalWorld
        target outputType faults outcome value ∧
      CompatibleAmbientHeap.HeapRepresents values.checked registry functions finalMap finalWorld after finalStore ∧
      LocationMap.Extends mapping finalMap ∧ WorldExtends world finalWorld ∧
      AdministrativePreserved mapping store finalMap finalStore ∧ Dynamic.HeapMetadataExtend before after ∧
      Nonempty (Entry methods functions caller finalMap finalWorld after finalStore) := by
  apply CallableCoercionSourcePathMeaning.preserves_for (row := Method.row)
    (State := fun mapping world heap store => Entry methods functions caller mapping world heap store)
    (fun entry maps worlds frame metadata => entry.extend maps worlds frame metadata)
    (functions := functions) (registry := registry) (faults := faults) (program := program)
    (context := context) (evidence := evidence) (caller := caller) (reason := reason)
    (chain := chain) (entry := entry) (heaps := heaps) (represented := represented) (trace := trace)
  intro method mapping world before after store input native outcome member entry heaps represented execution
  obtain ⟨selectedMethod, accepted⟩ := emitted_selection emitted member
  obtain ⟨receipt⟩ := CallableCoercionMethodCertificates.of_accepted accepted
  have sameBody : ∀ {selectedBody dictionary},
      Dynamic.OperatorMethodSelected program context evidence "Coerce" "coerce"
        method.step.requirements selectedBody dictionary → selectedBody = method.sourceBody :=
    fun selected => CallableCoercionSelectionIdentity.body_eq catalog
      (CallableCoercionSelectionIdentity.primary_unique ledger receipt.primarySelected) selected method.selected
  cases outcome with
  | value value =>
    cases execution with
    | primitive absent _ => exact False.elim (absent _ _ method.selected)
    | method selected invoked =>
      cases sameBody selected
      exact method_preserves_at_source functions extension faithful observations runtimeViews
        uninitialized missing escaped member entry heaps represented selected (.value invoked) reason
  | fault failed =>
    cases execution with
    | requirement unavailable =>
      exact False.elim (CallableCoercionRequirementSafety.selected_safe_for ledger receipt.roots method.selected unavailable)
    | primitiveInput absent _ _ => exact False.elim (absent _ _ method.selected)
    | method selected bodyFailed =>
      cases sameBody selected
      exact method_preserves_at_source functions extension faithful observations runtimeViews
        uninitialized missing escaped member entry heaps represented selected (.fault bodyFailed) reason

end Emission

end Rows

section SourceInversion
open Core Frontend SourceInference GeneralHeap ReadOnly CompatiblePayload
open CallablePreparedMethodSelection CallablePreparedMethodRuntimeMeaning
open CallableCoercionExpressionCertificates (Projector Specialized Lowered)

private theorem unary_dispatch_unique {operator : Syntax.UnaryOp}
    {leftTrait leftMethod rightTrait rightMethod : String}
    (left : UnaryTraitDispatch operator leftTrait leftMethod)
    (right : UnaryTraitDispatch operator rightTrait rightMethod) :
    leftTrait = rightTrait ∧ leftMethod = rightMethod :=
  CallablePreparedOperatorSourceBounds.unary_dispatch_unique left right

private theorem binary_dispatch_valid_left {operator : Syntax.BinaryOp}
    {traitName methodName : String} {value : Dynamic.Value}
    (dispatch : BinaryTraitDispatch operator traitName methodName)
    (invalid : Dynamic.BinaryLeftOperandInvalid operator value) : False :=
  CallablePreparedOperatorSourceBounds.binary_dispatch_valid_left dispatch invalid

private theorem binary_dispatch_unique {operator : Syntax.BinaryOp}
    {leftTrait leftMethod rightTrait rightMethod : String}
    (left : BinaryTraitDispatch operator leftTrait leftMethod)
    (right : BinaryTraitDispatch operator rightTrait rightMethod) :
    leftTrait = rightTrait ∧ leftMethod = rightMethod :=
  CallablePreparedOperatorSourceBounds.binary_dispatch_unique left right

variable {checkedProgram : CheckedProgram} {project : Projector} {caller : Specialized}
  {compilation : SourceCoreFunctions.Context} {child : SourceCoreEvidence.Child} {fuel : Nat}
  {source : TypedSource} {scope : SourceCoreLocalCell.Scope} {id : ExpressionId}
  {reasonAt : ExpressionId → Word} {policy : SourceCoreFunctions.CallablePolicy}
  {node : ExpressionNode} {output : Lowered}
  {receipt : Operator checkedProgram project caller compilation child fuel source scope id reasonAt policy node output}
  (selected : OperatorSource receipt)
  {program : Program} {context : SourceSemantics.Context} {evidence dictionary : Dynamic.EvidenceEnvironment}
  {sourceBody : Dynamic.BodyInstance}
  (catalog : CallableCoercionSelectionIdentity.Catalog program)
  (ledger : context.solvedRequirements = caller.function.solvedRequirements)
  (selection : Dynamic.OperatorMethodSelected program context evidence selected.traitName selected.methodName
    receipt.requirements sourceBody dictionary)

private theorem owned_eq {owned : List RequirementId}
    (layout : Dynamic.OrdinaryRequirementLayout node.requirements node.coercions owned) :
    owned = receipt.requirements :=
  CallablePreparedOperatorSourceBounds.owned_eq layout

include selected catalog ledger selection in
private theorem same_body {otherBody : Dynamic.BodyInstance} {otherDictionary : Dynamic.EvidenceEnvironment}
    (actual : Dynamic.OperatorMethodSelected program context evidence selected.traitName selected.methodName
      receipt.requirements otherBody otherDictionary) : otherBody = sourceBody :=
  CallablePreparedOperatorSourceBounds.same_body selected catalog ledger selection actual

include selected ledger selection in
private theorem requirement_safe {failed : RequirementId}
    (fault : Dynamic.RequirementListFaults context evidence receipt.requirements failed) : False :=
  CallablePreparedOperatorSourceBounds.requirement_safe selected ledger selection fault

include selected catalog ledger selection in
/-- Reverse the original raw source outcome, preserving each actual source
dictionary. An argument fault retains the anchor selection without invoking it. -/
theorem OperatorSource.raw_inv {environment : Dynamic.Environment} {before after : Dynamic.Heap}
    {outcome : Dynamic.ExpressionOutcome}
    (raw : CallableCoercionExpressionMeaning.RawOutcome program context evidence source environment before node outcome after) :
    ∃ actualDictionary,
      Dynamic.OperatorMethodSelected program context evidence selected.traitName selected.methodName
        receipt.requirements sourceBody actualDictionary ∧
      NamedCalls.Arguments.Trace program context evidence actualDictionary source environment before
        receipt.arguments sourceBody outcome after := by
  obtain ⟨size, measured⟩ : ∃ size,
      CallablePreparedOperatorSourceBounds.RawOutcomeAt program size context evidence source environment before node outcome after := by
    cases outcome with
    | value value => exact SourceExecutionSize.ExpressionFormEvaluates.has_size raw
    | fault reason => exact SourceExecutionSize.ExpressionFormFaults.has_size raw
  obtain ⟨actualDictionary, actual, traced⟩ :=
    CallablePreparedOperatorSourceBounds.OperatorSource.raw_inv_sized selected catalog ledger selection measured
  exact ⟨actualDictionary, actual, traced.sound⟩

include selected catalog ledger selection in
/-- Whole source outcomes retain the raw intermediate value and heap before
the original nonempty suffix. Neither its requirements nor its order changes. -/
theorem OperatorSource.source_inv {environment : Dynamic.Environment} {before after : Dynamic.Heap}
    {outcome : Dynamic.ExpressionOutcome}
    (unique : NodeOccurrencesUnique source)
    (trace : Dynamic.ExpressionEvaluatesOutcome program context evidence source environment before id outcome after) :
    CallableCoercionExpressionMeaning.TraceFor
      (fun rawOutcome rawHeap => ∃ actualDictionary,
        Dynamic.OperatorMethodSelected program context evidence selected.traitName selected.methodName
          receipt.requirements sourceBody actualDictionary ∧
        NamedCalls.Arguments.Trace program context evidence actualDictionary source environment before
          receipt.arguments sourceBody rawOutcome rawHeap)
      (fun heap value => CallableCoercionExpressionMeaning.Path program context evidence heap node.coercions value)
      outcome after := by
  obtain ⟨size, measured⟩ := RecursiveNamedCallBounds.ExpressionOutcome.has_size trace
  exact (CallablePreparedOperatorSourceBounds.OperatorSource.source_inv_sized
    selected catalog ledger selection unique measured).forget
    (fun ⟨actualDictionary, actual, traced⟩ => ⟨actualDictionary, actual, traced.sound⟩)
    CallablePreparedOperatorSourceBounds.PathAt.sound

end SourceInversion

section MethodCallInversion
open CallablePreparedMethodSelection
open CallableCoercionExpressionCertificates (Projector Specialized Lowered)

variable {checkedProgram : CheckedProgram} {project : Projector} {caller : Specialized}
  {compilation : SourceCoreFunctions.Context} {child : SourceCoreEvidence.Child} {fuel : Nat}
  {source : TypedSource} {scope : SourceCoreLocalCell.Scope} {id : ExpressionId}
  {reasonAt : ExpressionId → Word} {policy : SourceCoreFunctions.CallablePolicy}
  {node : ExpressionNode} {output : Lowered}
  {receipt : MethodCall checkedProgram project caller compilation child fuel source scope id reasonAt policy node output}
  (selected : MethodCallReceipt receipt)
  {program : Program} {context : SourceSemantics.Context} {evidence dictionary : Dynamic.EvidenceEnvironment}
  {sourceBody : Dynamic.BodyInstance}
  (catalog : CallableCoercionSelectionIdentity.Catalog program)
  (ledger : context.solvedRequirements = caller.function.solvedRequirements)
  (selection : Dynamic.OperatorMethodSelected program context evidence selected.signature.name receipt.methodName
    receipt.requirements sourceBody dictionary)

include selected catalog ledger selection in
/-- Reverse the raw source outcome of a trait method called by its name,
preserving each actual source dictionary. -/
theorem methodCall_raw_inv {environment : Dynamic.Environment} {before after : Dynamic.Heap}
    {outcome : Dynamic.ExpressionOutcome}
    (raw : CallableCoercionExpressionMeaning.RawOutcome program context evidence source environment before node outcome after) :
    ∃ actualDictionary,
      Dynamic.OperatorMethodSelected program context evidence selected.signature.name receipt.methodName
        receipt.requirements sourceBody actualDictionary ∧
      NamedCalls.Arguments.Trace program context evidence actualDictionary source environment before
        receipt.arguments sourceBody outcome after := by
  obtain ⟨size, measured⟩ : ∃ size,
      CallablePreparedOperatorSourceBounds.RawOutcomeAt program size context evidence source environment before node outcome after := by
    cases outcome with
    | value value => exact SourceExecutionSize.ExpressionFormEvaluates.has_size raw
    | fault reason => exact SourceExecutionSize.ExpressionFormFaults.has_size raw
  obtain ⟨actualDictionary, actual, traced⟩ :=
    CallablePreparedOperatorSourceBounds.methodCall_raw_inv_sized selected catalog ledger selection measured
  exact ⟨actualDictionary, actual, traced.sound⟩

include selected catalog ledger selection in
/-- The whole source outcome of a trait method called by its name keeps its raw
intermediate value and heap before its original output-coercion suffix. -/
theorem methodCall_source_inv {environment : Dynamic.Environment} {before after : Dynamic.Heap}
    {outcome : Dynamic.ExpressionOutcome}
    (unique : NodeOccurrencesUnique source)
    (trace : Dynamic.ExpressionEvaluatesOutcome program context evidence source environment before id outcome after) :
    CallableCoercionExpressionMeaning.TraceFor
      (fun rawOutcome rawHeap => ∃ actualDictionary,
        Dynamic.OperatorMethodSelected program context evidence selected.signature.name receipt.methodName
          receipt.requirements sourceBody actualDictionary ∧
        NamedCalls.Arguments.Trace program context evidence actualDictionary source environment before
          receipt.arguments sourceBody rawOutcome rawHeap)
      (fun heap value => CallableCoercionExpressionMeaning.Path program context evidence heap node.coercions value)
      outcome after := by
  obtain ⟨size, measured⟩ := RecursiveNamedCallBounds.ExpressionOutcome.has_size trace
  exact (CallablePreparedOperatorSourceBounds.methodCall_source_inv_sized
    selected catalog ledger selection unique measured).forget
    (fun ⟨actualDictionary, actual, traced⟩ => ⟨actualDictionary, actual, traced.sound⟩)
    CallablePreparedOperatorSourceBounds.PathAt.sound

end MethodCallInversion

section Operator
open CallablePreparedMethodRuntimeMeaning

variable {checked : SourceCoreCompatibleCatalog.Checked} {prepared : SourceCoreCallableIndexedPrograms.Prepared checked}
  {named : SourceCoreGeneralFunctions.Function} {diagnostics : SourceCoreDataPlaceFaultSites.Program} {code : Expr}
  {compiled : CallableIndexedNamedGeneration.Compilation prepared named diagnostics code}
  {values : SourceCoreCompatibleValues.Context} {ambient : AmbientDefinitions values.checked.catalog.definitions}
  {sourceBody : Dynamic.BodyInstance} {dictionary : Dynamic.EvidenceEnvironment}
  {administrative : Core.Context} {registry : SourceCoreRawMetadata.Registry} {faults : FunctionCalls.FaultRep}

variable (compiled : CallableIndexedNamedGeneration.Compilation prepared named diagnostics code)
  (profile : CallablePreparedMethodRuntimeMeaning.Profile compiled values ambient sourceBody dictionary administrative registry faults)
  (functions : FunctionModel values.checked.catalog ambient)
  (extension : SourceCoreRawMetadata.Extends values.registry registry)
  (program : Program) {identities : Dynamic.Value → Word → Prop}
  (faithful : DataEquality.IdentityFaithful identities)
  (observations : CompatibleEquality.FunctionObservations values.checked.catalog functions identities)
  (functionTypes : FunctionRuntimeViews functions)
  (uninitialized : ∀ id location, faults (.uninitializedLocation location) (diagnostics.reasonAt named.signature.key id))
  (missing : ∀ id key value tag, MetadataRep registry (.mapping key value) tag →
    faults (.missingMappingDefault value) ((diagnostics.reasonAt named.signature.key id).add tag))
  (escaped : faults .controlEscapedFunction compiled.own.table.escapedReason)
  {callerSource : TypedSource} {callerContext : SourceSemantics.Context}
  {callerEvidence : Dynamic.EvidenceEnvironment} {callerSolved : List SolvedRequirement}
  {callerReasonAt : ExpressionId → Word} {readFuel : Nat}
  (callerValid : CompatibleRuntimeContextValidity.Valid callerSolved callerContext callerEvidence)
  (callerUninitialized : ∀ id location, faults (.uninitializedLocation location) (callerReasonAt id))
  (callerMissing : ∀ id key value tag, MetadataRep registry (.mapping key value) tag →
    faults (.missingMappingDefault value) ((callerReasonAt id).add tag))
  {checkedProgram : CheckedProgram} {project : CallableCoercionExpressionCertificates.Projector}
  {caller : SourceSpecialization.SpecializedFunction} {compilation : SourceCoreFunctions.Context}
  {child : SourceCoreEvidence.Child} {fuel : Nat} {scope : SourceCoreLocalCell.Scope} {id : ExpressionId}
  {policy : SourceCoreFunctions.CallablePolicy} {node : ExpressionNode} {output : SourceCoreBasic.LoweredExpr}
  (receipt : CallablePreparedMethodSelection.Operator checkedProgram project caller compilation child fuel
    callerSource scope id callerReasonAt policy node output)

variable (alignment : OperatorAlignment (named := named) (sourceBody := sourceBody) (dictionary := dictionary) receipt)
  (selected : OperatorSource receipt)
  (selection : Dynamic.OperatorMethodSelected program callerContext callerEvidence selected.traitName selected.methodName
    receipt.requirements sourceBody dictionary)
  (children : DataExpressionSequence.Tree callerSource
    (CompatibleExpressionBuiltinRuntime.Certificate readFuel values callerSource callerContext callerSolved callerReasonAt)
    scope receipt.arguments (named.inputs.map (fun binding => binding.1.scheme.body)) receipt.loweredArguments)
  (nativeTypes : receipt.loweredArguments.map (·.type) = named.inputs.map Prod.snd)


variable {methods : Methods (prepared := prepared) (values := values) (ambient := ambient)
    (registry := registry) (faults := faults) (program := program) (context := callerContext) (evidence := callerEvidence)}
  (suffixUninitialized : ∀ method ∈ methods, ∀ id location,
    faults (.uninitializedLocation location) (method.diagnostics.reasonAt method.named.signature.key id))
  (suffixMissing : ∀ method ∈ methods, ∀ id key value tag, MetadataRep registry (.mapping key value) tag →
    faults (.missingMappingDefault value) ((method.diagnostics.reasonAt method.named.signature.key id).add tag))
  (suffixEscaped : ∀ method ∈ methods, faults .controlEscapedFunction method.compiled.own.table.escapedReason)
  {ξ : Renaming} {calls : List CallableCoercionSpine.Call}
  (emitted : Emitted checkedProgram project compilation caller receipt.available scope node policy ξ receipt.operand methods output calls)
  (steps : methods.map (·.step) = node.coercions)
  (chain : ChainFor Method.row sourceBody.resultType receipt.operand.type methods node.type output.type)


include alignment in
private theorem operand_type : receipt.operand.type = named.signature.resultType := by
  simpa only [alignment.signature] using congrArg SourceCoreBasic.LoweredExpr.type receipt.native.emitted


variable (catalog : CallableCoercionSelectionIdentity.Catalog program)
  (ledger : callerContext.solvedRequirements = caller.function.solvedRequirements)

include extension faithful observations functionTypes uninitialized missing escaped callerValid callerUninitialized callerMissing
  children nativeTypes profile alignment selected selection suffixUninitialized suffixMissing suffixEscaped emitted steps chain catalog ledger in
/-- An independent whole source outcome supplies its own raw and suffix
dictionaries. Actual selection fixes the full bodies; their static runtime
trees close every child and body execution obligation internally. -/
theorem preserves [FunctionCalls.FaultTokens faults] {mapping : LocationMap} {world : StoreTyping} {before after : Dynamic.Heap}
    {store : Store} {callerEnvironment canonical : Environment}
    {callerAdministrative actualContext : Core.Context} {sourceEnvironment : Dynamic.Environment}
    {outcome : Dynamic.ExpressionOutcome}
    (installed : CallablePreparedMethodRuntimeMeaning.Installed compiled (sourceBody := sourceBody) (administrative := administrative)
      functions mapping world before store callerEnvironment)
    (located : installed.globalIndex = ξ (scope.length + compilation.administrativePrefix + receipt.native.index))
    (suffixEntry : Entry methods functions callerEnvironment mapping world before store)
    (environments : DataHeap.EnvRepresents (CompatibleEquality.storageCatalog values.checked.catalog) mapping world
      callerAdministrative scope sourceEnvironment canonical ambient.definitions)
    (heaps : CompatibleAmbientHeap.HeapRepresents values.checked registry functions mapping world before store)
    (locals : Dynamic.EnvironmentAgrees before callerContext.locals sourceEnvironment)
    (layout : EnvironmentsAgree ξ canonical callerEnvironment)
    (actualTyped : RuntimeEnvironmentHasTypes world callerEnvironment actualContext ambient.definitions)
    (unique : NodeOccurrencesUnique callerSource)
    (execution : Dynamic.ExpressionEvaluatesOutcome program callerContext callerEvidence callerSource sourceEnvironment before id outcome after) :
    ∃ value finalStore finalMap finalWorld,
      Dynamic.ExpressionEvaluatesOutcome program callerContext callerEvidence callerSource sourceEnvironment before id outcome after ∧
      Evaluates callerEnvironment store (output.expression.rename ξ) value finalStore ∧
      FunctionCalls.ResultRepresents (CompatibleAmbientHeap.payloadModel values.checked registry functions)
        finalMap finalWorld node.type output.type faults outcome value ∧
      CompatibleAmbientHeap.HeapRepresents values.checked registry functions finalMap finalWorld after finalStore ∧
      LocationMap.Extends mapping finalMap ∧ WorldExtends world finalWorld ∧
      AdministrativePreserved mapping store finalMap finalStore ∧ Dynamic.HeapMetadataExtend before after ∧
      Nonempty (Entry methods functions callerEnvironment finalMap finalWorld after finalStore) ∧
      CellState prepared.ancestry.graph.inputs prepared.ancestry.graph.table prepared.ancestry.layout.frame
        installed.frameLocation installed.current installed.currentGhost finalStore ∧
      CallableIndexedSnapshots.All prepared.ancestry.graph.inputs prepared.ancestry.graph.table
        prepared.ancestry.layout.frame finalMap finalStore installed.records := by
  have trace := OperatorSource.source_inv selected catalog ledger selection unique execution
  have packedType : named.signature.parameterType = (SourceCoreCalls.packArguments receipt.loweredArguments).type := by
    simpa only [alignment.signature] using receipt.native.inputType
  have operandCode := alignment.operand_emitted receipt ξ
  rw [← located] at operandCode
  have wholeCode : output.expression.rename ξ = CallableCoercionSpine.emit compilation.internalReason
      (receipt.operand.expression.rename ξ) (methods.map (·.call)) := by
    rw [emitted.spine.code, CallableCoercionSpine.emit_rename, ← emitted.calls_eq]
  obtain ⟨value, finalStore, finalMap, finalWorld, evaluated, related, finalHeaps, maps, worlds, frame, metadata, next⟩ :=
    CallableCoercionExpressionMeaning.preserves_for functions
      (sourceType := sourceBody.resultType) (targetType := node.type)
      (State := Entry methods functions callerEnvironment)
      (fun entry maps worlds frame metadata => entry.extend maps worlds frame metadata)
      chain.final_type suffixEntry wholeCode
      (fun raw => by
        obtain ⟨actualDictionary, actualSelection, raw⟩ := raw
        have covers : actualDictionary.Covers sourceBody.context := by
          generalize receipt.requirements = requirements at actualSelection
          cases actualSelection with | intro _ _ _ _ _ _ _ _ _ _ _ _ _ covers => exact covers
        let sourceProfile := profile.with_evidence actualDictionary covers
        obtain ⟨value, finalStore, finalMap, finalWorld, evaluated, related, finalHeaps, maps, worlds, frame, metadata, _, _⟩ :=
          call_preserves compiled sourceProfile functions extension program faithful observations functionTypes uninitialized missing escaped
            callerValid callerUninitialized callerMissing children nativeTypes packedType
            installed environments heaps locals layout actualTyped unique raw
        exact ⟨value, finalStore, finalMap, finalWorld, operandCode.symm ▸ evaluated,
          by simpa only [operand_type receipt alignment] using related,
          finalHeaps, maps, worlds, frame, metadata⟩)
      (fun {nextMap nextWorld rawBefore rawAfter nextStore input native result} entry heaps represented path => by
        have path' : CallableCoercionSourcePathMeaning.PathFor Method.row program callerContext callerEvidence
            methods rawBefore input result rawAfter := by
          cases result <;> simpa only [CallableCoercionSourcePathMeaning.PathFor, CallableCoercionExpressionMeaning.Path, Method.row, steps] using path
        exact path_preserves_source functions extension faithful observations functionTypes
          suffixUninitialized suffixMissing suffixEscaped catalog ledger emitted chain entry heaps represented path' compilation.internalReason)
      trace
  let original := installed.extend maps worlds frame metadata
  exact ⟨value, finalStore, finalMap, finalWorld, execution,
    evaluated, related, finalHeaps, maps, worlds, frame, metadata, next, original.caller, original.snapshots⟩


include extension faithful observations functionTypes uninitialized missing escaped callerValid callerUninitialized callerMissing
  children nativeTypes profile alignment selected selection suffixUninitialized suffixMissing suffixEscaped emitted steps chain in
/-- The original measured native completion uses the established suffix
reflection directly, with no source execution or dictionary equality premise. -/
theorem reflects_sized [FunctionCalls.FaultTokens faults] {mapping : LocationMap} {world : StoreTyping} {before : Dynamic.Heap}
    {store finalStore : Store} {callerEnvironment canonical : Environment}
    {callerAdministrative actualContext : Core.Context} {sourceEnvironment : Dynamic.Environment}
    {value : Value} {size : Nat}
    (installed : CallablePreparedMethodRuntimeMeaning.Installed compiled (sourceBody := sourceBody) (administrative := administrative)
      functions mapping world before store callerEnvironment)
    (located : installed.globalIndex = ξ (scope.length + compilation.administrativePrefix + receipt.native.index))
    (suffixEntry : Entry methods functions callerEnvironment mapping world before store)
    (environments : DataHeap.EnvRepresents (CompatibleEquality.storageCatalog values.checked.catalog) mapping world
      callerAdministrative scope sourceEnvironment canonical ambient.definitions)
    (heaps : CompatibleAmbientHeap.HeapRepresents values.checked registry functions mapping world before store)
    (locals : Dynamic.EnvironmentAgrees before callerContext.locals sourceEnvironment)
    (layout : EnvironmentsAgree ξ canonical callerEnvironment)
    (actualTyped : RuntimeEnvironmentHasTypes world callerEnvironment actualContext ambient.definitions)
    (completed : EvaluationSize size callerEnvironment store (output.expression.rename ξ) value finalStore) :
    ∃ outcome after finalMap finalWorld,
      Dynamic.ExpressionEvaluatesOutcome program callerContext callerEvidence callerSource sourceEnvironment before id outcome after ∧
      FunctionCalls.ResultRepresents (CompatibleAmbientHeap.payloadModel values.checked registry functions)
        finalMap finalWorld node.type output.type faults outcome value ∧
      CompatibleAmbientHeap.HeapRepresents values.checked registry functions finalMap finalWorld after finalStore ∧
      LocationMap.Extends mapping finalMap ∧ WorldExtends world finalWorld ∧
      AdministrativePreserved mapping store finalMap finalStore ∧ Dynamic.HeapMetadataExtend before after ∧
      Nonempty (Entry methods functions callerEnvironment finalMap finalWorld after finalStore) ∧
      CellState prepared.ancestry.graph.inputs prepared.ancestry.graph.table prepared.ancestry.layout.frame
        installed.frameLocation installed.current installed.currentGhost finalStore ∧
      CallableIndexedSnapshots.All prepared.ancestry.graph.inputs prepared.ancestry.graph.table
        prepared.ancestry.layout.frame finalMap finalStore installed.records := by
  exact CallablePreparedOperatorSuffixMeaning.reflects_sized compiled profile functions extension program
    faithful observations functionTypes uninitialized missing escaped callerValid callerUninitialized callerMissing
    receipt alignment selected selection children nativeTypes suffixUninitialized suffixMissing suffixEscaped
    emitted steps chain installed located suffixEntry environments heaps locals layout actualTyped completed

end Operator

end Solcore.SourceSemantics.CoreLowering.CallablePreparedOperatorSourceMeaning
end
