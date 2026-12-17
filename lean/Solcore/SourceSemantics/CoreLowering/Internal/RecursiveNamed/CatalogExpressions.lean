import Solcore.SourceSemantics.CoreLowering.Internal.RecursiveNamed.CallEvidence
import Solcore.SourceSemantics.CoreLowering.Internal.Compatible.ExpressionRuntime
import Solcore.SourceSemantics.CoreLowering.Internal.Compatible.ExpressionReads
import Solcore.SourceSemantics.CoreLowering.Internal.RecursiveNamed.CatalogEntries
import Solcore.SourceSemantics.CoreLowering.Internal.Compatible.ExpressionGeneralBuiltins
import Solcore.SourceSemantics.CoreLowering.Internal.RecursiveNamed.CatalogAndSpecialization
import Solcore.SourceSemantics.CoreLowering.Internal.Statements.GenericImperativeForMeaning
import Solcore.SourceSemantics.CoreLowering.Internal.Compatible.ExpressionConstructors
import Solcore.SourceSemantics.CoreLowering.Internal.Statements.GenericImperativeMatchMeaning

/-!
# Recursive named rows: catalog expressions

Compiler certificates of expressions, native certificates of assignments, the catalog's profile factory and match profiles, and the factory of residual expressions.
-/

section
-- leanmerge: from Solcore.SourceSemantics.CoreLowering.RecursiveNamedExpressionCompilerCertificates
/-! The actual successful expression pass supplies the existing recursive
call Tree. A local admission filter states the covered source forms and their
compiler child positions. It is not a second expression grammar. Source typing,
ordinary metadata, reached selection coverage and retained domain order remain
static inputs. No expression evaluation or called-body meaning is stored here. -/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace Solcore.SourceSemantics.CoreLowering.RecursiveNamedExpressionCompilerCertificates
open Core Frontend SourceInference CompatibleExpressionPrimitives
open CompatibleExpressionConditionals CompatibleExpressionConstructors CompatibleExpressionMembers
open DataPatternValues CallableAncestryPairedLookup RecursiveNamedCatalog
open RecursiveNamedCallSelectionCertificates

abbrev ValuesContext := SourceCoreCompatibleValues.Context
abbrev Scope := SourceCoreLocalCell.Scope

/-- The compiler visits ordinary operands and direct-call arguments in this
order. Synthetic direct callee references are validated separately. -/
def evaluationChildren : ExpressionForm → List ExpressionId
  | .group child | .unary _ child | .member child _ _ => [child]
  | .binary left _ right | .index left right => [left, right]
  | .tuple children | .constructor _ children | .call _ children (.declaration _)
    | .call _ children (.builtinFunction _) => children
  | .conditional condition yes no => [condition, yes, no]
  | _ => []

/-- Nonrecursive form admission. Products with other arities, indirect calls,
lambdas, methods and output coercions are outside this extraction interface. -/
def compositionForm : ExpressionForm → Prop
  | .group _ | .unary _ _ | .binary _ _ _ | .conditional _ _ _
    | .tuple [_, _] | .constructor _ _ | .member _ _ _ | .index _ _
    | .call _ _ (.declaration _) => True
  -- A conversion is outside the subset.
  | .call _ _ (.builtinFunction function) => function.conversion? = none
  | _ => False

structure Admission (source : TypedSource) (admitted : ExpressionId → Prop) : Prop where
  found : ∀ id, admitted id → ∃ node, source.lookupExpression? id = some node
  shape : ∀ id node, admitted id → source.lookupExpression? id = some node →
    CompatibleExpressionBuiltins.Syntax source id ∨ compositionForm node.form
  children : ∀ id node, admitted id → source.lookupExpression? id = some node →
    ∀ child, child ∈ evaluationChildren node.form → admitted child

/-- The production leaf packer also accepts tuples outside the binary fragment. -/
def runtimeCompositionForm (form : ExpressionForm) : Prop :=
  compositionForm form ∨ ∃ ids, form = .tuple ids

structure RuntimeAdmission (source : TypedSource) (admitted : ExpressionId → Prop) : Prop where
  found : ∀ id, admitted id → ∃ node, source.lookupExpression? id = some node
  shape : ∀ id node, admitted id → source.lookupExpression? id = some node →
    CompatibleExpressionBuiltins.Syntax source id ∨ runtimeCompositionForm node.form
  children : ∀ id node, admitted id → source.lookupExpression? id = some node →
    ∀ child, child ∈ evaluationChildren node.form → admitted child

theorem Admission.toRuntime {source : TypedSource} {admitted : ExpressionId → Prop}
    (admission : Admission source admitted) : RuntimeAdmission source admitted where
  found := admission.found
  shape := fun id node allowed found => (admission.shape id node allowed found).imp (fun fragment => fragment) (fun shape => .inl shape)
  children := admission.children

/-- A static extension adds only its actual accepted leaf receipts. The same
compiler child order and the same runtime literal support are retained. -/
structure AdmissionFor (extra : ExpressionForm → Prop) (source : TypedSource)
    (admitted : ExpressionId → Prop) : Prop where
  found : ∀ id, admitted id → ∃ node, source.lookupExpression? id = some node
  shape : ∀ id node, admitted id → source.lookupExpression? id = some node →
    CompatibleExpressionBuiltins.Syntax source id ∨ runtimeCompositionForm node.form ∨ extra node.form
  children : ∀ id node, admitted id → source.lookupExpression? id = some node →
    ∀ child, child ∈ evaluationChildren node.form → admitted child

theorem RuntimeAdmission.to_for {source : TypedSource} {admitted : ExpressionId → Prop}
    (admission : RuntimeAdmission source admitted) : AdmissionFor (fun _ => False) source admitted where
  found := admission.found
  shape := fun id node allowed found => (admission.shape id node allowed found).imp (fun fragment => fragment) (fun form => .inl form)
  children := admission.children

/-- Extra compiler child positions have their own admission receipt. Ordinary
positions keep the existing definition and its original admission proof. -/
structure AdmissionWith (extra : ExpressionForm → Prop)
    (extraChildren : ExpressionForm → List ExpressionId) (source : TypedSource)
    (admitted : ExpressionId → Prop) : Prop where
  base : AdmissionFor extra source admitted
  extra_children : ∀ id node, admitted id → source.lookupExpression? id = some node →
    extra node.form → ∀ child ∈ extraChildren node.form, admitted child

/-- An existing leaf extension retains its empty extra child positions. -/
theorem AdmissionFor.with_empty {extra : ExpressionForm → Prop}
    {source : TypedSource} {admitted : ExpressionId → Prop}
    (admission : AdmissionFor extra source admitted) :
    AdmissionWith extra (fun _ => []) source admitted where
  base := admission
  extra_children := by simp

abbrev RuntimeExpressionsFor (calls : GenericExpressionMeaning.Certificate → GenericExpressionMeaning.Certificate)
    (fuel : Nat) (values : ValuesContext) (source : TypedSource) (context : SourceSemantics.Context)
    (solved : List SolvedRequirement) (reasonAt : ExpressionId → Word) :=
  CompatibleExpressionCalls.Tree.WithLiterals (calls := calls) (fuel := fuel) (values := values)
    (source := source) (context := context) (solved := solved) (reasonAt := reasonAt)
    (fun _ id code => CompatibleExpressionLiteralRuntime.Certificate solved source id code)

private theorem runtime_node_for
    {calls : GenericExpressionMeaning.Certificate → GenericExpressionMeaning.Certificate}
    {fuel : Nat} {values : ValuesContext} {source : TypedSource} {context : SourceSemantics.Context}
    {solved : List SolvedRequirement} {reasonAt : ExpressionId → Word} {scope : Scope}
    {id : ExpressionId} {lowered : SourceCoreBasic.LoweredExpr} {entries : List (ExpressionId × SourceCoreBasic.LoweredExpr)}
    (head : CompatibleExpressionCalls.Head calls values source context reasonAt (CompatibleExpressionCalls.Entries scope entries) scope id lowered)
    (children : ∀ child code, (child, code) ∈ entries → RuntimeExpressionsFor calls fuel values source context solved reasonAt scope child code) :
    RuntimeExpressionsFor calls fuel values source context solved reasonAt scope id lowered := by
  let trees := fun child code (member : (child, code) ∈ entries) => (children child code member).choose
  exact ⟨.node head trees, .node head trees (fun child code member => (children child code member).choose_spec)⟩

variable {checked : Checked} {base : Base checked}
  {prepared : SourceCoreCallableIndexedAncestry.Prepared base} {values : ValuesContext}
  {ambient : AmbientDefinitions values.checked.catalog.definitions} {program : Program}
  {headers : Inventory prepared values ambient.definitions program} {compilation : SourceCoreFunctions.Context}

/-- The same existing call tree and its actual numeric-leaf receipts. -/
abbrev RuntimeExpressionsWith (callerEvidence : Option Dynamic.EvidenceEnvironment)
    (headers : Inventory prepared values ambient.definitions program)
    (compilation : SourceCoreFunctions.Context) (fuel : Nat) (source : TypedSource)
    (context : SourceSemantics.Context) (solved : List SolvedRequirement) (reasonAt : ExpressionId → Word) :=
  CompatibleExpressionCalls.Tree.WithLiterals (calls := RecursiveNamedCallEvidenceHeads.Calls callerEvidence headers compilation source context)
    (fuel := fuel) (values := values) (source := source) (context := context) (solved := solved) (reasonAt := reasonAt)
    (fun _ id code => CompatibleExpressionLiteralRuntime.Certificate solved source id code)

abbrev RuntimeExpressions (headers : Inventory prepared values ambient.definitions program)
    (compilation : SourceCoreFunctions.Context) (fuel : Nat) (source : TypedSource)
    (context : SourceSemantics.Context) (solved : List SolvedRequirement) (reasonAt : ExpressionId → Word) :=
  RuntimeExpressionsWith none headers compilation fuel source context solved reasonAt

private theorem runtime_node_with {callerEvidence : Option Dynamic.EvidenceEnvironment} {fuel source context solved reasonAt scope id lowered entries}
    (head : CompatibleExpressionCalls.Head (RecursiveNamedCallEvidenceHeads.Calls callerEvidence headers compilation source context)
      values source context reasonAt (CompatibleExpressionCalls.Entries scope entries) scope id lowered)
    (children : ∀ child code, (child, code) ∈ entries →
      RuntimeExpressionsWith callerEvidence headers compilation fuel source context solved reasonAt scope child code) :
    RuntimeExpressionsWith callerEvidence headers compilation fuel source context solved reasonAt scope id lowered := by
  let trees := fun child code (member : (child, code) ∈ entries) => (children child code member).choose
  exact ⟨.node head trees, .node head trees (fun child code member => (children child code member).choose_spec)⟩

private theorem runtime_node {fuel source context solved reasonAt scope id lowered entries}
    (head : CompatibleExpressionCalls.Head (RecursiveNamedCatalog.Head headers compilation source context)
      values source context reasonAt (CompatibleExpressionCalls.Entries scope entries) scope id lowered)
    (children : ∀ child code, (child, code) ∈ entries →
      RuntimeExpressions headers compilation fuel source context solved reasonAt scope child code) :
    RuntimeExpressions headers compilation fuel source context solved reasonAt scope id lowered :=
  runtime_node_with (callerEvidence := none) head children

/-- Source signature rows authenticate the raw parameters and result separately
from native packing. These facts cannot be recovered from native type erasure. -/
structure SourceTypes (headers : Inventory prepared values ambient.definitions program)
    (context : SourceSemantics.Context) : Prop where
  parameters : ∀ header, header ∈ headers → ∀ signature,
    signature ∈ context.signatures.functions → header.instantiation.declaration = signature.id →
    signature.parameterTypes.map (TypeSystem.ParameterSubstitution.apply header.instantiation.parameterSubstitution) =
      header.bindings.map (fun binding => binding.1.scheme.body)
  result : ∀ header, header ∈ headers → ∀ signature,
    signature ∈ context.signatures.functions → header.instantiation.declaration = signature.id →
    header.instantiation.parameterSubstitution.apply (TypeSystem.Ty.productMany signature.returnTypes) = header.function.resultType
  projections : ∀ header, header ∈ headers →
    (header.bindings.map (fun binding => binding.1.scheme.body)).mapM values.checked.catalog.project =
      .ok (header.bindings.map Prod.snd)
  evidence : ∀ header, header ∈ headers → header.function.evidence = []

/-- Forget only the old global empty-evidence condition. Raw source types and
native projections retain their complete header indices. -/
theorem SourceTypes.to_evidence {context : SourceSemantics.Context}
    (types : SourceTypes headers context) : RecursiveNamedCallEvidenceHeads.SourceTypes headers context :=
  ⟨types.parameters, types.result, types.projections⟩

structure PolicyFor (policy : SourceCoreFunctions.Policy) (compilation : SourceCoreFunctions.Context)
    (readFuel : Nat) (values : ValuesContext) (source : TypedSource) (scope : Scope)
    (reasonAt : ExpressionId → Word) (admitted : ExpressionId → Prop) : Prop where
  fragment : CompatibleExpressionBuiltins.PolicyFor policy compilation readFuel values source scope reasonAt
  special : ∀ id, admitted id → ∀ child budget, (match policy.lowerSpecial? with
    | none => (Except.ok none : Except SourceCoreBasic.Error (Option SourceCoreBasic.LoweredExpr))
    | some lower => lower compilation child budget source scope id reasonAt) = .ok none
  read : ∀ id, admitted id → policy.readExpression source id =
    SourceCoreCompatibleDataExpressions.readExpression values.checked source id

/-- An authenticated site fixes the real hook, full selected row and the
source-produced callee dictionary for one actual caller. -/
structure AuthenticatedSite (policy : SourceCoreFunctions.Policy)
    (compilation : SourceCoreFunctions.Context) (source : TypedSource)
    (context : SourceSemantics.Context) (scope : Scope) (reasonAt : ExpressionId → Word)
    (id : ExpressionId) (node : ExpressionNode) (callerEvidence : Dynamic.EvidenceEnvironment) where
  compilerProgram : CheckedProgram
  caller : SourceSpecialization.SpecializedFunction
  callee : ExpressionId
  arguments : List ExpressionId
  instantiation : DeclarationInstantiation
  form : node.form = .call callee arguments (.declaration instantiation)
  active : caller.assumptions ≠ [] ∨ node.requirements ≠ []
  project : policy.projectType = SourceCoreCompatibleDataExpressions.projectType values.checked
  hook : ∀ child budget, (match policy.lowerSpecial? with
    | none => (Except.ok none : Except SourceCoreBasic.Error (Option SourceCoreBasic.LoweredExpr))
    | some lower => lower compilation child budget source scope id reasonAt) =
    SourceCoreEvidence.lowerWithProjector compilerProgram policy.projectType caller compilation
      child budget source scope id reasonAt policy.callables
  selected : ∀ child budget output,
    ∀ receipt : CallableCoercionExpressionCertificates.Direct compilerProgram policy.projectType caller compilation
      child budget source scope id callee arguments instantiation reasonAt policy.callables node output,
    ExpressionHasType source context id node.type →
    ∃ header, Nonempty (RecursiveNamedCallEvidenceHeads.Selected receipt (headers := headers) header) ∧
      SourceSemantics.DeclarationInstantiation.Valid context header.instantiation ∧
      Dynamic.DirectCallProducesEvidence context callerEvidence node.requirements node.coercions
        instantiation.predicates header.function.evidence

/-- Actual preparation ties every selected header to its full native row and
source frame. Both retained substitution orders remain explicit. -/
structure PreparedTarget {compiled : SourceCoreUnifiedCompilation.Compiled}
    {caller : SourceSpecialization.SpecializedFunction} {project : SourceCoreEvidence.Projector}
    {child : SourceCoreEvidence.Child} {budget : Nat} {scope : Scope}
    {id callee : ExpressionId} {arguments : List ExpressionId} {instantiation : DeclarationInstantiation}
    {reasonAt : ExpressionId → Word} {policy : SourceCoreFunctions.CallablePolicy}
    {node : ExpressionNode} {output : SourceCoreBasic.LoweredExpr}
    (receipt : CallableCoercionExpressionCertificates.Direct compiled.sourceProgram project caller compilation child budget
      caller.function.typedBody scope id callee arguments instantiation reasonAt policy node output)
    (header : Header prepared values ambient.definitions program) where
  actual : RecursiveNamedPublicSpecializationMeaning.Prepared compiled receipt.selection.specialized
  named : header.named = actual.named
  function : header.function = actual.view
  slot : header.slot = actual.index
  occurrenceOrder : instantiation.parameterSubstitution.map Prod.fst =
    (receipt.selection.specialized.parameterSubstitution.map Prod.fst).reverse
  headerOrder : header.instantiation.parameterSubstitution.map Prod.fst =
    (header.named.specialized.parameterSubstitution.map Prod.fst).reverse

/-- The actual resolver/authentication receipts supply the dictionary fields.
Only source context equalities and the real prepared header alignment enter. -/
theorem AuthenticatedSite.of_prepared {compiled : SourceCoreUnifiedCompilation.Compiled}
    {caller : SourceSpecialization.SpecializedFunction}
    (callerPrepared : RecursiveNamedPublicSpecializationMeaning.Prepared compiled caller)
    {policy : SourceCoreFunctions.Policy} {context : SourceSemantics.Context} {scope : Scope}
    {reasonAt : ExpressionId → Word} {id callee : ExpressionId} {arguments : List ExpressionId}
    {instantiation : DeclarationInstantiation} {node : ExpressionNode}
    (form : node.form = .call callee arguments (.declaration instantiation))
    (active : caller.assumptions ≠ [] ∨ node.requirements ≠ [])
    (project : policy.projectType = SourceCoreCompatibleDataExpressions.projectType values.checked)
    (hook : ∀ child budget, (match policy.lowerSpecial? with
      | none => (Except.ok none : Except SourceCoreBasic.Error (Option SourceCoreBasic.LoweredExpr))
      | some lower => lower compilation child budget caller.function.typedBody scope id reasonAt) =
      SourceCoreEvidence.lowerWithProjector compiled.sourceProgram policy.projectType caller compilation
        child budget caller.function.typedBody scope id reasonAt policy.callables)
    (plan : compilation.plan = base.plan)
    (globals : compilation.globals = compiled.indexed.base.globals)
    (signatures : context.signatures = compiled.sourceProgram.signatures)
    (programSignatures : context.signatures = program.signatures)
    (ledger : context.solvedRequirements = caller.function.solvedRequirements)
    (assumptions : ∀ predicate, predicate ∈ caller.assumptions → predicate ∈ context.assumptions)
    (coverage : ∀ child budget output,
      ∀ receipt : CallableCoercionExpressionCertificates.Direct compiled.sourceProgram policy.projectType caller compilation
        child budget caller.function.typedBody scope id callee arguments instantiation reasonAt policy.callables node output,
      ∃ header, header ∈ headers ∧ Nonempty (PreparedTarget receipt header)) :
    Nonempty (AuthenticatedSite (headers := headers) policy compilation caller.function.typedBody context scope reasonAt id node
      callerPrepared.view.evidence) := by
  refine ⟨⟨compiled.sourceProgram, caller, callee, arguments, instantiation, form, active, project, hook, ?_⟩⟩
  intro child budget output receipt typed
  obtain ⟨header, member, ⟨target⟩⟩ := coverage child budget output receipt
  have actual := RecursiveNamedPreparedCallEvidence.native_target receipt target.actual globals
  have selected : RecursiveNamedCallEvidenceHeads.Selected receipt (headers := headers) header := {
    member := member
    plan := plan
    specialized := (congrArg (·.specialized) target.named).trans target.actual.same |>.symm
    signature := actual.1.trans (congrArg (·.signature) target.named.symm)
    slot := actual.2.trans target.slot.symm
    occurrenceOrder := target.occurrenceOrder
    headerOrder := target.headerOrder }
  refine ⟨header, ⟨selected⟩, RecursiveNamedCallEvidenceHeads.header_valid header programSignatures typed.type_admissible.binders, ?_⟩
  rw [target.function]
  exact RecursiveNamedPreparedCallEvidence.produces receipt callerPrepared target.actual signatures ledger assumptions

/-- The ordinary route bypasses the hook. The authenticated route keeps its
actual `.some` compiler branch and is available only in the evidence family. -/
structure PolicyForWith (callerEvidence : Option Dynamic.EvidenceEnvironment)
    (policy : SourceCoreFunctions.Policy) (compilation : SourceCoreFunctions.Context)
    (readFuel : Nat) (values : ValuesContext) (source : TypedSource)
    (context : SourceSemantics.Context) (scope : Scope) (reasonAt : ExpressionId → Word)
    (admitted : ExpressionId → Prop) : Prop where
  fragment : CompatibleExpressionBuiltins.PolicyFor policy compilation readFuel values source scope reasonAt
  route : ∀ id node, admitted id → source.lookupExpression? id = some node →
    (∀ child budget, (match policy.lowerSpecial? with
      | none => (Except.ok none : Except SourceCoreBasic.Error (Option SourceCoreBasic.LoweredExpr))
      | some lower => lower compilation child budget source scope id reasonAt) = .ok none) ∨
    ∃ evidence, callerEvidence = some evidence ∧
      Nonempty (AuthenticatedSite (headers := headers) policy compilation source context scope reasonAt id node evidence)
  read : ∀ id, admitted id → policy.readExpression source id =
    SourceCoreCompatibleDataExpressions.readExpression values.checked source id

theorem PolicyFor.to_with {policy : SourceCoreFunctions.Policy} {readFuel : Nat}
    {source : TypedSource} {context : SourceSemantics.Context} {scope : Scope}
    {reasonAt : ExpressionId → Word} {admitted : ExpressionId → Prop}
    (policyFor : PolicyFor policy compilation readFuel values source scope reasonAt admitted) :
    PolicyForWith (headers := headers) none policy compilation readFuel values source context scope reasonAt admitted :=
  ⟨policyFor.fragment, fun id _node allowed _found => .inl (policyFor.special id allowed), policyFor.read⟩

private theorem AuthenticatedSite.not_none {policy : SourceCoreFunctions.Policy}
    {source : TypedSource} {context : SourceSemantics.Context} {scope : Scope}
    {reasonAt : ExpressionId → Word} {id : ExpressionId} {node : ExpressionNode}
    {callerEvidence : Dynamic.EvidenceEnvironment}
    (site : AuthenticatedSite (headers := headers) policy compilation source context scope reasonAt id node callerEvidence)
    (found : source.lookupExpression? id = some node)
    (child : SourceCoreEvidence.Child) (budget : Nat) :
    SourceCoreEvidence.lowerWithProjector site.compilerProgram policy.projectType site.caller compilation child budget
      source scope id reasonAt policy.callables ≠ .ok none := by
  intro accepted
  unfold SourceCoreEvidence.lowerWithProjector at accepted
  simp only [found, site.form, bind, Except.bind, pure, Except.pure] at accepted
  rcases site.active with caller | requirements
  · have nonempty : site.caller.assumptions.isEmpty = false := by
      cases same : site.caller.assumptions with
      | nil => exact False.elim (caller same)
      | cons _ _ => rfl
    simp only [nonempty, Bool.not_false, Bool.not_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte] at accepted
    repeat first | split at accepted | cases accepted
  · have nonempty : node.requirements.isEmpty = false := by
      cases same : node.requirements with
      | nil => exact False.elim (requirements same)
      | cons _ _ => rfl
    simp only [nonempty, Bool.or_false, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at accepted
    repeat first | split at accepted | cases accepted

private theorem bind_accepted {α β ε : Type} {action : Except ε α} {next : α → Except ε β} {output : β}
    (accepted : action >>= next = .ok output) : ∃ value, action = .ok value ∧ next value = .ok output := by
  cases action with
  | error error => cases accepted
  | ok value => exact ⟨value, rfl, accepted⟩

private theorem ensureType_ok {site : SourceCoreElaboration.ErrorSite} {expected actual : Core.Ty}
    (checked : SourceCoreBasic.ensureType site expected actual = .ok ()) : expected = actual := by
  by_cases same : expected = actual
  · exact same
  · simp [SourceCoreBasic.ensureType, same] at checked


private def selectedUnary (operator : Syntax.UnaryOp) (operand : Ty) (lookup : Option TypeSystem.Ty) :
    SourceCorePrimitive.UnaryLowering :=
  SourceCorePrimitive.unaryLowering operator operand (SourceCorePrimitive.narrowBitNotMask? lookup operator)
private def selectedMode : SourceCorePrimitive.BinaryLowering → Mode
  | .integer => .integer
  | .signed => .signed
  | .checked type => .checked type
  | .word => .word

private theorem unary_selected {catalog : SourceCoreCompatibleCatalog.Catalog}
    {operator : Syntax.UnaryOp} {operand result : TypeSystem.Ty} {core : SourceCorePrimitive.UnaryLowering} {type : Ty}
    {lookup : Option TypeSystem.Ty}
    (profile : UnaryProfile operator operand result core) (projected : catalog.project operand = .ok type)
    (lookupEq : lookup = some operand) :
    selectedUnary operator type lookup = core := by
  subst lookupEq
  cases profile <;> cases projected
  all_goals first
    | rfl
    | (rename_i kind; cases kind <;> simp_all [selectedUnary, SourceCorePrimitive.unaryLowering,
        SourceCorePrimitive.narrowBitNotMask?, SourceCorePrimitive.unaryOperator, TypeSystem.Ty.fixed,
        Dynamic.fixedLowMask])
private theorem binary_selected {catalog : SourceCoreCompatibleCatalog.Catalog}
    {operator : Syntax.BinaryOp} {operand amount result : TypeSystem.Ty} {mode : Mode} {type : Ty}
    {lookup : Option TypeSystem.Ty}
    (profile : BinaryProfile operator operand amount result mode) (projected : catalog.project operand = .ok type)
    (lookupEq : lookup = some operand) :
    selectedMode (SourceCorePrimitive.binaryLowering type lookup operator) = mode := by
  subst lookupEq
  cases profile <;> cases projected
  all_goals first
    | rfl
    | (rename_i kind; cases kind <;> simp_all [selectedMode, SourceCorePrimitive.binaryLowering,
        SourceCorePrimitive.signedOrdering, SourceCorePrimitive.checkedArithmetic, TypeSystem.Ty.fixed]; done)
    | (rename_i kind _; cases kind <;> simp_all [selectedMode, SourceCorePrimitive.binaryLowering,
        SourceCorePrimitive.signedOrdering, SourceCorePrimitive.checkedArithmetic, TypeSystem.Ty.fixed]; done)
    | (rename_i strict; cases strict <;> rfl)

private inductive Compound : ExpressionForm → Prop where
  | unary (operator : Syntax.UnaryOp) (operand : ExpressionId) : Compound (.unary operator operand)
  | binary (operator : Syntax.BinaryOp) (left right : ExpressionId) : Compound (.binary left operator right)
  | group (inner : ExpressionId) : Compound (.group inner)
  | pair (left right : ExpressionId) : Compound (.tuple [left, right])
  | conditional (condition thenId elseId : ExpressionId) : Compound (.conditional condition thenId elseId)

private inductive Step (policy : SourceCoreFunctions.Policy) (body : SourceCoreFunctions.BodyLowerer)
    (fuel : Nat) (context : SourceCoreFunctions.Context) (values : ValuesContext)
    (source : TypedSource) (scope : Scope) (reasonAt : ExpressionId → Word)
    (id : ExpressionId) (node : ExpressionNode) : SourceCoreBasic.LoweredExpr → Prop where
  | unary {operator operand child}
      (form : node.form = .unary operator operand)
      (metadata : Metadata values.checked source id node (selectedUnary operator child.type ((source.lookupExpression? operand).map (·.type))).resultType)
      (generated : SourceCoreFunctions.lowerExpressionWithPolicy policy body fuel context source scope operand reasonAt = .ok child)
      (operandType : (selectedUnary operator child.type ((source.lookupExpression? operand).map (·.type))).operandType = child.type) :
      Step policy body fuel context values source scope reasonAt id node
        ⟨(selectedUnary operator child.type ((source.lookupExpression? operand).map (·.type))).resultType, (selectedUnary operator child.type ((source.lookupExpression? operand).map (·.type))).lower child.expression⟩
  | binary {operator left right first second}
      (form : node.form = .binary left operator right)
      (metadata : Metadata values.checked source id node ((selectedMode (SourceCorePrimitive.binaryLowering first.type ((source.lookupExpression? left).map (·.type)) operator)).resultType operator))
      (firstGenerated : SourceCoreFunctions.lowerExpressionWithPolicy policy body fuel context source scope left reasonAt = .ok first)
      (secondGenerated : SourceCoreFunctions.lowerExpressionWithPolicy policy body fuel context source scope right reasonAt = .ok second)
      (leftType : (selectedMode (SourceCorePrimitive.binaryLowering first.type ((source.lookupExpression? left).map (·.type)) operator)).operandType operator = first.type)
      (rightType : (selectedMode (SourceCorePrimitive.binaryLowering first.type ((source.lookupExpression? left).map (·.type)) operator)).operandType operator = second.type) :
      Step policy body fuel context values source scope reasonAt id node
        ⟨(selectedMode (SourceCorePrimitive.binaryLowering first.type ((source.lookupExpression? left).map (·.type)) operator)).resultType operator, (selectedMode (SourceCorePrimitive.binaryLowering first.type ((source.lookupExpression? left).map (·.type)) operator)).binary operator first.expression second.expression⟩
  | group {inner lowered}
      (form : node.form = .group inner) (metadata : Metadata values.checked source id node lowered.type)
      (generated : SourceCoreFunctions.lowerExpressionWithPolicy policy body fuel context source scope inner reasonAt = .ok lowered) :
      Step policy body fuel context values source scope reasonAt id node lowered
  | pair {left right first second}
      (form : node.form = .tuple [left, right])
      (metadata : Metadata values.checked source id node (.product first.type second.type))
      (firstGenerated : SourceCoreFunctions.lowerExpressionWithPolicy policy body fuel context source scope left reasonAt = .ok first)
      (secondGenerated : SourceCoreFunctions.lowerExpressionWithPolicy policy body fuel context source scope right reasonAt = .ok second) :
      Step policy body fuel context values source scope reasonAt id node
        ⟨.product first.type second.type, LocalSequence.pair first.type second.type first.expression second.expression⟩

  | conditional {condition thenId elseId conditionCode thenCode elseCode type}
      (form : node.form = .conditional condition thenId elseId)
      (metadata : Metadata values.checked source id node type)
      (conditionGenerated : SourceCoreFunctions.lowerExpressionWithPolicy policy body fuel context source scope condition reasonAt = .ok ⟨.bool, conditionCode⟩)
      (thenGenerated : SourceCoreFunctions.lowerExpressionWithPolicy policy body fuel context source scope thenId reasonAt = .ok ⟨type, thenCode⟩)
      (elseGenerated : SourceCoreFunctions.lowerExpressionWithPolicy policy body fuel context source scope elseId reasonAt = .ok ⟨type, elseCode⟩) :
      Step policy body fuel context values source scope reasonAt id node
        ⟨type, LocalControl.choose type conditionCode thenCode elseCode⟩

private theorem step_of_functions
    {policy : SourceCoreFunctions.Policy} {body : SourceCoreFunctions.BodyLowerer}
    {fuel : Nat} {context : SourceCoreFunctions.Context} {values : ValuesContext}
    {source : TypedSource} {scope : Scope} {id : ExpressionId} {node : ExpressionNode}
    {reasonAt : ExpressionId → Word} {lowered : SourceCoreBasic.LoweredExpr}
    (found : source.lookupExpression? id = some node) (compound : Compound node.form)
    (special : ∀ child budget, (match policy.lowerSpecial? with
      | none => (Except.ok none : Except SourceCoreBasic.Error (Option SourceCoreBasic.LoweredExpr))
      | some lower => lower context child budget source scope id reasonAt) = .ok none)
    (readPolicy : policy.readExpression source id = SourceCoreCompatibleDataExpressions.readExpression values.checked source id)
    (accepted : SourceCoreFunctions.lowerExpressionWithPolicy policy body (fuel + 1) context source scope id reasonAt = .ok lowered) :
    Step policy body fuel context values source scope reasonAt id node lowered := by
  rw [SourceCoreFunctions.lowerExpressionWithPolicy] at accepted
  by_cases owner : id.occurrence.owner = source.owner
  · simp only [owner, ne_eq, not_true_eq_false, ↓reduceIte, found,
      bind, Except.bind, pure, Except.pure] at accepted
    have bypass := special (fun budget childSource childScope childId childReasonAt =>
      SourceCoreFunctions.lowerExpressionWithPolicy policy body (min budget fuel) context childSource childScope childId childReasonAt) (fuel + 1)
    cases hook : policy.lowerSpecial? <;> simp only [hook] at accepted bypass
    all_goals try rw [bypass] at accepted
    all_goals
      generalize form : node.form = shape at compound
      cases compound <;> simp only [form, readPolicy, bind, Except.bind, pure, Except.pure] at accepted
    all_goals
      cases read : SourceCoreCompatibleDataExpressions.readExpression values.checked source id with
      | error error => simp [read] at accepted
      | ok pair =>
        obtain ⟨other, type⟩ := pair
        have metadata := CompatibleExpressionReads.metadata_of_read read
        have same := Option.some.inj (metadata.found.symm.trans found)
        subst other
        simp only [read, form] at accepted
        first
        | obtain ⟨child, generated, afterChild⟩ := bind_accepted accepted
          obtain ⟨output, operandChecked, afterOperand⟩ := bind_accepted afterChild
          cases output
          obtain ⟨output, resultChecked, outputEq⟩ := bind_accepted afterOperand
          cases output
          have operandType := ensureType_ok operandChecked
          have resultType := ensureType_ok resultChecked
          subst type
          simp only [pure, Except.pure, Except.ok.injEq] at outputEq
          subst lowered
          exact .unary form metadata generated operandType
        | obtain ⟨first, generated, afterFirst⟩ := bind_accepted accepted
          obtain ⟨second, secondGenerated, afterSecond⟩ := bind_accepted afterFirst
          split at afterSecond <;>
            obtain ⟨output, firstChecked, afterChecked⟩ := bind_accepted afterSecond <;> cases output <;>
            obtain ⟨output, secondChecked, afterSecondChecked⟩ := bind_accepted afterChecked <;> cases output <;>
            obtain ⟨output, resultChecked, outputEq⟩ := bind_accepted afterSecondChecked <;> cases output
          all_goals
            rename_i branch
            have firstType := ensureType_ok firstChecked
            have secondType := ensureType_ok secondChecked
            have resultType := ensureType_ok resultChecked
            subst type
            simp only [pure, Except.pure, Except.ok.injEq] at outputEq
            subst lowered
            simpa only [selectedMode, branch, ↓reduceIte, Mode.binary, Mode.resultType] using (Step.binary form (by simpa only [selectedMode, branch, ↓reduceIte, Mode.resultType] using metadata)
              generated secondGenerated (by simpa only [selectedMode, branch, ↓reduceIte, Mode.operandType] using firstType)
              (by simpa only [selectedMode, branch, ↓reduceIte, Mode.operandType] using secondType))
        | obtain ⟨child, generated, afterChild⟩ := bind_accepted accepted
          obtain ⟨output, checked, outputEq⟩ := bind_accepted afterChild
          cases output
          have same := ensureType_ok checked
          subst type
          simp only [pure, Except.pure, Except.ok.injEq] at outputEq
          subst lowered
          exact .group form metadata generated
        | obtain ⟨first, generated, afterFirst⟩ := bind_accepted accepted
          obtain ⟨second, secondGenerated, afterSecond⟩ := bind_accepted afterFirst
          obtain ⟨output, checked, outputEq⟩ := bind_accepted afterSecond
          cases output
          have same := ensureType_ok checked
          subst type
          simp only [pure, Except.pure, Except.ok.injEq] at outputEq
          subst lowered
          exact .pair form metadata generated secondGenerated
        | obtain ⟨condition, conditionGenerated, afterCondition⟩ := bind_accepted accepted
          obtain ⟨output, conditionChecked, afterChecked⟩ := bind_accepted afterCondition
          cases output
          obtain ⟨thenCode, thenGenerated, afterThen⟩ := bind_accepted afterChecked
          obtain ⟨elseCode, elseGenerated, afterElse⟩ := bind_accepted afterThen
          obtain ⟨output, thenChecked, afterThenChecked⟩ := bind_accepted afterElse
          cases output
          obtain ⟨output, elseChecked, outputEq⟩ := bind_accepted afterThenChecked
          cases output
          have conditionType := ensureType_ok conditionChecked
          have thenType := ensureType_ok thenChecked
          have elseType := ensureType_ok elseChecked
          rcases condition with ⟨conditionType', conditionExpr⟩
          rcases thenCode with ⟨thenType', thenExpr⟩
          rcases elseCode with ⟨elseType', elseExpr⟩
          dsimp only at conditionType thenType elseType
          subst conditionType' thenType' elseType'
          simp only [pure, Except.pure, Except.ok.injEq] at outputEq
          subst lowered
          exact .conditional form metadata conditionGenerated thenGenerated elseGenerated
  · simp [owner, bind, Except.bind] at accepted


theorem tree_projected_for
    (calls : GenericExpressionMeaning.Certificate → GenericExpressionMeaning.Certificate)
    {source : TypedSource}
    (projected : ∀ {children scope id lowered node}, calls children scope id lowered →
      source.lookupExpression? id = some node → values.checked.catalog.project node.type = .ok lowered.type) {readFuel : Nat} {context : SourceSemantics.Context}
    {solved : List SolvedRequirement} {reasonAt : ExpressionId → Word} {scope : Scope}
    {id : ExpressionId} {lowered : SourceCoreBasic.LoweredExpr}
    (tree : CompatibleExpressionCalls.Tree calls readFuel values source context solved reasonAt scope id lowered)
    {node : ExpressionNode} (found : source.lookupExpression? id = some node) :
    values.checked.catalog.project node.type = .ok lowered.type := by
  cases tree with
  | fragment child => exact child.projected found
  | node head _ =>
    cases head with
    | primitive primitive =>
      cases primitive with
      | group metadata _ _ _ _ | pair metadata _ _ _ _ _ _ | unary metadata _ _ _ _ _ _
        | binary metadata _ _ _ _ _ _ _ _ _ | conditional metadata _ _ _ _ _ _ _ _ _ _ =>
        have same := Option.some.inj (metadata.found.symm.trans found)
        exact same ▸ metadata.projected
    | constructor receipt _ _ _ =>
      have same := Option.some.inj (receipt.metadata.found.symm.trans found)
      exact same ▸ receipt.metadata.projected
    | member metadata _ _ _ _ =>
      have same := Option.some.inj (metadata.found.symm.trans found)
      exact same ▸ metadata.projected
    | index header _ _ _ _ _ =>
      have same := Option.some.inj (header.metadata.found.symm.trans found)
      exact same ▸ header.metadata.projected
    | builtin builtin =>
      cases builtin with
      | contracted metadata _ _ _ _ =>
        have same := Option.some.inj (metadata.found.symm.trans found)
        exact same ▸ metadata.projected
    | tuple receipt _ =>
      have same := Option.some.inj (receipt.metadata.found.symm.trans found)
      exact same ▸ receipt.metadata.projected
    | call call => exact projected call found

theorem tree_projected_with {callerEvidence : Option Dynamic.EvidenceEnvironment} {readFuel : Nat} {source : TypedSource} {context : SourceSemantics.Context}
    {solved : List SolvedRequirement} {reasonAt : ExpressionId → Word} {scope : Scope}
    {id : ExpressionId} {lowered : SourceCoreBasic.LoweredExpr}
    (tree : CompatibleExpressionCalls.Tree (RecursiveNamedCallEvidenceHeads.Calls callerEvidence headers compilation source context) readFuel values source context solved reasonAt scope id lowered)
    {node : ExpressionNode} (found : source.lookupExpression? id = some node) :
    values.checked.catalog.project node.type = .ok lowered.type := by
  apply tree_projected_for (RecursiveNamedCallEvidenceHeads.Calls callerEvidence headers compilation source context) (tree := tree) (found := found)
  intro children scope id lowered node head found
  cases callerEvidence with
  | none => exact RecursiveNamedCallEvidenceHeads.projected (evidence := []) (.ordinary head) found
  | some evidence => exact RecursiveNamedCallEvidenceHeads.projected head found

theorem tree_projected {readFuel : Nat} {source : TypedSource} {context : SourceSemantics.Context}
    {solved : List SolvedRequirement} {reasonAt : ExpressionId → Word} {scope : Scope}
    {id : ExpressionId} {lowered : SourceCoreBasic.LoweredExpr}
    (tree : Expressions headers compilation readFuel source context solved reasonAt scope id lowered)
    {node : ExpressionNode} (found : source.lookupExpression? id = some node) :
    values.checked.catalog.project node.type = .ok lowered.type :=
  tree_projected_with (callerEvidence := none) tree found

private theorem compiled_child_certificates
    {policy : SourceCoreFunctions.Policy} {body : SourceCoreFunctions.BodyLowerer} {fuel : Nat}
    {source : TypedSource} {scope : Scope} {reasonAt : ExpressionId → Word} {context : SourceSemantics.Context}
    {ids : List ExpressionId} {types : List TypeSystem.Ty} {codes : List SourceCoreBasic.LoweredExpr}
    {certificate : ExpressionId → SourceCoreBasic.LoweredExpr → Prop}
    (projectChild : ∀ {id code}, certificate id code → ∀ {node}, source.lookupExpression? id = some node →
      values.checked.catalog.project node.type = .ok code.type)
    (unique : NodeOccurrencesUnique source) (typed : ExpressionsHaveTypes source context ids types)
    (generated : ids.mapM (fun id => SourceCoreFunctions.lowerExpressionWithPolicy policy body fuel compilation source scope id reasonAt) = .ok codes)
    (extract : ∀ id, id ∈ ids → ∀ node code, source.lookupExpression? id = some node →
      ExpressionHasType source context id node.type →
      SourceCoreFunctions.lowerExpressionWithPolicy policy body fuel compilation source scope id reasonAt = .ok code →
      certificate id code) :
    ids.length = types.length ∧ CompatibleExpressionConstructors.Nodes source ids types codes ∧
      types.mapM values.checked.catalog.project = .ok (codes.map (·.type)) ∧
      ∀ id code, (id, code) ∈ ids.zip codes →
        certificate id code := by
  induction ids generalizing types codes with
  | nil =>
    cases typed
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at generated
    subst codes
    exact ⟨rfl, .nil, rfl, by simp⟩
  | cons id ids ih =>
    cases typed with
    | @cons _ _ _ type types head tail =>
      rw [List.mapM_cons] at generated
      obtain ⟨code, first, generated⟩ := bind_accepted generated
      obtain ⟨restCodes, rest, generated⟩ := bind_accepted generated
      cases generated
      obtain ⟨node, contains, sourceType⟩ := head.stored_type
      have found := lookupExpression?_complete unique contains
      have child := extract id (by simp) node code found (sourceType ▸ head) first
      obtain ⟨count, nodes, projected, children⟩ := ih tail rest (fun id member => extract id (by simp [member]))
      refine ⟨congrArg Nat.succ count, .cons ⟨node, found, sourceType⟩ nodes, ?_, ?_⟩
      · simp [List.mapM_cons, ← sourceType, projectChild child found, projected, Functor.map, Except.map, bind, Except.bind]
      · intro other otherCode member
        rcases List.mem_cons.mp member with same | remaining
        · cases same; exact child
        · exact children other otherCode remaining

private theorem compiled_children
    {policy : SourceCoreFunctions.Policy} {body : SourceCoreFunctions.BodyLowerer} {fuel readFuel : Nat}
    {source : TypedSource} {scope : Scope} {reasonAt : ExpressionId → Word} {context : SourceSemantics.Context}
    {ids : List ExpressionId} {types : List TypeSystem.Ty} {codes : List SourceCoreBasic.LoweredExpr}
    (unique : NodeOccurrencesUnique source) (typed : ExpressionsHaveTypes source context ids types)
    (generated : ids.mapM (fun id => SourceCoreFunctions.lowerExpressionWithPolicy policy body fuel compilation source scope id reasonAt) = .ok codes)
    (extract : ∀ id, id ∈ ids → ∀ node code, source.lookupExpression? id = some node →
      ExpressionHasType source context id node.type →
      SourceCoreFunctions.lowerExpressionWithPolicy policy body fuel compilation source scope id reasonAt = .ok code →
      Expressions headers compilation readFuel source context compilation.solvedRequirements reasonAt scope id code) :
    ids.length = types.length ∧ CompatibleExpressionConstructors.Nodes source ids types codes ∧
      types.mapM values.checked.catalog.project = .ok (codes.map (·.type)) ∧
      ∀ id code, (id, code) ∈ ids.zip codes →
        Expressions headers compilation readFuel source context compilation.solvedRequirements reasonAt scope id code := by
  exact compiled_child_certificates (fun {_ _} child {_} found => tree_projected child found) unique typed generated extract


private theorem named_source_types_with {source : TypedSource} {context : SourceSemantics.Context}
    {id callee : ExpressionId} {arguments : List ExpressionId} {node : ExpressionNode}
    {header : Header prepared values ambient.definitions program}
    (sourceTypes : RecursiveNamedCallEvidenceHeads.SourceTypes headers context) (member : header ∈ headers)
    (unique : NodeOccurrencesUnique source) (found : source.lookupExpression? id = some node)
    (form : node.form = .call callee arguments (.declaration header.instantiation)) (coercions : node.coercions = [])
    (validInstantiation : SourceSemantics.DeclarationInstantiation.Admissible context header.instantiation →
      SourceSemantics.DeclarationInstantiation.Valid context header.instantiation)
    (typed : ExpressionHasType source context id node.type) :
    ExpressionsHaveTypes source context arguments (header.bindings.map (fun binding => binding.1.scheme.body)) ∧
      node.type = header.function.resultType ∧
      ∃ calleeNode name, source.lookupExpression? callee = some calleeNode ∧
        calleeNode.form = .reference name (.declaration header.instantiation) ∧
        calleeNode.requirements = [] ∧ calleeNode.coercions = [] ∧
        SourceSemantics.DeclarationInstantiation.Valid context header.instantiation := by
  generalize typeEq : node.type = type at typed
  cases typed with
  | @intro _ _ actualNode rawType plan contains raw _ _ _ valid =>
    have same := Option.some.inj ((lookupExpression?_complete unique contains).symm.trans found)
    subst actualNode
    have path := valid.outputPath
    rw [coercions] at path
    cases path
    rw [form] at raw
    generalize resultEq : node.type = result at raw
    cases raw with
    | directCall calleeValid application argumentsTyped =>
      cases application with
      | intro signatureMember instantiationValid declarationEq parameterEq resultEq _ _ =>
        have parameters := parameterEq.symm.trans (sourceTypes.parameters header member _ signatureMember declarationEq)
        have result := resultEq.symm.trans (sourceTypes.result header member _ signatureMember declarationEq)
        rw [parameters] at argumentsTyped
        refine ⟨argumentsTyped, result, ?_⟩
        cases calleeValid with
        | @intro calleeNode name _ contains form valid _ requirements coercions =>
          exact ⟨calleeNode, name, lookupExpression?_complete unique contains, form, requirements, coercions,
            validInstantiation valid⟩

private theorem named_source_types {source : TypedSource} {context : SourceSemantics.Context}
    {id callee : ExpressionId} {arguments : List ExpressionId} {node : ExpressionNode}
    {header : Header prepared values ambient.definitions program}
    (sourceTypes : SourceTypes headers context) (member : header ∈ headers)
    (unique : NodeOccurrencesUnique source) (found : source.lookupExpression? id = some node)
    (form : node.form = .call callee arguments (.declaration header.instantiation)) (coercions : node.coercions = [])
    (validInstantiation : SourceSemantics.DeclarationInstantiation.Admissible context header.instantiation →
      SourceSemantics.DeclarationInstantiation.Valid context header.instantiation)
    (typed : ExpressionHasType source context id node.type) :
    ExpressionsHaveTypes source context arguments (header.bindings.map (fun binding => binding.1.scheme.body)) ∧
      node.type = header.function.resultType ∧
      ∃ calleeNode name, source.lookupExpression? callee = some calleeNode ∧
        calleeNode.form = .reference name (.declaration header.instantiation) ∧
        calleeNode.requirements = [] ∧ calleeNode.coercions = [] ∧
        SourceSemantics.DeclarationInstantiation.Valid context header.instantiation :=
  named_source_types_with sourceTypes.to_evidence member unique found form coercions validInstantiation typed

private theorem cons_certificates {certificate : GenericExpressionMeaning.Certificate}
    {scope : Scope} {id : ExpressionId} {code : SourceCoreBasic.LoweredExpr}
    {entries : List (ExpressionId × SourceCoreBasic.LoweredExpr)}
    (head : certificate scope id code)
    (tail : ∀ child lowered, (child, lowered) ∈ entries → certificate scope child lowered) :
    ∀ child lowered, (child, lowered) ∈ (id, code) :: entries → certificate scope child lowered := by
  intro child lowered member
  rcases List.mem_cons.mp member with same | rest
  · cases same; exact head
  · exact tail child lowered rest

private theorem child_certificates
    {policy : SourceCoreFunctions.Policy} {body : SourceCoreFunctions.BodyLowerer} {fuel : Nat}
    {source : TypedSource} {scope : Scope} {reasonAt : ExpressionId → Word} {context : SourceSemantics.Context}
    {ids : List ExpressionId} {types : List TypeSystem.Ty} {codes : List SourceCoreBasic.LoweredExpr}
    {certificate : ExpressionId → SourceCoreBasic.LoweredExpr → Prop}
    (unique : NodeOccurrencesUnique source) (typed : ExpressionsHaveTypes source context ids types)
    (generated : ListRel (Argument values (fun budget source scope id reasonAt =>
      SourceCoreFunctions.lowerExpressionWithPolicy policy body budget compilation source scope id reasonAt)
      fuel source scope reasonAt) (ids.zip types) codes)
    (extract : ∀ id, id ∈ ids → ∀ node code,
      source.lookupExpression? id = some node → ExpressionHasType source context id node.type →
      SourceCoreFunctions.lowerExpressionWithPolicy policy body fuel compilation source scope id reasonAt = .ok code →
      certificate id code) :
    CompatibleExpressionConstructors.Nodes source ids types codes ∧ ∀ id code, (id, code) ∈ ids.zip codes →
      certificate id code := by
  induction ids generalizing types codes with
  | nil => cases typed; cases generated; exact ⟨.nil, by simp⟩
  | cons id ids ih =>
    cases typed with
    | @cons _ _ _ type types head tail =>
      cases generated with
      | @cons _ _ code codes first rest =>
        obtain ⟨node, contains, sourceType⟩ := head.stored_type
        have found := lookupExpression?_complete unique contains
        have child := extract id (by simp) node code found (sourceType ▸ head) first.generated
        obtain ⟨nodes, children⟩ := ih tail rest (fun id member => extract id (by simp [member]))
        refine ⟨.cons ⟨node, found, sourceType⟩ nodes, ?_⟩
        intro other otherCode member
        rcases List.mem_cons.mp member with same | remaining
        · cases same; exact child
        · exact children other otherCode remaining

private theorem child_trees
    {policy : SourceCoreFunctions.Policy} {body : SourceCoreFunctions.BodyLowerer} {fuel readFuel : Nat}
    {source : TypedSource} {scope : Scope} {reasonAt : ExpressionId → Word} {context : SourceSemantics.Context}
    {ids : List ExpressionId} {types : List TypeSystem.Ty} {codes : List SourceCoreBasic.LoweredExpr}
    (unique : NodeOccurrencesUnique source) (typed : ExpressionsHaveTypes source context ids types)
    (generated : ListRel (Argument values (fun budget source scope id reasonAt =>
      SourceCoreFunctions.lowerExpressionWithPolicy policy body budget compilation source scope id reasonAt)
      fuel source scope reasonAt) (ids.zip types) codes)
    (extract : ∀ id, id ∈ ids → ∀ node code,
      source.lookupExpression? id = some node → ExpressionHasType source context id node.type →
      SourceCoreFunctions.lowerExpressionWithPolicy policy body fuel compilation source scope id reasonAt = .ok code →
      Expressions headers compilation readFuel source context compilation.solvedRequirements reasonAt scope id code) :
    CompatibleExpressionConstructors.Nodes source ids types codes ∧ ∀ id code, (id, code) ∈ ids.zip codes →
      Expressions headers compilation readFuel source context compilation.solvedRequirements reasonAt scope id code := by
  exact child_certificates unique typed generated extract


private theorem builtin_source_types {source : TypedSource} {context : SourceSemantics.Context}
    {id callee : ExpressionId} {arguments : List ExpressionId} {function : BuiltinFunctionId} {node : ExpressionNode}
    (unique : NodeOccurrencesUnique source) (found : source.lookupExpression? id = some node)
    (form : node.form = .call callee arguments (.builtinFunction function)) (coercions : node.coercions = [])
    (typed : ExpressionHasType source context id node.type) :
    ExpressionsHaveTypes source context arguments function.parameterTypes ∧ node.type = function.returnType := by
  generalize typeEq : node.type = type at typed
  cases typed with
  | @intro _ _ actualNode rawType plan contains raw _ _ _ valid =>
    have same := Option.some.inj ((lookupExpression?_complete unique contains).symm.trans found)
    subst actualNode
    have path := valid.outputPath
    rw [coercions] at path
    cases path
    rw [form] at raw
    generalize resultEq : node.type = result at raw
    cases raw with
    | builtinCall _ argumentsTyped => exact ⟨argumentsTyped, rfl⟩

/-- Declaration validity is consumed only at an actually selected call site.
The full reached header and source instantiation are kept, together with the
original source admissibility and its independently well-formed binders. -/
def SelectedDeclarationLaw (headers : Inventory prepared values ambient.definitions program)
    (compilation : SourceCoreFunctions.Context) (source : TypedSource)
    (context : SourceSemantics.Context) (admitted : ExpressionId → Prop) : Prop :=
  ∀ id node callee arguments instantiation (header : Header prepared values ambient.definitions program)
    (policy : SourceCoreFunctions.Policy) index signature,
    admitted id → source.lookupExpression? id = some node →
    node.form = .call callee arguments (.declaration instantiation) →
    SourceCoreFunctions.selectedSignature policy compilation source node instantiation false = .ok (index, signature) →
    header ∈ headers → instantiation = header.instantiation →
    header.slot = index → header.named.signature = signature →
    TypeParameterBindersWellFormed context →
    SourceSemantics.DeclarationInstantiation.Admissible context instantiation →
    SourceSemantics.DeclarationInstantiation.Valid context instantiation

/-- Empty evidence is required only at an actual ordinary selected site.
Other headers in the same inventory may carry complete nonempty dictionaries. -/
def SelectedEmptyEvidence (headers : Inventory prepared values ambient.definitions program)
    (compilation : SourceCoreFunctions.Context) (source : TypedSource)
    (admitted : ExpressionId → Prop) : Prop :=
  ∀ id node callee arguments instantiation (header : Header prepared values ambient.definitions program)
    (policy : SourceCoreFunctions.Policy) index signature,
    admitted id → source.lookupExpression? id = some node →
    node.form = .call callee arguments (.declaration instantiation) →
    SourceCoreFunctions.selectedSignature policy compilation source node instantiation false = .ok (index, signature) →
    header ∈ headers → instantiation = header.instantiation →
    header.slot = index → header.named.signature = signature → header.function.evidence = []

/-- A former law for all admitted calls can be restricted to the selected site.
The reverse implication is neither required nor asserted. -/
theorem SelectedDeclarationLaw.of_declaration
    {source : TypedSource} {context : SourceSemantics.Context} {admitted : ExpressionId → Prop}
    (law : CompatibleExpressionInstantiationLaws.DeclarationLaw source context admitted) :
    SelectedDeclarationLaw headers compilation source context admitted := by
  intro id node callee arguments instantiation _header _policy _index _signature
    allowed found form _selected _member _same _slot _signatureEq _binders admissible
  exact law id node callee arguments instantiation allowed found form admissible

private theorem ordinary_call {callerEvidence : Option Dynamic.EvidenceEnvironment}
    {source : TypedSource} {context : SourceSemantics.Context}
    {children : GenericExpressionMeaning.Certificate} {scope : Scope}
    {id : ExpressionId} {lowered : SourceCoreBasic.LoweredExpr}
    (head : RecursiveNamedCatalog.Head headers compilation source context children scope id lowered) :
    RecursiveNamedCallEvidenceHeads.Calls callerEvidence headers compilation source context children scope id lowered := by
  cases callerEvidence with
  | none => exact head
  | some evidence => exact .ordinary head

/-- Keep the existing arithmetic declaration's two historical internal binder
names. The general arity proof below consumes this same declaration. -/
local syntax "retain_legacy_arity" : command
macro_rules
  | `(retain_legacy_arity) => do
    let declaration := Lean.mkIdent `tree_of_functions_at_runtime_with_calls._proof_1_33
    let checked := Lean.mkIdent `checked
    let base := Lean.mkIdent `base
    let prepared := Lean.mkIdent `prepared
    let values := Lean.mkIdent `values
    let ambient := Lean.mkIdent `ambient
    let program := Lean.mkIdent `program
    let arguments := Lean.mkIdent `arguments
    let index := Lean.mkIdent `index
    let specialized := Lean.mkIdent `specialized
    let header := Lean.mkIdent `header
    let count := Lean.mkIdent `count
    let left := Lean.mkIdent (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `left.«_@».Solcore.SourceSemantics.CoreLowering.RecursiveNamedExpressionCompilerCertificates 1386745371) "_hygCtx") "_hyg") 3410)
    let different := Lean.mkIdent (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `a.«_@»._internal 0) "Solcore") "SourceSemantics") "CoreLowering") "RecursiveNamedExpressionCompilerCertificates") 1386745371) "_hygCtx") "_hyg") 3710)
    `(theorem $declaration
        {$checked : Checked} {$base : Base $checked}
        {$prepared : SourceCoreCallableIndexedAncestry.Prepared $base}
        {$values : ValuesContext}
        {$ambient : AmbientDefinitions ($values).checked.catalog.definitions}
        {$program : Program}
        ($arguments : List ExpressionId) ($index : Nat)
        ($specialized : SourceSpecialization.SpecializedFunction)
        ($left : ($arguments).length = ($specialized).function.typedBody.inputs.length)
        ($header : Header $prepared $values ($ambient).definitions $program)
        ($count : ($arguments).length = ($header).bindings.length)
        ($different : ¬ @List.length (TypedBinder × Ty) ($header).bindings = ($arguments).length) : False := by
      omega)
retain_legacy_arity

/-- The existing Tree is extracted by the actual compiler's fuel induction.
Each child keeps its original compiler result and source type. -/
theorem tree_of_functions_at_runtime_with_children
    {source : TypedSource} {context : SourceSemantics.Context}
    (callerEvidence : Option Dynamic.EvidenceEnvironment)
    (calls : GenericExpressionMeaning.Certificate → GenericExpressionMeaning.Certificate)
    (includeCall : ∀ {children scope id lowered},
      RecursiveNamedCallEvidenceHeads.Calls callerEvidence headers compilation source context children scope id lowered →
      calls children scope id lowered)
    (projectedCall : ∀ {children scope id lowered node}, calls children scope id lowered →
      source.lookupExpression? id = some node → values.checked.catalog.project node.type = .ok lowered.type)
    (extra : ExpressionForm → Prop) (extraChildren : ExpressionForm → List ExpressionId)
    {policy : SourceCoreFunctions.Policy} {body : SourceCoreFunctions.BodyLowerer}
    {readFuel : Nat} {scope : Scope} {reasonAt : ExpressionId → Word}
    {admitted : ExpressionId → Prop}
    (admission : AdmissionWith extra extraChildren source admitted) (coverage : ReachedCoverage headers compilation source admitted)
    (sourceTypes : RecursiveNamedCallEvidenceHeads.SourceTypes headers context)
    (emptyEvidence : SelectedEmptyEvidence headers compilation source admitted)
    (order : ∀ id callee arguments instantiation node, admitted id → source.lookupExpression? id = some node →
      node.form = .call callee arguments (.declaration instantiation) → Ordered compilation.plan instantiation)
    (unique : NodeOccurrencesUnique source)
    (declarations : CompatibleExpressionReads.ScopeDeclarations source scope context)
    (signatures : context.signatures = values.checked.signatures)
    (constructorValid : CompatibleExpressionInstantiationLaws.ConstructorLaw source context admitted)
    (fragmentValid : CompatibleExpressionInstantiationLaws.ConstructorLaw source context (CompatibleExpressionBuiltins.Syntax source))
    (selectedValid : SelectedDeclarationLaw headers compilation source context admitted)
    (policyFor : PolicyForWith (headers := headers) callerEvidence policy compilation readFuel values source context scope reasonAt admitted)
    (native : SourceCoreGeneralFunctions.CallableContext) (active : TypeSystem.Substitution)
    (profile : policy.callables = SourceCoreGeneralFunctions.callablePolicy (some native) active)
    (fragmentCoercions : ∀ id node, CompatibleExpressionBuiltins.Syntax source id → source.lookupExpression? id = some node → node.coercions = [])
    (coercions : ∀ id node, admitted id → source.lookupExpression? id = some node → node.coercions = [])
    (extraReceipt : ∀ childFuel id node lowered, admitted id → source.lookupExpression? id = some node →
      extra node.form → ExpressionHasType source context id node.type →
      SourceCoreFunctions.lowerExpressionWithPolicy policy body (childFuel + 1) compilation source scope id reasonAt = .ok lowered →
      ∃ entries : List (ExpressionId × SourceCoreBasic.LoweredExpr),
        calls (CompatibleExpressionCalls.Entries scope entries) scope id lowered ∧
        entries.map Prod.fst = extraChildren node.form ∧
        ∀ child code, (child, code) ∈ entries → ∃ childNode,
          source.lookupExpression? child = some childNode ∧
          ExpressionHasType source context child childNode.type ∧
          SourceCoreFunctions.lowerExpressionWithPolicy policy body childFuel compilation source scope child reasonAt = .ok code)
    {fuel : Nat} {id : ExpressionId} {node : ExpressionNode} {lowered : SourceCoreBasic.LoweredExpr}
    (allowed : admitted id) (found : source.lookupExpression? id = some node)
    (typed : ExpressionHasType source context id node.type)
    (accepted : SourceCoreFunctions.lowerExpressionWithPolicy policy body fuel compilation source scope id reasonAt = .ok lowered) :
    RuntimeExpressionsFor calls readFuel values source context compilation.solvedRequirements reasonAt scope id lowered := by
  induction fuel generalizing id node lowered with
  | zero => simp [SourceCoreFunctions.lowerExpressionWithPolicy] at accepted
  | succ fuel ih =>
    rcases admission.base.shape id node allowed found with fragment | composition
    · obtain ⟨tree, sites⟩ := CompatibleExpressionBuiltinRuntime.of_functions unique declarations signatures fragmentValid
        policyFor.fragment native active profile fragmentCoercions fragment found typed accepted
      exact ⟨.fragment tree, .fragment tree sites⟩
    rcases composition with composition | additional
    case inr =>
      obtain ⟨entries, head, positions, generated⟩ := extraReceipt fuel id node lowered allowed found additional typed accepted
      apply runtime_node_for (.call head)
      intro child code member
      obtain ⟨childNode, childFound, childTyped, childAccepted⟩ := generated child code member
      have position : child ∈ extraChildren node.form := by
        rw [← positions]
        exact List.mem_map.mpr ⟨(child, code), member, rfl⟩
      exact ih (admission.extra_children id node allowed found additional child position) childFound childTyped childAccepted
    have owner : id.occurrence.owner = source.owner := by
      by_cases same : id.occurrence.owner = source.owner
      · exact same
      · rw [SourceCoreFunctions.lowerExpressionWithPolicy] at accepted
        simp [same, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at accepted
    have children := admission.base.children id node allowed found
    rcases policyFor.route id node allowed found with special | ⟨evidence, mode, ⟨site⟩⟩
    case inr =>
      subst callerEvidence
      let callback : SourceCoreEvidence.Child := fun budget childSource childScope childId childReasonAt =>
        SourceCoreFunctions.lowerExpressionWithPolicy policy body (min budget fuel) compilation childSource childScope childId childReasonAt
      have hook := site.hook callback (fuel + 1)
      obtain ⟨special, specialEq⟩ : ∃ special, policy.lowerSpecial? = some special := by
        cases actual : policy.lowerSpecial? with
        | none =>
          have impossible := site.not_none found callback (fuel + 1)
          exact False.elim (impossible (by simpa only [actual] using hook.symm))
        | some special => exact ⟨special, rfl⟩
      have hook := (show special compilation callback (fuel + 1) source scope id reasonAt = _ from by
        simpa only [specialEq] using hook)
      have selected : SourceCoreEvidence.lowerWithProjector site.compilerProgram policy.projectType site.caller compilation callback (fuel + 1)
          source scope id reasonAt policy.callables = .ok (some lowered) := by
        rw [SourceCoreFunctions.lowerExpressionWithPolicy] at accepted
        simp only [owner, ne_eq, not_true_eq_false, ↓reduceIte, found, specialEq, bind, Except.bind, pure, Except.pure] at accepted
        rw [hook] at accepted
        cases actualResult : SourceCoreEvidence.lowerWithProjector site.compilerProgram policy.projectType site.caller compilation callback (fuel + 1)
            source scope id reasonAt policy.callables with
        | error error => simp only [actualResult] at accepted; cases accepted
        | ok result =>
          cases result with
          | none => exact False.elim (site.not_none found callback (fuel + 1) actualResult)
          | some output =>
            simp only [actualResult, Except.ok.injEq] at accepted
            cases accepted
            rfl
      obtain ⟨receipt⟩ := CallableCoercionExpressionCertificates.direct_of_accepted found site.form selected
      obtain ⟨header, ⟨reached⟩, valid, produced⟩ := site.selected callback (fuel + 1) lowered receipt typed
      have form := site.form
      rw [reached.metadata receipt] at form
      obtain ⟨argumentsTyped, sourceType, calleeNode, name, calleeFound, calleeForm, calleeRequirements, calleeCoercions, _⟩ :=
        named_source_types_with sourceTypes reached.member unique found form (coercions id node allowed found) (fun _ => valid) typed
      have argumentsAccepted : site.arguments.mapM (fun child => SourceCoreFunctions.lowerExpressionWithPolicy policy body fuel compilation source scope child reasonAt)
          = .ok receipt.loweredArguments := by
        simpa only [callback, Nat.min_eq_right (Nat.le_succ fuel)] using receipt.argumentsAccepted
      obtain ⟨count, nodes, projected, childTrees⟩ := compiled_child_certificates
        (fun {_ _} child {_} found => tree_projected_for calls projectedCall child.choose found) unique argumentsTyped argumentsAccepted
        (fun child member node code childFound childTyped generated =>
          ih (children child (by simpa [evaluationChildren, site.form] using member)) childFound childTyped generated)
      have nativeTypes := Except.ok.inj (projected.symm.trans (sourceTypes.projections header reached.member))
      have sequence := sequence_of_nodes
        (certificate := CompatibleExpressionCalls.Entries scope (site.arguments.zip receipt.loweredArguments)) count nodes
        (fun child code member => ⟨rfl, member⟩)
      let certified : RecursiveNamedCallEvidenceHeads.RawCall receipt context evidence
          (CompatibleExpressionCalls.Entries scope (site.arguments.zip receipt.loweredArguments)) (headers := headers) header :=
        ⟨reached, sourceType, calleeNode, name, calleeFound, calleeForm, calleeRequirements, calleeCoercions, valid,
          produced, sequence, nativeTypes⟩
      have empty := coercions id node allowed found
      have outputType := congrArg (fun code : SourceCoreBasic.LoweredExpr => code.type) (certified.emitted receipt empty)
      have projection := CompatibleExpressionReads.projectType_of_accepted
        (by simpa only [site.project] using receipt.suffix.outputProjection)
      have metadata : RecursiveNamedCallEvidenceHeads.RawMetadata values.checked source id node header.output :=
        ⟨found, owner, empty, by simpa only [outputType] using projection⟩
      exact runtime_node_for (entries := site.arguments.zip receipt.loweredArguments)
        (.call (includeCall (.direct receipt certified metadata))) childTrees
    case inl =>
      have readPolicy := policyFor.read id allowed
      cases form : node.form with
      | group inner =>
        have step := step_of_functions found (by rw [form]; constructor) special readPolicy accepted
        cases step with
        | @group actualInner actualLowered otherForm metadata generated =>
          have same := ExpressionForm.group.inj (form.symm.trans otherForm)
          subst inner
          obtain ⟨innerNode, innerFound, sourceType, childTyped⟩ :=
            CompatibleExpressionProducts.group_source_types unique found form metadata.coercions typed
          have childTree := ih (children actualInner (by simp [evaluationChildren, form])) innerFound childTyped generated
          exact runtime_node_for (entries := [(actualInner, lowered)]) (.primitive (.group metadata form innerFound sourceType ⟨rfl, by simp⟩))
            (cons_certificates childTree (by simp))
        | unary otherForm _ _ _ | binary otherForm _ _ _ _ _ | pair otherForm _ _ _ | conditional otherForm _ _ _ _ => simp [form] at otherForm
      | unary operator operand =>
        have step := step_of_functions found (by rw [form]; constructor) special readPolicy accepted
        cases step with
        | @unary actualOperator actualOperand compiled otherForm metadata generated inputChecked =>
          obtain ⟨rfl, rfl⟩ := ExpressionForm.unary.inj (form.symm.trans otherForm)
          obtain ⟨childNode, core, childFound, childTyped, sourceProfile⟩ :=
            unary_source_types unique found form metadata.coercions metadata.requirements typed
          have childTree := ih (children operand (by simp [evaluationChildren, form])) childFound childTyped generated
          have lookupEq : _ = some childNode.type := congrArg (Option.map (·.type)) childFound
          have chosen := unary_selected sourceProfile (tree_projected_for calls projectedCall childTree.choose childFound)
            lookupEq
          rw [chosen] at metadata inputChecked ⊢
          obtain ⟨childType, childCode⟩ := compiled
          dsimp only at inputChecked childTree ⊢
          subst childType
          exact runtime_node_for (entries := [(operand, ⟨core.operandType, childCode⟩)]) (.primitive (.unary metadata form childFound rfl rfl sourceProfile ⟨rfl, by simp⟩))
            (cons_certificates childTree (by simp))
        | binary otherForm _ _ _ _ _ | group otherForm _ _ | pair otherForm _ _ _ | conditional otherForm _ _ _ _ => simp [form] at otherForm
      | binary left operator right =>
        have step := step_of_functions found (by rw [form]; constructor) special readPolicy accepted
        cases step with
        | @binary actualOperator actualLeft actualRight first second otherForm metadata firstGenerated secondGenerated leftChecked rightChecked =>
          obtain ⟨rfl, rfl, rfl⟩ := ExpressionForm.binary.inj (form.symm.trans otherForm)
          obtain ⟨leftNode, rightNode, mode, leftFound, rightFound, leftTyped, rightTyped, sourceProfile⟩ :=
            binary_source_types unique found form metadata.coercions metadata.requirements typed
          have firstTree := ih (children left (by simp [evaluationChildren, form])) leftFound leftTyped firstGenerated
          have secondTree := ih (children right (by simp [evaluationChildren, form])) rightFound rightTyped secondGenerated
          have lookupEq : _ = some leftNode.type := congrArg (Option.map (·.type)) leftFound
          have chosen := binary_selected sourceProfile (tree_projected_for calls projectedCall firstTree.choose leftFound)
            lookupEq
          rw [chosen] at metadata leftChecked rightChecked ⊢
          obtain ⟨firstType, leftCode⟩ := first
          obtain ⟨secondType, rightCode⟩ := second
          dsimp only at leftChecked rightChecked firstTree secondTree ⊢
          subst firstType secondType
          exact runtime_node_for (entries := [(left, ⟨mode.operandType operator, leftCode⟩), (right, ⟨mode.operandType operator, rightCode⟩)]) (.primitive (.binary metadata form leftFound rightFound rfl rfl rfl sourceProfile
            ⟨rfl, by simp⟩ ⟨rfl, by simp⟩)) (cons_certificates firstTree (cons_certificates secondTree (by simp)))
        | unary otherForm _ _ _ | group otherForm _ _ | pair otherForm _ _ _ | conditional otherForm _ _ _ _ => simp [form] at otherForm
      | tuple items =>
        obtain ⟨codes, arguments, rfl, metadata⟩ := CompatibleExpressionTuples.of_functions
          found form special readPolicy policyFor.fragment.leaf accepted
        obtain ⟨types, argumentsTyped, sourceType⟩ := CompatibleExpressionTuples.source_types unique found form metadata.coercions typed
        obtain ⟨count, nodes, projections, childTrees⟩ := compiled_child_certificates
          (fun {_ _} child {_} found => tree_projected_for calls projectedCall child.choose found) unique argumentsTyped arguments
          (fun child member node code childFound childTyped generated =>
            ih (children child (by simpa [evaluationChildren, form] using member)) childFound childTyped generated)
        have sequence := sequence_of_nodes (certificate := CompatibleExpressionCalls.Entries scope (items.zip codes)) count nodes
          (fun child code member => ⟨rfl, member⟩)
        exact runtime_node_for (entries := items.zip codes) (.tuple ⟨metadata, form, sourceType⟩ sequence) childTrees
      | conditional condition thenId elseId =>
        have step := step_of_functions found (by rw [form]; constructor) special readPolicy accepted
        cases step with
        | @conditional actualCondition actualThen actualElse conditionCode thenCode elseCode type otherForm metadata conditionGenerated thenGenerated elseGenerated =>
          obtain ⟨rfl, rfl, rfl⟩ := ExpressionForm.conditional.inj (form.symm.trans otherForm)
          obtain ⟨conditionNode, thenNode, elseNode, conditionFound, thenFound, elseFound, conditionType, thenType, elseType,
            conditionTyped, thenTyped, elseTyped⟩ := conditional_source_types unique found form metadata.coercions typed
          have conditionTree := ih (children condition (by simp [evaluationChildren, form])) conditionFound conditionTyped conditionGenerated
          have thenTree := ih (children thenId (by simp [evaluationChildren, form])) thenFound thenTyped thenGenerated
          have elseTree := ih (children elseId (by simp [evaluationChildren, form])) elseFound elseTyped elseGenerated
          exact runtime_node_for (entries := [(condition, ⟨.bool, conditionCode⟩), (thenId, ⟨type, thenCode⟩), (elseId, ⟨type, elseCode⟩)]) (.primitive (.conditional metadata form conditionFound thenFound elseFound conditionType thenType elseType
            ⟨rfl, by simp⟩ ⟨rfl, by simp⟩ ⟨rfl, by simp⟩))
            (cons_certificates conditionTree (cons_certificates thenTree (cons_certificates elseTree (by simp))))
        | unary otherForm _ _ _ | binary otherForm _ _ _ _ _ | group otherForm _ _ | pair otherForm _ _ _ => simp [form] at otherForm
      | constructor instantiation ids =>
        obtain ⟨tag, header, codes, rfl, receipt, count, arguments⟩ := constructor_of_functions found form special readPolicy policyFor.fragment.leaf accepted
        obtain ⟨admissible, argumentsTyped, sourceType⟩ := constructor_source_types unique found form receipt.metadata.coercions typed
        obtain ⟨nodes, childTrees⟩ := child_certificates unique argumentsTyped arguments
          (fun child member node code childFound childTyped generated =>
            ih (children child (by simpa [evaluationChildren, form] using member)) childFound childTyped generated)
        have sequence := sequence_of_nodes (certificate := CompatibleExpressionCalls.Entries scope (ids.zip codes)) count nodes
          (fun child code member => ⟨rfl, member⟩)
        exact runtime_node_for (entries := ids.zip codes) (.constructor receipt form (constructorValid id node instantiation ids allowed found form admissible) sequence) childTrees
      | member base name index =>
        obtain ⟨baseType, baseTyped, projection⟩ := member_source_types unique found form (coercions id node allowed found) typed
        obtain ⟨baseNode, contains, sourceType⟩ := baseTyped.stored_type
        have baseFound := lookupExpression?_complete unique contains
        rw [← sourceType] at baseTyped projection
        obtain ⟨identity, branches, result, code, rfl, metadata, baseMetadata, layout, generated⟩ :=
          member_of_functions signatures found baseFound form projection special readPolicy policyFor.fragment.leaf accepted
        have childTree := ih (children base (by simp [evaluationChildren, form])) baseFound baseTyped generated
        exact runtime_node_for (entries := [(base, code)]) (.member metadata baseMetadata form layout ⟨rfl, by simp⟩) (cons_certificates childTree (by simp))
      | index base key =>
        obtain ⟨keyType, baseTyped, keyTyped⟩ := CompatibleExpressionIndices.index_source_types unique found form
          (coercions id node allowed found) typed
        obtain ⟨baseNode, baseContains, baseType⟩ := baseTyped.stored_type
        obtain ⟨keyNode, keyContains, actualKeyType⟩ := keyTyped.stored_type
        have baseFound := lookupExpression?_complete unique baseContains
        have keyFound := lookupExpression?_complete unique keyContains
        rw [← actualKeyType] at keyTyped baseType baseTyped
        rw [← baseType] at baseTyped
        obtain ⟨layout, comparison, first, second, rfl, header, firstGenerated, secondGenerated⟩ :=
          CompatibleExpressionIndices.index_of_functions found baseFound form special readPolicy policyFor.fragment.leaf accepted
        have firstTree := ih (children base (by simp [evaluationChildren, form])) baseFound baseTyped firstGenerated
        have secondTree := ih (children key (by simp [evaluationChildren, form])) keyFound keyTyped secondGenerated
        exact runtime_node_for (entries := [(base, first), (key, second)]) (.index header keyFound form baseType ⟨rfl, by simp⟩ ⟨rfl, by simp⟩)
          (cons_certificates firstTree (cons_certificates secondTree (by simp)))
      | call callee arguments resolution =>
        cases resolution with
        | indirect => simp [runtimeCompositionForm, compositionForm, form] at composition
        | declaration instantiation =>
          have bypass := special (fun budget childSource childScope childId childReasonAt =>
            SourceCoreFunctions.lowerExpressionWithPolicy policy body (min budget fuel) compilation childSource childScope childId childReasonAt) (fuel + 1)
          cases read : policy.readExpression source id with
          | error error =>
            cases hook : policy.lowerSpecial? <;> simp only [hook] at bypass
            all_goals simp [SourceCoreFunctions.lowerExpressionWithPolicy, owner, found, form, hook, bypass, read,
              bind, Except.bind, pure, Except.pure] at accepted
          | ok pair =>
            obtain ⟨actualNode, nativeType⟩ := pair
            have compatibleRead := read
            rw [readPolicy] at compatibleRead
            have metadata := CompatibleExpressionReads.metadata_of_read compatibleRead
            have same := Option.some.inj (metadata.found.symm.trans found)
            subst actualNode
            obtain ⟨index, signature, specialized, codes, selected, exactRecord, originalArity, argumentsAccepted, _, resultType, emitted, nativeTypeEq⟩ :=
              NamedCalls.Arguments.call_of_accepted metadata.owner found read form bypass accepted
            obtain ⟨header, member, slot, signatureEq, instantiationEq, headerRecord⟩ :=
              RecursiveNamedCallSelectionCertificates.selected_at coverage allowed found form (order id callee arguments instantiation node allowed found form) selected
            subst instantiation
            obtain ⟨argumentsTyped, sourceType, calleeNode, name, calleeFound, calleeForm, calleeRequirements, calleeCoercions, valid⟩ :=
              named_source_types_with sourceTypes member unique found form metadata.coercions (selectedValid id node callee arguments header.instantiation header policy index signature
                allowed found form selected member rfl slot signatureEq typed.type_admissible.binders) typed
            obtain ⟨count, nodes, projected, childTrees⟩  := compiled_child_certificates (fun {_ _} receipt {_} found => tree_projected_for calls projectedCall receipt.choose found) unique argumentsTyped argumentsAccepted
              (fun child member node code childFound childTyped generated =>
                ih (children child (by simpa [evaluationChildren, form] using member)) childFound childTyped generated)
            have nativeTypes := Except.ok.inj (projected.symm.trans (sourceTypes.projections header member))
            rw [← signatureEq, header.resultType] at resultType
            cases resultType
            have loweredType : lowered.type = header.output := nativeTypeEq
            obtain ⟨loweredType', expression⟩ := lowered
            dsimp only at loweredType
            subst loweredType'
            have sequence := sequence_of_nodes (certificate := CompatibleExpressionCalls.Entries scope (arguments.zip codes)) count nodes
              (fun child code member => ⟨rfl, member⟩)
            have arity : header.function.parameters.length = arguments.length := by
              rw [header.parameters]
              simp only [List.length_map] at count ⊢
              apply Classical.byContradiction
              intro different
              exact tree_of_functions_at_runtime_with_calls._proof_1_33
                arguments index specialized originalArity header count different
            have evidenceEmpty := emptyEvidence id node callee arguments header.instantiation header policy index signature
              allowed found form selected member rfl slot signatureEq
            have predicates : header.instantiation.predicates = [] := header.predicates_of_empty evidenceEmpty
            let emission : NamedCalls.Arguments.Emission compilation source scope id callee arguments header.instantiation
                header.named.signature codes ⟨header.output, expression⟩ :=
              ⟨policy, body, fuel, reasonAt, node, header.output, metadata.owner, found, read, form, bypass, accepted,
                index, signatureEq.symm ▸ selected, argumentsAccepted⟩
            exact runtime_node_for (entries := arguments.zip codes) (.call (includeCall (ordinary_call (.named member metadata sourceType form calleeFound calleeForm calleeRequirements calleeCoercions
              valid predicates evidenceEmpty arity emission (by change index = header.slot; exact slot.symm) sequence nativeTypes)))) childTrees
        | builtinFunction function =>
          have bypass := special (fun budget childSource childScope childId childReasonAt =>
            SourceCoreFunctions.lowerExpressionWithPolicy policy body (min budget fuel) compilation childSource childScope childId childReasonAt) (fuel + 1)
          by_cases owner : id.occurrence.owner = source.owner
          · cases read : policy.readExpression source id with
            | error error =>
              cases hook : policy.lowerSpecial? <;> simp only [hook] at bypass
              all_goals simp [SourceCoreFunctions.lowerExpressionWithPolicy, owner, found, form, hook, bypass, read,
                bind, Except.bind, pure, Except.pure] at accepted
            | ok pair =>
              obtain ⟨actualNode, nativeType⟩ := pair
              have compatibleRead := read
              rw [readPolicy] at compatibleRead
              have metadata := CompatibleExpressionReads.metadata_of_read compatibleRead
              have same := Option.some.inj (metadata.found.symm.trans found)
              subst actualNode
              obtain ⟨calleeNode, calleeType, calleeCode, codes, expression, _, _, reference,
                argumentsAccepted, _, resultType, emitted, rfl⟩ := BuiltinCalls.call_of_accepted owner found read form bypass
                  (by simpa [runtimeCompositionForm, compositionForm, form] using composition) accepted
              have sourceTypes := builtin_source_types unique found form metadata.coercions typed
              obtain ⟨count, nodes, projected, childTrees⟩  := compiled_child_certificates (fun {_ _} receipt {_} found => tree_projected_for calls projectedCall receipt.choose found) unique sourceTypes.1 argumentsAccepted
                (fun child member node code childFound childTyped generated =>
                  ih (children child (by simpa [evaluationChildren, form] using member)) childFound childTyped generated)
              cases reference with
              | @intro index identity calleeExpression _ _ inventory _ decorated =>
                cases selected : SourceCoreCallableContracts.descriptor native.table (.builtin function) with
                | error error => simp [profile, SourceCoreGeneralFunctions.callablePolicy, selected, Except.mapError, bind, Except.bind] at decorated
                | ok descriptor =>
                  rw [profile, ActualCallablePolicy.builtin_decoration native active compilation source calleeNode function
                    (SourceCoreInteger.builtinParameter function) (SourceCoreInteger.builtinResult function) _ descriptor] at decorated
                  cases decorated
                  rw [profile, BuiltinCalls.Typed.builtin_call native active compilation source node callee arguments function nativeType _ _ descriptor form] at emitted
                  cases emitted
                  subst nativeType
                  rw [CompatibleBuiltinMeaning.argumentTypes_project function
                (BuiltinFunctionId.conversion?_of_inventory inventory)] at projected
                  have sequence := sequence_of_nodes (certificate := CompatibleExpressionCalls.Entries scope (arguments.zip codes)) count nodes
                    (fun child code member => ⟨rfl, member⟩)
                  exact runtime_node_for (entries := arguments.zip codes) (.builtin (.contracted metadata form sourceTypes.2 sequence (Except.ok.inj projected).symm)) childTrees
          · rw [SourceCoreFunctions.lowerExpressionWithPolicy] at accepted
            simp only [owner, ne_eq, not_false_eq_true, ↓reduceIte] at accepted
            cases accepted
      | literal | integerLiteral | reference | lambda | proxy | newArray | arrayLength
      | arrayIndex | arrayLiteral | arraySlice | toArray | elementRef
          | memrefLoad | memrefStore | methodCall | fromIntegerLiteral | fromInteger | stringPrim =>
        simp [runtimeCompositionForm, compositionForm, form] at composition

/-- The existing Tree is extracted by the actual compiler's fuel induction.
Each child keeps its original compiler result and source type. -/
theorem tree_of_functions_at_runtime_with_calls
    {source : TypedSource} {context : SourceSemantics.Context}
    (callerEvidence : Option Dynamic.EvidenceEnvironment)
    (calls : GenericExpressionMeaning.Certificate → GenericExpressionMeaning.Certificate)
    (includeCall : ∀ {children scope id lowered},
      RecursiveNamedCallEvidenceHeads.Calls callerEvidence headers compilation source context children scope id lowered →
      calls children scope id lowered)
    (projectedCall : ∀ {children scope id lowered node}, calls children scope id lowered →
      source.lookupExpression? id = some node → values.checked.catalog.project node.type = .ok lowered.type)
    (extra : ExpressionForm → Prop)
    {policy : SourceCoreFunctions.Policy} {body : SourceCoreFunctions.BodyLowerer}
    {readFuel : Nat} {scope : Scope} {reasonAt : ExpressionId → Word}
    {admitted : ExpressionId → Prop}
    (admission : AdmissionFor extra source admitted) (coverage : ReachedCoverage headers compilation source admitted)
    (sourceTypes : RecursiveNamedCallEvidenceHeads.SourceTypes headers context)
    (emptyEvidence : SelectedEmptyEvidence headers compilation source admitted)
    (order : ∀ id callee arguments instantiation node, admitted id → source.lookupExpression? id = some node →
      node.form = .call callee arguments (.declaration instantiation) → Ordered compilation.plan instantiation)
    (unique : NodeOccurrencesUnique source)
    (declarations : CompatibleExpressionReads.ScopeDeclarations source scope context)
    (signatures : context.signatures = values.checked.signatures)
    (constructorValid : CompatibleExpressionInstantiationLaws.ConstructorLaw source context admitted)
    (fragmentValid : CompatibleExpressionInstantiationLaws.ConstructorLaw source context (CompatibleExpressionBuiltins.Syntax source))
    (selectedValid : SelectedDeclarationLaw headers compilation source context admitted)
    (policyFor : PolicyForWith (headers := headers) callerEvidence policy compilation readFuel values source context scope reasonAt admitted)
    (native : SourceCoreGeneralFunctions.CallableContext) (active : TypeSystem.Substitution)
    (profile : policy.callables = SourceCoreGeneralFunctions.callablePolicy (some native) active)
    (fragmentCoercions : ∀ id node, CompatibleExpressionBuiltins.Syntax source id → source.lookupExpression? id = some node → node.coercions = [])
    (coercions : ∀ id node, admitted id → source.lookupExpression? id = some node → node.coercions = [])
    (extraReceipt : ∀ fuel id node lowered, admitted id → source.lookupExpression? id = some node →
      extra node.form → ExpressionHasType source context id node.type →
      SourceCoreFunctions.lowerExpressionWithPolicy policy body fuel compilation source scope id reasonAt = .ok lowered →
      calls (CompatibleExpressionCalls.Entries scope []) scope id lowered)
    {fuel : Nat} {id : ExpressionId} {node : ExpressionNode} {lowered : SourceCoreBasic.LoweredExpr}
    (allowed : admitted id) (found : source.lookupExpression? id = some node)
    (typed : ExpressionHasType source context id node.type)
    (accepted : SourceCoreFunctions.lowerExpressionWithPolicy policy body fuel compilation source scope id reasonAt = .ok lowered) :
    RuntimeExpressionsFor calls readFuel values source context compilation.solvedRequirements reasonAt scope id lowered := by
  apply tree_of_functions_at_runtime_with_children callerEvidence calls includeCall projectedCall
    extra (fun _ => []) admission.with_empty coverage sourceTypes emptyEvidence order unique declarations signatures
    constructorValid fragmentValid selectedValid policyFor native active profile fragmentCoercions coercions
    _ allowed found typed accepted
  intro childFuel child childNode childLowered childAllowed childFound additional childTyped childAccepted
  exact ⟨[], extraReceipt (childFuel + 1) child childNode childLowered childAllowed childFound additional childTyped childAccepted,
    rfl, by simp⟩

theorem tree_of_functions_at_runtime_evidence (callerEvidence : Option Dynamic.EvidenceEnvironment)
    {policy : SourceCoreFunctions.Policy} {body : SourceCoreFunctions.BodyLowerer}
    {readFuel : Nat} {source : TypedSource} {scope : Scope} {reasonAt : ExpressionId → Word}
    {context : SourceSemantics.Context} {admitted : ExpressionId → Prop}
    (admission : RuntimeAdmission source admitted) (coverage : ReachedCoverage headers compilation source admitted)
    (sourceTypes : RecursiveNamedCallEvidenceHeads.SourceTypes headers context)
    (emptyEvidence : SelectedEmptyEvidence headers compilation source admitted)
    (order : ∀ id callee arguments instantiation node, admitted id → source.lookupExpression? id = some node →
      node.form = .call callee arguments (.declaration instantiation) → Ordered compilation.plan instantiation)
    (unique : NodeOccurrencesUnique source)
    (declarations : CompatibleExpressionReads.ScopeDeclarations source scope context)
    (signatures : context.signatures = values.checked.signatures)
    (constructorValid : CompatibleExpressionInstantiationLaws.ConstructorLaw source context admitted)
    (fragmentValid : CompatibleExpressionInstantiationLaws.ConstructorLaw source context (CompatibleExpressionBuiltins.Syntax source))
    (selectedValid : SelectedDeclarationLaw headers compilation source context admitted)
    (policyFor : PolicyForWith (headers := headers) callerEvidence policy compilation readFuel values source context scope reasonAt admitted)
    (native : SourceCoreGeneralFunctions.CallableContext) (active : TypeSystem.Substitution)
    (profile : policy.callables = SourceCoreGeneralFunctions.callablePolicy (some native) active)
    (fragmentCoercions : ∀ id node, CompatibleExpressionBuiltins.Syntax source id → source.lookupExpression? id = some node → node.coercions = [])
    (coercions : ∀ id node, admitted id → source.lookupExpression? id = some node → node.coercions = [])
    {fuel : Nat} {id : ExpressionId} {node : ExpressionNode} {lowered : SourceCoreBasic.LoweredExpr}
    (allowed : admitted id) (found : source.lookupExpression? id = some node)
    (typed : ExpressionHasType source context id node.type)
    (accepted : SourceCoreFunctions.lowerExpressionWithPolicy policy body fuel compilation source scope id reasonAt = .ok lowered) :
    RuntimeExpressionsWith callerEvidence headers compilation readFuel source context compilation.solvedRequirements reasonAt scope id lowered := by
  apply tree_of_functions_at_runtime_with_calls callerEvidence
    (RecursiveNamedCallEvidenceHeads.Calls callerEvidence headers compilation source context)
    (fun head => head) (fun {_ _ _ _ _} head found => by
      cases callerEvidence with
      | none => exact RecursiveNamedCallEvidenceHeads.projected (evidence := []) (.ordinary head) found
      | some evidence => exact RecursiveNamedCallEvidenceHeads.projected head found)
    (fun _ => False) admission.to_for coverage sourceTypes emptyEvidence order unique declarations signatures
    constructorValid fragmentValid selectedValid policyFor native active profile fragmentCoercions coercions
    (fun _ _ _ _ _ _ impossible _ _ => False.elim impossible) allowed found typed accepted

theorem tree_of_functions_at_runtime_admission
    {policy : SourceCoreFunctions.Policy} {body : SourceCoreFunctions.BodyLowerer}
    {readFuel : Nat} {source : TypedSource} {scope : Scope} {reasonAt : ExpressionId → Word}
    {context : SourceSemantics.Context} {admitted : ExpressionId → Prop}
    (admission : RuntimeAdmission source admitted) (coverage : ReachedCoverage headers compilation source admitted)
    (sourceTypes : SourceTypes headers context)
    (order : ∀ id callee arguments instantiation node, admitted id → source.lookupExpression? id = some node →
      node.form = .call callee arguments (.declaration instantiation) → Ordered compilation.plan instantiation)
    (unique : NodeOccurrencesUnique source)
    (declarations : CompatibleExpressionReads.ScopeDeclarations source scope context)
    (signatures : context.signatures = values.checked.signatures)
    (constructorValid : CompatibleExpressionInstantiationLaws.ConstructorLaw source context admitted)
    (fragmentValid : CompatibleExpressionInstantiationLaws.ConstructorLaw source context (CompatibleExpressionBuiltins.Syntax source))
    (selectedValid : SelectedDeclarationLaw headers compilation source context admitted)
    (policyFor : PolicyFor policy compilation readFuel values source scope reasonAt admitted)
    (native : SourceCoreGeneralFunctions.CallableContext) (active : TypeSystem.Substitution)
    (profile : policy.callables = SourceCoreGeneralFunctions.callablePolicy (some native) active)
    (fragmentCoercions : ∀ id node, CompatibleExpressionBuiltins.Syntax source id → source.lookupExpression? id = some node → node.coercions = [])
    (coercions : ∀ id node, admitted id → source.lookupExpression? id = some node → node.coercions = [])
    {fuel : Nat} {id : ExpressionId} {node : ExpressionNode} {lowered : SourceCoreBasic.LoweredExpr}
    (allowed : admitted id) (found : source.lookupExpression? id = some node)
    (typed : ExpressionHasType source context id node.type)
    (accepted : SourceCoreFunctions.lowerExpressionWithPolicy policy body fuel compilation source scope id reasonAt = .ok lowered) :
    RuntimeExpressions headers compilation readFuel source context compilation.solvedRequirements reasonAt scope id lowered :=
  tree_of_functions_at_runtime_evidence none admission coverage sourceTypes.to_evidence
    (fun _ _ _ _ _ header _ _ _ _ _ _ _ member _ _ _ => sourceTypes.evidence header member)
    order unique declarations signatures constructorValid fragmentValid selectedValid policyFor.to_with
    native active profile fragmentCoercions coercions allowed found typed accepted

/-- The former restricted admission is transported to the single traversal. -/
theorem tree_of_functions_at_runtime
    {policy : SourceCoreFunctions.Policy} {body : SourceCoreFunctions.BodyLowerer}
    {readFuel : Nat} {source : TypedSource} {scope : Scope} {reasonAt : ExpressionId → Word}
    {context : SourceSemantics.Context} {admitted : ExpressionId → Prop}
    (admission : Admission source admitted) (coverage : ReachedCoverage headers compilation source admitted)
    (sourceTypes : SourceTypes headers context)
    (order : ∀ id callee arguments instantiation node, admitted id → source.lookupExpression? id = some node →
      node.form = .call callee arguments (.declaration instantiation) → Ordered compilation.plan instantiation)
    (unique : NodeOccurrencesUnique source)
    (declarations : CompatibleExpressionReads.ScopeDeclarations source scope context)
    (signatures : context.signatures = values.checked.signatures)
    (constructorValid : CompatibleExpressionInstantiationLaws.ConstructorLaw source context admitted)
    (fragmentValid : CompatibleExpressionInstantiationLaws.ConstructorLaw source context (CompatibleExpressionBuiltins.Syntax source))
    (selectedValid : SelectedDeclarationLaw headers compilation source context admitted)
    (policyFor : PolicyFor policy compilation readFuel values source scope reasonAt admitted)
    (native : SourceCoreGeneralFunctions.CallableContext) (active : TypeSystem.Substitution)
    (profile : policy.callables = SourceCoreGeneralFunctions.callablePolicy (some native) active)
    (fragmentCoercions : ∀ id node, CompatibleExpressionBuiltins.Syntax source id → source.lookupExpression? id = some node → node.coercions = [])
    (coercions : ∀ id node, admitted id → source.lookupExpression? id = some node → node.coercions = [])
    {fuel : Nat} {id : ExpressionId} {node : ExpressionNode} {lowered : SourceCoreBasic.LoweredExpr}
    (allowed : admitted id) (found : source.lookupExpression? id = some node)
    (typed : ExpressionHasType source context id node.type)
    (accepted : SourceCoreFunctions.lowerExpressionWithPolicy policy body fuel compilation source scope id reasonAt = .ok lowered) :
    RuntimeExpressions headers compilation readFuel source context compilation.solvedRequirements reasonAt scope id lowered := by
  exact tree_of_functions_at_runtime_admission admission.toRuntime coverage sourceTypes order unique declarations signatures
    constructorValid fragmentValid selectedValid policyFor native active profile fragmentCoercions coercions allowed found typed accepted

/-- Original tree-only API projected from the single actual compiler traversal. -/
theorem tree_of_functions_at
    {policy : SourceCoreFunctions.Policy} {body : SourceCoreFunctions.BodyLowerer}
    {readFuel : Nat} {source : TypedSource} {scope : Scope} {reasonAt : ExpressionId → Word}
    {context : SourceSemantics.Context} {admitted : ExpressionId → Prop}
    (admission : Admission source admitted) (coverage : ReachedCoverage headers compilation source admitted)
    (sourceTypes : SourceTypes headers context)
    (order : ∀ id callee arguments instantiation node, admitted id → source.lookupExpression? id = some node →
      node.form = .call callee arguments (.declaration instantiation) → Ordered compilation.plan instantiation)
    (unique : NodeOccurrencesUnique source)
    (declarations : CompatibleExpressionReads.ScopeDeclarations source scope context)
    (signatures : context.signatures = values.checked.signatures)
    (constructorValid : CompatibleExpressionInstantiationLaws.ConstructorLaw source context admitted)
    (fragmentValid : CompatibleExpressionInstantiationLaws.ConstructorLaw source context (CompatibleExpressionBuiltins.Syntax source))
    (selectedValid : SelectedDeclarationLaw headers compilation source context admitted)
    (policyFor : PolicyFor policy compilation readFuel values source scope reasonAt admitted)
    (native : SourceCoreGeneralFunctions.CallableContext) (active : TypeSystem.Substitution)
    (profile : policy.callables = SourceCoreGeneralFunctions.callablePolicy (some native) active)
    (fragmentCoercions : ∀ id node, CompatibleExpressionBuiltins.Syntax source id → source.lookupExpression? id = some node → node.coercions = [])
    (coercions : ∀ id node, admitted id → source.lookupExpression? id = some node → node.coercions = [])
    {fuel : Nat} {id : ExpressionId} {node : ExpressionNode} {lowered : SourceCoreBasic.LoweredExpr}
    (allowed : admitted id) (found : source.lookupExpression? id = some node)
    (typed : ExpressionHasType source context id node.type)
    (accepted : SourceCoreFunctions.lowerExpressionWithPolicy policy body fuel compilation source scope id reasonAt = .ok lowered) :
    Expressions headers compilation readFuel source context compilation.solvedRequirements reasonAt scope id lowered := by
  exact (tree_of_functions_at_runtime admission coverage sourceTypes order unique declarations signatures
    constructorValid fragmentValid selectedValid policyFor native active profile fragmentCoercions coercions allowed found typed accepted).choose

/-- Preserve the former whole-inventory interface as a restriction. -/
theorem tree_of_functions_with_selected_validity
    {policy : SourceCoreFunctions.Policy} {body : SourceCoreFunctions.BodyLowerer}
    {readFuel : Nat} {source : TypedSource} {scope : Scope} {reasonAt : ExpressionId → Word}
    {context : SourceSemantics.Context} {admitted : ExpressionId → Prop}
    (admission : Admission source admitted) (coverage : Coverage headers compilation)
    (sourceTypes : SourceTypes headers context)
    (order : ∀ id callee arguments instantiation node, admitted id → source.lookupExpression? id = some node →
      node.form = .call callee arguments (.declaration instantiation) → Ordered compilation.plan instantiation)
    (unique : NodeOccurrencesUnique source)
    (declarations : CompatibleExpressionReads.ScopeDeclarations source scope context)
    (signatures : context.signatures = values.checked.signatures)
    (constructorValid : CompatibleExpressionInstantiationLaws.ConstructorLaw source context admitted)
    (fragmentValid : CompatibleExpressionInstantiationLaws.ConstructorLaw source context (CompatibleExpressionBuiltins.Syntax source))
    (selectedValid : SelectedDeclarationLaw headers compilation source context admitted)
    (policyFor : PolicyFor policy compilation readFuel values source scope reasonAt admitted)
    (native : SourceCoreGeneralFunctions.CallableContext) (active : TypeSystem.Substitution)
    (profile : policy.callables = SourceCoreGeneralFunctions.callablePolicy (some native) active)
    (fragmentCoercions : ∀ id node, CompatibleExpressionBuiltins.Syntax source id → source.lookupExpression? id = some node → node.coercions = [])
    (coercions : ∀ id node, admitted id → source.lookupExpression? id = some node → node.coercions = [])
    {fuel : Nat} {id : ExpressionId} {node : ExpressionNode} {lowered : SourceCoreBasic.LoweredExpr}
    (allowed : admitted id) (found : source.lookupExpression? id = some node)
    (typed : ExpressionHasType source context id node.type)
    (accepted : SourceCoreFunctions.lowerExpressionWithPolicy policy body fuel compilation source scope id reasonAt = .ok lowered) :
    Expressions headers compilation readFuel source context compilation.solvedRequirements reasonAt scope id lowered := by
  exact tree_of_functions_at admission coverage.restrict sourceTypes order unique declarations signatures
    constructorValid fragmentValid selectedValid policyFor native active profile fragmentCoercions coercions allowed found typed accepted

/-- Preserve the original all-admitted-site interface as a restriction adapter. -/
theorem tree_of_functions_with_validity
    {policy : SourceCoreFunctions.Policy} {body : SourceCoreFunctions.BodyLowerer}
    {readFuel : Nat} {source : TypedSource} {scope : Scope} {reasonAt : ExpressionId → Word}
    {context : SourceSemantics.Context} {admitted : ExpressionId → Prop}
    (admission : Admission source admitted) (coverage : Coverage headers compilation)
    (sourceTypes : SourceTypes headers context)
    (order : ∀ id callee arguments instantiation node, admitted id → source.lookupExpression? id = some node →
      node.form = .call callee arguments (.declaration instantiation) → Ordered compilation.plan instantiation)
    (unique : NodeOccurrencesUnique source)
    (declarations : CompatibleExpressionReads.ScopeDeclarations source scope context)
    (signatures : context.signatures = values.checked.signatures)
    (constructorValid : CompatibleExpressionInstantiationLaws.ConstructorLaw source context admitted)
    (fragmentValid : CompatibleExpressionInstantiationLaws.ConstructorLaw source context (CompatibleExpressionBuiltins.Syntax source))
    (declarationValid : CompatibleExpressionInstantiationLaws.DeclarationLaw source context admitted)
    (policyFor : PolicyFor policy compilation readFuel values source scope reasonAt admitted)
    (native : SourceCoreGeneralFunctions.CallableContext) (active : TypeSystem.Substitution)
    (profile : policy.callables = SourceCoreGeneralFunctions.callablePolicy (some native) active)
    (fragmentCoercions : ∀ id node, CompatibleExpressionBuiltins.Syntax source id → source.lookupExpression? id = some node → node.coercions = [])
    (coercions : ∀ id node, admitted id → source.lookupExpression? id = some node → node.coercions = [])
    {fuel : Nat} {id : ExpressionId} {node : ExpressionNode} {lowered : SourceCoreBasic.LoweredExpr}
    (allowed : admitted id) (found : source.lookupExpression? id = some node)
    (typed : ExpressionHasType source context id node.type)
    (accepted : SourceCoreFunctions.lowerExpressionWithPolicy policy body fuel compilation source scope id reasonAt = .ok lowered) :
    Expressions headers compilation readFuel source context compilation.solvedRequirements reasonAt scope id lowered := by
  exact tree_of_functions_with_selected_validity (policy := policy) (body := body) (readFuel := readFuel)
    (source := source) (scope := scope) (reasonAt := reasonAt) (context := context) (admitted := admitted)
    (admission := admission) (coverage := coverage) (sourceTypes := sourceTypes) (order := order) (unique := unique)
    (declarations := declarations) (signatures := signatures) (constructorValid := constructorValid)
    (fragmentValid := fragmentValid) (selectedValid := SelectedDeclarationLaw.of_declaration declarationValid)
    (policyFor := policyFor) (native := native) (active := active) (profile := profile)
    (fragmentCoercions := fragmentCoercions) (coercions := coercions) (fuel := fuel) (id := id) (node := node)
    (lowered := lowered) (allowed := allowed) (found := found) (typed := typed) (accepted := accepted)

/-- Compatibility with the former false residual scope. -/
theorem tree_of_functions
    {policy : SourceCoreFunctions.Policy} {body : SourceCoreFunctions.BodyLowerer}
    {readFuel : Nat} {source : TypedSource} {scope : Scope} {reasonAt : ExpressionId → Word}
    {context : SourceSemantics.Context} {admitted : ExpressionId → Prop}
    (admission : Admission source admitted) (coverage : Coverage headers compilation)
    (sourceTypes : SourceTypes headers context)
    (order : ∀ id callee arguments instantiation node, admitted id → source.lookupExpression? id = some node →
      node.form = .call callee arguments (.declaration instantiation) → Ordered compilation.plan instantiation)
    (unique : NodeOccurrencesUnique source)
    (declarations : CompatibleExpressionReads.ScopeDeclarations source scope context)
    (signatures : context.signatures = values.checked.signatures)
    (closed : context.typeVariables = []) (residual : context.residualTypeVariables = false)
    (policyFor : PolicyFor policy compilation readFuel values source scope reasonAt admitted)
    (native : SourceCoreGeneralFunctions.CallableContext) (active : TypeSystem.Substitution)
    (profile : policy.callables = SourceCoreGeneralFunctions.callablePolicy (some native) active)
    (fragmentCoercions : ∀ id node, CompatibleExpressionBuiltins.Syntax source id → source.lookupExpression? id = some node → node.coercions = [])
    (coercions : ∀ id node, admitted id → source.lookupExpression? id = some node → node.coercions = [])
    {fuel : Nat} {id : ExpressionId} {node : ExpressionNode} {lowered : SourceCoreBasic.LoweredExpr}
    (allowed : admitted id) (found : source.lookupExpression? id = some node)
    (typed : ExpressionHasType source context id node.type)
    (accepted : SourceCoreFunctions.lowerExpressionWithPolicy policy body fuel compilation source scope id reasonAt = .ok lowered) :
    Expressions headers compilation readFuel source context compilation.solvedRequirements reasonAt scope id lowered := by
  exact tree_of_functions_with_validity (policy := policy) (body := body) (readFuel := readFuel) (source := source)
    (scope := scope) (reasonAt := reasonAt) (context := context) (admitted := admitted) (admission := admission)
    (coverage := coverage) (sourceTypes := sourceTypes) (order := order) (unique := unique)
    (declarations := declarations) (signatures := signatures)
    (constructorValid := CompatibleExpressionInstantiationLaws.ConstructorLaw.of_closed closed residual)
    (fragmentValid := CompatibleExpressionInstantiationLaws.ConstructorLaw.of_closed closed residual)
    (declarationValid := CompatibleExpressionInstantiationLaws.DeclarationLaw.of_closed closed residual)
    (policyFor := policyFor) (native := native) (active := active) (profile := profile)
    (fragmentCoercions := fragmentCoercions) (coercions := coercions) (fuel := fuel) (id := id) (node := node)
    (lowered := lowered) (allowed := allowed) (found := found) (typed := typed) (accepted := accepted)

private theorem ordinary_general {source : TypedSource} {locals : SourceCoreLocalPolymorphism.Catalog}
    {owner : SourceSpecialization.SpecializationKey} (ordinary : CompatibleExpressionBuiltins.Ordinary source locals owner) :
    CompatibleExpressionGeneral.Ordinary source locals owner :=
  ⟨fun id node child => ordinary.requirements id node (.fragment child),
   fun id node child => ordinary.coercions id node (.fragment child),
   fun id child => ordinary.notInitializer id (.fragment child),
   fun id node name binder child => ordinary.localBinder id node name binder (.fragment child)⟩

private theorem contextualSource_fragment
    (program : CheckedProgram) (plan : SourceSpecializationWorklist.Plan)
    (locals : SourceCoreLocalPolymorphism.Catalog) (owner : SourceSpecialization.SpecializationKey)
    (parent : Option SourceCoreLocalEvidence.Prepared) {source : TypedSource} {id : ExpressionId}
    (ordinary : CompatibleExpressionBuiltins.Ordinary source locals owner) (syntaxTree : CompatibleExpressionBuiltins.Syntax source id) :
    SourceCoreGeneralFunctions.contextualSource program plan locals owner parent source id = .ok source := by
  cases syntaxTree with
  | fragment child => exact CompatibleExpressionGeneral.contextualSource_fragment program plan locals owner parent (ordinary_general ordinary) child
  | proxy found form | unary found form _ | binary found form _ _ | group found form _ | pair found form _ _ | conditional found form _ _ _ | constructor found form _ | member found form _ | index found form _ _ _ | builtin found form _ =>
      simp [SourceCoreGeneralFunctions.contextualSource, found, form, bind, Except.bind, pure, Except.pure]

private theorem evidence_fragment (program : CheckedProgram) (projector : SourceCoreEvidence.Projector)
    (caller : SourceSpecialization.SpecializedFunction) (context : SourceCoreFunctions.Context)
    (child : SourceCoreFunctions.ExpressionLowerer) (fuel : Nat) (scope : Scope)
    (reasonAt : ExpressionId → Word) (callables : SourceCoreFunctions.CallablePolicy)
    {source : TypedSource} {id : ExpressionId} {node : ExpressionNode}
    (syntaxTree : CompatibleExpressionBuiltins.Syntax source id) (found : source.lookupExpression? id = some node)
    (requirements : node.requirements = CompatibleExpressionLiterals.owned node.form) (coercions : node.coercions = []) :
    SourceCoreEvidence.lowerWithProjector program projector caller context child fuel source scope id reasonAt callables = .ok none := by
  have ordinaryOwned : SourceCompilationPlan.ordinaryOwnedRequirements? node = some (CompatibleExpressionLiterals.owned node.form) := by
    unfold SourceCompilationPlan.ordinaryOwnedRequirements?
    rw [requirements, coercions]
    change (if (CompatibleExpressionLiterals.owned node.form).length < 0 then none else
      if CompatibleExpressionLiterals.owned node.form = (CompatibleExpressionLiterals.owned node.form).take
          ((CompatibleExpressionLiterals.owned node.form).length - 0) ++ [] then
        some ((CompatibleExpressionLiterals.owned node.form).take ((CompatibleExpressionLiterals.owned node.form).length - 0)) else none) = _
    simp
  cases syntaxTree with
  | fragment old => exact CompatibleExpressionGeneral.evidence_fragment program projector caller context child fuel scope reasonAt callables old found requirements coercions
  | proxy originalFound form | unary originalFound form _ | binary originalFound form _ _ | group originalFound form _ | pair originalFound form _ _ | conditional originalFound form _ _ _ | constructor originalFound form _ | member originalFound form _ | index originalFound form _ _ _ | builtin originalFound form _ =>
      have same := Option.some.inj (originalFound.symm.trans found)
      subst node
      simp [SourceCoreEvidence.lowerWithProjector, found, form, ordinaryOwned, requirements, coercions,
        CompatibleExpressionLiterals.owned, bind, Except.bind, pure, Except.pure]

private theorem fragment_has_node {source : TypedSource} {id : ExpressionId} (syntaxTree : CompatibleExpressionBuiltins.Syntax source id) :
    ∃ node, source.lookupExpression? id = some node := by
  cases syntaxTree with
  | fragment child => exact CompatibleExpressionGeneral.fragment_has_node child
  | proxy found _ | unary found _ _ | binary found _ _ _ | group found _ _ | pair found _ _ _ | conditional found _ _ _ _ | constructor found _ _ | member found _ _ | index found _ _ _ _ | builtin found _ _ => exact ⟨_, found⟩


/-- Ordinary metadata for the admitted occurrences and the existing builtin
fragment. The selected caller is separately required to have no assumptions;
this keeps direct named calls on the actual ordinary lowering branch. -/
structure Ordinary (source : TypedSource) (locals : SourceCoreLocalPolymorphism.Catalog)
    (owner : SourceSpecialization.SpecializationKey) (admitted : ExpressionId → Prop) : Prop where
  fragment : CompatibleExpressionBuiltins.Ordinary source locals owner
  requirements : ∀ id node, admitted id → source.lookupExpression? id = some node →
    node.requirements = CompatibleExpressionLiterals.owned node.form
  coercions : ∀ id node, admitted id → source.lookupExpression? id = some node → node.coercions = []
  notInitializer : ∀ id, admitted id → locals.bindings.find?
    (fun binding => decide (binding.caller = owner ∧ binding.initializer = id)) = none
  localBinder : ∀ id node name binder, admitted id → source.lookupExpression? id = some node →
    node.form = .reference name (.local binder) →
    locals.bindings.any (fun binding => decide (binding.caller = owner ∧ binding.binder.id = binder)) = false

private theorem contextualSource_admitted_fields
    (checkedProgram : CheckedProgram) (plan : SourceSpecializationWorklist.Plan)
    (locals : SourceCoreLocalPolymorphism.Catalog) (owner : SourceSpecialization.SpecializationKey)
    {source : TypedSource} {id : ExpressionId} {node : ExpressionNode} {admitted : ExpressionId → Prop}
    (admission : RuntimeAdmission source admitted) (ordinary : CompatibleExpressionBuiltins.Ordinary source locals owner)
    (allowed : admitted id) (found : source.lookupExpression? id = some node) :
    SourceCoreGeneralFunctions.contextualSource checkedProgram plan locals owner none source id = .ok source := by
  rcases admission.shape id node allowed found with fragment | composition
  · exact contextualSource_fragment checkedProgram plan locals owner none ordinary fragment
  · cases form : node.form <;> simp [runtimeCompositionForm, compositionForm, form] at composition
    all_goals simp [SourceCoreGeneralFunctions.contextualSource, found, form, bind, Except.bind, pure, Except.pure]

private theorem contextualSource_admitted_runtime
    (checkedProgram : CheckedProgram) (plan : SourceSpecializationWorklist.Plan)
    (locals : SourceCoreLocalPolymorphism.Catalog) (owner : SourceSpecialization.SpecializationKey)
    {source : TypedSource} {id : ExpressionId} {node : ExpressionNode} {admitted : ExpressionId → Prop}
    (admission : RuntimeAdmission source admitted) (ordinary : Ordinary source locals owner admitted)
    (allowed : admitted id) (found : source.lookupExpression? id = some node) :
    SourceCoreGeneralFunctions.contextualSource checkedProgram plan locals owner none source id = .ok source :=
  contextualSource_admitted_fields checkedProgram plan locals owner admission ordinary.fragment allowed found

private theorem contextualSource_admitted
    (checkedProgram : CheckedProgram) (plan : SourceSpecializationWorklist.Plan)
    (locals : SourceCoreLocalPolymorphism.Catalog) (owner : SourceSpecialization.SpecializationKey)
    {source : TypedSource} {id : ExpressionId} {node : ExpressionNode} {admitted : ExpressionId → Prop}
    (admission : Admission source admitted) (ordinary : Ordinary source locals owner admitted)
    (allowed : admitted id) (found : source.lookupExpression? id = some node) :
    SourceCoreGeneralFunctions.contextualSource checkedProgram plan locals owner none source id = .ok source := by
  exact contextualSource_admitted_runtime checkedProgram plan locals owner admission.toRuntime ordinary allowed found

private theorem evidence_admitted_runtime
    (checkedProgram : CheckedProgram) (projector : SourceCoreEvidence.Projector)
    (caller : SourceSpecialization.SpecializedFunction) (context : SourceCoreFunctions.Context)
    (child : SourceCoreFunctions.ExpressionLowerer) (fuel : Nat) (scope : Scope)
    (reasonAt : ExpressionId → Word) (callables : SourceCoreFunctions.CallablePolicy)
    {source : TypedSource} {id : ExpressionId} {node : ExpressionNode} {admitted : ExpressionId → Prop} {locals : SourceCoreLocalPolymorphism.Catalog}
    (admission : RuntimeAdmission source admitted) (ordinary : Ordinary source locals context.owner admitted)
    (callerClosed : caller.assumptions = []) (allowed : admitted id)
    (found : source.lookupExpression? id = some node) :
    SourceCoreEvidence.lowerWithProjector checkedProgram projector caller context child fuel source scope id reasonAt callables = .ok none := by
  have requirements := ordinary.requirements id node allowed found
  have coercions := ordinary.coercions id node allowed found
  rcases admission.shape id node allowed found with fragment | composition
  · exact evidence_fragment checkedProgram projector caller context child fuel scope reasonAt callables fragment found requirements coercions
  · have ordinaryOwned : SourceCompilationPlan.ordinaryOwnedRequirements? node = some (CompatibleExpressionLiterals.owned node.form) := by
      unfold SourceCompilationPlan.ordinaryOwnedRequirements?
      rw [requirements, coercions]
      change (if (CompatibleExpressionLiterals.owned node.form).length < 0 then none else
        if CompatibleExpressionLiterals.owned node.form = (CompatibleExpressionLiterals.owned node.form).take
            ((CompatibleExpressionLiterals.owned node.form).length - 0) ++ [] then
          some ((CompatibleExpressionLiterals.owned node.form).take ((CompatibleExpressionLiterals.owned node.form).length - 0)) else none) = _
      simp
    cases form : node.form <;> simp [runtimeCompositionForm, compositionForm, form] at composition
    case call callee arguments resolution =>
      cases resolution <;> simp [runtimeCompositionForm, compositionForm] at composition
      all_goals simp [SourceCoreEvidence.lowerWithProjector, found, form, ordinaryOwned, requirements, coercions,
        callerClosed, CompatibleExpressionLiterals.owned, bind, Except.bind, pure, Except.pure]
    all_goals simp [SourceCoreEvidence.lowerWithProjector, found, form, ordinaryOwned, requirements, coercions,
      callerClosed, CompatibleExpressionLiterals.owned, bind, Except.bind, pure, Except.pure]

private theorem evidence_admitted
    (checkedProgram : CheckedProgram) (projector : SourceCoreEvidence.Projector)
    (caller : SourceSpecialization.SpecializedFunction) (context : SourceCoreFunctions.Context)
    (child : SourceCoreFunctions.ExpressionLowerer) (fuel : Nat) (scope : Scope)
    (reasonAt : ExpressionId → Word) (callables : SourceCoreFunctions.CallablePolicy)
    {source : TypedSource} {id : ExpressionId} {node : ExpressionNode} {admitted : ExpressionId → Prop} {locals : SourceCoreLocalPolymorphism.Catalog}
    (admission : Admission source admitted) (ordinary : Ordinary source locals context.owner admitted)
    (callerClosed : caller.assumptions = []) (allowed : admitted id)
    (found : source.lookupExpression? id = some node) :
    SourceCoreEvidence.lowerWithProjector checkedProgram projector caller context child fuel source scope id reasonAt callables = .ok none := by
  exact evidence_admitted_runtime checkedProgram projector caller context child fuel scope reasonAt callables admission.toRuntime ordinary callerClosed allowed found

/-- Ordinary local metadata is required only outside the authenticated named
route. Reached declaration calls retain all their actual requirement rows. -/
structure ContextualFields (source : TypedSource) (locals : SourceCoreLocalPolymorphism.Catalog)
    (owner : SourceSpecialization.SpecializationKey) (admitted : ExpressionId → Prop) : Prop where
  fragment : CompatibleExpressionBuiltins.Ordinary source locals owner
  requirements : ∀ id node, admitted id → source.lookupExpression? id = some node →
    (∀ callee arguments instantiation, node.form ≠ .call callee arguments (.declaration instantiation)) →
    node.requirements = CompatibleExpressionLiterals.owned node.form
  coercions : ∀ id node, admitted id → source.lookupExpression? id = some node → node.coercions = []
  notInitializer : ∀ id, admitted id → locals.bindings.find?
    (fun binding => decide (binding.caller = owner ∧ binding.initializer = id)) = none
  localBinder : ∀ id node name binder, admitted id → source.lookupExpression? id = some node →
    node.form = .reference name (.local binder) →
    locals.bindings.any (fun binding => decide (binding.caller = owner ∧ binding.binder.id = binder)) = false

private theorem evidence_inactive
    (checkedProgram : CheckedProgram) (projector : SourceCoreEvidence.Projector)
    (caller : SourceSpecialization.SpecializedFunction) (context : SourceCoreFunctions.Context)
    (child : SourceCoreFunctions.ExpressionLowerer) (fuel : Nat) (scope : Scope)
    (reasonAt : ExpressionId → Word) (callables : SourceCoreFunctions.CallablePolicy)
    {source : TypedSource} {id : ExpressionId} {node : ExpressionNode} {admitted : ExpressionId → Prop} {locals : SourceCoreLocalPolymorphism.Catalog}
    (admission : RuntimeAdmission source admitted) (ordinary : ContextualFields source locals context.owner admitted)
    (inactive : ∀ callee arguments instantiation, node.form = .call callee arguments (.declaration instantiation) →
      caller.assumptions = [] ∧ node.requirements = [])
    (allowed : admitted id) (found : source.lookupExpression? id = some node) :
    SourceCoreEvidence.lowerWithProjector checkedProgram projector caller context child fuel source scope id reasonAt callables = .ok none := by
  have coercions := ordinary.coercions id node allowed found
  have requirements : node.requirements = CompatibleExpressionLiterals.owned node.form := by
    by_cases direct : ∃ callee arguments instantiation, node.form = .call callee arguments (.declaration instantiation)
    · obtain ⟨callee, arguments, instantiation, form⟩ := direct
      simpa [form, CompatibleExpressionLiterals.owned] using (inactive callee arguments instantiation form).2
    · exact ordinary.requirements id node allowed found (fun callee arguments instantiation form => direct ⟨callee, arguments, instantiation, form⟩)
  have ordinaryOwned : SourceCompilationPlan.ordinaryOwnedRequirements? node = some (CompatibleExpressionLiterals.owned node.form) := by
    unfold SourceCompilationPlan.ordinaryOwnedRequirements?
    rw [requirements, coercions]
    change (if (CompatibleExpressionLiterals.owned node.form).length < 0 then none else
      if CompatibleExpressionLiterals.owned node.form = (CompatibleExpressionLiterals.owned node.form).take
          ((CompatibleExpressionLiterals.owned node.form).length - 0) ++ [] then
        some ((CompatibleExpressionLiterals.owned node.form).take ((CompatibleExpressionLiterals.owned node.form).length - 0)) else none) = _
    simp
  rcases admission.shape id node allowed found with fragment | composition
  · exact evidence_fragment checkedProgram projector caller context child fuel scope reasonAt callables fragment found requirements coercions
  · cases form : node.form <;> simp [runtimeCompositionForm, compositionForm, form] at composition
    case call callee arguments resolution =>
      cases resolution <;> simp [runtimeCompositionForm, compositionForm] at composition
      case declaration instantiation =>
        obtain ⟨closed, _⟩ := inactive callee arguments instantiation form
        simp [SourceCoreEvidence.lowerWithProjector, found, form, ordinaryOwned, requirements, coercions, closed,
          CompatibleExpressionLiterals.owned, bind, Except.bind, pure, Except.pure]
      all_goals simp [SourceCoreEvidence.lowerWithProjector, found, form, ordinaryOwned, requirements, coercions,
        CompatibleExpressionLiterals.owned, bind, Except.bind, pure, Except.pure]
    all_goals simp [SourceCoreEvidence.lowerWithProjector, found, form, ordinaryOwned, requirements, coercions,
      CompatibleExpressionLiterals.owned, bind, Except.bind, pure, Except.pure]

/-- The actual root contextual pass selects either its unchanged ordinary
route or its authenticated direct-call receipt. Both routes enter one fuel
traversal and keep every ordered child under the same caller dictionary.
Local specialization, indirect calls and coercion paths remain outside this
admission; full selected metadata and source typing are static conditions. -/
theorem tree_of_contextual_at_runtime_evidence
    {checkedProgram : CheckedProgram} {representation : SourceCoreGeneralFunctions.Representation}
    {signatures : ProgramSignatures} {locals : SourceCoreLocalPolymorphism.Catalog}
    {parents : List SourceCoreLocalEvidence.Prepared} {assignments : SourceCoreAssignmentFaultSites.Table}
    {diagnostics : SourceCoreDataPlaceFaultSites.Program} {native : SourceCoreGeneralFunctions.CallableContext}
    {skipInitializer : Option ExpressionId} {fuel readFuel : Nat}
    {source : TypedSource} {scope : Scope} {id : ExpressionId} {node : ExpressionNode}
    {reasonAt : ExpressionId → Word} {lowered : SourceCoreBasic.LoweredExpr}
    {sourceContext : SourceSemantics.Context} {admitted : ExpressionId → Prop}
    {caller : SourceSpecialization.SpecializedFunction}
    (admission : RuntimeAdmission source admitted) (coverage : ReachedCoverage headers compilation source admitted)
    (sourceTypes : RecursiveNamedCallEvidenceHeads.SourceTypes headers sourceContext)
    (emptySelected : SelectedEmptyEvidence headers compilation source admitted)
    (order : ∀ id callee arguments instantiation node, admitted id → source.lookupExpression? id = some node →
      node.form = .call callee arguments (.declaration instantiation) → Ordered compilation.plan instantiation)
    (ordinary : ContextualFields source locals compilation.owner admitted)
    (callerSelected : SourceCompilationPlan.exactSpecialization compilation.plan compilation.owner = .ok caller)
    (callerEvidence : Dynamic.EvidenceEnvironment)
    (selected : ∀ policy id node callee arguments instantiation, admitted id →
      source.lookupExpression? id = some node → node.form = .call callee arguments (.declaration instantiation) →
      caller.assumptions ≠ [] ∨ node.requirements ≠ [] →
      policy.projectType = SourceCoreCompatibleDataExpressions.projectType values.checked →
      (∀ child budget, (match policy.lowerSpecial? with
        | none => (Except.ok none : Except SourceCoreBasic.Error (Option SourceCoreBasic.LoweredExpr))
        | some lower => lower compilation child budget source scope id reasonAt) =
        SourceCoreEvidence.lowerWithProjector checkedProgram policy.projectType caller compilation child budget source scope id reasonAt policy.callables) →
      Nonempty (AuthenticatedSite (headers := headers) policy compilation source sourceContext scope reasonAt id node callerEvidence))
    (unique : NodeOccurrencesUnique source)
    (constructorValid : CompatibleExpressionInstantiationLaws.ConstructorLaw source sourceContext admitted)
    (fragmentValid : CompatibleExpressionInstantiationLaws.ConstructorLaw source sourceContext (CompatibleExpressionBuiltins.Syntax source))
    (selectedValid : SelectedDeclarationLaw headers compilation source sourceContext admitted)
    (declarations : CompatibleExpressionReads.ScopeDeclarations source scope sourceContext)
    (sourceSignatures : sourceContext.signatures = values.checked.signatures)
    (allowed : admitted id) (found : source.lookupExpression? id = some node)
    (typed : ExpressionHasType source sourceContext id node.type)
    (readPolicy : representation.expressions.readExpression = SourceCoreCompatibleDataExpressions.readExpression values.checked)
    (lowerPolicy : representation.expressions.lowerRead = SourceCoreCompatibleDataExpressions.lowerRead readFuel values)
    (leafPolicy : representation.expressions.leafLowerer = SourceCoreCompatibleDataExpressions.leafLowerer values)
    (projectPolicy : representation.expressions.projectType = SourceCoreCompatibleDataExpressions.projectType values.checked)
    (accepted : SourceCoreGeneralFunctions.lowerContextualExpression checkedProgram representation signatures locals parents assignments
      diagnostics compilation (some native) none skipInitializer fuel source scope id reasonAt = .ok lowered) :
    RuntimeExpressionsWith (some callerEvidence) headers compilation readFuel source sourceContext compilation.solvedRequirements reasonAt scope id lowered := by
  cases fuel with
  | zero => simp [SourceCoreGeneralFunctions.lowerContextualExpression] at accepted
  | succ fuel =>
    rw [SourceCoreGeneralFunctions.lowerContextualExpression.eq_def] at accepted
    dsimp only at accepted
    simp only [callerSelected, Except.mapError, bind, Except.bind, pure, Except.pure] at accepted
    refine tree_of_functions_at_runtime_evidence (some callerEvidence) admission coverage sourceTypes emptySelected order unique declarations sourceSignatures constructorValid fragmentValid selectedValid
      ?_ native [] rfl ordinary.fragment.coercions ordinary.coercions allowed found typed accepted
    refine ⟨⟨?_, ?_, lowerPolicy, leafPolicy⟩, ?_, ?_⟩
    · intro childId childTree child budget
      obtain ⟨childNode, childFound⟩ := fragment_has_node childTree
      dsimp only
      rw [contextualSource_fragment checkedProgram compilation.plan locals compilation.owner none ordinary.fragment childTree]
      simp only [bind, Except.bind, pure, Except.pure, childFound, ordinary.fragment.notInitializer _ childTree, Option.filter]
      rw [evidence_fragment checkedProgram _ caller compilation child budget scope reasonAt _ childTree childFound
        (ordinary.fragment.requirements _ _ childTree childFound) (ordinary.fragment.coercions _ _ childTree childFound)]
      cases childForm : childNode.form <;> simp only [childForm]
      case reference name resolution =>
        cases resolution <;> simp only
        case «local» binder =>
          rw [ordinary.fragment.localBinder _ _ _ _ childTree childFound childForm]
          rfl
    · intro childId childTree
      change (do
        let viewed ← SourceCoreGeneralFunctions.contextualSource checkedProgram compilation.plan locals compilation.owner none source childId
        representation.expressions.readExpression viewed childId) = _
      rw [contextualSource_fragment checkedProgram compilation.plan locals compilation.owner none ordinary.fragment childTree]
      simp only [bind, Except.bind, readPolicy]
    · intro childId childNode allowed childFound
      by_cases active : ∃ callee arguments instantiation,
          childNode.form = .call callee arguments (.declaration instantiation) ∧
            (caller.assumptions ≠ [] ∨ childNode.requirements ≠ [])
      · right
        refine ⟨callerEvidence, rfl, ?_⟩
        obtain ⟨callee, arguments, instantiation, form, active⟩ := active
        refine selected _ childId childNode callee arguments instantiation allowed childFound form active ?_ ?_
        · exact projectPolicy
        intro child budget
        dsimp only
        rw [contextualSource_admitted_fields checkedProgram compilation.plan locals compilation.owner admission ordinary.fragment allowed childFound]
        simp only [bind, Except.bind, pure, Except.pure, childFound, ordinary.notInitializer _ allowed, Option.filter]
        cases actual : SourceCoreEvidence.lowerWithProjector checkedProgram _ caller compilation child budget source scope childId reasonAt _ with
        | error error => rfl
        | ok result => cases result <;> simp only [form]
      · left
        intro child budget
        dsimp only
        rw [contextualSource_admitted_fields checkedProgram compilation.plan locals compilation.owner admission ordinary.fragment allowed childFound]
        simp only [bind, Except.bind, pure, Except.pure, childFound, ordinary.notInitializer _ allowed, Option.filter]
        have inactive : ∀ callee arguments instantiation,
            childNode.form = .call callee arguments (.declaration instantiation) →
            caller.assumptions = [] ∧ childNode.requirements = [] := by
          intro callee arguments instantiation form
          by_cases closed : caller.assumptions = []
          · refine ⟨closed, ?_⟩
            exact Classical.byContradiction (fun requirements => active ⟨callee, arguments, instantiation, form, Or.inr requirements⟩)
          · exact False.elim (active ⟨callee, arguments, instantiation, form, Or.inl closed⟩)
        rw [evidence_inactive checkedProgram _ caller compilation child budget scope reasonAt _ admission ordinary inactive allowed childFound]
        cases childForm : childNode.form <;> simp only [childForm]
        case reference name resolution =>
          cases resolution <;> simp only
          case «local» binder =>
            rw [ordinary.localBinder _ _ _ _ allowed childFound childForm]
            rfl
    · intro childId allowed
      obtain ⟨childNode, childFound⟩ := admission.found _ allowed
      change (do
        let viewed ← SourceCoreGeneralFunctions.contextualSource checkedProgram compilation.plan locals compilation.owner none source childId
        representation.expressions.readExpression viewed childId) = _
      rw [contextualSource_admitted_fields checkedProgram compilation.plan locals compilation.owner admission ordinary.fragment allowed childFound]
      simp only [bind, Except.bind, readPolicy]


theorem tree_of_contextual_prepared
    {compiled : SourceCoreUnifiedCompilation.Compiled} {representation : SourceCoreGeneralFunctions.Representation}
    {signatures : ProgramSignatures} {locals : SourceCoreLocalPolymorphism.Catalog}
    {parents : List SourceCoreLocalEvidence.Prepared} {assignments : SourceCoreAssignmentFaultSites.Table}
    {diagnostics : SourceCoreDataPlaceFaultSites.Program} {native : SourceCoreGeneralFunctions.CallableContext}
    {skipInitializer : Option ExpressionId} {fuel readFuel : Nat}
    {scope : Scope} {id : ExpressionId} {node : ExpressionNode}
    {reasonAt : ExpressionId → Word} {lowered : SourceCoreBasic.LoweredExpr}
    {sourceContext : SourceSemantics.Context} {admitted : ExpressionId → Prop}
    {caller : SourceSpecialization.SpecializedFunction}
    (callerPrepared : RecursiveNamedPublicSpecializationMeaning.Prepared compiled caller)
    (admission : RuntimeAdmission caller.function.typedBody admitted) (coverage : ReachedCoverage headers compilation caller.function.typedBody admitted)
    (sourceTypes : RecursiveNamedCallEvidenceHeads.SourceTypes headers sourceContext)
    (emptySelected : SelectedEmptyEvidence headers compilation caller.function.typedBody admitted)
    (order : ∀ id callee arguments instantiation node, admitted id → caller.function.typedBody.lookupExpression? id = some node →
      node.form = .call callee arguments (.declaration instantiation) → Ordered compilation.plan instantiation)
    (ordinary : ContextualFields caller.function.typedBody locals compilation.owner admitted)
    (callerSelected : SourceCompilationPlan.exactSpecialization compilation.plan compilation.owner = .ok caller)
    (plan : compilation.plan = base.plan)
    (globals : compilation.globals = compiled.indexed.base.globals)
    (signaturesEq : sourceContext.signatures = compiled.sourceProgram.signatures)
    (programSignatures : sourceContext.signatures = program.signatures)
    (ledger : sourceContext.solvedRequirements = caller.function.solvedRequirements)
    (assumptions : ∀ predicate, predicate ∈ caller.assumptions → predicate ∈ sourceContext.assumptions)
    (preparedCoverage : ∀ (policy : SourceCoreFunctions.Policy) id node callee arguments instantiation,
      admitted id → caller.function.typedBody.lookupExpression? id = some node →
      node.form = .call callee arguments (.declaration instantiation) →
      ∀ child budget output,
      ∀ receipt : CallableCoercionExpressionCertificates.Direct compiled.sourceProgram policy.projectType caller compilation
        child budget caller.function.typedBody scope id callee arguments instantiation reasonAt policy.callables node output,
      ∃ header, header ∈ headers ∧ Nonempty (PreparedTarget receipt header))
    (unique : NodeOccurrencesUnique caller.function.typedBody)
    (constructorValid : CompatibleExpressionInstantiationLaws.ConstructorLaw caller.function.typedBody sourceContext admitted)
    (fragmentValid : CompatibleExpressionInstantiationLaws.ConstructorLaw caller.function.typedBody sourceContext (CompatibleExpressionBuiltins.Syntax caller.function.typedBody))
    (selectedValid : SelectedDeclarationLaw headers compilation caller.function.typedBody sourceContext admitted)
    (declarations : CompatibleExpressionReads.ScopeDeclarations caller.function.typedBody scope sourceContext)
    (sourceSignatures : sourceContext.signatures = values.checked.signatures)
    (allowed : admitted id) (found : caller.function.typedBody.lookupExpression? id = some node)
    (typed : ExpressionHasType caller.function.typedBody sourceContext id node.type)
    (readPolicy : representation.expressions.readExpression = SourceCoreCompatibleDataExpressions.readExpression values.checked)
    (lowerPolicy : representation.expressions.lowerRead = SourceCoreCompatibleDataExpressions.lowerRead readFuel values)
    (leafPolicy : representation.expressions.leafLowerer = SourceCoreCompatibleDataExpressions.leafLowerer values)
    (projectPolicy : representation.expressions.projectType = SourceCoreCompatibleDataExpressions.projectType values.checked)
    (accepted : SourceCoreGeneralFunctions.lowerContextualExpression compiled.sourceProgram representation signatures locals parents assignments
      diagnostics compilation (some native) none skipInitializer fuel caller.function.typedBody scope id reasonAt = .ok lowered) :
    RuntimeExpressionsWith (some callerPrepared.view.evidence) headers compilation readFuel caller.function.typedBody sourceContext compilation.solvedRequirements reasonAt scope id lowered := by
  apply tree_of_contextual_at_runtime_evidence admission coverage sourceTypes emptySelected order ordinary callerSelected
    callerPrepared.view.evidence ?_ unique constructorValid fragmentValid selectedValid declarations sourceSignatures
    allowed found typed readPolicy lowerPolicy leafPolicy projectPolicy accepted
  intro policy childId childNode callee arguments instantiation allowed found form active project hook
  exact AuthenticatedSite.of_prepared callerPrepared form active project hook plan globals signaturesEq
    programSignatures ledger assumptions (preparedCoverage policy childId childNode callee arguments instantiation allowed found form)

theorem tree_of_contextual_at_runtime_admission
    {checkedProgram : CheckedProgram} {representation : SourceCoreGeneralFunctions.Representation}
    {signatures : ProgramSignatures} {locals : SourceCoreLocalPolymorphism.Catalog}
    {parents : List SourceCoreLocalEvidence.Prepared} {assignments : SourceCoreAssignmentFaultSites.Table}
    {diagnostics : SourceCoreDataPlaceFaultSites.Program} {native : SourceCoreGeneralFunctions.CallableContext}
    {skipInitializer : Option ExpressionId} {fuel readFuel : Nat}
    {source : TypedSource} {scope : Scope} {id : ExpressionId} {node : ExpressionNode}
    {reasonAt : ExpressionId → Word} {lowered : SourceCoreBasic.LoweredExpr}
    {sourceContext : SourceSemantics.Context} {admitted : ExpressionId → Prop}
    {caller : SourceSpecialization.SpecializedFunction}
    (admission : RuntimeAdmission source admitted) (coverage : ReachedCoverage headers compilation source admitted)
    (sourceTypes : SourceTypes headers sourceContext)
    (order : ∀ id callee arguments instantiation node, admitted id → source.lookupExpression? id = some node →
      node.form = .call callee arguments (.declaration instantiation) → Ordered compilation.plan instantiation)
    (ordinary : Ordinary source locals compilation.owner admitted)
    (callerSelected : SourceCompilationPlan.exactSpecialization compilation.plan compilation.owner = .ok caller)
    (callerClosed : caller.assumptions = [])
    (unique : NodeOccurrencesUnique source)
    (constructorValid : CompatibleExpressionInstantiationLaws.ConstructorLaw source sourceContext admitted)
    (fragmentValid : CompatibleExpressionInstantiationLaws.ConstructorLaw source sourceContext (CompatibleExpressionBuiltins.Syntax source))
    (selectedValid : SelectedDeclarationLaw headers compilation source sourceContext admitted)
    (declarations : CompatibleExpressionReads.ScopeDeclarations source scope sourceContext)
    (sourceSignatures : sourceContext.signatures = values.checked.signatures)
    (allowed : admitted id) (found : source.lookupExpression? id = some node)
    (typed : ExpressionHasType source sourceContext id node.type)
    (readPolicy : representation.expressions.readExpression = SourceCoreCompatibleDataExpressions.readExpression values.checked)
    (lowerPolicy : representation.expressions.lowerRead = SourceCoreCompatibleDataExpressions.lowerRead readFuel values)
    (leafPolicy : representation.expressions.leafLowerer = SourceCoreCompatibleDataExpressions.leafLowerer values)
    (accepted : SourceCoreGeneralFunctions.lowerContextualExpression checkedProgram representation signatures locals parents assignments
      diagnostics compilation (some native) none skipInitializer fuel source scope id reasonAt = .ok lowered) :
    RuntimeExpressions headers compilation readFuel source sourceContext compilation.solvedRequirements reasonAt scope id lowered := by
  cases fuel with
  | zero => simp [SourceCoreGeneralFunctions.lowerContextualExpression] at accepted
  | succ fuel =>
    rw [SourceCoreGeneralFunctions.lowerContextualExpression.eq_def] at accepted
    dsimp only at accepted
    simp only [callerSelected, Except.mapError, bind, Except.bind, pure, Except.pure] at accepted
    refine tree_of_functions_at_runtime_admission admission coverage sourceTypes order unique declarations sourceSignatures constructorValid fragmentValid selectedValid
      ?_ native [] rfl ordinary.fragment.coercions ordinary.coercions allowed found typed accepted
    refine ⟨⟨?_, ?_, lowerPolicy, leafPolicy⟩, ?_, ?_⟩
    · intro childId childTree child budget
      obtain ⟨childNode, childFound⟩ := fragment_has_node childTree
      dsimp only
      rw [contextualSource_fragment checkedProgram compilation.plan locals compilation.owner none ordinary.fragment childTree]
      simp only [bind, Except.bind, pure, Except.pure, childFound, ordinary.fragment.notInitializer _ childTree, Option.filter]
      rw [evidence_fragment checkedProgram _ caller compilation child budget scope reasonAt _ childTree childFound
        (ordinary.fragment.requirements _ _ childTree childFound) (ordinary.fragment.coercions _ _ childTree childFound)]
      cases childForm : childNode.form <;> simp only [childForm]
      case reference name resolution =>
        cases resolution <;> simp only
        case «local» binder =>
          rw [ordinary.fragment.localBinder _ _ _ _ childTree childFound childForm]
          rfl
    · intro childId childTree
      change (do
        let viewed ← SourceCoreGeneralFunctions.contextualSource checkedProgram compilation.plan locals compilation.owner none source childId
        representation.expressions.readExpression viewed childId) = _
      rw [contextualSource_fragment checkedProgram compilation.plan locals compilation.owner none ordinary.fragment childTree]
      simp only [bind, Except.bind, readPolicy]
    · intro childId allowed child budget
      have childFound := admission.found _ allowed
      obtain ⟨childNode, childFound⟩ := childFound
      dsimp only
      rw [contextualSource_admitted_runtime checkedProgram compilation.plan locals compilation.owner admission ordinary allowed childFound]
      simp only [bind, Except.bind, pure, Except.pure, childFound, ordinary.notInitializer _ allowed, Option.filter]
      rw [evidence_admitted_runtime checkedProgram _ caller compilation child budget scope reasonAt _ admission ordinary callerClosed allowed childFound]
      cases childForm : childNode.form <;> simp only [childForm]
      case reference name resolution =>
        cases resolution <;> simp only
        case «local» binder =>
          rw [ordinary.localBinder _ _ _ _ allowed childFound childForm]
          rfl
    · intro childId allowed
      obtain ⟨childNode, childFound⟩ := admission.found _ allowed
      change (do
        let viewed ← SourceCoreGeneralFunctions.contextualSource checkedProgram compilation.plan locals compilation.owner none source childId
        representation.expressions.readExpression viewed childId) = _
      rw [contextualSource_admitted_runtime checkedProgram compilation.plan locals compilation.owner admission ordinary allowed childFound]
      simp only [bind, Except.bind, readPolicy]

/-- Original admission keeps its former public contextual API. -/
theorem tree_of_contextual_at_runtime
    {checkedProgram : CheckedProgram} {representation : SourceCoreGeneralFunctions.Representation}
    {signatures : ProgramSignatures} {locals : SourceCoreLocalPolymorphism.Catalog}
    {parents : List SourceCoreLocalEvidence.Prepared} {assignments : SourceCoreAssignmentFaultSites.Table}
    {diagnostics : SourceCoreDataPlaceFaultSites.Program} {native : SourceCoreGeneralFunctions.CallableContext}
    {skipInitializer : Option ExpressionId} {fuel readFuel : Nat}
    {source : TypedSource} {scope : Scope} {id : ExpressionId} {node : ExpressionNode}
    {reasonAt : ExpressionId → Word} {lowered : SourceCoreBasic.LoweredExpr}
    {sourceContext : SourceSemantics.Context} {admitted : ExpressionId → Prop}
    {caller : SourceSpecialization.SpecializedFunction}
    (admission : Admission source admitted) (coverage : ReachedCoverage headers compilation source admitted)
    (sourceTypes : SourceTypes headers sourceContext)
    (order : ∀ id callee arguments instantiation node, admitted id → source.lookupExpression? id = some node →
      node.form = .call callee arguments (.declaration instantiation) → Ordered compilation.plan instantiation)
    (ordinary : Ordinary source locals compilation.owner admitted)
    (callerSelected : SourceCompilationPlan.exactSpecialization compilation.plan compilation.owner = .ok caller)
    (callerClosed : caller.assumptions = [])
    (unique : NodeOccurrencesUnique source)
    (constructorValid : CompatibleExpressionInstantiationLaws.ConstructorLaw source sourceContext admitted)
    (fragmentValid : CompatibleExpressionInstantiationLaws.ConstructorLaw source sourceContext (CompatibleExpressionBuiltins.Syntax source))
    (selectedValid : SelectedDeclarationLaw headers compilation source sourceContext admitted)
    (declarations : CompatibleExpressionReads.ScopeDeclarations source scope sourceContext)
    (sourceSignatures : sourceContext.signatures = values.checked.signatures)
    (allowed : admitted id) (found : source.lookupExpression? id = some node)
    (typed : ExpressionHasType source sourceContext id node.type)
    (readPolicy : representation.expressions.readExpression = SourceCoreCompatibleDataExpressions.readExpression values.checked)
    (lowerPolicy : representation.expressions.lowerRead = SourceCoreCompatibleDataExpressions.lowerRead readFuel values)
    (leafPolicy : representation.expressions.leafLowerer = SourceCoreCompatibleDataExpressions.leafLowerer values)
    (accepted : SourceCoreGeneralFunctions.lowerContextualExpression checkedProgram representation signatures locals parents assignments
      diagnostics compilation (some native) none skipInitializer fuel source scope id reasonAt = .ok lowered) :
    RuntimeExpressions headers compilation readFuel source sourceContext compilation.solvedRequirements reasonAt scope id lowered := by
  exact tree_of_contextual_at_runtime_admission admission.toRuntime coverage sourceTypes order ordinary callerSelected callerClosed unique
    constructorValid fragmentValid selectedValid declarations sourceSignatures allowed found typed readPolicy lowerPolicy leafPolicy accepted

/-- Original contextual API retains its exact former type by projection. -/
theorem tree_of_contextual_at
    {checkedProgram : CheckedProgram} {representation : SourceCoreGeneralFunctions.Representation}
    {signatures : ProgramSignatures} {locals : SourceCoreLocalPolymorphism.Catalog}
    {parents : List SourceCoreLocalEvidence.Prepared} {assignments : SourceCoreAssignmentFaultSites.Table}
    {diagnostics : SourceCoreDataPlaceFaultSites.Program} {native : SourceCoreGeneralFunctions.CallableContext}
    {skipInitializer : Option ExpressionId} {fuel readFuel : Nat}
    {source : TypedSource} {scope : Scope} {id : ExpressionId} {node : ExpressionNode}
    {reasonAt : ExpressionId → Word} {lowered : SourceCoreBasic.LoweredExpr}
    {sourceContext : SourceSemantics.Context} {admitted : ExpressionId → Prop}
    {caller : SourceSpecialization.SpecializedFunction}
    (admission : Admission source admitted) (coverage : ReachedCoverage headers compilation source admitted)
    (sourceTypes : SourceTypes headers sourceContext)
    (order : ∀ id callee arguments instantiation node, admitted id → source.lookupExpression? id = some node →
      node.form = .call callee arguments (.declaration instantiation) → Ordered compilation.plan instantiation)
    (ordinary : Ordinary source locals compilation.owner admitted)
    (callerSelected : SourceCompilationPlan.exactSpecialization compilation.plan compilation.owner = .ok caller)
    (callerClosed : caller.assumptions = [])
    (unique : NodeOccurrencesUnique source)
    (constructorValid : CompatibleExpressionInstantiationLaws.ConstructorLaw source sourceContext admitted)
    (fragmentValid : CompatibleExpressionInstantiationLaws.ConstructorLaw source sourceContext (CompatibleExpressionBuiltins.Syntax source))
    (selectedValid : SelectedDeclarationLaw headers compilation source sourceContext admitted)
    (declarations : CompatibleExpressionReads.ScopeDeclarations source scope sourceContext)
    (sourceSignatures : sourceContext.signatures = values.checked.signatures)
    (allowed : admitted id) (found : source.lookupExpression? id = some node)
    (typed : ExpressionHasType source sourceContext id node.type)
    (readPolicy : representation.expressions.readExpression = SourceCoreCompatibleDataExpressions.readExpression values.checked)
    (lowerPolicy : representation.expressions.lowerRead = SourceCoreCompatibleDataExpressions.lowerRead readFuel values)
    (leafPolicy : representation.expressions.leafLowerer = SourceCoreCompatibleDataExpressions.leafLowerer values)
    (accepted : SourceCoreGeneralFunctions.lowerContextualExpression checkedProgram representation signatures locals parents assignments
      diagnostics compilation (some native) none skipInitializer fuel source scope id reasonAt = .ok lowered) :
    Expressions headers compilation readFuel source sourceContext compilation.solvedRequirements reasonAt scope id lowered := by
  exact (tree_of_contextual_at_runtime admission coverage sourceTypes order ordinary callerSelected callerClosed unique
    constructorValid fragmentValid selectedValid declarations sourceSignatures allowed found typed readPolicy lowerPolicy leafPolicy accepted).choose

/-- Preserve the former whole-inventory interface as a restriction. -/
theorem tree_of_contextual_with_selected_validity
    {checkedProgram : CheckedProgram} {representation : SourceCoreGeneralFunctions.Representation}
    {signatures : ProgramSignatures} {locals : SourceCoreLocalPolymorphism.Catalog}
    {parents : List SourceCoreLocalEvidence.Prepared} {assignments : SourceCoreAssignmentFaultSites.Table}
    {diagnostics : SourceCoreDataPlaceFaultSites.Program} {native : SourceCoreGeneralFunctions.CallableContext}
    {skipInitializer : Option ExpressionId} {fuel readFuel : Nat}
    {source : TypedSource} {scope : Scope} {id : ExpressionId} {node : ExpressionNode}
    {reasonAt : ExpressionId → Word} {lowered : SourceCoreBasic.LoweredExpr}
    {sourceContext : SourceSemantics.Context} {admitted : ExpressionId → Prop}
    {caller : SourceSpecialization.SpecializedFunction}
    (admission : Admission source admitted) (coverage : Coverage headers compilation)
    (sourceTypes : SourceTypes headers sourceContext)
    (order : ∀ id callee arguments instantiation node, admitted id → source.lookupExpression? id = some node →
      node.form = .call callee arguments (.declaration instantiation) → Ordered compilation.plan instantiation)
    (ordinary : Ordinary source locals compilation.owner admitted)
    (callerSelected : SourceCompilationPlan.exactSpecialization compilation.plan compilation.owner = .ok caller)
    (callerClosed : caller.assumptions = [])
    (unique : NodeOccurrencesUnique source)
    (constructorValid : CompatibleExpressionInstantiationLaws.ConstructorLaw source sourceContext admitted)
    (fragmentValid : CompatibleExpressionInstantiationLaws.ConstructorLaw source sourceContext (CompatibleExpressionBuiltins.Syntax source))
    (selectedValid : SelectedDeclarationLaw headers compilation source sourceContext admitted)
    (declarations : CompatibleExpressionReads.ScopeDeclarations source scope sourceContext)
    (sourceSignatures : sourceContext.signatures = values.checked.signatures)
    (allowed : admitted id) (found : source.lookupExpression? id = some node)
    (typed : ExpressionHasType source sourceContext id node.type)
    (readPolicy : representation.expressions.readExpression = SourceCoreCompatibleDataExpressions.readExpression values.checked)
    (lowerPolicy : representation.expressions.lowerRead = SourceCoreCompatibleDataExpressions.lowerRead readFuel values)
    (leafPolicy : representation.expressions.leafLowerer = SourceCoreCompatibleDataExpressions.leafLowerer values)
    (accepted : SourceCoreGeneralFunctions.lowerContextualExpression checkedProgram representation signatures locals parents assignments
      diagnostics compilation (some native) none skipInitializer fuel source scope id reasonAt = .ok lowered) :
    Expressions headers compilation readFuel source sourceContext compilation.solvedRequirements reasonAt scope id lowered := by
  exact tree_of_contextual_at admission coverage.restrict sourceTypes order ordinary callerSelected callerClosed
    unique constructorValid fragmentValid selectedValid declarations sourceSignatures allowed found typed readPolicy lowerPolicy leafPolicy accepted

/-- Preserve the original all-admitted-site interface as a restriction adapter. -/
theorem tree_of_contextual_with_validity
    {checkedProgram : CheckedProgram} {representation : SourceCoreGeneralFunctions.Representation}
    {signatures : ProgramSignatures} {locals : SourceCoreLocalPolymorphism.Catalog}
    {parents : List SourceCoreLocalEvidence.Prepared} {assignments : SourceCoreAssignmentFaultSites.Table}
    {diagnostics : SourceCoreDataPlaceFaultSites.Program} {native : SourceCoreGeneralFunctions.CallableContext}
    {skipInitializer : Option ExpressionId} {fuel readFuel : Nat}
    {source : TypedSource} {scope : Scope} {id : ExpressionId} {node : ExpressionNode}
    {reasonAt : ExpressionId → Word} {lowered : SourceCoreBasic.LoweredExpr}
    {sourceContext : SourceSemantics.Context} {admitted : ExpressionId → Prop}
    {caller : SourceSpecialization.SpecializedFunction}
    (admission : Admission source admitted) (coverage : Coverage headers compilation)
    (sourceTypes : SourceTypes headers sourceContext)
    (order : ∀ id callee arguments instantiation node, admitted id → source.lookupExpression? id = some node →
      node.form = .call callee arguments (.declaration instantiation) → Ordered compilation.plan instantiation)
    (ordinary : Ordinary source locals compilation.owner admitted)
    (callerSelected : SourceCompilationPlan.exactSpecialization compilation.plan compilation.owner = .ok caller)
    (callerClosed : caller.assumptions = [])
    (unique : NodeOccurrencesUnique source)
    (constructorValid : CompatibleExpressionInstantiationLaws.ConstructorLaw source sourceContext admitted)
    (fragmentValid : CompatibleExpressionInstantiationLaws.ConstructorLaw source sourceContext (CompatibleExpressionBuiltins.Syntax source))
    (declarationValid : CompatibleExpressionInstantiationLaws.DeclarationLaw source sourceContext admitted)
    (declarations : CompatibleExpressionReads.ScopeDeclarations source scope sourceContext)
    (sourceSignatures : sourceContext.signatures = values.checked.signatures)
    (allowed : admitted id) (found : source.lookupExpression? id = some node)
    (typed : ExpressionHasType source sourceContext id node.type)
    (readPolicy : representation.expressions.readExpression = SourceCoreCompatibleDataExpressions.readExpression values.checked)
    (lowerPolicy : representation.expressions.lowerRead = SourceCoreCompatibleDataExpressions.lowerRead readFuel values)
    (leafPolicy : representation.expressions.leafLowerer = SourceCoreCompatibleDataExpressions.leafLowerer values)
    (accepted : SourceCoreGeneralFunctions.lowerContextualExpression checkedProgram representation signatures locals parents assignments
      diagnostics compilation (some native) none skipInitializer fuel source scope id reasonAt = .ok lowered) :
    Expressions headers compilation readFuel source sourceContext compilation.solvedRequirements reasonAt scope id lowered := by
  exact tree_of_contextual_with_selected_validity (checkedProgram := checkedProgram)
    (representation := representation) (signatures := signatures) (locals := locals) (parents := parents)
    (assignments := assignments) (diagnostics := diagnostics) (native := native)
    (skipInitializer := skipInitializer) (fuel := fuel) (readFuel := readFuel) (source := source) (scope := scope)
    (id := id) (node := node) (reasonAt := reasonAt) (lowered := lowered) (sourceContext := sourceContext)
    (admitted := admitted) (caller := caller) (admission := admission) (coverage := coverage)
    (sourceTypes := sourceTypes) (order := order) (ordinary := ordinary) (callerSelected := callerSelected)
    (callerClosed := callerClosed) (unique := unique) (constructorValid := constructorValid)
    (fragmentValid := fragmentValid) (selectedValid := SelectedDeclarationLaw.of_declaration declarationValid)
    (declarations := declarations) (sourceSignatures := sourceSignatures) (allowed := allowed) (found := found)
    (typed := typed) (readPolicy := readPolicy) (lowerPolicy := lowerPolicy) (leafPolicy := leafPolicy)
    (accepted := accepted)

/-- Compatibility with the former false residual scope. -/
theorem tree_of_contextual
    {checkedProgram : CheckedProgram} {representation : SourceCoreGeneralFunctions.Representation}
    {signatures : ProgramSignatures} {locals : SourceCoreLocalPolymorphism.Catalog}
    {parents : List SourceCoreLocalEvidence.Prepared} {assignments : SourceCoreAssignmentFaultSites.Table}
    {diagnostics : SourceCoreDataPlaceFaultSites.Program} {native : SourceCoreGeneralFunctions.CallableContext}
    {skipInitializer : Option ExpressionId} {fuel readFuel : Nat}
    {source : TypedSource} {scope : Scope} {id : ExpressionId} {node : ExpressionNode}
    {reasonAt : ExpressionId → Word} {lowered : SourceCoreBasic.LoweredExpr}
    {sourceContext : SourceSemantics.Context} {admitted : ExpressionId → Prop}
    {caller : SourceSpecialization.SpecializedFunction}
    (admission : Admission source admitted) (coverage : Coverage headers compilation)
    (sourceTypes : SourceTypes headers sourceContext)
    (order : ∀ id callee arguments instantiation node, admitted id → source.lookupExpression? id = some node →
      node.form = .call callee arguments (.declaration instantiation) → Ordered compilation.plan instantiation)
    (ordinary : Ordinary source locals compilation.owner admitted)
    (callerSelected : SourceCompilationPlan.exactSpecialization compilation.plan compilation.owner = .ok caller)
    (callerClosed : caller.assumptions = [])
    (unique : NodeOccurrencesUnique source)
    (closed : sourceContext.typeVariables = []) (residual : sourceContext.residualTypeVariables = false)
    (declarations : CompatibleExpressionReads.ScopeDeclarations source scope sourceContext)
    (sourceSignatures : sourceContext.signatures = values.checked.signatures)
    (allowed : admitted id) (found : source.lookupExpression? id = some node)
    (typed : ExpressionHasType source sourceContext id node.type)
    (readPolicy : representation.expressions.readExpression = SourceCoreCompatibleDataExpressions.readExpression values.checked)
    (lowerPolicy : representation.expressions.lowerRead = SourceCoreCompatibleDataExpressions.lowerRead readFuel values)
    (leafPolicy : representation.expressions.leafLowerer = SourceCoreCompatibleDataExpressions.leafLowerer values)
    (accepted : SourceCoreGeneralFunctions.lowerContextualExpression checkedProgram representation signatures locals parents assignments
      diagnostics compilation (some native) none skipInitializer fuel source scope id reasonAt = .ok lowered) :
    Expressions headers compilation readFuel source sourceContext compilation.solvedRequirements reasonAt scope id lowered := by
  exact tree_of_contextual_with_validity (checkedProgram := checkedProgram) (representation := representation)
    (signatures := signatures) (locals := locals) (parents := parents) (assignments := assignments)
    (diagnostics := diagnostics) (native := native) (skipInitializer := skipInitializer) (fuel := fuel)
    (readFuel := readFuel) (source := source) (scope := scope) (id := id) (node := node) (reasonAt := reasonAt)
    (lowered := lowered) (sourceContext := sourceContext) (admitted := admitted) (caller := caller)
    (admission := admission) (coverage := coverage) (sourceTypes := sourceTypes) (order := order)
    (ordinary := ordinary) (callerSelected := callerSelected) (callerClosed := callerClosed) (unique := unique)
    (constructorValid := CompatibleExpressionInstantiationLaws.ConstructorLaw.of_closed closed residual)
    (fragmentValid := CompatibleExpressionInstantiationLaws.ConstructorLaw.of_closed closed residual)
    (declarationValid := CompatibleExpressionInstantiationLaws.DeclarationLaw.of_closed closed residual)
    (declarations := declarations) (sourceSignatures := sourceSignatures) (allowed := allowed) (found := found)
    (typed := typed) (readPolicy := readPolicy) (lowerPolicy := lowerPolicy) (leafPolicy := leafPolicy)
    (accepted := accepted)




end Solcore.SourceSemantics.CoreLowering.RecursiveNamedExpressionCompilerCertificates
end

section
-- leanmerge: from Solcore.SourceSemantics.CoreLowering.RecursiveNamedCatalogProfileFactory
/-! Native body typing is supplied from the cached lambda at the actual entry.
The existing single compiler traversal supplies the same Tree and its precise
residual diagnostic predicate. Source syntax, child certificates, assignment
child native typing and residual diagnostic interpretation remain explicit.
No body execution or recursive meaning is stored in a receipt. -/
set_option autoImplicit false
namespace Solcore.SourceSemantics.CoreLowering.RecursiveNamedCatalogProfileFactory
open Core Frontend SourceInference GeneralHeap ReadOnly CompatiblePayload
open CallableAncestryPairedLookup RecursiveNamedCatalog RecursiveNamedCatalogInvocationBounds
open RecursiveNamedCatalogNativeContexts NativeExpressionContextSupport

variable {checked : Checked} {base : Base checked}
  {prepared : SourceCoreCallableIndexedAncestry.Prepared base} {values : ValuesContext}
  {ambient : AmbientDefinitions values.checked.catalog.definitions} {program : Program}
  {headers : Inventory prepared values ambient.definitions program}
  {header : Header prepared values ambient.definitions program}
  {compilation : SourceCoreFunctions.Context} {expressionSyntax : ExpressionId → Prop}
  {administrative : Core.Context} {diagnosticPolicy : AssignmentDiagnosticPolicy}

structure Receipt (diagnosticPolicy : AssignmentDiagnosticPolicy)
    (headers : Inventory prepared values ambient.definitions program)
    (header : Header prepared values ambient.definitions program)
    (compilation : SourceCoreFunctions.Context) (expressionSyntax : ExpressionId → Prop)
    (administrative : Core.Context) where
  accepted : SourceCoreLoops.lowerStatementsWithPolicy header.policy header.fuel header.function.source
    (bodyScope header) header.function.body header.output header.reasonAt header.fellThrough header.escaped = .ok header.body
  projection : values.checked.catalog.project header.function.resultType = .ok header.output
  flow : Expr
  generated : SourceCoreLoops.lowerFlowStatementsWithPolicy header.policy header.fuel header.function.source
    (bodyScope header) header.function.body header.output header.reasonAt true header.escaped = .ok flow
  extracted : GenericImperativeFor.DiagnosticExtraction diagnosticPolicy header.layouts header.owner header.active
    prepared.layout.frame header.globals header.onError values header.function.source expressionSyntax
    (fun context => Expressions headers compilation header.readFuel header.function.source context header.solved header.reasonAt)
    ambient.definitions administrative header.context (bodyScope header)
    (.statements true header.function.body) header.function.resultType header.output flow

/-- Interpret only the predicate of the returned extraction, rather than all
arbitrary receipts with the same code. -/
def Receipt.profile
    (initialValid : CompatibleExpressionLiterals.ContextValid header.solved header.context header.function.evidence)
    (receipt : Receipt diagnosticPolicy headers header compilation expressionSyntax administrative)
    {registry : SourceCoreRawMetadata.Registry} {faults : FunctionCalls.FaultRep}
    (interpreted : receipt.extracted.diagnostics registry faults) :
    ProfileFor diagnosticPolicy headers header compilation header.readFuel expressionSyntax administrative registry faults :=
  receipt.extracted.catalog_profile initialValid receipt.accepted receipt.projection receipt.generated interpreted

variable {locations : Locations} {functions : FunctionModel values.checked.catalog ambient}
  {registry : SourceCoreRawMetadata.Registry} {arguments : List Dynamic.Value} {before : Dynamic.Heap}
  {initialStore : Store} {initialMap : LocationMap} {initialWorld : StoreTyping}
  {actualContext : Core.Context} {actual : Environment} {ξ : Renaming} {frameLocation : Location}
  {current : CallableIndexedHistory.NativeFrame} {ghost : CallableIndexedHistory.GhostFrame}
  {invalidProjection : SourceCoreElaboration.ErrorSite → Resolved.LocalId → Word}
  {invalidOperand : SourceCoreElaboration.ErrorSite → Resolved.LocalId → Solcore.Syntax.ValueAssignOp → Word}
  {invalidUnary : SourceCoreElaboration.ErrorSite → Resolved.LocalId → Word}
  {missingDefault : SourceCoreElaboration.ErrorSite → Resolved.LocalId → TypeSystem.Ty → Word}

/-- Actual cached output typing and a checked support bound remove the whole
body/native-loop typing premise at this entry. All static child/source and
remaining diagnostic obligations are visible in this interface. -/
theorem extract_with_residual (residualMode : Bool) (diagnosticPolicy : AssignmentDiagnosticPolicy) {tracked : Bool}
    (factory : AssignmentDiagnosticOrigins.Factory tracked diagnosticPolicy header.function.source invalidOperand)
    (readPolicy : header.policy.readStatement = SourceCoreCompatibleDataExpressions.readStatement values.checked)
    (binderPolicy : ∀ scope binder, binder.scheme.quantified = [] →
      header.policy.lowerBinder header.function.source scope binder = SourceCoreCompatibleDataExpressions.lowerBinder values.checked header.function.source scope binder)
    (allocationPolicy : header.policy.sourceCells = some (SourceCoreCallableIndexedAllocationFrames.allocator prepared.layout.frame header.globals
      (header.layouts.allocatorAt header.owner header.active header.onError)))
    (expressions : ∀ sourceContext, sourceContext.typeVariables = [] → sourceContext.residualTypeVariables = residualMode →
      sourceContext.signatures = values.checked.signatures →
      ∀ {scope fuel id node lowered}, CompatibleExpressionReads.ScopeDeclarations header.function.source scope sourceContext → expressionSyntax id →
      header.function.source.lookupExpression? id = some node → ExpressionHasType header.function.source sourceContext id node.type →
      header.policy.lowerExpression fuel header.function.source scope id header.reasonAt = .ok lowered →
      (fun context => Expressions headers compilation header.readFuel header.function.source context header.solved header.reasonAt) sourceContext scope id lowered)
    (assignments : CompatibleAssignmentStatements.AssignmentPolicy header.policy values invalidProjection invalidOperand missingDefault)
    (unaryPolicy : CompatibleBitNotStatements.Policy header.policy values invalidProjection invalidUnary missingDefault)
    (assignmentExpressions : ∀ sourceContext scope fuel id lowered,
      sourceContext.typeVariables = [] → sourceContext.residualTypeVariables = residualMode →
      sourceContext.signatures = values.checked.signatures →
      CompatibleExpressionReads.ScopeDeclarations header.function.source scope sourceContext →
      expressionSyntax id → ∀ node, header.function.source.lookupExpression? id = some node →
      ExpressionHasType header.function.source sourceContext id node.type →
      header.policy.lowerExpression fuel header.function.source scope id header.reasonAt = .ok lowered →
        (fun context => Expressions headers compilation header.readFuel header.function.source context header.solved header.reasonAt) sourceContext scope id lowered ∧
        HasType (SourceCoreLocalCell.coreContext scope ++ (SourceCoreCompatibleCatalog.packTypes (header.bindings.map Prod.snd) :: administrative)) lowered.expression
          (LanguageResult.resultType lowered.type) ambient.definitions)
    (syntaxTree : GenericImperativeFor.Syntax header.function.source expressionSyntax header.context
      (.statements true header.function.body) header.function.resultType)
    (closed : header.context.typeVariables = []) (residual : header.context.residualTypeVariables = residualMode)
    (sourceSignatures : header.context.signatures = values.checked.signatures)
    (declarations : CompatibleExpressionReads.ScopeDeclarations header.function.source (bodyScope header) header.context)
    (projection : values.checked.catalog.project header.function.resultType = .ok header.output)
    (accepted : SourceCoreLoops.lowerStatementsWithPolicy header.policy header.fuel header.function.source
      (bodyScope header) header.function.body header.output header.reasonAt header.fellThrough header.escaped = .ok header.body)
    {suffix : Core.Context}
    (cachedTyped : HasType (base.globals.map (·.referenceType) ++ .cell prepared.layout.frame.type :: suffix)
      (.lambda header.named.signature.parameterType (LanguageResult.resultType header.named.signature.resultType) header.code)
      header.named.signature.functionType ambient.definitions)
    (support : supported (.lambda header.named.signature.parameterType
      (LanguageResult.resultType header.named.signature.resultType) header.code) (base.globals.length + 1) = true)
    (complete : Complete headers) (globals : header.globals = base.globals.length)
    (entry : BodyState headers locations 0 functions registry header arguments before initialStore initialMap initialWorld
      administrative actualContext actual ξ frameLocation current ghost) :
    Nonempty (Receipt diagnosticPolicy headers header compilation expressionSyntax
      (SourceCoreCompatibleCatalog.packTypes (header.bindings.map Prod.snd) :: administrative)) := by
  have typed := canonical_cached complete globals cachedTyped support entry
  obtain ⟨flow, generated, extracted, _⟩ := GenericImperativeFor.extraction_of_typed_body_with_residual residualMode diagnosticPolicy factory
    readPolicy binderPolicy allocationPolicy expressions assignments unaryPolicy header.unique assignmentExpressions
    syntaxTree closed residual sourceSignatures declarations projection accepted typed
  exact ⟨⟨accepted, projection, flow, generated, extracted⟩⟩

/-- Compatibility entry for the former closed residual scope. -/
theorem extract (diagnosticPolicy : AssignmentDiagnosticPolicy) {tracked : Bool}
    (factory : AssignmentDiagnosticOrigins.Factory tracked diagnosticPolicy header.function.source invalidOperand)
    (readPolicy : header.policy.readStatement = SourceCoreCompatibleDataExpressions.readStatement values.checked)
    (binderPolicy : ∀ scope binder, binder.scheme.quantified = [] →
      header.policy.lowerBinder header.function.source scope binder = SourceCoreCompatibleDataExpressions.lowerBinder values.checked header.function.source scope binder)
    (allocationPolicy : header.policy.sourceCells = some (SourceCoreCallableIndexedAllocationFrames.allocator prepared.layout.frame header.globals
      (header.layouts.allocatorAt header.owner header.active header.onError)))
    (expressions : ∀ sourceContext, sourceContext.typeVariables = [] → sourceContext.residualTypeVariables = false →
      sourceContext.signatures = values.checked.signatures →
      ∀ {scope fuel id node lowered}, CompatibleExpressionReads.ScopeDeclarations header.function.source scope sourceContext → expressionSyntax id →
      header.function.source.lookupExpression? id = some node → ExpressionHasType header.function.source sourceContext id node.type →
      header.policy.lowerExpression fuel header.function.source scope id header.reasonAt = .ok lowered →
      (fun context => Expressions headers compilation header.readFuel header.function.source context header.solved header.reasonAt) sourceContext scope id lowered)
    (assignments : CompatibleAssignmentStatements.AssignmentPolicy header.policy values invalidProjection invalidOperand missingDefault)
    (unaryPolicy : CompatibleBitNotStatements.Policy header.policy values invalidProjection invalidUnary missingDefault)
    (assignmentExpressions : ∀ sourceContext scope fuel id lowered,
      sourceContext.typeVariables = [] → sourceContext.residualTypeVariables = false →
      sourceContext.signatures = values.checked.signatures →
      CompatibleExpressionReads.ScopeDeclarations header.function.source scope sourceContext →
      expressionSyntax id → ∀ node, header.function.source.lookupExpression? id = some node →
      ExpressionHasType header.function.source sourceContext id node.type →
      header.policy.lowerExpression fuel header.function.source scope id header.reasonAt = .ok lowered →
        (fun context => Expressions headers compilation header.readFuel header.function.source context header.solved header.reasonAt) sourceContext scope id lowered ∧
        HasType (SourceCoreLocalCell.coreContext scope ++ (SourceCoreCompatibleCatalog.packTypes (header.bindings.map Prod.snd) :: administrative)) lowered.expression
          (LanguageResult.resultType lowered.type) ambient.definitions)
    (syntaxTree : GenericImperativeFor.Syntax header.function.source expressionSyntax header.context
      (.statements true header.function.body) header.function.resultType)
    (closed : header.context.typeVariables = []) (residual : header.context.residualTypeVariables = false)
    (sourceSignatures : header.context.signatures = values.checked.signatures)
    (declarations : CompatibleExpressionReads.ScopeDeclarations header.function.source (bodyScope header) header.context)
    (projection : values.checked.catalog.project header.function.resultType = .ok header.output)
    (accepted : SourceCoreLoops.lowerStatementsWithPolicy header.policy header.fuel header.function.source
      (bodyScope header) header.function.body header.output header.reasonAt header.fellThrough header.escaped = .ok header.body)
    {suffix : Core.Context}
    (cachedTyped : HasType (base.globals.map (·.referenceType) ++ .cell prepared.layout.frame.type :: suffix)
      (.lambda header.named.signature.parameterType (LanguageResult.resultType header.named.signature.resultType) header.code)
      header.named.signature.functionType ambient.definitions)
    (support : supported (.lambda header.named.signature.parameterType
      (LanguageResult.resultType header.named.signature.resultType) header.code) (base.globals.length + 1) = true)
    (complete : Complete headers) (globals : header.globals = base.globals.length)
    (entry : BodyState headers locations 0 functions registry header arguments before initialStore initialMap initialWorld
      administrative actualContext actual ξ frameLocation current ghost) :
    Nonempty (Receipt diagnosticPolicy headers header compilation expressionSyntax
      (SourceCoreCompatibleCatalog.packTypes (header.bindings.map Prod.snd) :: administrative)) := by
  exact extract_with_residual false (diagnosticPolicy := diagnosticPolicy) (tracked := tracked) (factory := factory)
    (readPolicy := readPolicy) (binderPolicy := binderPolicy) (allocationPolicy := allocationPolicy)
    (expressions := expressions) (assignments := assignments) (unaryPolicy := unaryPolicy)
    (assignmentExpressions := assignmentExpressions) (syntaxTree := syntaxTree) (closed := closed)
    (residual := residual) (sourceSignatures := sourceSignatures) (declarations := declarations)
    (projection := projection) (accepted := accepted) (suffix := suffix) (cachedTyped := cachedTyped)
    (support := support) (complete := complete) (globals := globals) (entry := entry)

/-- Use the real source declaration context; its residual flag is derived
from structural instantiation and the actual monomorphic parameters. -/
theorem extract_source (diagnosticPolicy : AssignmentDiagnosticPolicy) {tracked : Bool}
    (factory : AssignmentDiagnosticOrigins.Factory tracked diagnosticPolicy header.function.source invalidOperand)
    (readPolicy : header.policy.readStatement = SourceCoreCompatibleDataExpressions.readStatement values.checked)
    (binderPolicy : ∀ scope binder, binder.scheme.quantified = [] →
      header.policy.lowerBinder header.function.source scope binder = SourceCoreCompatibleDataExpressions.lowerBinder values.checked header.function.source scope binder)
    (allocationPolicy : header.policy.sourceCells = some (SourceCoreCallableIndexedAllocationFrames.allocator prepared.layout.frame header.globals
      (header.layouts.allocatorAt header.owner header.active header.onError)))
    (expressions : ∀ sourceContext, sourceContext.typeVariables = [] → sourceContext.residualTypeVariables = true →
      sourceContext.signatures = values.checked.signatures →
      ∀ {scope fuel id node lowered}, CompatibleExpressionReads.ScopeDeclarations header.function.source scope sourceContext → expressionSyntax id →
      header.function.source.lookupExpression? id = some node → ExpressionHasType header.function.source sourceContext id node.type →
      header.policy.lowerExpression fuel header.function.source scope id header.reasonAt = .ok lowered →
      (fun context => Expressions headers compilation header.readFuel header.function.source context header.solved header.reasonAt) sourceContext scope id lowered)
    (assignments : CompatibleAssignmentStatements.AssignmentPolicy header.policy values invalidProjection invalidOperand missingDefault)
    (unaryPolicy : CompatibleBitNotStatements.Policy header.policy values invalidProjection invalidUnary missingDefault)
    (assignmentExpressions : ∀ sourceContext scope fuel id lowered,
      sourceContext.typeVariables = [] → sourceContext.residualTypeVariables = true →
      sourceContext.signatures = values.checked.signatures →
      CompatibleExpressionReads.ScopeDeclarations header.function.source scope sourceContext →
      expressionSyntax id → ∀ node, header.function.source.lookupExpression? id = some node →
      ExpressionHasType header.function.source sourceContext id node.type →
      header.policy.lowerExpression fuel header.function.source scope id header.reasonAt = .ok lowered →
        (fun context => Expressions headers compilation header.readFuel header.function.source context header.solved header.reasonAt) sourceContext scope id lowered ∧
        HasType (SourceCoreLocalCell.coreContext scope ++ (SourceCoreCompatibleCatalog.packTypes (header.bindings.map Prod.snd) :: administrative)) lowered.expression
          (LanguageResult.resultType lowered.type) ambient.definitions)
    (syntaxTree : GenericImperativeFor.Syntax header.function.source expressionSyntax header.context
      (.statements true header.function.body) header.function.resultType)
    (sourceSignatures : header.context.signatures = values.checked.signatures)
    (declarations : CompatibleExpressionReads.ScopeDeclarations header.function.source (bodyScope header) header.context)
    (projection : values.checked.catalog.project header.function.resultType = .ok header.output)
    (accepted : SourceCoreLoops.lowerStatementsWithPolicy header.policy header.fuel header.function.source
      (bodyScope header) header.function.body header.output header.reasonAt header.fellThrough header.escaped = .ok header.body)
    {suffix : Core.Context}
    (cachedTyped : HasType (base.globals.map (·.referenceType) ++ .cell prepared.layout.frame.type :: suffix)
      (.lambda header.named.signature.parameterType (LanguageResult.resultType header.named.signature.resultType) header.code)
      header.named.signature.functionType ambient.definitions)
    (support : supported (.lambda header.named.signature.parameterType
      (LanguageResult.resultType header.named.signature.resultType) header.code) (base.globals.length + 1) = true)
    (complete : Complete headers) (globals : header.globals = base.globals.length)
    (entry : BodyState headers locations 0 functions registry header arguments before initialStore initialMap initialWorld
      administrative actualContext actual ξ frameLocation current ghost) :
    Nonempty (Receipt diagnosticPolicy headers header compilation expressionSyntax
      (SourceCoreCompatibleCatalog.packTypes (header.bindings.map Prod.snd) :: administrative)) := by
  exact extract_with_residual true (diagnosticPolicy := diagnosticPolicy) (tracked := tracked) (factory := factory)
    (readPolicy := readPolicy) (binderPolicy := binderPolicy) (allocationPolicy := allocationPolicy)
    (expressions := expressions) (assignments := assignments) (unaryPolicy := unaryPolicy)
    (assignmentExpressions := assignmentExpressions) (syntaxTree := syntaxTree)
    (closed := RecursiveNamedSourceContextFacts.header_typeVariables header)
    (residual := RecursiveNamedSourceContextFacts.header_residual header) (sourceSignatures := sourceSignatures)
    (declarations := declarations) (projection := projection) (accepted := accepted) (suffix := suffix)
    (cachedTyped := cachedTyped) (support := support) (complete := complete) (globals := globals) (entry := entry)

/-- A state-indexed returned receipt plus its own residual interpretation is
exactly the static provider consumed by mutual body induction. There is no
request for profiles at an unreachable arbitrary administrative context. -/
def Receipt.provider
    (initialValid : CompatibleExpressionLiterals.ContextValid header.solved header.context header.function.evidence)
    (receipts : ∀ {arguments before initialStore initialMap initialWorld administrative actualContext actual ξ frameLocation current ghost},
      BodyState headers locations 0 functions registry header arguments before initialStore initialMap initialWorld
        administrative actualContext actual ξ frameLocation current ghost →
      Receipt diagnosticPolicy headers header compilation expressionSyntax
        (SourceCoreCompatibleCatalog.packTypes (header.bindings.map Prod.snd) :: administrative))
    {faults : FunctionCalls.FaultRep}
    (interpreted : ∀ {arguments before initialStore initialMap initialWorld administrative actualContext actual ξ frameLocation current ghost}
      (entry : BodyState headers locations 0 functions registry header arguments before initialStore initialMap initialWorld
        administrative actualContext actual ξ frameLocation current ghost),
      (receipts entry).extracted.diagnostics registry faults)
    (entry : BodyState headers locations 0 functions registry header arguments before initialStore initialMap initialWorld
      administrative actualContext actual ξ frameLocation current ghost) :
    ProfileFor diagnosticPolicy headers header compilation header.readFuel expressionSyntax
      (SourceCoreCompatibleCatalog.packTypes (header.bindings.map Prod.snd) :: administrative) registry faults :=
  (receipts entry).profile initialValid (interpreted entry)

end Solcore.SourceSemantics.CoreLowering.RecursiveNamedCatalogProfileFactory
end

section
-- leanmerge: from Solcore.SourceSemantics.CoreLowering.RecursiveNamedAssignmentNativeCertificates
/-! Actual entry reference slots supply native typing for the existing
assignment-child callback. Source expression certificates remain independent;
no runtime expression/body law or new compiler traversal is introduced. -/
set_option autoImplicit false
namespace Solcore.SourceSemantics.CoreLowering.RecursiveNamedAssignmentNativeCertificates
open Core Frontend SourceInference GeneralHeap ReadOnly CompatiblePayload
open CallableAncestryPairedLookup RecursiveNamedCatalog RecursiveNamedCatalogInvocationBounds
open RecursiveNamedCatalogNativeContexts RecursiveNamedCatalogProfileFactory
open RecursiveNamedExpressionNativeTyping NativeExpressionContextSupport
open CompatibleExpressionScalarNativeTyping

variable {checked : Checked} {base : Base checked}
  {prepared : SourceCoreCallableIndexedAncestry.Prepared base} {values : ValuesContext}
  {ambient : AmbientDefinitions values.checked.catalog.definitions} {program : Program}
  {headers : Inventory prepared values ambient.definitions program} {locations : Locations}
  {functions : FunctionModel values.checked.catalog ambient} {registry : SourceCoreRawMetadata.Registry}
  {header : Header prepared values ambient.definitions program} {compilation : SourceCoreFunctions.Context}
  {arguments : List Dynamic.Value} {before : Dynamic.Heap} {initialStore : Store}
  {initialMap : LocationMap} {initialWorld : StoreTyping} {administrative actualContext : Core.Context}
  {actual : Environment} {ξ : Renaming} {frameLocation : Location}
  {current : CallableIndexedHistory.NativeFrame} {ghost : CallableIndexedHistory.GhostFrame}

/-- The administrative context is recovered from real canonical values and
its own typing derivation. All later lexical scopes prepend before these slots. -/
theorem entry_slots (prefixEq : compilation.administrativePrefix = 1)
    (entry : BodyState headers locations 0 functions registry header arguments before initialStore initialMap initialWorld
      administrative actualContext actual ξ frameLocation current ghost) :
    Slots headers compilation (SourceCoreCompatibleCatalog.packTypes (header.bindings.map Prod.snd) :: administrative) := by
  intro target member
  have found := entry.catalog.globals target member
  have types := entry.environments.runtime_hasTypes.type_tags
  change entry.canonical.map Value.type = SourceCoreLocalCell.coreContext (bodyScope header) ++
    SourceCoreCompatibleCatalog.packTypes (header.bindings.map Prod.snd) :: administrative at types
  have typed : (SourceCoreLocalCell.coreContext (bodyScope header) ++
      SourceCoreCompatibleCatalog.packTypes (header.bindings.map Prod.snd) :: administrative)[(bodyScope header).length + (0 + 1) + target.slot]? = some target.named.signature.referenceType := by
    rw [← types]
    simpa [bodyScope, List.getElem?_map, found, Value.type, SourceCoreCalls.Signature.referenceType, OptionalCell.referenceType] using
      congrArg (Option.map Value.type) found
  simpa [SourceCoreLocalCell.coreContext, List.getElem?_append, List.length_map,
    prefixEq, Nat.add_assoc] using typed

private theorem key_typed {source : TypedSource} {context : SourceSemantics.Context}
    {root leaf : TypeSystem.Ty} {projections : List PlaceProjection}
    (typed : SourceProjectionsHaveType source context root projections leaf)
    {id : ExpressionId} (member : id ∈ DataPlaceKeyOrder.sourceKeys projections) :
    ∃ type, ExpressionHasType source context id type := by
  induction projections generalizing root leaf with
  | nil => cases typed; cases member
  | cons projection projections ih =>
    cases typed with
    | index head rest =>
      rcases List.mem_cons.mp member with rfl | tail
      · exact ⟨_, head⟩
      · exact ih rest tail
    | member _ rest => exact ih rest member
    | element _ _ => cases member

/-- Only RHS and real ordered-key members are selected from source typing. -/
theorem assignment_child_source {source : TypedSource} {context : SourceSemantics.Context}
    {assignment : AssignmentResolution} {operator : Syntax.ValueAssignOp} {rhs id : ExpressionId}
    (unique : NodeOccurrencesUnique source)
    (typed : SourceAssignmentHasType source context assignment operator rhs)
    (member : id ∈ rhs :: DataPlaceKeyOrder.sourceKeys assignment.target.projections) :
    ∃ node, source.lookupExpression? id = some node ∧ ExpressionHasType source context id node.type := by
  have child : ∃ type, ExpressionHasType source context id type := by
    cases typed with
    | equal target right _ | wordCompound _ target right _ | fixedCompound _ target right _
    | shiftCompound _ target _ right _ _ =>
      rcases List.mem_cons.mp member with rfl | member
      · exact ⟨_, right⟩
      · cases target with
        | intro _ path _ => exact key_typed path member
  obtain ⟨type, typed⟩ := child
  obtain ⟨node, contains, same⟩ := typed.stored_type
  exact ⟨node, lookupExpression?_complete unique contains, same.symm ▸ typed⟩

variable {source : TypedSource} {context : SourceSemantics.Context} {scope : SourceCoreLocalCell.Scope}
  {solved : List SolvedRequirement} {reasonAt : ExpressionId → Word} {readFuel fuel : Nat}

/-- This finite callback types the actual RHS/key compiler outputs. Duplicate
key occurrences remain members of the original list, with no deduplication. -/
theorem assignment_children
    (shaped : CompatibleCatalogNominalCoverage.Shapes values.checked.signatures values.checked.catalog)
    (complete : CompatibleCatalogNominalCoverage.Complete values.checked.catalog)
    (slots : Slots headers compilation administrative)
    {assignment : AssignmentResolution} {operator : Syntax.ValueAssignOp} {rhs : ExpressionId}
    {expression : SourceCoreLoops.ExpressionLowerer}
    (unique : NodeOccurrencesUnique source)
    (typed : SourceAssignmentHasType source context assignment operator rhs)
    (expressions : ∀ id, id ∈ rhs :: DataPlaceKeyOrder.sourceKeys assignment.target.projections →
      ∀ node lowered, source.lookupExpression? id = some node → ExpressionHasType source context id node.type →
      expression fuel source scope id reasonAt = .ok lowered →
      Expressions headers compilation readFuel source context solved reasonAt scope id lowered) :
    ∀ id lowered, id ∈ rhs :: DataPlaceKeyOrder.sourceKeys assignment.target.projections →
      expression fuel source scope id reasonAt = .ok lowered → ∃ node,
      source.lookupExpression? id = some node ∧
      Expressions headers compilation readFuel source context solved reasonAt scope id lowered ∧
      HasType (SourceCoreLocalCell.coreContext scope ++ administrative) lowered.expression
        (LanguageResult.resultType lowered.type) ambient.definitions := by
  intro id lowered member generated
  obtain ⟨node, found, sourceTyped⟩ := assignment_child_source unique typed member
  have tree := expressions id member node lowered found sourceTyped generated
  exact ⟨node, found, tree, (tree_native_at shaped complete slots ambient.basePrefix tree).2⟩

variable {expressionSyntax : ExpressionId → Prop}
  {invalidProjection : SourceCoreElaboration.ErrorSite → Resolved.LocalId → Word}
  {invalidOperand : SourceCoreElaboration.ErrorSite → Resolved.LocalId → Syntax.ValueAssignOp → Word}
  {invalidUnary : SourceCoreElaboration.ErrorSite → Resolved.LocalId → Word}
  {missingDefault : SourceCoreElaboration.ErrorSite → Resolved.LocalId → TypeSystem.Ty → Word}

theorem extract_with_residual (residualMode : Bool) (diagnosticPolicy : AssignmentDiagnosticPolicy)
    {catalogSignatures : ProgramSignatures} {catalogFuel : Nat} {catalogTypes : List TypeSystem.Ty}
    {metadata : List SourceCoreCompatibleCatalog.Metadata} {limits : SourceCoreCompatibleCatalog.Limits} {contracts : Bool}
    (registered : SourceCoreCompatibleCatalog.prepare catalogSignatures catalogFuel catalogTypes metadata limits contracts = .ok values.checked)
    (prefixEq : compilation.administrativePrefix = 1) {tracked : Bool}
    (factory : AssignmentDiagnosticOrigins.Factory tracked diagnosticPolicy header.function.source invalidOperand)
    (readPolicy : header.policy.readStatement = SourceCoreCompatibleDataExpressions.readStatement values.checked)
    (binderPolicy : ∀ scope binder, binder.scheme.quantified = [] →
      header.policy.lowerBinder header.function.source scope binder = SourceCoreCompatibleDataExpressions.lowerBinder values.checked header.function.source scope binder)
    (allocationPolicy : header.policy.sourceCells = some (SourceCoreCallableIndexedAllocationFrames.allocator prepared.layout.frame header.globals
      (header.layouts.allocatorAt header.owner header.active header.onError)))
    (expressions : ∀ sourceContext, sourceContext.typeVariables = [] → sourceContext.residualTypeVariables = residualMode →
      sourceContext.signatures = values.checked.signatures →
      ∀ {scope fuel id node lowered}, CompatibleExpressionReads.ScopeDeclarations header.function.source scope sourceContext → expressionSyntax id →
      header.function.source.lookupExpression? id = some node → ExpressionHasType header.function.source sourceContext id node.type →
      header.policy.lowerExpression fuel header.function.source scope id header.reasonAt = .ok lowered →
      (fun context => Expressions headers compilation header.readFuel header.function.source context header.solved header.reasonAt) sourceContext scope id lowered)
    (assignments : CompatibleAssignmentStatements.AssignmentPolicy header.policy values invalidProjection invalidOperand missingDefault)
    (unaryPolicy : CompatibleBitNotStatements.Policy header.policy values invalidProjection invalidUnary missingDefault)
    (syntaxTree : GenericImperativeFor.Syntax header.function.source expressionSyntax header.context
      (.statements true header.function.body) header.function.resultType)
    (closed : header.context.typeVariables = []) (residual : header.context.residualTypeVariables = residualMode)
    (sourceSignatures : header.context.signatures = values.checked.signatures)
    (declarations : CompatibleExpressionReads.ScopeDeclarations header.function.source (bodyScope header) header.context)
    (projection : values.checked.catalog.project header.function.resultType = .ok header.output)
    (accepted : SourceCoreLoops.lowerStatementsWithPolicy header.policy header.fuel header.function.source
      (bodyScope header) header.function.body header.output header.reasonAt header.fellThrough header.escaped = .ok header.body)
    {suffix : Core.Context}
    (cachedTyped : HasType (base.globals.map (·.referenceType) ++ .cell prepared.layout.frame.type :: suffix)
      (.lambda header.named.signature.parameterType (LanguageResult.resultType header.named.signature.resultType) header.code)
      header.named.signature.functionType ambient.definitions)
    (support : supported (.lambda header.named.signature.parameterType
      (LanguageResult.resultType header.named.signature.resultType) header.code) (base.globals.length + 1) = true)
    (complete : Complete headers) (globals : header.globals = base.globals.length)
    (entry : BodyState headers locations 0 functions registry header arguments before initialStore initialMap initialWorld
      administrative actualContext actual ξ frameLocation current ghost) :
    Nonempty (Receipt diagnosticPolicy headers header compilation expressionSyntax
      (SourceCoreCompatibleCatalog.packTypes (header.bindings.map Prod.snd) :: administrative)) := by
  have shaped := CompatibleCatalogNominalCoverage.prepare_shapes registered
  rw [← SourceCoreCompatibleCatalog.prepare_signatures registered] at shaped
  have completeCatalog := CompatibleCatalogNominalCoverage.prepare_complete registered
  have slots := entry_slots prefixEq entry
  apply RecursiveNamedCatalogProfileFactory.extract_with_residual residualMode diagnosticPolicy factory readPolicy binderPolicy allocationPolicy
    expressions assignments unaryPolicy ?_ syntaxTree closed residual sourceSignatures declarations projection accepted
    cachedTyped support complete globals entry
  intro sourceContext scope fuel id lowered closed residual signatures declarations syntaxTree node found typed generated
  have tree := expressions sourceContext closed residual signatures declarations syntaxTree found typed generated
  exact ⟨tree, (tree_native_at shaped completeCatalog slots ambient.basePrefix tree).2⟩

/-- Compatibility entry for the former closed residual scope. -/
theorem extract (diagnosticPolicy : AssignmentDiagnosticPolicy)
    {catalogSignatures : ProgramSignatures} {catalogFuel : Nat} {catalogTypes : List TypeSystem.Ty}
    {metadata : List SourceCoreCompatibleCatalog.Metadata} {limits : SourceCoreCompatibleCatalog.Limits} {contracts : Bool}
    (registered : SourceCoreCompatibleCatalog.prepare catalogSignatures catalogFuel catalogTypes metadata limits contracts = .ok values.checked)
    (prefixEq : compilation.administrativePrefix = 1) {tracked : Bool}
    (factory : AssignmentDiagnosticOrigins.Factory tracked diagnosticPolicy header.function.source invalidOperand)
    (readPolicy : header.policy.readStatement = SourceCoreCompatibleDataExpressions.readStatement values.checked)
    (binderPolicy : ∀ scope binder, binder.scheme.quantified = [] →
      header.policy.lowerBinder header.function.source scope binder = SourceCoreCompatibleDataExpressions.lowerBinder values.checked header.function.source scope binder)
    (allocationPolicy : header.policy.sourceCells = some (SourceCoreCallableIndexedAllocationFrames.allocator prepared.layout.frame header.globals
      (header.layouts.allocatorAt header.owner header.active header.onError)))
    (expressions : ∀ sourceContext, sourceContext.typeVariables = [] → sourceContext.residualTypeVariables = false →
      sourceContext.signatures = values.checked.signatures →
      ∀ {scope fuel id node lowered}, CompatibleExpressionReads.ScopeDeclarations header.function.source scope sourceContext → expressionSyntax id →
      header.function.source.lookupExpression? id = some node → ExpressionHasType header.function.source sourceContext id node.type →
      header.policy.lowerExpression fuel header.function.source scope id header.reasonAt = .ok lowered →
      (fun context => Expressions headers compilation header.readFuel header.function.source context header.solved header.reasonAt) sourceContext scope id lowered)
    (assignments : CompatibleAssignmentStatements.AssignmentPolicy header.policy values invalidProjection invalidOperand missingDefault)
    (unaryPolicy : CompatibleBitNotStatements.Policy header.policy values invalidProjection invalidUnary missingDefault)
    (syntaxTree : GenericImperativeFor.Syntax header.function.source expressionSyntax header.context
      (.statements true header.function.body) header.function.resultType)
    (closed : header.context.typeVariables = []) (residual : header.context.residualTypeVariables = false)
    (sourceSignatures : header.context.signatures = values.checked.signatures)
    (declarations : CompatibleExpressionReads.ScopeDeclarations header.function.source (bodyScope header) header.context)
    (projection : values.checked.catalog.project header.function.resultType = .ok header.output)
    (accepted : SourceCoreLoops.lowerStatementsWithPolicy header.policy header.fuel header.function.source
      (bodyScope header) header.function.body header.output header.reasonAt header.fellThrough header.escaped = .ok header.body)
    {suffix : Core.Context}
    (cachedTyped : HasType (base.globals.map (·.referenceType) ++ .cell prepared.layout.frame.type :: suffix)
      (.lambda header.named.signature.parameterType (LanguageResult.resultType header.named.signature.resultType) header.code)
      header.named.signature.functionType ambient.definitions)
    (support : supported (.lambda header.named.signature.parameterType
      (LanguageResult.resultType header.named.signature.resultType) header.code) (base.globals.length + 1) = true)
    (complete : Complete headers) (globals : header.globals = base.globals.length)
    (entry : BodyState headers locations 0 functions registry header arguments before initialStore initialMap initialWorld
      administrative actualContext actual ξ frameLocation current ghost) :
    Nonempty (Receipt diagnosticPolicy headers header compilation expressionSyntax
      (SourceCoreCompatibleCatalog.packTypes (header.bindings.map Prod.snd) :: administrative)) := by
  exact extract_with_residual false (diagnosticPolicy := diagnosticPolicy) (catalogSignatures := catalogSignatures)
    (catalogFuel := catalogFuel) (catalogTypes := catalogTypes) (metadata := metadata) (limits := limits)
    (contracts := contracts) (registered := registered) (prefixEq := prefixEq) (tracked := tracked) (factory := factory)
    (readPolicy := readPolicy) (binderPolicy := binderPolicy) (allocationPolicy := allocationPolicy)
    (expressions := expressions) (assignments := assignments) (unaryPolicy := unaryPolicy) (syntaxTree := syntaxTree)
    (closed := closed) (residual := residual) (sourceSignatures := sourceSignatures) (declarations := declarations)
    (projection := projection) (accepted := accepted) (suffix := suffix) (cachedTyped := cachedTyped)
    (support := support) (complete := complete) (globals := globals) (entry := entry)

/-- Use the real source declaration context; its residual flag is derived
from structural instantiation and the actual monomorphic parameters. -/
theorem extract_source (diagnosticPolicy : AssignmentDiagnosticPolicy)
    {catalogSignatures : ProgramSignatures} {catalogFuel : Nat} {catalogTypes : List TypeSystem.Ty}
    {metadata : List SourceCoreCompatibleCatalog.Metadata} {limits : SourceCoreCompatibleCatalog.Limits} {contracts : Bool}
    (registered : SourceCoreCompatibleCatalog.prepare catalogSignatures catalogFuel catalogTypes metadata limits contracts = .ok values.checked)
    (prefixEq : compilation.administrativePrefix = 1) {tracked : Bool}
    (factory : AssignmentDiagnosticOrigins.Factory tracked diagnosticPolicy header.function.source invalidOperand)
    (readPolicy : header.policy.readStatement = SourceCoreCompatibleDataExpressions.readStatement values.checked)
    (binderPolicy : ∀ scope binder, binder.scheme.quantified = [] →
      header.policy.lowerBinder header.function.source scope binder = SourceCoreCompatibleDataExpressions.lowerBinder values.checked header.function.source scope binder)
    (allocationPolicy : header.policy.sourceCells = some (SourceCoreCallableIndexedAllocationFrames.allocator prepared.layout.frame header.globals
      (header.layouts.allocatorAt header.owner header.active header.onError)))
    (expressions : ∀ sourceContext, sourceContext.typeVariables = [] → sourceContext.residualTypeVariables = true →
      sourceContext.signatures = values.checked.signatures →
      ∀ {scope fuel id node lowered}, CompatibleExpressionReads.ScopeDeclarations header.function.source scope sourceContext → expressionSyntax id →
      header.function.source.lookupExpression? id = some node → ExpressionHasType header.function.source sourceContext id node.type →
      header.policy.lowerExpression fuel header.function.source scope id header.reasonAt = .ok lowered →
      (fun context => Expressions headers compilation header.readFuel header.function.source context header.solved header.reasonAt) sourceContext scope id lowered)
    (assignments : CompatibleAssignmentStatements.AssignmentPolicy header.policy values invalidProjection invalidOperand missingDefault)
    (unaryPolicy : CompatibleBitNotStatements.Policy header.policy values invalidProjection invalidUnary missingDefault)
    (syntaxTree : GenericImperativeFor.Syntax header.function.source expressionSyntax header.context
      (.statements true header.function.body) header.function.resultType)
    (sourceSignatures : header.context.signatures = values.checked.signatures)
    (declarations : CompatibleExpressionReads.ScopeDeclarations header.function.source (bodyScope header) header.context)
    (projection : values.checked.catalog.project header.function.resultType = .ok header.output)
    (accepted : SourceCoreLoops.lowerStatementsWithPolicy header.policy header.fuel header.function.source
      (bodyScope header) header.function.body header.output header.reasonAt header.fellThrough header.escaped = .ok header.body)
    {suffix : Core.Context}
    (cachedTyped : HasType (base.globals.map (·.referenceType) ++ .cell prepared.layout.frame.type :: suffix)
      (.lambda header.named.signature.parameterType (LanguageResult.resultType header.named.signature.resultType) header.code)
      header.named.signature.functionType ambient.definitions)
    (support : supported (.lambda header.named.signature.parameterType
      (LanguageResult.resultType header.named.signature.resultType) header.code) (base.globals.length + 1) = true)
    (complete : Complete headers) (globals : header.globals = base.globals.length)
    (entry : BodyState headers locations 0 functions registry header arguments before initialStore initialMap initialWorld
      administrative actualContext actual ξ frameLocation current ghost) :
    Nonempty (Receipt diagnosticPolicy headers header compilation expressionSyntax
      (SourceCoreCompatibleCatalog.packTypes (header.bindings.map Prod.snd) :: administrative)) := by
  exact extract_with_residual true (diagnosticPolicy := diagnosticPolicy) (catalogSignatures := catalogSignatures)
    (catalogFuel := catalogFuel) (catalogTypes := catalogTypes) (metadata := metadata) (limits := limits)
    (contracts := contracts) (registered := registered) (prefixEq := prefixEq) (tracked := tracked) (factory := factory)
    (readPolicy := readPolicy) (binderPolicy := binderPolicy) (allocationPolicy := allocationPolicy)
    (expressions := expressions) (assignments := assignments) (unaryPolicy := unaryPolicy) (syntaxTree := syntaxTree)
    (closed := RecursiveNamedSourceContextFacts.header_typeVariables header)
    (residual := RecursiveNamedSourceContextFacts.header_residual header) (sourceSignatures := sourceSignatures)
    (declarations := declarations) (projection := projection) (accepted := accepted) (suffix := suffix)
    (cachedTyped := cachedTyped) (support := support) (complete := complete) (globals := globals) (entry := entry)

end Solcore.SourceSemantics.CoreLowering.RecursiveNamedAssignmentNativeCertificates
end

section
-- leanmerge: from Solcore.SourceSemantics.CoreLowering.RecursiveNamedCachedSupport
/-! Actual accepted initialization stores each cached closure with exactly
the global references, the frame reference and its installer Unit prefix.
Native type preservation bounds the stored body; syntactic renaming reflection
removes the installer prefix. No source authority or execution law is inferred
from this bound. -/
set_option autoImplicit false
namespace Solcore.SourceSemantics.CoreLowering.RecursiveNamedCachedSupport
open Core Frontend SourceInference GeneralHeap ReadOnly CompatiblePayload
open CallableAncestryPairedLookup RecursiveNamedCatalog RecursiveNamedCatalogInvocationBounds
open RecursiveNamedCatalogNativeContexts RecursiveNamedCatalogProfileFactory
open NativeExpressionContextSupport RecursiveGlobalInitializationMeaning RecursiveGlobalInitializationTyping

theorem environment_length (signatures : List Signature) (layout : SourceCoreCallableIndexedFrames.Layout) :
    (initialEnvironment signatures layout).length = signatures.length + 1 := by
  rw [initialEnvironment, reserved_environment]
  simp

theorem captured_length {world : StoreTyping} {context : Core.Context} {definitions : DataEnvironment}
    (signatures : List Signature) (layout : SourceCoreCallableIndexedFrames.Layout) (slot : Nat)
    (typed : RuntimeEnvironmentHasTypes world
      (List.replicate slot .unit ++ initialEnvironment signatures layout) context definitions) :
    context.length = slot + signatures.length + 1 := by
  have lengths := congrArg List.length typed.type_tags
  simp only [List.length_map, List.length_append, List.length_replicate, environment_length] at lengths
  omega

/-- Only the actual body typing obtained from the stored closure is needed.
Parameter/result well-formedness is not separately assumed to rebuild a lambda
typing derivation. -/
theorem row_supported {compiled : SourceCoreUnifiedCompilation.Compiled} {recipe : SourceCoreIndexedSession.Recipe}
    (accepted : SourceCoreIndexedSession.Recipe.prepare compiled = .ok recipe)
    (rows : List LambdaRow) (cached : compiled.indexed.secondPass.closures = rows.map LambdaRow.expression)
    (ordered : ∀ (i : Nat) (row : LambdaRow), rows[i]? = some row → ∃ (signature : Signature),
      compiled.indexed.base.globals[i]? = some signature ∧ signature.functionType = .function row.parameter row.result)
    {slot : Nat} {row : LambdaRow} (found : rows[slot]? = some row) :
    supported row.expression (compiled.indexed.base.globals.length + 1) = true := by
  obtain ⟨world, typed⟩ := stored accepted rows cached ordered
  have read := RecursiveNamedCatalogInitialization.closure_read compiled.indexed.base.globals rows
    compiled.indexed.ancestry.layout.frame ordered found
  obtain ⟨context, capturedTyped, bodyTyped⟩ := stored_closure typed read
  have length := captured_length compiled.indexed.base.globals compiled.indexed.ancestry.layout.frame slot capturedTyped
  have bodySupport := of_typing bodyTyped
  have renamed : supported (row.expression.rename (shift slot))
      (compiled.indexed.base.globals.length + 1 + slot) = true := by
    simpa only [LambdaRow.expression, Expr.rename, supported, List.length_cons, length,
      Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using bodySupport
  exact NativeExpressionRenamingSupport.shift row.expression slot _ renamed

theorem cached_supported {compiled : SourceCoreUnifiedCompilation.Compiled} {recipe : SourceCoreIndexedSession.Recipe}
    (accepted : SourceCoreIndexedSession.Recipe.prepare compiled = .ok recipe)
    (rows : List LambdaRow) (cached : compiled.indexed.secondPass.closures = rows.map LambdaRow.expression)
    (ordered : ∀ (i : Nat) (row : LambdaRow), rows[i]? = some row → ∃ (signature : Signature),
      compiled.indexed.base.globals[i]? = some signature ∧ signature.functionType = .function row.parameter row.result)
    {slot : Nat} {parameter result : Ty} {body : Expr}
    (selected : compiled.indexed.secondPass.closures[slot]? = some (.lambda parameter result body)) :
    supported (.lambda parameter result body) (compiled.indexed.base.globals.length + 1) = true := by
  rw [cached] at selected
  exact row_supported accepted rows cached ordered (RecursiveNamedCatalogInitialization.row_of_cached selected)

variable (cached : SourceCoreUnifiedCompilation.Compiled)
  {recipe : SourceCoreIndexedSession.Recipe}
  (recipeAccepted : SourceCoreIndexedSession.Recipe.prepare cached = .ok recipe)
  (rows : List LambdaRow)
  (cachedRows : cached.indexed.secondPass.closures = rows.map LambdaRow.expression)
  (ordered : ∀ (i : Nat) (row : LambdaRow), rows[i]? = some row → ∃ (signature : Signature),
    cached.indexed.base.globals[i]? = some signature ∧ signature.functionType = .function row.parameter row.result)
  {nativeEntry : SourceCoreCallableIndexedPrograms.Entry cached.indexed.layouts}
  (member : nativeEntry ∈ cached.indexed.entries)
  {values : ValuesContext} {ambient : AmbientDefinitions values.checked.catalog.definitions} {program : SourceSemantics.Program}
  (definitions : ambient.definitions = cached.indexed.layouts.definitions)
  {headers : Inventory cached.indexed.ancestry values ambient.definitions program} {locations : Locations}
  {header : Header cached.indexed.ancestry values ambient.definitions program}
  (sameCache : header.compiled.closures = cached.indexed.secondPass.closures)
  (complete : Complete headers) (globals : header.globals = cached.indexed.base.globals.length)
  {functions : FunctionModel values.checked.catalog ambient} {registry : SourceCoreRawMetadata.Registry}
  {arguments : List Dynamic.Value} {before : Dynamic.Heap} {initialStore : Store}
  {initialMap : LocationMap} {initialWorld : StoreTyping} {administrative actualContext : Core.Context}
  {actual : Environment} {ξ : Renaming} {frameLocation : Location}
  {current : CallableIndexedHistory.NativeFrame} {ghost : CallableIndexedHistory.GhostFrame}
  (entry : BodyState headers locations 0 functions registry header arguments before initialStore initialMap initialWorld
    administrative actualContext actual ξ frameLocation current ghost)

include recipeAccepted cachedRows ordered sameCache in
/-- This is the same selected full cached lambda used by native extraction. -/
theorem header_supported :
    supported (.lambda header.named.signature.parameterType
      (LanguageResult.resultType header.named.signature.resultType) header.code)
      (cached.indexed.base.globals.length + 1) = true := by
  apply cached_supported recipeAccepted rows cachedRows ordered
  rw [← sameCache]
  exact header.cached

include member definitions sameCache in
private theorem original_cached :
    HasType (cached.indexed.base.globals.map (·.referenceType) ++ .cell cached.indexed.ancestry.layout.frame.type ::
      SourceCoreGeneralEntry.nativeInputContext nativeEntry.native.inputTypes)
      (.lambda header.named.signature.parameterType (LanguageResult.resultType header.named.signature.resultType) header.code)
      header.named.signature.functionType ambient.definitions := by
  have selected := header.cached
  rw [sameCache] at selected
  have typed := CallableIndexedCachedNativeTyping.prepared_native_closure cached.indexedPrepared member selected
    (CallableIndexedPreparedInventories.cached_global_at cached header.selected)
  simpa only [← definitions] using typed

include member definitions sameCache complete globals recipeAccepted cachedRows ordered entry in
theorem canonical_body :
    HasType (SourceCoreLocalCell.coreContext (bodyScope header) ++
      SourceCoreCompatibleCatalog.packTypes (header.bindings.map Prod.snd) :: administrative)
      header.body (LanguageResult.resultType header.output) ambient.definitions :=
  canonical_cached complete globals (original_cached cached member definitions sameCache) (header_supported cached recipeAccepted rows cachedRows ordered sameCache) entry

variable {compilation : SourceCoreFunctions.Context} {expressionSyntax : ExpressionId → Prop}
  {invalidProjection : SourceCoreElaboration.ErrorSite → Resolved.LocalId → Word}
  {invalidOperand : SourceCoreElaboration.ErrorSite → Resolved.LocalId → Solcore.Syntax.ValueAssignOp → Word}
  {invalidUnary : SourceCoreElaboration.ErrorSite → Resolved.LocalId → Word}
  {missingDefault : SourceCoreElaboration.ErrorSite → Resolved.LocalId → TypeSystem.Ty → Word}

include member definitions sameCache complete globals recipeAccepted cachedRows ordered entry in
/-- This consumer feeds the real prepared root's native proof into the single
compiler traversal, without requesting body/loop HasType at actual Γ. -/
theorem extract_with_residual (residualMode : Bool) (diagnosticPolicy : AssignmentDiagnosticPolicy)
    {catalogSignatures : ProgramSignatures} {catalogFuel : Nat} {catalogTypes : List TypeSystem.Ty}
    {metadata : List SourceCoreCompatibleCatalog.Metadata} {limits : SourceCoreCompatibleCatalog.Limits} {contracts : Bool}
    (registered : SourceCoreCompatibleCatalog.prepare catalogSignatures catalogFuel catalogTypes metadata limits contracts = .ok values.checked)
    (prefixEq : compilation.administrativePrefix = 1) {tracked : Bool}
    (factory : AssignmentDiagnosticOrigins.Factory tracked diagnosticPolicy header.function.source invalidOperand)
    (readPolicy : header.policy.readStatement = SourceCoreCompatibleDataExpressions.readStatement values.checked)
    (binderPolicy : ∀ scope binder, binder.scheme.quantified = [] →
      header.policy.lowerBinder header.function.source scope binder = SourceCoreCompatibleDataExpressions.lowerBinder values.checked header.function.source scope binder)
    (allocationPolicy : header.policy.sourceCells = some (SourceCoreCallableIndexedAllocationFrames.allocator cached.indexed.ancestry.layout.frame header.globals
      (header.layouts.allocatorAt header.owner header.active header.onError)))
    (expressions : ∀ sourceContext, sourceContext.typeVariables = [] → sourceContext.residualTypeVariables = residualMode →
      sourceContext.signatures = values.checked.signatures →
      ∀ {scope fuel id node lowered}, CompatibleExpressionReads.ScopeDeclarations header.function.source scope sourceContext → expressionSyntax id →
      header.function.source.lookupExpression? id = some node → ExpressionHasType header.function.source sourceContext id node.type →
      header.policy.lowerExpression fuel header.function.source scope id header.reasonAt = .ok lowered →
      (fun context => Expressions headers compilation header.readFuel header.function.source context header.solved header.reasonAt) sourceContext scope id lowered)
    (assignments : CompatibleAssignmentStatements.AssignmentPolicy header.policy values invalidProjection invalidOperand missingDefault)
    (unaryPolicy : CompatibleBitNotStatements.Policy header.policy values invalidProjection invalidUnary missingDefault)
    (syntaxTree : GenericImperativeFor.Syntax header.function.source expressionSyntax header.context
      (.statements true header.function.body) header.function.resultType)
    (closed : header.context.typeVariables = []) (residual : header.context.residualTypeVariables = residualMode)
    (sourceSignatures : header.context.signatures = values.checked.signatures)
    (declarations : CompatibleExpressionReads.ScopeDeclarations header.function.source (bodyScope header) header.context)
    (projection : values.checked.catalog.project header.function.resultType = .ok header.output)
    (accepted : SourceCoreLoops.lowerStatementsWithPolicy header.policy header.fuel header.function.source
      (bodyScope header) header.function.body header.output header.reasonAt header.fellThrough header.escaped = .ok header.body)
    : Nonempty (Receipt diagnosticPolicy headers header compilation expressionSyntax
      (SourceCoreCompatibleCatalog.packTypes (header.bindings.map Prod.snd) :: administrative)) :=
  RecursiveNamedAssignmentNativeCertificates.extract_with_residual residualMode diagnosticPolicy registered prefixEq factory readPolicy binderPolicy allocationPolicy
    expressions assignments unaryPolicy syntaxTree closed residual sourceSignatures declarations
    projection accepted (original_cached cached member definitions sameCache) (header_supported cached recipeAccepted rows cachedRows ordered sameCache) complete globals entry

include member definitions sameCache complete globals recipeAccepted cachedRows ordered entry in
/-- Compatibility entry for the former closed residual scope. -/
theorem extract (diagnosticPolicy : AssignmentDiagnosticPolicy)
    {catalogSignatures : ProgramSignatures} {catalogFuel : Nat} {catalogTypes : List TypeSystem.Ty}
    {metadata : List SourceCoreCompatibleCatalog.Metadata} {limits : SourceCoreCompatibleCatalog.Limits} {contracts : Bool}
    (registered : SourceCoreCompatibleCatalog.prepare catalogSignatures catalogFuel catalogTypes metadata limits contracts = .ok values.checked)
    (prefixEq : compilation.administrativePrefix = 1) {tracked : Bool}
    (factory : AssignmentDiagnosticOrigins.Factory tracked diagnosticPolicy header.function.source invalidOperand)
    (readPolicy : header.policy.readStatement = SourceCoreCompatibleDataExpressions.readStatement values.checked)
    (binderPolicy : ∀ scope binder, binder.scheme.quantified = [] →
      header.policy.lowerBinder header.function.source scope binder = SourceCoreCompatibleDataExpressions.lowerBinder values.checked header.function.source scope binder)
    (allocationPolicy : header.policy.sourceCells = some (SourceCoreCallableIndexedAllocationFrames.allocator cached.indexed.ancestry.layout.frame header.globals
      (header.layouts.allocatorAt header.owner header.active header.onError)))
    (expressions : ∀ sourceContext, sourceContext.typeVariables = [] → sourceContext.residualTypeVariables = false →
      sourceContext.signatures = values.checked.signatures →
      ∀ {scope fuel id node lowered}, CompatibleExpressionReads.ScopeDeclarations header.function.source scope sourceContext → expressionSyntax id →
      header.function.source.lookupExpression? id = some node → ExpressionHasType header.function.source sourceContext id node.type →
      header.policy.lowerExpression fuel header.function.source scope id header.reasonAt = .ok lowered →
      (fun context => Expressions headers compilation header.readFuel header.function.source context header.solved header.reasonAt) sourceContext scope id lowered)
    (assignments : CompatibleAssignmentStatements.AssignmentPolicy header.policy values invalidProjection invalidOperand missingDefault)
    (unaryPolicy : CompatibleBitNotStatements.Policy header.policy values invalidProjection invalidUnary missingDefault)
    (syntaxTree : GenericImperativeFor.Syntax header.function.source expressionSyntax header.context
      (.statements true header.function.body) header.function.resultType)
    (closed : header.context.typeVariables = []) (residual : header.context.residualTypeVariables = false)
    (sourceSignatures : header.context.signatures = values.checked.signatures)
    (declarations : CompatibleExpressionReads.ScopeDeclarations header.function.source (bodyScope header) header.context)
    (projection : values.checked.catalog.project header.function.resultType = .ok header.output)
    (accepted : SourceCoreLoops.lowerStatementsWithPolicy header.policy header.fuel header.function.source
      (bodyScope header) header.function.body header.output header.reasonAt header.fellThrough header.escaped = .ok header.body)
    : Nonempty (Receipt diagnosticPolicy headers header compilation expressionSyntax
      (SourceCoreCompatibleCatalog.packTypes (header.bindings.map Prod.snd) :: administrative)) := by
  exact extract_with_residual false (cached := cached) (rows := rows) (member := member) (definitions := definitions)
    (sameCache := sameCache) (complete := complete) (globals := globals) (recipeAccepted := recipeAccepted)
    (cachedRows := cachedRows) (ordered := ordered) (entry := entry) (diagnosticPolicy := diagnosticPolicy)
    (catalogSignatures := catalogSignatures) (catalogFuel := catalogFuel) (catalogTypes := catalogTypes)
    (metadata := metadata) (limits := limits) (contracts := contracts) (registered := registered) (prefixEq := prefixEq)
    (tracked := tracked) (factory := factory) (readPolicy := readPolicy) (binderPolicy := binderPolicy)
    (allocationPolicy := allocationPolicy) (expressions := expressions) (assignments := assignments)
    (unaryPolicy := unaryPolicy) (syntaxTree := syntaxTree) (closed := closed) (residual := residual)
    (sourceSignatures := sourceSignatures) (declarations := declarations) (projection := projection)
    (accepted := accepted)

include member definitions sameCache complete globals recipeAccepted cachedRows ordered entry in
/-- Use the real source declaration context; its residual flag is derived
from structural instantiation and the actual monomorphic parameters. -/
theorem extract_source (diagnosticPolicy : AssignmentDiagnosticPolicy)
    {catalogSignatures : ProgramSignatures} {catalogFuel : Nat} {catalogTypes : List TypeSystem.Ty}
    {metadata : List SourceCoreCompatibleCatalog.Metadata} {limits : SourceCoreCompatibleCatalog.Limits} {contracts : Bool}
    (registered : SourceCoreCompatibleCatalog.prepare catalogSignatures catalogFuel catalogTypes metadata limits contracts = .ok values.checked)
    (prefixEq : compilation.administrativePrefix = 1) {tracked : Bool}
    (factory : AssignmentDiagnosticOrigins.Factory tracked diagnosticPolicy header.function.source invalidOperand)
    (readPolicy : header.policy.readStatement = SourceCoreCompatibleDataExpressions.readStatement values.checked)
    (binderPolicy : ∀ scope binder, binder.scheme.quantified = [] →
      header.policy.lowerBinder header.function.source scope binder = SourceCoreCompatibleDataExpressions.lowerBinder values.checked header.function.source scope binder)
    (allocationPolicy : header.policy.sourceCells = some (SourceCoreCallableIndexedAllocationFrames.allocator cached.indexed.ancestry.layout.frame header.globals
      (header.layouts.allocatorAt header.owner header.active header.onError)))
    (expressions : ∀ sourceContext, sourceContext.typeVariables = [] → sourceContext.residualTypeVariables = true →
      sourceContext.signatures = values.checked.signatures →
      ∀ {scope fuel id node lowered}, CompatibleExpressionReads.ScopeDeclarations header.function.source scope sourceContext → expressionSyntax id →
      header.function.source.lookupExpression? id = some node → ExpressionHasType header.function.source sourceContext id node.type →
      header.policy.lowerExpression fuel header.function.source scope id header.reasonAt = .ok lowered →
      (fun context => Expressions headers compilation header.readFuel header.function.source context header.solved header.reasonAt) sourceContext scope id lowered)
    (assignments : CompatibleAssignmentStatements.AssignmentPolicy header.policy values invalidProjection invalidOperand missingDefault)
    (unaryPolicy : CompatibleBitNotStatements.Policy header.policy values invalidProjection invalidUnary missingDefault)
    (syntaxTree : GenericImperativeFor.Syntax header.function.source expressionSyntax header.context
      (.statements true header.function.body) header.function.resultType)
    (sourceSignatures : header.context.signatures = values.checked.signatures)
    (declarations : CompatibleExpressionReads.ScopeDeclarations header.function.source (bodyScope header) header.context)
    (projection : values.checked.catalog.project header.function.resultType = .ok header.output)
    (accepted : SourceCoreLoops.lowerStatementsWithPolicy header.policy header.fuel header.function.source
      (bodyScope header) header.function.body header.output header.reasonAt header.fellThrough header.escaped = .ok header.body)
    : Nonempty (Receipt diagnosticPolicy headers header compilation expressionSyntax
      (SourceCoreCompatibleCatalog.packTypes (header.bindings.map Prod.snd) :: administrative)) := by
  exact extract_with_residual true (cached := cached) (rows := rows) (member := member) (definitions := definitions)
    (sameCache := sameCache) (complete := complete) (globals := globals) (recipeAccepted := recipeAccepted)
    (cachedRows := cachedRows) (ordered := ordered) (entry := entry) (diagnosticPolicy := diagnosticPolicy)
    (catalogSignatures := catalogSignatures) (catalogFuel := catalogFuel) (catalogTypes := catalogTypes)
    (metadata := metadata) (limits := limits) (contracts := contracts) (registered := registered) (prefixEq := prefixEq)
    (tracked := tracked) (factory := factory) (readPolicy := readPolicy) (binderPolicy := binderPolicy)
    (allocationPolicy := allocationPolicy) (expressions := expressions) (assignments := assignments)
    (unaryPolicy := unaryPolicy) (syntaxTree := syntaxTree)
    (closed := RecursiveNamedSourceContextFacts.header_typeVariables header)
    (residual := RecursiveNamedSourceContextFacts.header_residual header) (sourceSignatures := sourceSignatures)
    (declarations := declarations) (projection := projection) (accepted := accepted)

end Solcore.SourceSemantics.CoreLowering.RecursiveNamedCachedSupport
end

section
-- leanmerge: from Solcore.SourceSemantics.CoreLowering.RecursiveNamedCatalogMatchProfiles
/-! Static match profiles retain the actual body and flow compiler equations.
They carry the existing Match Tree and its site-specific diagnostic/catalog
receipt, without execution laws. Original For profiles embed with identical
code and administrative context, without a new catalog-validity premise. -/
set_option autoImplicit false
namespace Solcore.SourceSemantics.CoreLowering.RecursiveNamedCatalog
open Core Frontend SourceInference GeneralHeap ReadOnly CompatiblePayload
open CallableAncestryPairedLookup
variable {checked : Checked} {base : Base checked}
  {prepared : SourceCoreCallableIndexedAncestry.Prepared base} {values : ValuesContext}
  {ambient : AmbientDefinitions values.checked.catalog.definitions} {program : Program}

/-- Shared static body receipts use the actual source context. The condition P
contains no execution law and the expression family indexes this same Tree. -/
structure MatchProfileWith (P : SourceSemantics.Context → Prop)
    (certificates : SourceSemantics.Context → GenericExpressionMeaning.Certificate)
    (diagnosticPolicy : AssignmentDiagnosticPolicy)
    (header : Header prepared values ambient.definitions program)
    (expressionSyntax : ExpressionId → Prop) (administrative : Core.Context)
    (registry : SourceCoreRawMetadata.Registry) (faults : FunctionCalls.FaultRep) where private mk ::
  initialValid : P header.context
  accepted : SourceCoreLoops.lowerStatementsWithPolicy header.policy header.fuel header.function.source
    (header.bindings.reverse.map (fun binding => (binding.1.id, binding.2))) header.function.body
    header.output header.reasonAt header.fellThrough header.escaped = .ok header.body
  projection : values.checked.catalog.project header.function.resultType = .ok header.output
  flow : Expr
  generated : SourceCoreLoops.lowerFlowStatementsWithPolicy header.policy header.fuel header.function.source
    (header.bindings.reverse.map (fun binding => (binding.1.id, binding.2))) header.function.body
    header.output header.reasonAt true header.escaped = .ok flow
  emitted : header.body = CompatibleStatements.finish header.output flow header.fellThrough header.escaped
  tree : GenericImperativeMatch.Tree header.layouts header.owner header.active prepared.layout.frame header.globals
    header.onError values header.function.source expressionSyntax
    certificates
    ambient.definitions administrative header.context
    (header.bindings.reverse.map (fun binding => (binding.1.id, binding.2)))
    (.statements true header.function.body) header.function.resultType header.output flow
  errors : GenericImperativeMatch.Tree.CatalogSites diagnosticPolicy registry faults tree

structure MatchProfileFor (diagnosticPolicy : AssignmentDiagnosticPolicy) (headers : Inventory prepared values ambient.definitions program)
    (header : Header prepared values ambient.definitions program)
    (compilation : SourceCoreFunctions.Context) (expressionFuel : Nat)
    (expressionSyntax : ExpressionId → Prop) (administrative : Core.Context)
    (registry : SourceCoreRawMetadata.Registry) (faults : FunctionCalls.FaultRep) extends MatchProfileWith
      (fun context => CompatibleExpressionLiterals.ContextValid header.solved context header.function.evidence)
      (fun context => Expressions headers compilation expressionFuel header.function.source context header.solved header.reasonAt)
      diagnosticPolicy header expressionSyntax administrative registry faults where private mk ::

def ProfileFor.to_match
    {diagnosticPolicy : AssignmentDiagnosticPolicy}
    {headers : Inventory prepared values ambient.definitions program}
    {header : Header prepared values ambient.definitions program}
    {compilation : SourceCoreFunctions.Context} {expressionFuel : Nat}
    {expressionSyntax : ExpressionId → Prop} {administrative : Core.Context}
    {registry : SourceCoreRawMetadata.Registry} {faults : FunctionCalls.FaultRep}
    (certificate : ProfileFor diagnosticPolicy headers header compilation expressionFuel expressionSyntax administrative registry faults) :
    MatchProfileFor diagnosticPolicy headers header compilation expressionFuel expressionSyntax administrative registry faults :=
  ⟨⟨certificate.initialValid, certificate.accepted, certificate.projection, certificate.flow, certificate.generated, certificate.emitted, GenericImperativeMatch.Tree.of_for certificate.tree,
    GenericImperativeMatch.Tree.CatalogSites.of_for certificate.errors⟩⟩

def MatchProfileWith.of_extracted
    {P : SourceSemantics.Context → Prop}
    {certificates : SourceSemantics.Context → GenericExpressionMeaning.Certificate}
    {diagnosticPolicy : AssignmentDiagnosticPolicy}
    {header : Header prepared values ambient.definitions program}
    {expressionSyntax : ExpressionId → Prop} {administrative : Core.Context}
    {registry : SourceCoreRawMetadata.Registry} {faults : FunctionCalls.FaultRep} {flow : Expr}
    (valid : P header.context)
    (accepted : SourceCoreLoops.lowerStatementsWithPolicy header.policy header.fuel header.function.source
      (header.bindings.reverse.map (fun binding => (binding.1.id, binding.2))) header.function.body
      header.output header.reasonAt header.fellThrough header.escaped = .ok header.body)
    (projection : values.checked.catalog.project header.function.resultType = .ok header.output)
    (generated : SourceCoreLoops.lowerFlowStatementsWithPolicy header.policy header.fuel header.function.source
      (header.bindings.reverse.map (fun binding => (binding.1.id, binding.2))) header.function.body
      header.output header.reasonAt true header.escaped = .ok flow)
    (tree : GenericImperativeMatch.Tree header.layouts header.owner header.active prepared.layout.frame header.globals
      header.onError values header.function.source expressionSyntax
      certificates
      ambient.definitions administrative header.context
      (header.bindings.reverse.map (fun binding => (binding.1.id, binding.2)))
      (.statements true header.function.body) header.function.resultType header.output flow)
    (errors : GenericImperativeMatch.Tree.CatalogSites diagnosticPolicy registry faults tree) :
    MatchProfileWith P certificates diagnosticPolicy header expressionSyntax administrative registry faults := by
  have emitted : header.body = CompatibleStatements.finish header.output flow header.fellThrough header.escaped := by
    unfold SourceCoreLoops.lowerStatementsWithPolicy at accepted
    rw [generated] at accepted
    exact Except.ok.inj accepted.symm
  exact ⟨valid, accepted, projection, flow, generated, emitted, tree, errors⟩

def MatchProfileFor.of_extracted {diagnosticPolicy : AssignmentDiagnosticPolicy}
    {headers : Inventory prepared values ambient.definitions program}
    {header : Header prepared values ambient.definitions program}
    {compilation : SourceCoreFunctions.Context} {expressionFuel : Nat}
    {expressionSyntax : ExpressionId → Prop} {administrative : Core.Context}
    {registry : SourceCoreRawMetadata.Registry} {faults : FunctionCalls.FaultRep} {flow : Expr}
    (initialValid : CompatibleExpressionLiterals.ContextValid header.solved header.context header.function.evidence)
    (accepted : SourceCoreLoops.lowerStatementsWithPolicy header.policy header.fuel header.function.source
      (header.bindings.reverse.map (fun binding => (binding.1.id, binding.2))) header.function.body
      header.output header.reasonAt header.fellThrough header.escaped = .ok header.body)
    (projection : values.checked.catalog.project header.function.resultType = .ok header.output)
    (generated : SourceCoreLoops.lowerFlowStatementsWithPolicy header.policy header.fuel header.function.source
      (header.bindings.reverse.map (fun binding => (binding.1.id, binding.2))) header.function.body
      header.output header.reasonAt true header.escaped = .ok flow)
    (tree : GenericImperativeMatch.Tree header.layouts header.owner header.active prepared.layout.frame header.globals
      header.onError values header.function.source expressionSyntax
      (fun context => Expressions headers compilation expressionFuel header.function.source context header.solved header.reasonAt)
      ambient.definitions administrative header.context
      (header.bindings.reverse.map (fun binding => (binding.1.id, binding.2)))
      (.statements true header.function.body) header.function.resultType header.output flow)
    (errors : GenericImperativeMatch.Tree.CatalogSites diagnosticPolicy registry faults tree) :
    MatchProfileFor diagnosticPolicy headers header compilation expressionFuel expressionSyntax administrative registry faults :=
  ⟨MatchProfileWith.of_extracted initialValid accepted projection generated tree errors⟩

def MatchProfileFor.of_ready {diagnosticPolicy : AssignmentDiagnosticPolicy}
    {headers : Inventory prepared values ambient.definitions program}
    {header : Header prepared values ambient.definitions program}
    {compilation : SourceCoreFunctions.Context} {expressionFuel : Nat}
    {expressionSyntax : ExpressionId → Prop} {administrative : Core.Context}
    {registry : SourceCoreRawMetadata.Registry} {faults : FunctionCalls.FaultRep} {flow : Expr}
    (initialValid : CompatibleExpressionLiterals.ContextValid header.solved header.context header.function.evidence)
    (accepted : SourceCoreLoops.lowerStatementsWithPolicy header.policy header.fuel header.function.source
      (header.bindings.reverse.map (fun binding => (binding.1.id, binding.2))) header.function.body
      header.output header.reasonAt header.fellThrough header.escaped = .ok header.body)
    (projection : values.checked.catalog.project header.function.resultType = .ok header.output)
    (generated : SourceCoreLoops.lowerFlowStatementsWithPolicy header.policy header.fuel header.function.source
      (header.bindings.reverse.map (fun binding => (binding.1.id, binding.2))) header.function.body
      header.output header.reasonAt true header.escaped = .ok flow)
    (tree : GenericImperativeMatch.Tree header.layouts header.owner header.active prepared.layout.frame header.globals
      header.onError values header.function.source expressionSyntax
      (fun context => Expressions headers compilation expressionFuel header.function.source context header.solved header.reasonAt)
      ambient.definitions administrative header.context
      (header.bindings.reverse.map (fun binding => (binding.1.id, binding.2)))
      (.statements true header.function.body) header.function.resultType header.output flow)
    (catalog : SignatureCatalogWellFormed values.checked.signatures)
    (errors : GenericImperativeMatch.Tree.ReadyFor diagnosticPolicy registry faults tree) :
    MatchProfileFor diagnosticPolicy headers header compilation expressionFuel expressionSyntax administrative registry faults :=
  MatchProfileFor.of_extracted initialValid accepted projection generated tree
    (GenericImperativeMatch.Tree.CatalogSites.of_catalog catalog errors)

end Solcore.SourceSemantics.CoreLowering.RecursiveNamedCatalog
end

section
-- leanmerge: from Solcore.SourceSemantics.CoreLowering.RecursiveNamedCatalogRuntimeMatchProfiles
/-! Runtime profiles retain the same accepted body, emitted flow and native
Tree, with actual literal receipts attached to each expression occurrence.
Initial context validity is static and indexed by the actual Header context.
This unit does not close body execution or weaken Header.valid. Source syntax,
child compilation receipts, native typing and assignment diagnostics remain
inputs to the same Tree/extractor boundary. -/
set_option autoImplicit false
namespace Solcore.SourceSemantics.CoreLowering.RecursiveNamedCatalog
open Core Frontend SourceInference GeneralHeap ReadOnly CompatiblePayload
open CallableAncestryPairedLookup
variable {checked : Checked} {base : Base checked}
  {prepared : SourceCoreCallableIndexedAncestry.Prepared base} {values : ValuesContext}
  {ambient : AmbientDefinitions values.checked.catalog.definitions} {program : Program}

abbrev RuntimeMatchProfileForWith (authenticated : Bool) (diagnosticPolicy : AssignmentDiagnosticPolicy)
    (headers : Inventory prepared values ambient.definitions program)
    (header : Header prepared values ambient.definitions program)
    (compilation : SourceCoreFunctions.Context) (expressionFuel : Nat)
    (expressionSyntax : ExpressionId → Prop) (administrative : Core.Context)
    (registry : SourceCoreRawMetadata.Registry) (faults : FunctionCalls.FaultRep) :=
  MatchProfileWith
    (fun context => CompatibleRuntimeContextValidity.Valid header.solved context header.function.evidence)
    (fun context => RecursiveNamedExpressionCompilerCertificates.RuntimeExpressionsWith (if authenticated then some header.function.evidence else none) headers compilation
      expressionFuel header.function.source context header.solved header.reasonAt)
    diagnosticPolicy header expressionSyntax administrative registry faults

abbrev RuntimeMatchProfileFor (diagnosticPolicy : AssignmentDiagnosticPolicy)
    (headers : Inventory prepared values ambient.definitions program)
    (header : Header prepared values ambient.definitions program)
    (compilation : SourceCoreFunctions.Context) (expressionFuel : Nat)
    (expressionSyntax : ExpressionId → Prop) (administrative : Core.Context)
    (registry : SourceCoreRawMetadata.Registry) (faults : FunctionCalls.FaultRep) :=
  RuntimeMatchProfileForWith false diagnosticPolicy headers header compilation expressionFuel expressionSyntax administrative registry faults

def RuntimeMatchProfileForWith.of_extracted (authenticated : Bool) {diagnosticPolicy : AssignmentDiagnosticPolicy}
    {headers : Inventory prepared values ambient.definitions program}
    {header : Header prepared values ambient.definitions program}
    {compilation : SourceCoreFunctions.Context} {expressionFuel : Nat}
    {expressionSyntax : ExpressionId → Prop} {administrative : Core.Context}
    {registry : SourceCoreRawMetadata.Registry} {faults : FunctionCalls.FaultRep} {flow : Expr}
    (valid : CompatibleRuntimeContextValidity.Valid header.solved header.context header.function.evidence)
    (accepted : SourceCoreLoops.lowerStatementsWithPolicy header.policy header.fuel header.function.source
      (header.bindings.reverse.map (fun binding => (binding.1.id, binding.2))) header.function.body
      header.output header.reasonAt header.fellThrough header.escaped = .ok header.body)
    (projection : values.checked.catalog.project header.function.resultType = .ok header.output)
    (generated : SourceCoreLoops.lowerFlowStatementsWithPolicy header.policy header.fuel header.function.source
      (header.bindings.reverse.map (fun binding => (binding.1.id, binding.2))) header.function.body
      header.output header.reasonAt true header.escaped = .ok flow)
    (tree : GenericImperativeMatch.Tree header.layouts header.owner header.active prepared.layout.frame header.globals
      header.onError values header.function.source expressionSyntax
      (fun context => RecursiveNamedExpressionCompilerCertificates.RuntimeExpressionsWith (if authenticated then some header.function.evidence else none) headers compilation expressionFuel header.function.source context header.solved header.reasonAt)
      ambient.definitions administrative header.context
      (header.bindings.reverse.map (fun binding => (binding.1.id, binding.2)))
      (.statements true header.function.body) header.function.resultType header.output flow)
    (errors : GenericImperativeMatch.Tree.CatalogSites diagnosticPolicy registry faults tree) :
    RuntimeMatchProfileForWith authenticated diagnosticPolicy headers header compilation expressionFuel expressionSyntax administrative registry faults :=
  MatchProfileWith.of_extracted valid accepted projection generated tree errors


def RuntimeMatchProfileFor.of_extracted {diagnosticPolicy : AssignmentDiagnosticPolicy}
    {headers : Inventory prepared values ambient.definitions program}
    {header : Header prepared values ambient.definitions program}
    {compilation : SourceCoreFunctions.Context} {expressionFuel : Nat}
    {expressionSyntax : ExpressionId → Prop} {administrative : Core.Context}
    {registry : SourceCoreRawMetadata.Registry} {faults : FunctionCalls.FaultRep} {flow : Expr}
    (valid : CompatibleRuntimeContextValidity.Valid header.solved header.context header.function.evidence)
    (accepted : SourceCoreLoops.lowerStatementsWithPolicy header.policy header.fuel header.function.source
      (header.bindings.reverse.map (fun binding => (binding.1.id, binding.2))) header.function.body
      header.output header.reasonAt header.fellThrough header.escaped = .ok header.body)
    (projection : values.checked.catalog.project header.function.resultType = .ok header.output)
    (generated : SourceCoreLoops.lowerFlowStatementsWithPolicy header.policy header.fuel header.function.source
      (header.bindings.reverse.map (fun binding => (binding.1.id, binding.2))) header.function.body
      header.output header.reasonAt true header.escaped = .ok flow)
    (tree : GenericImperativeMatch.Tree header.layouts header.owner header.active prepared.layout.frame header.globals
      header.onError values header.function.source expressionSyntax
      (fun context => RecursiveNamedExpressionCompilerCertificates.RuntimeExpressions headers compilation expressionFuel header.function.source context header.solved header.reasonAt)
      ambient.definitions administrative header.context
      (header.bindings.reverse.map (fun binding => (binding.1.id, binding.2)))
      (.statements true header.function.body) header.function.resultType header.output flow)
    (errors : GenericImperativeMatch.Tree.CatalogSites diagnosticPolicy registry faults tree) :
    RuntimeMatchProfileFor diagnosticPolicy headers header compilation expressionFuel expressionSyntax administrative registry faults :=
  RuntimeMatchProfileForWith.of_extracted false valid accepted projection generated tree errors

/-- The actual independent source frame supplies the initial runtime condition;
no Header.valid or template-empty premise is used here. -/
def RuntimeMatchProfileForWith.of_frame (authenticated : Bool) {diagnosticPolicy : AssignmentDiagnosticPolicy}
    {headers : Inventory prepared values ambient.definitions program}
    {header : Header prepared values ambient.definitions program}
    {compilation : SourceCoreFunctions.Context} {expressionFuel : Nat}
    {expressionSyntax : ExpressionId → Prop} {administrative : Core.Context}
    {registry : SourceCoreRawMetadata.Registry} {faults : FunctionCalls.FaultRep} {flow : Expr}
    (programTyped : ProgramWellFormed program)
    (sameLedger : header.function.context.solvedRequirements = header.solved)
    (accepted : SourceCoreLoops.lowerStatementsWithPolicy header.policy header.fuel header.function.source
      (header.bindings.reverse.map (fun binding => (binding.1.id, binding.2))) header.function.body
      header.output header.reasonAt header.fellThrough header.escaped = .ok header.body)
    (projection : values.checked.catalog.project header.function.resultType = .ok header.output)
    (generated : SourceCoreLoops.lowerFlowStatementsWithPolicy header.policy header.fuel header.function.source
      (header.bindings.reverse.map (fun binding => (binding.1.id, binding.2))) header.function.body
      header.output header.reasonAt true header.escaped = .ok flow)
    (tree : GenericImperativeMatch.Tree header.layouts header.owner header.active prepared.layout.frame header.globals
      header.onError values header.function.source expressionSyntax
      (fun context => RecursiveNamedExpressionCompilerCertificates.RuntimeExpressionsWith (if authenticated then some header.function.evidence else none) headers compilation expressionFuel header.function.source context header.solved header.reasonAt)
      ambient.definitions administrative header.context
      (header.bindings.reverse.map (fun binding => (binding.1.id, binding.2)))
      (.statements true header.function.body) header.function.resultType header.output flow)
    (errors : GenericImperativeMatch.Tree.CatalogSites diagnosticPolicy registry faults tree) :
    RuntimeMatchProfileForWith authenticated diagnosticPolicy headers header compilation expressionFuel expressionSyntax administrative registry faults :=
  RuntimeMatchProfileForWith.of_extracted authenticated
    (CompatibleRuntimeContextValidity.of_frame header.frame header.extended programTyped sameLedger)
    accepted projection generated tree errors

def RuntimeMatchProfileFor.of_frame {diagnosticPolicy : AssignmentDiagnosticPolicy}
    {headers : Inventory prepared values ambient.definitions program}
    {header : Header prepared values ambient.definitions program}
    {compilation : SourceCoreFunctions.Context} {expressionFuel : Nat}
    {expressionSyntax : ExpressionId → Prop} {administrative : Core.Context}
    {registry : SourceCoreRawMetadata.Registry} {faults : FunctionCalls.FaultRep} {flow : Expr}
    (programTyped : ProgramWellFormed program)
    (sameLedger : header.function.context.solvedRequirements = header.solved)
    (accepted : SourceCoreLoops.lowerStatementsWithPolicy header.policy header.fuel header.function.source
      (header.bindings.reverse.map (fun binding => (binding.1.id, binding.2))) header.function.body
      header.output header.reasonAt header.fellThrough header.escaped = .ok header.body)
    (projection : values.checked.catalog.project header.function.resultType = .ok header.output)
    (generated : SourceCoreLoops.lowerFlowStatementsWithPolicy header.policy header.fuel header.function.source
      (header.bindings.reverse.map (fun binding => (binding.1.id, binding.2))) header.function.body
      header.output header.reasonAt true header.escaped = .ok flow)
    (tree : GenericImperativeMatch.Tree header.layouts header.owner header.active prepared.layout.frame header.globals
      header.onError values header.function.source expressionSyntax
      (fun context => RecursiveNamedExpressionCompilerCertificates.RuntimeExpressions headers compilation expressionFuel header.function.source context header.solved header.reasonAt)
      ambient.definitions administrative header.context
      (header.bindings.reverse.map (fun binding => (binding.1.id, binding.2)))
      (.statements true header.function.body) header.function.resultType header.output flow)
    (errors : GenericImperativeMatch.Tree.CatalogSites diagnosticPolicy registry faults tree) :
    RuntimeMatchProfileFor diagnosticPolicy headers header compilation expressionFuel expressionSyntax administrative registry faults :=
  RuntimeMatchProfileForWith.of_frame false programTyped sameLedger accepted projection generated tree errors


end Solcore.SourceSemantics.CoreLowering.RecursiveNamedCatalog
end

section
-- leanmerge: from Solcore.SourceSemantics.CoreLowering.RecursiveNamedResidualExpressionFactory
/-! Real declaration scopes keep their residual flag. Full closed raw ranges
supply only source instantiation validity; actual compiler receipts supply the
existing recursive expression Tree. Static source admission, full inventory
coverage, source typing and diagnostic interpretation remain independent. -/
set_option autoImplicit false
namespace Solcore.SourceSemantics.CoreLowering.RecursiveNamedResidualExpressionFactory
open Core Frontend SourceInference GeneralHeap ReadOnly CompatiblePayload
open CallableAncestryPairedLookup RecursiveNamedCatalog RecursiveNamedCatalogInvocationBounds
open RecursiveNamedCatalogNativeContexts RecursiveNamedCatalogProfileFactory
open RecursiveNamedExpressionCompilerCertificates RecursiveNamedCallSelectionCertificates
open CompatibleExpressionInstantiationLaws
open RecursiveGlobalInitializationMeaning RecursiveGlobalInitializationTyping

section Expressions
variable {checked : Checked} {base : Base checked}
  {prepared : SourceCoreCallableIndexedAncestry.Prepared base} {values : SourceCoreCompatibleValues.Context}
  {ambient : AmbientDefinitions values.checked.catalog.definitions} {program : SourceSemantics.Program}
  {headers : Inventory prepared values ambient.definitions program} {compilation : SourceCoreFunctions.Context}

/-- SourceTypes depends on signature rows, not lexical bindings or the residual
flag. Raw parameter/result identities and retained evidence are unchanged. -/
theorem sourceTypes_at {initial target : SourceSemantics.Context}
    (same : target.signatures = initial.signatures) (types : SourceTypes headers initial) :
    SourceTypes headers target := by
  refine ⟨?_, ?_, types.projections, types.evidence⟩
  · intro header member signature declared selected
    exact types.parameters header member signature (same ▸ declared) selected
  · intro header member signature declared selected
    exact types.result header member signature (same ▸ declared) selected

theorem tree_of_contextual_of_ranges
    {checkedProgram : CheckedProgram} {representation : SourceCoreGeneralFunctions.Representation}
    {signatures : ProgramSignatures} {locals : SourceCoreLocalPolymorphism.Catalog}
    {parents : List SourceCoreLocalEvidence.Prepared} {assignments : SourceCoreAssignmentFaultSites.Table}
    {diagnostics : SourceCoreDataPlaceFaultSites.Program} {native : SourceCoreGeneralFunctions.CallableContext}
    {skipInitializer : Option ExpressionId} {fuel readFuel : Nat}
    {source : TypedSource} {scope : SourceCoreLocalCell.Scope} {id : ExpressionId} {node : ExpressionNode}
    {reasonAt : ExpressionId → Word} {lowered : SourceCoreBasic.LoweredExpr}
    {sourceContext : SourceSemantics.Context} {admitted : ExpressionId → Prop}
    {caller : SourceSpecialization.SpecializedFunction}
    (admission : Admission source admitted) (coverage : Coverage headers compilation)
    (sourceTypes : SourceTypes headers sourceContext)
    (order : ∀ id callee arguments instantiation node, admitted id → source.lookupExpression? id = some node →
      node.form = .call callee arguments (.declaration instantiation) → Ordered compilation.plan instantiation)
    (ordinary : Ordinary source locals compilation.owner admitted)
    (callerSelected : SourceCompilationPlan.exactSpecialization compilation.plan compilation.owner = .ok caller)
    (callerClosed : caller.assumptions = [])
    (unique : NodeOccurrencesUnique source)
    (lexical : sourceContext.typeVariables = [])
    (constructorRanges : ConstructorRanges source
      (fun id => admitted id ∨ CompatibleExpressionBuiltins.Syntax source id))
    (declarationRanges : DeclarationRanges source admitted)
    (declarations : CompatibleExpressionReads.ScopeDeclarations source scope sourceContext)
    (sourceSignatures : sourceContext.signatures = values.checked.signatures)
    (allowed : admitted id) (found : source.lookupExpression? id = some node)
    (typed : ExpressionHasType source sourceContext id node.type)
    (readPolicy : representation.expressions.readExpression = SourceCoreCompatibleDataExpressions.readExpression values.checked)
    (lowerPolicy : representation.expressions.lowerRead = SourceCoreCompatibleDataExpressions.lowerRead readFuel values)
    (leafPolicy : representation.expressions.leafLowerer = SourceCoreCompatibleDataExpressions.leafLowerer values)
    (accepted : SourceCoreGeneralFunctions.lowerContextualExpression checkedProgram representation signatures locals parents assignments
      diagnostics compilation (some native) none skipInitializer fuel source scope id reasonAt = .ok lowered) :
    Expressions headers compilation readFuel source sourceContext compilation.solvedRequirements reasonAt scope id lowered := by
  exact tree_of_contextual_with_validity
    (checkedProgram := checkedProgram)
    (representation := representation)
    (signatures := signatures)
    (locals := locals)
    (parents := parents)
    (assignments := assignments)
    (diagnostics := diagnostics)
    (native := native)
    (skipInitializer := skipInitializer)
    (fuel := fuel)
    (readFuel := readFuel)
    (source := source)
    (scope := scope)
    (id := id)
    (node := node)
    (reasonAt := reasonAt)
    (lowered := lowered)
    (sourceContext := sourceContext)
    (admitted := admitted)
    (caller := caller)
    (admission := admission)
    (coverage := coverage)
    (sourceTypes := sourceTypes)
    (order := order)
    (ordinary := ordinary)
    (callerSelected := callerSelected)
    (callerClosed := callerClosed)
    (unique := unique)
    (declarations := declarations)
    (sourceSignatures := sourceSignatures)
    (allowed := allowed)
    (found := found)
    (typed := typed)
    (readPolicy := readPolicy)
    (lowerPolicy := lowerPolicy)
    (leafPolicy := leafPolicy)
    (accepted := accepted)
    (constructorValid := ConstructorLaw.of_ranges lexical (constructorRanges.restrict (fun _ allowed => Or.inl allowed)))
    (fragmentValid := ConstructorLaw.of_ranges lexical (constructorRanges.restrict (fun _ allowed => Or.inr allowed)))
    (declarationValid := DeclarationLaw.of_ranges lexical declarationRanges)

end Expressions

variable (cached : SourceCoreUnifiedCompilation.Compiled)
  {recipe : SourceCoreIndexedSession.Recipe}
  (recipeAccepted : SourceCoreIndexedSession.Recipe.prepare cached = .ok recipe)
  (rows : List LambdaRow)
  (cachedRows : cached.indexed.secondPass.closures = rows.map LambdaRow.expression)
  (ordered : ∀ (i : Nat) (row : LambdaRow), rows[i]? = some row → ∃ (signature : Signature),
    cached.indexed.base.globals[i]? = some signature ∧ signature.functionType = .function row.parameter row.result)
  {nativeEntry : SourceCoreCallableIndexedPrograms.Entry cached.indexed.layouts}
  (member : nativeEntry ∈ cached.indexed.entries)
  {values : SourceCoreCompatibleValues.Context} {ambient : AmbientDefinitions values.checked.catalog.definitions} {program : SourceSemantics.Program}
  (definitions : ambient.definitions = cached.indexed.layouts.definitions)
  {headers : Inventory cached.indexed.ancestry values ambient.definitions program} {locations : Locations}
  {header : Header cached.indexed.ancestry values ambient.definitions program}
  (sameCache : header.compiled.closures = cached.indexed.secondPass.closures)
  (complete : Complete headers) (globals : header.globals = cached.indexed.base.globals.length)
  {functions : FunctionModel values.checked.catalog ambient} {registry : SourceCoreRawMetadata.Registry}
  {arguments : List Dynamic.Value} {before : Dynamic.Heap} {initialStore : Store}
  {initialMap : LocationMap} {initialWorld : StoreTyping} {administrative actualContext : Core.Context}
  {actual : Environment} {ξ : Renaming} {frameLocation : Location}
  {current : CallableIndexedHistory.NativeFrame} {ghost : CallableIndexedHistory.GhostFrame}
  (entry : BodyState headers locations 0 functions registry header arguments before initialStore initialMap initialWorld
    administrative actualContext actual ξ frameLocation current ghost)


variable {compilation : SourceCoreFunctions.Context} {expressionSyntax : ExpressionId → Prop}
  {invalidProjection : SourceCoreElaboration.ErrorSite → Resolved.LocalId → Word}
  {invalidOperand : SourceCoreElaboration.ErrorSite → Resolved.LocalId → Solcore.Syntax.ValueAssignOp → Word}
  {invalidUnary : SourceCoreElaboration.ErrorSite → Resolved.LocalId → Word}
  {missingDefault : SourceCoreElaboration.ErrorSite → Resolved.LocalId → TypeSystem.Ty → Word}


/-- The same actual contextual compiler is used at every lexical child scope.
Only signature-dependent source rows move between scopes. The original ledger,
raw instantiations, admission domains and stored node identities remain fixed. -/
theorem expressions
    {checkedProgram : CheckedProgram} {signatures : ProgramSignatures}
    {locals : SourceCoreLocalPolymorphism.Catalog} {parents : List SourceCoreLocalEvidence.Prepared}
    {assignmentTable : SourceCoreAssignmentFaultSites.Table} {diagnostics : SourceCoreDataPlaceFaultSites.Program}
    {native : SourceCoreGeneralFunctions.CallableContext} {skipInitializer : Option ExpressionId}
    {caller : SourceSpecialization.SpecializedFunction}
    (policyExpression : header.policy.lowerExpression = SourceCoreGeneralFunctions.lowerContextualExpression
      checkedProgram header.representation signatures locals parents assignmentTable diagnostics compilation
      (some native) none skipInitializer)
    (sameLedger : compilation.solvedRequirements = header.solved)
    (admission : Admission header.function.source expressionSyntax)
    (coverage : Coverage headers compilation) (sourceTypes : SourceTypes headers header.context)
    (order : ∀ id callee arguments instantiation node, expressionSyntax id →
      header.function.source.lookupExpression? id = some node →
      node.form = .call callee arguments (.declaration instantiation) → Ordered compilation.plan instantiation)
    (ordinary : Ordinary header.function.source locals compilation.owner expressionSyntax)
    (callerSelected : SourceCompilationPlan.exactSpecialization compilation.plan compilation.owner = .ok caller)
    (callerClosed : caller.assumptions = [])
    (constructorRanges : ConstructorRanges header.function.source
      (fun id => expressionSyntax id ∨ CompatibleExpressionBuiltins.Syntax header.function.source id))
    (declarationRanges : DeclarationRanges header.function.source expressionSyntax)
    (expressionRead : header.representation.expressions.readExpression =
      SourceCoreCompatibleDataExpressions.readExpression values.checked)
    (expressionLower : header.representation.expressions.lowerRead =
      SourceCoreCompatibleDataExpressions.lowerRead header.readFuel values)
    (expressionLeaf : header.representation.expressions.leafLowerer =
      SourceCoreCompatibleDataExpressions.leafLowerer values)
    (sourceSignatures : header.context.signatures = values.checked.signatures) :
∀ sourceContext, sourceContext.typeVariables = [] → sourceContext.residualTypeVariables = true →
      sourceContext.signatures = values.checked.signatures →
      ∀ {scope fuel id node lowered}, CompatibleExpressionReads.ScopeDeclarations header.function.source scope sourceContext → expressionSyntax id →
      header.function.source.lookupExpression? id = some node → ExpressionHasType header.function.source sourceContext id node.type →
      header.policy.lowerExpression fuel header.function.source scope id header.reasonAt = .ok lowered →
      (fun context => Expressions headers compilation header.readFuel header.function.source context header.solved header.reasonAt) sourceContext scope id lowered := by
  intro sourceContext lexical _residual childSignatures scope fuel id node lowered declarations allowed found typed generated
  rw [policyExpression] at generated
  have tree := tree_of_contextual_of_ranges admission coverage
    (sourceTypes_at (childSignatures.trans sourceSignatures.symm) sourceTypes) order ordinary
    callerSelected callerClosed header.unique lexical constructorRanges declarationRanges declarations
    childSignatures allowed found typed expressionRead expressionLower expressionLeaf generated
  simpa only [sameLedger] using tree

include member definitions sameCache complete globals recipeAccepted cachedRows ordered entry in
/-- Actual cached typing and support still feed the unique statement traversal.
There is no external expression/body meaning or arbitrary child native typing
premise. Full raw closed ranges and independent source admission remain explicit. -/
theorem extract (diagnosticPolicy : AssignmentDiagnosticPolicy)
    {catalogSignatures : ProgramSignatures} {catalogFuel : Nat} {catalogTypes : List TypeSystem.Ty}
    {metadata : List SourceCoreCompatibleCatalog.Metadata} {limits : SourceCoreCompatibleCatalog.Limits} {contracts : Bool}
    (registered : SourceCoreCompatibleCatalog.prepare catalogSignatures catalogFuel catalogTypes metadata limits contracts = .ok values.checked)
    (prefixEq : compilation.administrativePrefix = 1) {tracked : Bool}
    (factory : AssignmentDiagnosticOrigins.Factory tracked diagnosticPolicy header.function.source invalidOperand)
    (readPolicy : header.policy.readStatement = SourceCoreCompatibleDataExpressions.readStatement values.checked)
    (binderPolicy : ∀ scope binder, binder.scheme.quantified = [] →
      header.policy.lowerBinder header.function.source scope binder = SourceCoreCompatibleDataExpressions.lowerBinder values.checked header.function.source scope binder)
    (allocationPolicy : header.policy.sourceCells = some (SourceCoreCallableIndexedAllocationFrames.allocator cached.indexed.ancestry.layout.frame header.globals
      (header.layouts.allocatorAt header.owner header.active header.onError)))
    {checkedProgram : CheckedProgram} {signatures : ProgramSignatures}
    {locals : SourceCoreLocalPolymorphism.Catalog} {parents : List SourceCoreLocalEvidence.Prepared}
    {assignmentTable : SourceCoreAssignmentFaultSites.Table} {diagnostics : SourceCoreDataPlaceFaultSites.Program}
    {native : SourceCoreGeneralFunctions.CallableContext} {skipInitializer : Option ExpressionId}
    {caller : SourceSpecialization.SpecializedFunction}
    (policyExpression : header.policy.lowerExpression = SourceCoreGeneralFunctions.lowerContextualExpression
      checkedProgram header.representation signatures locals parents assignmentTable diagnostics compilation
      (some native) none skipInitializer)
    (sameLedger : compilation.solvedRequirements = header.solved)
    (admission : Admission header.function.source expressionSyntax)
    (coverage : Coverage headers compilation) (sourceTypes : SourceTypes headers header.context)
    (order : ∀ id callee arguments instantiation node, expressionSyntax id →
      header.function.source.lookupExpression? id = some node →
      node.form = .call callee arguments (.declaration instantiation) → Ordered compilation.plan instantiation)
    (ordinary : Ordinary header.function.source locals compilation.owner expressionSyntax)
    (callerSelected : SourceCompilationPlan.exactSpecialization compilation.plan compilation.owner = .ok caller)
    (callerClosed : caller.assumptions = [])
    (constructorRanges : ConstructorRanges header.function.source
      (fun id => expressionSyntax id ∨ CompatibleExpressionBuiltins.Syntax header.function.source id))
    (declarationRanges : DeclarationRanges header.function.source expressionSyntax)
    (expressionRead : header.representation.expressions.readExpression =
      SourceCoreCompatibleDataExpressions.readExpression values.checked)
    (expressionLower : header.representation.expressions.lowerRead =
      SourceCoreCompatibleDataExpressions.lowerRead header.readFuel values)
    (expressionLeaf : header.representation.expressions.leafLowerer =
      SourceCoreCompatibleDataExpressions.leafLowerer values)
    (assignments : CompatibleAssignmentStatements.AssignmentPolicy header.policy values invalidProjection invalidOperand missingDefault)
    (unaryPolicy : CompatibleBitNotStatements.Policy header.policy values invalidProjection invalidUnary missingDefault)
    (syntaxTree : GenericImperativeFor.Syntax header.function.source expressionSyntax header.context
      (.statements true header.function.body) header.function.resultType)
    (sourceSignatures : header.context.signatures = values.checked.signatures)
    (declarations : CompatibleExpressionReads.ScopeDeclarations header.function.source (bodyScope header) header.context)
    (projection : values.checked.catalog.project header.function.resultType = .ok header.output)
    (accepted : SourceCoreLoops.lowerStatementsWithPolicy header.policy header.fuel header.function.source
      (bodyScope header) header.function.body header.output header.reasonAt header.fellThrough header.escaped = .ok header.body)
    : Nonempty (Receipt diagnosticPolicy headers header compilation expressionSyntax
      (SourceCoreCompatibleCatalog.packTypes (header.bindings.map Prod.snd) :: administrative)) := by
  apply RecursiveNamedCachedSupport.extract_source cached recipeAccepted rows cachedRows ordered
    member definitions sameCache complete globals entry diagnosticPolicy registered prefixEq factory
    readPolicy binderPolicy allocationPolicy
    (expressions (cached := cached) policyExpression sameLedger admission coverage sourceTypes order ordinary callerSelected callerClosed
      constructorRanges declarationRanges expressionRead expressionLower expressionLeaf sourceSignatures)
    assignments unaryPolicy syntaxTree sourceSignatures declarations projection accepted

end Solcore.SourceSemantics.CoreLowering.RecursiveNamedResidualExpressionFactory
end
