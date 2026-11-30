import Solcore.SourceSemantics.CoreLowering.AcceptedLambdaTrees
import Solcore.SourceSemantics.CoreLowering.AcceptedLambdaFormation

/-!
# Accepted bodies: the reached expressions of a row with lambda sites

The accepted-expression meaning of a named row whose accepted expressions are
nested sites or lambda sites, at the children of its compiler trees and at the
root function model. A nested child has the nested bounds; a lambda-site child
has the formation heads of `CellAwareInvocationAcceptedLambdaBounds`, whose
site premises come from the row's checks and its trees.

Main declarations:
- `CellAwareInvocationAcceptedNestedExpressions.reached_preserves` and
  `reached_reflects`, the bounds at the reached children from the bounds at the
  nested ones;
- `CellAwareInvocationAcceptedNestedExpressions.reached_expressions`, the
  reached-expression input of the statement closure, from the inputs that
  `CellAwareInvocationAcceptedNestedExpressions.expressions` takes;
- `reached_preserves_arms`, `reached_reflects_arms` and
  `reached_expressions_arms`, the same from the row's checks with C2′ in place
  of C2 (`CellAwareInvocationAcceptedLambdaChecks.LambdaChecksArms`), from which
  the three above are proved;
- `reached_preserves_nested`, `reached_reflects_nested` and
  `reached_expressions_nested`, the same from the row's checks without C4
  (`CellAwareInvocationAcceptedLambdaChecks.LambdaChecksNested`), from which the
  three under C2′ are proved, and `site_premises`, the site premises of the
  formation heads at any body index whose compiler Source is the row's.
-/

section
/-! The scope of a lambda site's receipt has distinct identifiers: the
template hook its code passes refuses a scope with a repeated identifier. -/
set_option autoImplicit false
namespace Solcore.SourceSemantics.CoreLowering.CellAwareLambdaCertificates
open Core Frontend SourceInference
open CallableIndexedNamedGeneration (Compilation)

private theorem mapError_ok {α ε δ : Type} {action : Except ε α} {convert : ε → δ} {value : α}
    (accepted : action.mapError convert = .ok value) : action = .ok value := by
  cases action <;> cases accepted <;> rfl

/-- The lambda template hook refuses a scope with a repeated identifier. -/
private theorem hook_nodup {checked : SourceCoreCompatibleCatalog.Checked}
    {inventory : SourceCoreLambdaTemplates.Inventory checked}
    {owner : SourceSpecialization.SpecializationKey} {active : TypeSystem.Substitution}
    {compilation : SourceCoreFunctions.Context} {source : TypedSource} {scope : SourceCoreLocalCell.Scope}
    {node : ExpressionNode} {parameter result : Ty} {body emitted : Expr}
    (accepted : SourceCoreLambdaTemplates.hook inventory owner active compilation source scope node parameter result
      body = .ok emitted) :
    (scope.map Prod.fst).Nodup := by
  simp only [SourceCoreLambdaTemplates.hook, bind, Except.bind, pure, Except.pure, throw,
    throwThe, MonadExceptOf.throw] at accepted
  repeat' first | split at accepted | contradiction
  rename_i _ template selected metadata header _ fields fieldsAccepted _ checkedScope scopeChecks
  have generated := mapError_ok fieldsAccepted
  change ((do
      unless (scope.map Prod.fst).Nodup do throw SourceCoreLambdaTemplates.Error.duplicateScope
      scope.mapM fun (binder, type) => do
        let row ← match template.context.bindingAt? binder with
          | some row => pure row
          | none => throw (SourceCoreLambdaTemplates.Error.scopeMismatch binder)
        pure (row.key, type)) : Except SourceCoreLambdaTemplates.Error (List (Word × Ty))) = .ok fields at generated
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at generated
  split at generated
  · assumption
  · cases generated

variable {whole : SourceCoreUnifiedCompilation.Compiled} {named : SourceCoreGeneralFunctions.Function}
  {diagnostics : SourceCoreDataPlaceFaultSites.Program} {code : Expr}
  {generation : Compilation whole.indexed named diagnostics code} {rootFuel fuel : Nat}
  {source : TypedSource} {scope : SourceCoreLocalCell.Scope} {id : ExpressionId}
  {reasonAt : ExpressionId → Word} {lowered : SourceCoreBasic.LoweredExpr}

/-- The scope of a lambda site's receipt has distinct identifiers, given a
native typing of its emitted code: the receipt's code at the named policy
passes the template hook. -/
private theorem Receipt.scope_nodup (receipt : Receipt generation rootFuel fuel source scope id reasonAt lowered)
    (profile : whole.compatible.checked.catalog.callableContracts = true)
    (issued : CallableIndexedOwnedContextualLambdaIssuedRecipes.IssuedAt whole.indexed diagnostics)
    (sourceEq : source = CallableIndexedNamedGeneration.source named) (sourceContext : SourceSemantics.Context)
    {administrative : Core.Context}
    (typed : ∃ nativeType, HasType (SourceCoreLocalCell.coreContext scope ++ administrative) lowered.expression
      nativeType whole.indexed.layouts.definitions) :
    (scope.map Prod.fst).Nodup := by
  obtain ⟨lambda, -⟩ := CellAwareInvocationAcceptedLambdaFormation.lambda_code receipt profile issued sourceEq
    sourceContext [] typed
  have hook := lambda.receipt.bodyHook
  rw [lambda.manifest] at hook
  exact hook_nodup hook

end Solcore.SourceSemantics.CoreLowering.CellAwareLambdaCertificates
end

section
/-! The reached expressions of a named row whose accepted expressions are
nested sites or lambda sites, at the root function model, from the row's
checks without C4 (`LambdaChecksNested`), so that a lambda body may form
closures. A nested child has the bounds of the nested children and a
lambda-site child the formation heads, whose site premises `site_premises`
gives at any body index whose compiler Source is the row's: the child's scope
holds copied binders (`Tree.lambda_scopes_arms`, from C1, C2′ and a copied
initial scope), its emitted code is typed at the scope's context
(`Tree.lambda_typed_arms`, from C1, C2′, C3 and the body's native typing), and
its scope's identifiers are distinct (`Receipt.scope_nodup`). At the row the
initial scope is the row's inputs; its reason words are the row's and its
caller is a header of the model. The next section's declarations are proved
from these through `LambdaChecksArms.nested`. -/
set_option autoImplicit false
set_option Elab.async false
namespace Solcore.SourceSemantics.CoreLowering.CellAwareInvocationAcceptedNestedExpressions
open Core Frontend SourceInference GeneralHeap ReadOnly CompatiblePayload CoreProof
open CallableIndexedOwnedFunctionState
open CallableIndexedOwnedFunctionValues (Header Key OwnedKey)
open CellAwareInvocationAcceptedTerminals (children)
open CellAwareInvocationAcceptedNamedInvocation (rowIndex)
open CellAwareInvocationAcceptedNestedTrees (NamedValuesOf IndirectRegime)
open CellAwareInvocationAcceptedCallExpressions (Ports)
open CellAwareInvocationAcceptedIndirectPremises (CoversPlan NoLambdas)
open CellAwareInvocationAcceptedLambdaSites (LambdaSite)
open CellAwareInvocationAcceptedLambdaChecks (ClosedLambda LambdaChecksNested WholeNested isLambda)
open CellAwareInvocationAcceptedLambdaTrees (Copied)
open CellAwareLambdaCertificates (Receipt)

/-- The site premises of the formation heads at a reached lambda child of a
body index whose compiler Source is a row's, from the row's checks without C4,
a copied initial scope of the body and the body's native typing: the child's
scope holds copied binders, its emitted code is typed at the scope's context,
and, given the site's receipt, its scope's identifiers are distinct. -/
theorem site_premises {whole : SourceCoreUnifiedCompilation.Compiled} {named : SourceCoreGeneralFunctions.Function}
    {diagnostics : SourceCoreDataPlaceFaultSites.Program} {code : Expr}
    {generation : CallableIndexedNamedGeneration.Compilation whole.indexed named diagnostics code}
    (index : ActualBodyInvocation.Index whole ActualBodyInvocation.ReachedView)
    (view : index.compilerSource = CallableIndexedNamedGeneration.source named)
    (checks : WholeNested (CallableIndexedNamedGeneration.source named))
    (initial : Copied (CallableIndexedNamedGeneration.source named) index.scope) {administrative : Core.Context}
    (native : ∃ nativeType, HasType (SourceCoreLocalCell.coreContext index.scope ++ administrative) index.body
      nativeType whole.indexed.layouts.definitions)
    {fuel rootFuel lambdaFuel : Nat} {source : TypedSource} {scope : SourceCoreLocalCell.Scope} {id : ExpressionId}
    {reasonAt : ExpressionId → Word} {lowered : SourceCoreBasic.LoweredExpr}
    (certified : CellAwareInvocationAcceptedInputs.reached index fuel scope id lowered)
    (lambda : isLambda (CallableIndexedNamedGeneration.source named) id = true)
    (receipt : Receipt generation rootFuel lambdaFuel source scope id reasonAt lowered)
    (profile : whole.compatible.checked.catalog.callableContracts = true)
    (issued : CallableIndexedOwnedContextualLambdaIssuedRecipes.IssuedAt whole.indexed diagnostics)
    (sourceEq : source = CallableIndexedNamedGeneration.source named) (context : SourceSemantics.Context) :
    Copied (CallableIndexedNamedGeneration.source named) scope ∧ (scope.map Prod.fst).Nodup ∧
      ∃ nativeType, HasType (SourceCoreLocalCell.coreContext scope ++ administrative) lowered.expression nativeType
        whole.indexed.layouts.definitions := by
  have copied : CellAwareInvocationAcceptedLambdaChecks.CopiedBinders index.compilerSource := view ▸ checks.copied
  have armFree : CellAwareInvocationAcceptedLambdaChecks.ArmFree index.compilerSource := view ▸ checks.armFree
  have slots : CellAwareInvocationAcceptedLambdaChecks.LambdaSlots index.compilerSource := view ▸ checks.slots
  have start : Copied index.compilerSource index.scope := view ▸ initial
  have childLambda : isLambda index.compilerSource id = true := view ▸ lambda
  obtain ⟨body, transparent, child, childMember, -, rfl, rfl, rfl⟩ := certified
  have flowNative : ∃ nativeType, HasType (SourceCoreLocalCell.coreContext index.scope ++ administrative)
      body.flow nativeType whole.indexed.layouts.definitions := by
    obtain ⟨_, native⟩ := native
    rw [body.emitted] at native
    exact TypedLexicalWhile.Native.finished_flow native
  have typed := CellAwareInvocationAcceptedLambdaTrees.Tree.lambda_typed_arms index copied armFree slots body.tree
    transparent flowNative child childMember childLambda
  have scopes : Copied index.compilerSource child.scope :=
    CellAwareInvocationAcceptedLambdaTrees.Tree.lambda_scopes_arms
      (CellAwareInvocationAcceptedSourceFacts.compiler_read index) copied armFree body.tree start child childMember
      childLambda
  exact ⟨view ▸ scopes, receipt.scope_nodup profile issued sourceEq context typed, typed⟩

variable {whole : SourceCoreUnifiedCompilation.Compiled}
  {headers : List (Header whole (Program.ofChecked whole.sourceProgram))}
  {keys : List (Key whole (Program.ofChecked whole.sourceProgram))}
  {named : SourceCoreGeneralFunctions.Function}
  {diagnostics : SourceCoreDataPlaceFaultSites.Program} {code : Expr}
  (generation : CallableIndexedNamedGeneration.Compilation whole.indexed named diagnostics code)
  (record : SourceCompilationPlan.exactSpecialization whole.indexed.base.plan named.signature.key =
    .ok named.specialized)
  (called : DeclarationInstantiation → Prop) {regime : IndirectRegime}
  (closed : ClosedLambda generation record called) (lambdas : LambdaChecksNested generation record)
  (caller : Header whole (Program.ofChecked whole.sourceProgram)) (sameNamed : caller.named = named)
  (member : caller ∈ headers)
  (issued : CallableIndexedOwnedContextualLambdaIssuedRecipes.IssuedAt whole.indexed diagnostics)
  (issuer : CellAwareNamedDiagnosticIssuer.Named whole.indexed named (diagnostics.reasonAt named.signature.key))
  (inputs : (CallableIndexedNamedGeneration.source named).inputs = named.inputs.map Prod.fst)
  (native : ∃ nativeType, HasType (SourceCoreLocalCell.coreContext (rowIndex generation record).scope ++
      RecursiveNamedLambdaFormationHeads.nativePrefix (values := .initial whole.compatible.checked) caller)
    (rowIndex generation record).body nativeType whole.indexed.layouts.definitions)
  {receiving bodyRegistry : SourceCoreRawMetadata.Registry} {semanticFaults : FunctionCalls.FaultRep}
  (profile : whole.compatible.checked.catalog.callableContracts = true)
  (owner : OwnedKey keys) (keyPhysical : CallableIndexedOwnedNamedPhysicalCaptures.KeyPhysical owner.key headers)
  (registry : Staging.Recursive.Registry) (invocation : Staging.Recursive.Scope)
  (faults : RecursiveStageMeaning.FaultRep)

local notation "rootFunctions" =>
  CellAwarePhysicalFunctionOrigins.functions headers keys bodyRegistry semanticFaults profile
local notation "model" => CompatibleAmbientHeap.payloadModel whole.compatible.checked receiving rootFunctions
local notation "callerBridge" => CallableIndexedOwnedNamedCallerProtocol.Carrier.forgetSlots
  (CallableIndexedOwnedPhysicalCanonicalState.ordinaryCaller owner 1 keyPhysical.locations)

/-- The lambda receipt of an accepted expression of the row at a lambda site. -/
private theorem site_receipt_nested {fuel : Nat} {scope : SourceCoreLocalCell.Scope} {id : ExpressionId}
    {lowered : SourceCoreBasic.LoweredExpr}
    (site : LambdaSite whole.indexed named (CallableIndexedNamedGeneration.source named) id)
    (accepted : children (rowIndex generation record) fuel scope id lowered) :
    ∃ rootFuel lambdaFuel, Nonempty (Receipt generation rootFuel lambdaFuel
      (CallableIndexedNamedGeneration.source named) scope id (rowIndex generation record).reasonAt lowered) := by
  change SourceCoreGeneralFunctions.lowerContextualExpression _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = _ at accepted
  cases fuel with
  | zero => simp [SourceCoreGeneralFunctions.lowerContextualExpression.eq_def] at accepted
  | succ rootFuel =>
    rw [GeneralizedLocalInitializerCompilation.named_contextual generation record] at accepted
    exact ⟨rootFuel, rootFuel, CellAwareLambdaCertificates.Receipt.of_site generation rootFuel site accepted⟩

include lambdas issued inputs native profile in
/-- The site premises of the formation heads at a reached child of the row at
a lambda site, from the row's checks without C4: the receipt, the copied scope,
its distinct identifiers and the typing of the emitted code. -/
private theorem site_inputs_nested (sourceEq : invocation.source = (rowIndex generation record).source)
    {fuel : Nat} {scope : SourceCoreLocalCell.Scope} {id : ExpressionId} {lowered : SourceCoreBasic.LoweredExpr}
    (certified : CellAwareInvocationAcceptedInputs.reached (rowIndex generation record) fuel scope id lowered)
    (site : LambdaSite whole.indexed named (CallableIndexedNamedGeneration.source named) id)
    (context : SourceSemantics.Context) :
    ∃ rootFuel lambdaFuel,
      Nonempty (Receipt generation rootFuel lambdaFuel invocation.source scope id
        (rowIndex generation record).reasonAt lowered) ∧
      (∀ entry ∈ scope, ∃ binder, CaptureBinders.copiedBinder? invocation.source entry.1 = some binder) ∧
      (scope.map Prod.fst).Nodup ∧
      ∃ nativeType, HasType (SourceCoreLocalCell.coreContext scope ++
          RecursiveNamedLambdaFormationHeads.nativePrefix (values := .initial whole.compatible.checked) caller)
        lowered.expression nativeType whole.indexed.layouts.definitions := by
  have sourceNamed : invocation.source = CallableIndexedNamedGeneration.source named := sourceEq
  have accepted := CellAwareInvocationAcceptedInputs.reached_children certified
  have checks := lambdas ⟨fuel, scope, id, lowered, accepted, ⟨site⟩⟩
  obtain ⟨rootFuel, lambdaFuel, ⟨receipt⟩⟩ := site_receipt_nested generation record site accepted
  have initial : Copied (CallableIndexedNamedGeneration.source named)
      (named.inputs.reverse.map fun binding => (binding.1.id, binding.2)) :=
    CellAwareInvocationAcceptedLambdaTrees.Copied.inputs checks.copied
      (fun input inputMember => by rw [inputs]; exact List.mem_map.mpr ⟨input, inputMember, rfl⟩)
  obtain ⟨copiedScope, scopeNodup, typed⟩ := site_premises (rowIndex generation record) rfl checks initial native
    certified (CellAwareInvocationAcceptedLambdaChecks.isLambda_of_form site.found site.form) receipt profile issued
    rfl context
  rw [← sourceNamed] at receipt copiedScope
  exact ⟨rootFuel, lambdaFuel, ⟨receipt⟩, copiedScope, scopeNodup, typed⟩

include closed lambdas sameNamed member issued issuer inputs native in
/-- `reached_preserves` from the row's checks without C4: every reached child
of a named row whose accepted expressions are nested sites or lambda sites
preserves its staged Source execution at a grade, given the bounds of the row's
nested children at the grade. -/
theorem reached_preserves_nested (fuel : Nat) {context : SourceSemantics.Context}
    (sourceEq : invocation.source = (rowIndex generation record).source)
    (runtime : Dynamic.SourceRuntimeValid (Program.ofChecked whole.sourceProgram) context
      (rowIndex generation record).source)
    (covers : invocation.evidence.Covers context)
    (sameLedger : context.solvedRequirements = (rowIndex generation record).compilation.solvedRequirements)
    (size : Nat)
    (nested : CellAwareInvocationExpressionBounds.PreservesAt (attachment := fun _ _ _ => True) callerBridge context
      model (rowIndex generation record) registry invocation (Accepted generation record called fuel) faults size) :
    CellAwareInvocationExpressionBounds.PreservesAt (attachment := fun _ _ _ => True) callerBridge context model
      (rowIndex generation record) registry invocation
      (CellAwareInvocationAcceptedInputs.reached (rowIndex generation record) fuel) faults size := by
  intro scope id lowered certified node
  have accepted := CellAwareInvocationAcceptedInputs.reached_children certified
  rcases closed fuel scope id lowered accepted with nestedSite | lambdaSite
  · exact nested ⟨accepted, nestedSite⟩
  · obtain ⟨site⟩ := lambdaSite
    subst sameNamed
    have sourceRuntime : Dynamic.SourceRuntimeValid (Program.ofChecked whole.sourceProgram) context
        invocation.source := sourceEq ▸ runtime
    obtain ⟨_, _, ⟨receipt⟩, copiedScope, scopeNodup, typed⟩ :=
      site_inputs_nested generation record lambdas caller issued inputs native profile invocation sourceEq certified
        site context
    exact CellAwareInvocationAcceptedLambdaBounds.preserves callerBridge
      (fun state => ((CallableIndexedOwnedPhysicalCanonicalState.caller 1).slots state).1) generation member
      receipt rfl copiedScope scopeNodup sameLedger profile issued issuer sourceEq typed
      (index := rowIndex generation record) rfl rfl rfl rfl faults sourceRuntime.graph.nodeOccurrencesUnique
      sourceRuntime covers size ⟨rfl, rfl, rfl⟩

include closed lambdas sameNamed member issued issuer inputs native in
/-- `reached_reflects` from the row's checks without C4: every completed
native run of a reached child of a named row whose accepted expressions are
nested sites or lambda sites reconstructs a Source grade, outcome and heap,
given the bounds of the row's nested children at the native grade. -/
theorem reached_reflects_nested (fuel : Nat) {context : SourceSemantics.Context}
    (sourceEq : invocation.source = (rowIndex generation record).source)
    (runtime : Dynamic.SourceRuntimeValid (Program.ofChecked whole.sourceProgram) context
      (rowIndex generation record).source)
    (covers : invocation.evidence.Covers context)
    (sameLedger : context.solvedRequirements = (rowIndex generation record).compilation.solvedRequirements)
    (size : Nat)
    (nested : CellAwareInvocationExpressionBounds.ReflectsAt (attachment := fun _ _ _ => True) callerBridge context
      model (rowIndex generation record) registry invocation (Accepted generation record called fuel) faults size) :
    CellAwareInvocationExpressionBounds.ReflectsAt (attachment := fun _ _ _ => True) callerBridge context model
      (rowIndex generation record) registry invocation
      (CellAwareInvocationAcceptedInputs.reached (rowIndex generation record) fuel) faults size := by
  intro scope id lowered certified node
  have accepted := CellAwareInvocationAcceptedInputs.reached_children certified
  rcases closed fuel scope id lowered accepted with nestedSite | lambdaSite
  · exact nested ⟨accepted, nestedSite⟩
  · obtain ⟨site⟩ := lambdaSite
    subst sameNamed
    have sourceRuntime : Dynamic.SourceRuntimeValid (Program.ofChecked whole.sourceProgram) context
        invocation.source := sourceEq ▸ runtime
    obtain ⟨_, _, ⟨receipt⟩, copiedScope, scopeNodup, typed⟩ :=
      site_inputs_nested generation record lambdas caller issued inputs native profile invocation sourceEq certified
        site context
    exact CellAwareInvocationAcceptedLambdaBounds.reflects callerBridge
      (fun state => ((CallableIndexedOwnedPhysicalCanonicalState.caller 1).slots state).1) generation member
      receipt rfl copiedScope scopeNodup sameLedger profile issued issuer sourceEq typed
      (index := rowIndex generation record) rfl rfl rfl rfl faults sourceRuntime.graph.nodeOccurrencesUnique
      sourceRuntime covers size ⟨rfl, rfl, rfl⟩

include closed lambdas sameNamed member issued issuer inputs native in
/-- `reached_expressions` from the row's checks without C4: a named row whose
accepted expressions are nested sites or lambda sites discharges the
reached-expression input of the statement closure at the root function model at
a budget, from the inputs `expressions` takes for a row whose accepted
expressions are nested sites. -/
theorem reached_expressions_nested [RecursiveStageMeaning.FaultTokens faults]
    [CellAwareInvocationAcceptedConversionFaults.DirtyToken faults] (budget : Nat)
    (sourceEq : invocation.source = (rowIndex generation record).source)
    (extension : SourceCoreRawMetadata.Extends
      (SourceCoreCompatibleValues.Context.initial whole.compatible.checked).registry receiving)
    (reads : CellAwareInvocationAcceptedExpressions.Reads (rowIndex generation record) faults)
    (missing : CellAwareInvocationAcceptedNestedBounds.MissingDefaults whole receiving rootFunctions invocation.source
      (rowIndex generation record).reasonAt faults)
    (selectedBodies : Staging.Recursive.SelectedPreservation.SelectedBodies (Program.ofChecked whole.sourceProgram)
      registry)
    (wellFormed : ProgramWellFormed (Program.ofChecked whole.sourceProgram))
    (ports : Ports (headers := headers) generation record)
    (applications : ∀ header, header ∈ headers → called header.instantiation →
      CellAwareInvocationAcceptedDirectCalls.PreservesBelow (attachment := fun _ _ _ => True) (headers := headers)
        (keys := keys) model registry faults header budget ∧
      CellAwareInvocationAcceptedDirectCalls.ReflectsBelow (attachment := fun _ _ _ => True) (headers := headers)
        (keys := keys) model registry faults header budget)
    (valuePorts : NamedValuesOf whole.indexed.base.plan named.signature.key →
      CellAwareNamedValuePorts.ValuePorts generation headers)
    (gateFaults : CellAwareInvocationAcceptedNestedBounds.IndirectFaults whole invocation faults)
    (guardFrames : ∀ {sidecar : SourceCoreStageContracts.Sidecar},
      SourceCoreStageContracts.prepareSidecar whole.indexed.base.plan named.signature.key = .ok sidecar →
      invocation.guards = CallableLedger.frame sidecar)
    (preservedApplications : CoversPlan whole.indexed.base.plan called →
      NoLambdas whole.indexed.ancestry.graph.inputs.callable.table ∨ regime.holds → ∀ grade,
      (∀ header, header ∈ headers → called header.instantiation →
        CellAwareInvocationAcceptedDirectCalls.PreservesBelow (attachment := fun _ _ _ => True) (headers := headers)
          (keys := keys) model registry faults header grade) →
      CellAwareInvocationAcceptedIndirectApplication.PreservesBelow (attachment := fun _ _ _ => True)
        (headers := headers) (keys := keys) model registry faults grade)
    (reflectedApplications : CoversPlan whole.indexed.base.plan called →
      NoLambdas whole.indexed.ancestry.graph.inputs.callable.table ∨ regime.holds → ∀ grade,
      (∀ header, header ∈ headers → called header.instantiation →
        CellAwareInvocationAcceptedDirectCalls.ReflectsBelow (attachment := fun _ _ _ => True) (headers := headers)
          (keys := keys) model registry faults header grade) →
      CellAwareInvocationAcceptedIndirectApplication.ReflectsBelow (attachment := fun _ _ _ => True)
        (headers := headers) (keys := keys) model registry faults grade) :
    CellAwareInvocationAcceptedInputs.ReachedExpressions (attachment := fun _ _ _ => True) (receiving := receiving)
      (functions := rootFunctions) callerBridge (rowIndex generation record) registry invocation faults budget := by
  intro fuel context runtime covers sameLedger
  refine ⟨fun size smaller => ?_, fun size smaller => ?_⟩
  · have below : ∀ header, header ∈ headers → called header.instantiation →
        CellAwareInvocationAcceptedDirectCalls.PreservesBelow (attachment := fun _ _ _ => True) (headers := headers)
          (keys := keys) model registry faults header size :=
      fun header member admitted below less => (applications header member admitted).1 below
        (Nat.lt_trans less smaller)
    have bundle : CellAwareInvocationAcceptedNestedBounds.PreservedBelow (attachment := fun _ _ _ => True)
        (headers := headers) (keys := keys) model registry faults called size :=
      ⟨below, fun plan either => preservedApplications plan either size below⟩
    intro scope id lowered certified
    refine reached_preserves_nested generation record called closed lambdas caller sameNamed member issued issuer inputs
      native profile owner keyPhysical registry invocation faults fuel sourceEq runtime covers sameLedger size
      (preserves generation record called owner keyPhysical registry invocation faults fuel sourceEq extension reads
        (CallableIndexedLambdaValues.identity_faithful whole.indexed)
        (CellAwarePhysicalFunctionOrigins.observations profile) (CellAwarePhysicalFunctionOrigins.runtime_views profile)
        profile (CellAwareBuiltinValueOrigins.included profile) missing selectedBodies wellFormed runtime covers
        sameLedger ports size bundle
        valuePorts (CellAwareInvocationNamedValueBounds.included_root profile)
        (fun represented shape => CellAwareInvocationAcceptedIndirectReceipts.origins profile represented shape)
        (fun represented => CellAwareInvocationAcceptedIndirectReceipts.named_origins profile represented)
        gateFaults guardFrames) certified
  · have below : ∀ header, header ∈ headers → called header.instantiation →
        CellAwareInvocationAcceptedDirectCalls.ReflectsBelow (attachment := fun _ _ _ => True) (headers := headers)
          (keys := keys) model registry faults header size :=
      fun header member admitted below less => (applications header member admitted).2 below
        (Nat.lt_trans less smaller)
    have bundle : CellAwareInvocationAcceptedNestedBounds.ReflectedBelow (attachment := fun _ _ _ => True)
        (headers := headers) (keys := keys) model registry faults called size :=
      ⟨below, fun plan either => reflectedApplications plan either size below⟩
    intro scope id lowered certified
    refine reached_reflects_nested generation record called closed lambdas caller sameNamed member issued issuer inputs
      native profile owner keyPhysical registry invocation faults fuel sourceEq runtime covers sameLedger size
      (reflects generation record called owner keyPhysical registry invocation faults fuel sourceEq extension reads
        (CallableIndexedLambdaValues.identity_faithful whole.indexed)
        (CellAwarePhysicalFunctionOrigins.observations profile) (CellAwarePhysicalFunctionOrigins.runtime_views profile)
        profile (CellAwareBuiltinValueOrigins.included profile) missing selectedBodies wellFormed runtime covers
        sameLedger ports size bundle
        valuePorts (CellAwareInvocationNamedValueBounds.included_root profile)
        (fun represented shape => CellAwareInvocationAcceptedIndirectReceipts.origins profile represented shape)
        (fun represented => CellAwareInvocationAcceptedIndirectReceipts.named_origins profile represented)
        gateFaults guardFrames) certified


end Solcore.SourceSemantics.CoreLowering.CellAwareInvocationAcceptedNestedExpressions
end

section
/-! The reached expressions of a named row whose accepted expressions are
nested sites or lambda sites, at the root function model, from the row's
checks with C2′ in place of C2 (`LambdaChecksArms`). They are the previous
section's, through `LambdaChecksArms.nested`, and the next section's
declarations are proved from these through `LambdaChecks.arms`. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
namespace Solcore.SourceSemantics.CoreLowering.CellAwareInvocationAcceptedNestedExpressions
open Core Frontend SourceInference GeneralHeap ReadOnly CompatiblePayload CoreProof
open CallableIndexedOwnedFunctionState
open CallableIndexedOwnedFunctionValues (Header Key OwnedKey)
open CellAwareInvocationAcceptedTerminals (children)
open CellAwareInvocationAcceptedNamedInvocation (rowIndex)
open CellAwareInvocationAcceptedNestedTrees (NamedValuesOf IndirectRegime)
open CellAwareInvocationAcceptedCallExpressions (Ports)
open CellAwareInvocationAcceptedIndirectPremises (CoversPlan NoLambdas)
open CellAwareInvocationAcceptedLambdaSites (LambdaSite)
open CellAwareInvocationAcceptedLambdaChecks (ClosedLambda LambdaChecksArms)
open CellAwareLambdaCertificates (Receipt)

variable {whole : SourceCoreUnifiedCompilation.Compiled}
  {headers : List (Header whole (Program.ofChecked whole.sourceProgram))}
  {keys : List (Key whole (Program.ofChecked whole.sourceProgram))}
  {named : SourceCoreGeneralFunctions.Function}
  {diagnostics : SourceCoreDataPlaceFaultSites.Program} {code : Expr}
  (generation : CallableIndexedNamedGeneration.Compilation whole.indexed named diagnostics code)
  (record : SourceCompilationPlan.exactSpecialization whole.indexed.base.plan named.signature.key =
    .ok named.specialized)
  (called : DeclarationInstantiation → Prop) {regime : IndirectRegime}
  (closed : ClosedLambda generation record called) (lambdas : LambdaChecksArms generation record)
  (caller : Header whole (Program.ofChecked whole.sourceProgram)) (sameNamed : caller.named = named)
  (member : caller ∈ headers)
  (issued : CallableIndexedOwnedContextualLambdaIssuedRecipes.IssuedAt whole.indexed diagnostics)
  (issuer : CellAwareNamedDiagnosticIssuer.Named whole.indexed named (diagnostics.reasonAt named.signature.key))
  (inputs : (CallableIndexedNamedGeneration.source named).inputs = named.inputs.map Prod.fst)
  (native : ∃ nativeType, HasType (SourceCoreLocalCell.coreContext (rowIndex generation record).scope ++
      RecursiveNamedLambdaFormationHeads.nativePrefix (values := .initial whole.compatible.checked) caller)
    (rowIndex generation record).body nativeType whole.indexed.layouts.definitions)
  {receiving bodyRegistry : SourceCoreRawMetadata.Registry} {semanticFaults : FunctionCalls.FaultRep}
  (profile : whole.compatible.checked.catalog.callableContracts = true)
  (owner : OwnedKey keys) (keyPhysical : CallableIndexedOwnedNamedPhysicalCaptures.KeyPhysical owner.key headers)
  (registry : Staging.Recursive.Registry) (invocation : Staging.Recursive.Scope)
  (faults : RecursiveStageMeaning.FaultRep)

local notation "rootFunctions" =>
  CellAwarePhysicalFunctionOrigins.functions headers keys bodyRegistry semanticFaults profile
local notation "model" => CompatibleAmbientHeap.payloadModel whole.compatible.checked receiving rootFunctions
local notation "callerBridge" => CallableIndexedOwnedNamedCallerProtocol.Carrier.forgetSlots
  (CallableIndexedOwnedPhysicalCanonicalState.ordinaryCaller owner 1 keyPhysical.locations)

include closed lambdas sameNamed member issued issuer inputs native in
/-- `reached_preserves` from the row's checks under C2′: every reached child of
a named row whose accepted expressions are nested sites or lambda sites
preserves its staged Source execution at a grade, given the bounds of the row's
nested children at the grade. -/
theorem reached_preserves_arms (fuel : Nat) {context : SourceSemantics.Context}
    (sourceEq : invocation.source = (rowIndex generation record).source)
    (runtime : Dynamic.SourceRuntimeValid (Program.ofChecked whole.sourceProgram) context
      (rowIndex generation record).source)
    (covers : invocation.evidence.Covers context)
    (sameLedger : context.solvedRequirements = (rowIndex generation record).compilation.solvedRequirements)
    (size : Nat)
    (nested : CellAwareInvocationExpressionBounds.PreservesAt (attachment := fun _ _ _ => True) callerBridge context
      model (rowIndex generation record) registry invocation (Accepted generation record called fuel) faults size) :
    CellAwareInvocationExpressionBounds.PreservesAt (attachment := fun _ _ _ => True) callerBridge context model
      (rowIndex generation record) registry invocation
      (CellAwareInvocationAcceptedInputs.reached (rowIndex generation record) fuel) faults size := by
  exact reached_preserves_nested generation record called closed lambdas.nested caller sameNamed member issued
    issuer inputs native profile owner keyPhysical registry invocation faults fuel sourceEq runtime covers sameLedger
    size nested

include closed lambdas sameNamed member issued issuer inputs native in
/-- `reached_reflects` from the row's checks under C2′: every completed native
run of a reached child of a named row whose accepted expressions are nested
sites or lambda sites reconstructs a Source grade, outcome and heap, given the
bounds of the row's nested children at the native grade. -/
theorem reached_reflects_arms (fuel : Nat) {context : SourceSemantics.Context}
    (sourceEq : invocation.source = (rowIndex generation record).source)
    (runtime : Dynamic.SourceRuntimeValid (Program.ofChecked whole.sourceProgram) context
      (rowIndex generation record).source)
    (covers : invocation.evidence.Covers context)
    (sameLedger : context.solvedRequirements = (rowIndex generation record).compilation.solvedRequirements)
    (size : Nat)
    (nested : CellAwareInvocationExpressionBounds.ReflectsAt (attachment := fun _ _ _ => True) callerBridge context
      model (rowIndex generation record) registry invocation (Accepted generation record called fuel) faults size) :
    CellAwareInvocationExpressionBounds.ReflectsAt (attachment := fun _ _ _ => True) callerBridge context model
      (rowIndex generation record) registry invocation
      (CellAwareInvocationAcceptedInputs.reached (rowIndex generation record) fuel) faults size := by
  exact reached_reflects_nested generation record called closed lambdas.nested caller sameNamed member issued
    issuer inputs native profile owner keyPhysical registry invocation faults fuel sourceEq runtime covers sameLedger
    size nested

include closed lambdas sameNamed member issued issuer inputs native in
/-- `reached_expressions` from the row's checks under C2′: a named row whose
accepted expressions are nested sites or lambda sites discharges the
reached-expression input of the statement closure at the root function model at
a budget, from the inputs `expressions` takes for a row whose accepted
expressions are nested sites. -/
theorem reached_expressions_arms [RecursiveStageMeaning.FaultTokens faults]
    [CellAwareInvocationAcceptedConversionFaults.DirtyToken faults] (budget : Nat)
    (sourceEq : invocation.source = (rowIndex generation record).source)
    (extension : SourceCoreRawMetadata.Extends
      (SourceCoreCompatibleValues.Context.initial whole.compatible.checked).registry receiving)
    (reads : CellAwareInvocationAcceptedExpressions.Reads (rowIndex generation record) faults)
    (missing : CellAwareInvocationAcceptedNestedBounds.MissingDefaults whole receiving rootFunctions invocation.source
      (rowIndex generation record).reasonAt faults)
    (selectedBodies : Staging.Recursive.SelectedPreservation.SelectedBodies (Program.ofChecked whole.sourceProgram)
      registry)
    (wellFormed : ProgramWellFormed (Program.ofChecked whole.sourceProgram))
    (ports : Ports (headers := headers) generation record)
    (applications : ∀ header, header ∈ headers → called header.instantiation →
      CellAwareInvocationAcceptedDirectCalls.PreservesBelow (attachment := fun _ _ _ => True) (headers := headers)
        (keys := keys) model registry faults header budget ∧
      CellAwareInvocationAcceptedDirectCalls.ReflectsBelow (attachment := fun _ _ _ => True) (headers := headers)
        (keys := keys) model registry faults header budget)
    (valuePorts : NamedValuesOf whole.indexed.base.plan named.signature.key →
      CellAwareNamedValuePorts.ValuePorts generation headers)
    (gateFaults : CellAwareInvocationAcceptedNestedBounds.IndirectFaults whole invocation faults)
    (guardFrames : ∀ {sidecar : SourceCoreStageContracts.Sidecar},
      SourceCoreStageContracts.prepareSidecar whole.indexed.base.plan named.signature.key = .ok sidecar →
      invocation.guards = CallableLedger.frame sidecar)
    (preservedApplications : CoversPlan whole.indexed.base.plan called →
      NoLambdas whole.indexed.ancestry.graph.inputs.callable.table ∨ regime.holds → ∀ grade,
      (∀ header, header ∈ headers → called header.instantiation →
        CellAwareInvocationAcceptedDirectCalls.PreservesBelow (attachment := fun _ _ _ => True) (headers := headers)
          (keys := keys) model registry faults header grade) →
      CellAwareInvocationAcceptedIndirectApplication.PreservesBelow (attachment := fun _ _ _ => True)
        (headers := headers) (keys := keys) model registry faults grade)
    (reflectedApplications : CoversPlan whole.indexed.base.plan called →
      NoLambdas whole.indexed.ancestry.graph.inputs.callable.table ∨ regime.holds → ∀ grade,
      (∀ header, header ∈ headers → called header.instantiation →
        CellAwareInvocationAcceptedDirectCalls.ReflectsBelow (attachment := fun _ _ _ => True) (headers := headers)
          (keys := keys) model registry faults header grade) →
      CellAwareInvocationAcceptedIndirectApplication.ReflectsBelow (attachment := fun _ _ _ => True)
        (headers := headers) (keys := keys) model registry faults grade) :
    CellAwareInvocationAcceptedInputs.ReachedExpressions (attachment := fun _ _ _ => True) (receiving := receiving)
      (functions := rootFunctions) callerBridge (rowIndex generation record) registry invocation faults budget := by
  exact reached_expressions_nested generation record called closed lambdas.nested caller sameNamed member issued
    issuer inputs native profile owner keyPhysical registry invocation faults budget sourceEq extension reads missing
    selectedBodies wellFormed ports applications valuePorts gateFaults guardFrames preservedApplications
    reflectedApplications

end Solcore.SourceSemantics.CoreLowering.CellAwareInvocationAcceptedNestedExpressions
end

section
/-! The reached expressions of a named row whose accepted expressions are
nested sites or lambda sites, at the root function model. A nested child has
the bounds of the nested children, an input of `reached_preserves` and
`reached_reflects` that `reached_expressions` supplies from `preserves` and
`reflects`. A lambda-site child has the formation heads, whose site premises
the row gives: its scope holds copied binders (`Tree.lambda_scopes`, from C1, C2
and the row's inputs), its emitted code is typed at the scope's context
(`Tree.lambda_typed`, from C1 to C3 and the row's native body typing, as the
child's tree is transparent), its scope's identifiers are distinct
(`Receipt.scope_nodup`), its reason words are the row's and its caller is a
header of the model. The declarations are proved from their twins of the
previous section through `LambdaChecks.arms`. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
namespace Solcore.SourceSemantics.CoreLowering.CellAwareInvocationAcceptedNestedExpressions
open Core Frontend SourceInference GeneralHeap ReadOnly CompatiblePayload CoreProof
open CallableIndexedOwnedFunctionState
open CallableIndexedOwnedFunctionValues (Header Key OwnedKey)
open CellAwareInvocationAcceptedTerminals (children)
open CellAwareInvocationAcceptedNamedInvocation (rowIndex)
open CellAwareInvocationAcceptedNestedTrees (NamedValuesOf IndirectRegime)
open CellAwareInvocationAcceptedCallExpressions (Ports)
open CellAwareInvocationAcceptedIndirectPremises (CoversPlan NoLambdas)
open CellAwareInvocationAcceptedLambdaSites (LambdaSite)
open CellAwareInvocationAcceptedLambdaChecks (ClosedLambda LambdaChecks)
open CellAwareLambdaCertificates (Receipt)

variable {whole : SourceCoreUnifiedCompilation.Compiled}
  {headers : List (Header whole (Program.ofChecked whole.sourceProgram))}
  {keys : List (Key whole (Program.ofChecked whole.sourceProgram))}
  {named : SourceCoreGeneralFunctions.Function}
  {diagnostics : SourceCoreDataPlaceFaultSites.Program} {code : Expr}
  (generation : CallableIndexedNamedGeneration.Compilation whole.indexed named diagnostics code)
  (record : SourceCompilationPlan.exactSpecialization whole.indexed.base.plan named.signature.key =
    .ok named.specialized)
  (called : DeclarationInstantiation → Prop) {regime : IndirectRegime}
  (closed : ClosedLambda generation record called) (lambdas : LambdaChecks generation record)
  (caller : Header whole (Program.ofChecked whole.sourceProgram)) (sameNamed : caller.named = named)
  (member : caller ∈ headers)
  (issued : CallableIndexedOwnedContextualLambdaIssuedRecipes.IssuedAt whole.indexed diagnostics)
  (issuer : CellAwareNamedDiagnosticIssuer.Named whole.indexed named (diagnostics.reasonAt named.signature.key))
  (inputs : (CallableIndexedNamedGeneration.source named).inputs = named.inputs.map Prod.fst)
  (native : ∃ nativeType, HasType (SourceCoreLocalCell.coreContext (rowIndex generation record).scope ++
      RecursiveNamedLambdaFormationHeads.nativePrefix (values := .initial whole.compatible.checked) caller)
    (rowIndex generation record).body nativeType whole.indexed.layouts.definitions)
  {receiving bodyRegistry : SourceCoreRawMetadata.Registry} {semanticFaults : FunctionCalls.FaultRep}
  (profile : whole.compatible.checked.catalog.callableContracts = true)
  (owner : OwnedKey keys) (keyPhysical : CallableIndexedOwnedNamedPhysicalCaptures.KeyPhysical owner.key headers)
  (registry : Staging.Recursive.Registry) (invocation : Staging.Recursive.Scope)
  (faults : RecursiveStageMeaning.FaultRep)

local notation "rootFunctions" =>
  CellAwarePhysicalFunctionOrigins.functions headers keys bodyRegistry semanticFaults profile
local notation "model" => CompatibleAmbientHeap.payloadModel whole.compatible.checked receiving rootFunctions
local notation "callerBridge" => CallableIndexedOwnedNamedCallerProtocol.Carrier.forgetSlots
  (CallableIndexedOwnedPhysicalCanonicalState.ordinaryCaller owner 1 keyPhysical.locations)

include closed lambdas sameNamed member issued issuer inputs native in
/-- Every reached child of a named row whose accepted expressions are nested
sites or lambda sites preserves its staged Source execution at a grade, given
the bounds of the row's nested children at the grade. -/
theorem reached_preserves (fuel : Nat) {context : SourceSemantics.Context}
    (sourceEq : invocation.source = (rowIndex generation record).source)
    (runtime : Dynamic.SourceRuntimeValid (Program.ofChecked whole.sourceProgram) context
      (rowIndex generation record).source)
    (covers : invocation.evidence.Covers context)
    (sameLedger : context.solvedRequirements = (rowIndex generation record).compilation.solvedRequirements)
    (size : Nat)
    (nested : CellAwareInvocationExpressionBounds.PreservesAt (attachment := fun _ _ _ => True) callerBridge context
      model (rowIndex generation record) registry invocation (Accepted generation record called fuel) faults size) :
    CellAwareInvocationExpressionBounds.PreservesAt (attachment := fun _ _ _ => True) callerBridge context model
      (rowIndex generation record) registry invocation
      (CellAwareInvocationAcceptedInputs.reached (rowIndex generation record) fuel) faults size := by
  exact reached_preserves_arms generation record called closed lambdas.arms caller sameNamed member issued issuer
    inputs native profile owner keyPhysical registry invocation faults fuel sourceEq runtime covers sameLedger size
    nested

include closed lambdas sameNamed member issued issuer inputs native in
/-- Every completed native run of a reached child of a named row whose
accepted expressions are nested sites or lambda sites reconstructs a Source
grade, outcome and heap, given the bounds of the row's nested children at the
native grade. -/
theorem reached_reflects (fuel : Nat) {context : SourceSemantics.Context}
    (sourceEq : invocation.source = (rowIndex generation record).source)
    (runtime : Dynamic.SourceRuntimeValid (Program.ofChecked whole.sourceProgram) context
      (rowIndex generation record).source)
    (covers : invocation.evidence.Covers context)
    (sameLedger : context.solvedRequirements = (rowIndex generation record).compilation.solvedRequirements)
    (size : Nat)
    (nested : CellAwareInvocationExpressionBounds.ReflectsAt (attachment := fun _ _ _ => True) callerBridge context
      model (rowIndex generation record) registry invocation (Accepted generation record called fuel) faults size) :
    CellAwareInvocationExpressionBounds.ReflectsAt (attachment := fun _ _ _ => True) callerBridge context model
      (rowIndex generation record) registry invocation
      (CellAwareInvocationAcceptedInputs.reached (rowIndex generation record) fuel) faults size := by
  exact reached_reflects_arms generation record called closed lambdas.arms caller sameNamed member issued issuer
    inputs native profile owner keyPhysical registry invocation faults fuel sourceEq runtime covers sameLedger size
    nested

include closed lambdas sameNamed member issued issuer inputs native in
/-- A named row whose accepted expressions are nested sites or lambda sites
discharges the reached-expression input of the statement closure at the root
function model at a budget, from the inputs `expressions` takes for a row
whose accepted expressions are nested sites. -/
theorem reached_expressions [RecursiveStageMeaning.FaultTokens faults]
    [CellAwareInvocationAcceptedConversionFaults.DirtyToken faults] (budget : Nat)
    (sourceEq : invocation.source = (rowIndex generation record).source)
    (extension : SourceCoreRawMetadata.Extends
      (SourceCoreCompatibleValues.Context.initial whole.compatible.checked).registry receiving)
    (reads : CellAwareInvocationAcceptedExpressions.Reads (rowIndex generation record) faults)
    (missing : CellAwareInvocationAcceptedNestedBounds.MissingDefaults whole receiving rootFunctions invocation.source
      (rowIndex generation record).reasonAt faults)
    (selectedBodies : Staging.Recursive.SelectedPreservation.SelectedBodies (Program.ofChecked whole.sourceProgram)
      registry)
    (wellFormed : ProgramWellFormed (Program.ofChecked whole.sourceProgram))
    (ports : Ports (headers := headers) generation record)
    (applications : ∀ header, header ∈ headers → called header.instantiation →
      CellAwareInvocationAcceptedDirectCalls.PreservesBelow (attachment := fun _ _ _ => True) (headers := headers)
        (keys := keys) model registry faults header budget ∧
      CellAwareInvocationAcceptedDirectCalls.ReflectsBelow (attachment := fun _ _ _ => True) (headers := headers)
        (keys := keys) model registry faults header budget)
    (valuePorts : NamedValuesOf whole.indexed.base.plan named.signature.key →
      CellAwareNamedValuePorts.ValuePorts generation headers)
    (gateFaults : CellAwareInvocationAcceptedNestedBounds.IndirectFaults whole invocation faults)
    (guardFrames : ∀ {sidecar : SourceCoreStageContracts.Sidecar},
      SourceCoreStageContracts.prepareSidecar whole.indexed.base.plan named.signature.key = .ok sidecar →
      invocation.guards = CallableLedger.frame sidecar)
    (preservedApplications : CoversPlan whole.indexed.base.plan called →
      NoLambdas whole.indexed.ancestry.graph.inputs.callable.table ∨ regime.holds → ∀ grade,
      (∀ header, header ∈ headers → called header.instantiation →
        CellAwareInvocationAcceptedDirectCalls.PreservesBelow (attachment := fun _ _ _ => True) (headers := headers)
          (keys := keys) model registry faults header grade) →
      CellAwareInvocationAcceptedIndirectApplication.PreservesBelow (attachment := fun _ _ _ => True)
        (headers := headers) (keys := keys) model registry faults grade)
    (reflectedApplications : CoversPlan whole.indexed.base.plan called →
      NoLambdas whole.indexed.ancestry.graph.inputs.callable.table ∨ regime.holds → ∀ grade,
      (∀ header, header ∈ headers → called header.instantiation →
        CellAwareInvocationAcceptedDirectCalls.ReflectsBelow (attachment := fun _ _ _ => True) (headers := headers)
          (keys := keys) model registry faults header grade) →
      CellAwareInvocationAcceptedIndirectApplication.ReflectsBelow (attachment := fun _ _ _ => True)
        (headers := headers) (keys := keys) model registry faults grade) :
    CellAwareInvocationAcceptedInputs.ReachedExpressions (attachment := fun _ _ _ => True) (receiving := receiving)
      (functions := rootFunctions) callerBridge (rowIndex generation record) registry invocation faults budget := by
  exact reached_expressions_arms generation record called closed lambdas.arms caller sameNamed member issued issuer
    inputs native profile owner keyPhysical registry invocation faults budget sourceEq extension reads missing
    selectedBodies wellFormed ports applications valuePorts gateFaults guardFrames preservedApplications
    reflectedApplications

end Solcore.SourceSemantics.CoreLowering.CellAwareInvocationAcceptedNestedExpressions
end
