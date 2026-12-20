import Solcore.SourceSemantics.CoreLowering.AcceptedLambdaFamily
import Solcore.SourceSemantics.CoreLowering.AcceptedLambdaApplication

/-!
# Accepted bodies: indirect calls of closures

The application of a closure value at an indirect call site of the accepted
route, for programs whose rows form closures and whose local inventory has no
materialized instance: the closure leaves of the root function model, the
static receipts and the bounds of a closure body at its lambda index, and the
size induction across bodies for a family of lambda rows.

Main declarations:
- `CellAwareInvocationAcceptedLambdaLeaves.InstancesEmpty` and `lambdaRegime`,
  the regime of the indirect sites on the route with lambdas;
- `CellAwareInvocationAcceptedLambdaLeaves.preserves_closure` and
  `reflects_closure`, a closure value's application at a grade, given its
  body's receipts and meaning at the grade (`BodiesAt`);
- `CellAwareInvocationAcceptedLambdaBodies.bodies`, `reached_nested` and
  `lambda_reached`, a closure body's receipts, nested children and meaning at
  its reached expressions, from its row's sweep and checks;
- `CellAwareInvocationAcceptedCallFamily.lambda_applications`,
  `reached_lambda`, `preserves_lambda` and `reflects_lambda`, the family
  induction over lambda rows with indirect calls of closures;
- the same for rows under C2′ (`LambdaRowArms`): `bodies_arms`,
  `reached_nested_arms`, `lambda_reached_arms`, `lambda_applications_arms`,
  `reached_lambda_arms`, `preserves_lambda_arms` and `reflects_lambda_arms`,
  from which the declarations above follow;
- the same for rows without C4 (`LambdaRowNested`), whose closure bodies may
  form closures: `bodies_nested`, `reached_sites_nested`, `initial_nested`,
  `lambda_reached_nested` (a lambda child of a closure body through the
  formation heads at its lambda index), `lambda_applications_nested`,
  `reached_lambda_nested`, `preserves_lambda_nested` and
  `reflects_lambda_nested`, from which the declarations under C2′ follow;
- `CellAwarePublicAcceptedCallRoot.reached_of_lambda_family`,
  `reached_of_lambda_family_arms` and `reached_of_lambda_family_nested`, the
  reached-expression input of the `_reached` call roots on the route with
  lambdas, the second under C2′ and the third without C4, so that the root row's
  and the family's lambda bodies may form closures.
-/

section
/-! The closure leaves of the root function model. A closure value of the root
model is a generalized materialized local or a closure an accepted lambda site
formed (`closure_origin`). A generalized local reads a binding through its
selected instance (`CallablePreparedViewSelection.at_receipt`), so an inventory
whose bindings have no instances has none (`generalized_absurd`). A closure an
accepted lambda site formed applies through
`CellAwareInvocationAcceptedLambdaApplication.preserves` and `reflects`, whose
body inputs are premises here (`BodiesAt`). -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
namespace Solcore.SourceSemantics.CoreLowering.CellAwareInvocationAcceptedLambdaLeaves
open Core Frontend SourceInference GeneralHeap ReadOnly CompatiblePayload CoreProof
open CallableIndexedOwnedFunctionState
open CallableIndexedOwnedFunctionValues (Header Key OwnedKey)
open CellAwareInvocationAcceptedNestedTrees (IndirectRegime)

/-- No binding of the local inventory has a materialized instance. -/
def InstancesEmpty (locals : SourceCoreLocalPolymorphism.Catalog) : Prop :=
  ∀ binding ∈ locals.bindings, binding.instances = []

instance (locals : SourceCoreLocalPolymorphism.Catalog) : Decidable (InstancesEmpty locals) :=
  inferInstanceAs (Decidable (∀ binding ∈ locals.bindings, binding.instances = []))

/-- The regime of the route with lambdas: an indirect site admits a callable
table with lambdas when no binding of the local inventory has an instance. -/
abbrev lambdaRegime (whole : SourceCoreUnifiedCompilation.Compiled) : IndirectRegime :=
  ⟨InstancesEmpty whole.indexed.base.locals⟩

private theorem binding_member {catalog : SourceCoreLocalPolymorphism.Catalog}
    {caller : SourceCoreLocalPolymorphism.Key} {binder : Resolved.LocalId}
    {binding : SourceCoreLocalPolymorphism.Binding}
    (located : catalog.binding caller binder = .ok binding) : binding ∈ catalog.bindings := by
  unfold SourceCoreLocalPolymorphism.Catalog.binding at located
  split at located
  · cases located
  · next actual only =>
    cases located
    have member : binding ∈ [binding] := by simp
    rw [← only] at member
    exact (List.mem_filter.mp member).1
  · cases located

variable {compiled : SourceCoreUnifiedCompilation.Compiled}

/-- A generalized materialized closure reads its local through a selected
instance of the local's binding, so an inventory whose bindings have no
instances materializes none. -/
theorem generalized_absurd (empty : InstancesEmpty compiled.indexed.base.locals) {mapping : LocationMap}
    {world : StoreTyping} {function : Dynamic.Closure} {native : Value}
    {bindings : List CallableIndexedParameterCertificates.Binding} {parameter result : Ty}
    (member : GeneralizedLocalMaterializedAssociation.Association compiled mapping world function native bindings
      parameter result) : False := by
  cases member with
  | viewed material view _ =>
    obtain ⟨receipt, _, shape⟩ := CallableIndexedFormation.lowerView_receipt compiled.indexed.ancestry view.accepted
    rcases shape with ⟨_, same⟩ | ⟨wraps, _⟩
    · have cyclic := view.emitted
      rw [same] at cyclic
      have sizes := congrArg sizeOf cyclic
      simp only [SourceCoreCallableIndexedAncestry.viewLower, LanguageResult.bind, Expr.caseE.sizeOf_spec] at sizes
      omega
    · obtain ⟨selection⟩ := CallablePreparedViewSelection.at_receipt compiled.indexed.ancestry receipt wraps
      have instanceMember := selection.candidate_member.1
      rw [empty _ (binding_member selection.located)] at instanceMember
      cases instanceMember

section Origins
variable {headers : List (Header compiled (Program.ofChecked compiled.sourceProgram))}
  {keys : List (Key compiled (Program.ofChecked compiled.sourceProgram))}
  {bodyRegistry receiving : SourceCoreRawMetadata.Registry} {semanticFaults : FunctionCalls.FaultRep}
  (profile : compiled.compatible.checked.catalog.callableContracts = true)

/-- A closure value of the root model has a leaf of the root function model. -/
theorem closure_origin {mapping : LocationMap} {world : StoreTyping} {sourceType : TypeSystem.Ty}
    {sourceValue : Dynamic.Value} {carrier : Value} {type : Ty}
    (represented : ValueRep compiled.compatible.checked receiving
      (CellAwarePhysicalFunctionOrigins.functions headers keys bodyRegistry semanticFaults profile)
      mapping world sourceType sourceValue carrier type) :
    ∀ function, sourceValue = .closure function → ∃ originType,
      CellAwarePhysicalFunctionOrigins.FunctionOrigins headers keys bodyRegistry semanticFaults mapping world
        originType (.closure function) carrier type := by
  induction represented using ValueRep.rec
    (motive_2 := fun _ _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ _ _ _ => True)
    (motive_4 := fun _ _ _ _ => True) with
  | function related =>
    intro function same
    subst same
    exact ⟨_, related⟩
  | compatible _ _ ih => exact ih
  | unit | bool | word | integer | fixed | product | proxy | constructed | mappingValue | arrayRef | arraySlice
  | memref =>
    intro function impossible; cases impossible
  | nil | cons | empty | entry | absent | present => trivial

end Origins

section Application
variable {whole : SourceCoreUnifiedCompilation.Compiled}
  {headers : List (Header whole (Program.ofChecked whole.sourceProgram))}
  {keys : List (Key whole (Program.ofChecked whole.sourceProgram))}
  {bodyRegistry : SourceCoreRawMetadata.Registry} {semanticFaults : FunctionCalls.FaultRep}
  (profile : whole.compatible.checked.catalog.callableContracts = true)
  {completion : CallableIndexedOwnedPublicFaultReceivers.Receiver whole.indexed}
  (receiver : CallableIndexedOwnedPublicFaultReceiverTables.IssuedAt whole.indexed completion.entry
    completion.result.context.registry completion.result.extension completion.result.diagnostics)
  (support : SelectedCompilationNamedSupport.Support whole)
  {workspace : Workspace.RawWorkspace} {checkFuel : Nat} {sourceCompiled : SourceCoreCompiler.Compiled}
  (artifact : sourceCompiled.artifact? = some whole)
  (checked : checkProgram workspace checkFuel = .ok sourceCompiled.program)

local notation "rootFunctions" =>
  CellAwarePhysicalFunctionOrigins.functions headers keys bodyRegistry semanticFaults profile
local notation "model" =>
  CompatibleAmbientHeap.payloadModel whole.compatible.checked completion.result.context.registry rootFunctions
local notation "stages" => SelectedCompilationPhysicalProgramSupport.stages whole
local notation "faults" => CallableIndexedOwnedPublicDecodedStagedCallFaults.faults completion.result.diagnostics
set_option quotPrecheck false in
local notation "bridge" =>
  (CallableIndexedOwnedPhysicalCanonicalState.caller (headers := headers) (keys := keys) 1).forgetSlots

/-- The body inputs of the lambda application at a grade, for every closure an
accepted lambda site of a header of the model formed: the body's static
receipts and its meaning at its reached expressions at the grade. -/
def BodiesAt (size : Nat) : Prop :=
  ∀ {function : Dynamic.Closure} {scope : SourceCoreLocalCell.Scope} {administrative : Core.Context}
    {code : CallableIndexedLambdaValues.Code whole.indexed function scope administrative}
    (site : CellAwarePhysicalFunctionOrigins.AcceptedCode code), site.caller ∈ headers →
    CellAwareInvocationAcceptedLambdaApplication.Bodies site ∧
    ∀ {child : Staging.Recursive.Scope}, (stages).Closure function child →
      CellAwareInvocationAcceptedInputs.ReachedExpressions (attachment := fun _ _ _ => True)
        (receiving := completion.result.context.registry) (functions := rootFunctions) bridge
        (CellAwareInvocationAcceptedLambdaApplication.lambdaIndex site) stages child faults size

include profile receiver support artifact checked in
/-- Applying a closure value at the root model agrees with the staged Source
application at a grade, for an inventory whose bindings have no instances,
given the body inputs at the grade. -/
theorem preserves_closure
    (empty : InstancesEmpty whole.indexed.base.locals) {size : Nat}
    (bodies : BodiesAt (headers := headers) (keys := keys) (bodyRegistry := bodyRegistry)
      (semanticFaults := semanticFaults) (completion := completion) profile size)
    (function : Dynamic.Closure) :
    CellAwareInvocationAcceptedIndirectApplication.PreservesAtValue (attachment := fun _ _ _ => True)
      (headers := headers) (keys := keys) model stages faults (.closure function) size := by
  intro scope mapping world before store canonical caller cache stable context invocation runtime covers heapTyped
    carrier parameter result parameterCore resultCore calleeTyped related sourceTypes nativeTypes sources payloads
    bundle nativeBundle sourcesTyped values arity heaps outcome after trace
  obtain ⟨originType, origin⟩ := closure_origin profile related function rfl
  generalize typeEq : CallableContract.functionType parameterCore resultCore = nativeType at origin
  cases origin with
  | ordinary _ notClosure => exact absurd rfl (notClosure function)
  | generalized member _ _ => exact (generalized_absurd empty member).elim
  | accepted owner captured code history site prefixContext globals referenceIndex _ slots paired member =>
    obtain ⟨parameterEq, resultEq⟩ := CallableIndexedOwnedStoredNativePackReceipts.callable_parameters typeEq
    subst parameterEq resultEq
    obtain ⟨receipts, expressions⟩ := bodies site member
    exact CellAwareInvocationAcceptedLambdaApplication.preserves profile receiver support artifact checked size caller
      cache stable runtime heapTyped calleeTyped owner captured code history site prefixContext globals referenceIndex
      slots paired receipts expressions bundle nativeBundle sourcesTyped values arity heaps trace

include profile receiver support artifact checked in
/-- Native completion of the application of a closure value at the root model
reconstructs a staged Source application, for an inventory whose bindings have
no instances, given the body inputs at the native grade. The body's staged
scope is the closure's selected one. -/
theorem reflects_closure
    (empty : InstancesEmpty whole.indexed.base.locals) {size : Nat}
    (bodies : BodiesAt (headers := headers) (keys := keys) (bodyRegistry := bodyRegistry)
      (semanticFaults := semanticFaults) (completion := completion) profile size)
    (function : Dynamic.Closure) :
    CellAwareInvocationAcceptedIndirectApplication.ReflectsAtValue (attachment := fun _ _ _ => True)
      (headers := headers) (keys := keys) model stages faults (.closure function) size := by
  intro scope mapping world before store canonical caller cache stable context invocation runtime covers heapTyped
    carrier parameter result parameterCore resultCore calleeTyped related sourceTypes nativeTypes sources payloads
    bundle nativeBundle sourcesTyped values arity heaps value finalStore completed
  obtain ⟨originType, origin⟩ := closure_origin profile related function rfl
  generalize typeEq : CallableContract.functionType parameterCore resultCore = nativeType at origin
  cases origin with
  | ordinary _ notClosure => exact absurd rfl (notClosure function)
  | generalized member _ _ => exact (generalized_absurd empty member).elim
  | accepted owner captured code history site prefixContext globals referenceIndex _ slots paired member =>
    obtain ⟨parameterEq, resultEq⟩ := CallableIndexedOwnedStoredNativePackReceipts.callable_parameters typeEq
    subst parameterEq resultEq
    obtain ⟨receipts, expressions⟩ := bodies site member
    obtain ⟨_sidecar, _issued, selected⟩ :=
      CallableIndexedOwnedPreparedDirectStageScopeReceipts.code_scope code site.source_receipt site.unique
    exact CellAwareInvocationAcceptedLambdaApplication.reflects profile receiver support artifact checked size caller
      cache stable runtime heapTyped calleeTyped owner captured code history site prefixContext globals referenceIndex
      slots paired receipts expressions
      (RecursiveNamedPreparedStageScopes.anonymous_preserved
        (SelectedCompilationPhysicalProgramSupport.stagePrepared whole) selected)
      bundle nativeBundle sourcesTyped values arity heaps completed

end Application

end Solcore.SourceSemantics.CoreLowering.CellAwareInvocationAcceptedLambdaLeaves
end

section
/-! The static receipts of a closure body at its lambda index. Every child of
a tree of statements the index reaches is reached from the body's statements
(`Tree.children_reaches`). For a closure an accepted lambda
site of a lambda row formed, the lambda is a lambda site of the row, by the
row's sweep (`code_site`), so the row's whole-row checks hold; every reached
child of the body is then a nested site: the sweep makes it one, a reference
the compiler rejects, or a lambda site, which C4 excludes in a lambda's body
(`reached_nested`). The body's refined receipt is covered, from C5's shape at
the lambda's result (`bodies`). The same holds for a row under C2′
(`LambdaRowArms`); the declarations for lambda rows are proved from these
twins through `LambdaRow.arms`. For a row without C4 (`LambdaRowNested`) a
reached child of the body may also be a lambda site (`reached_sites_nested`):
its formation heads run at the body's lambda index, from the body's copied
initial scope (`initial_nested`: the lambda's parameters by C1 and the creation
scope by the leaf's `copiedScope`) and the body's native typing at the row's
prefix (the leaf's `prefixContext`), and the formed closure is the root model's
leaf at the closure's header, which `BodiesAt` places among the headers. The
nested children's bounds (`nested_sites_preserves`, `nested_sites_reflects`)
serve both, and the declarations under C2′ are proved from the twins without
C4 through `LambdaRowArms.nested`. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
namespace Solcore.SourceSemantics.CoreLowering.CellAwareInvocationAcceptedLambdaBodies
open Core Frontend SourceInference
open AcceptedNamedBodyFlow (Tree)
variable {whole : SourceCoreUnifiedCompilation.Compiled} {bodyRelation : ActualBodyInvocation.BodyRelation}

section RowsNested
open CallableIndexedOwnedFunctionValues (Header)
open CellAwareInvocationAcceptedNestedTrees (Nested IndirectRegime)
open CellAwareInvocationAcceptedLambdaApplication (lambdaIndex)
open CellAwareInvocationAcceptedLambdaTrees (Copied)
variable {headers : List (Header whole (Program.ofChecked whole.sourceProgram))}
  {regime : IndirectRegime} {called : DeclarationInstantiation → Prop}
  {header : Header whole (Program.ofChecked whole.sourceProgram)}
  (row : CellAwareInvocationAcceptedCallFamily.LambdaRowNested (headers := headers) called header)
  {function : Dynamic.Closure} {scope : SourceCoreLocalCell.Scope} {administrative : Core.Context}
  {code : CallableIndexedLambdaValues.Code whole.indexed function scope administrative}
  (site : CellAwarePhysicalFunctionOrigins.AcceptedCode code) (same : site.caller = header)

include same in
/-- The closure's Source is its row's, for a row without C4. -/
theorem source_eq_nested : function.source = CallableIndexedNamedGeneration.source row.named := by
  rw [site.source, same, row.sameNamed]

include same in
/-- The body's compiler Source is its row's, for a row without C4. -/
theorem view_eq_nested : (lambdaIndex site).compilerSource = CallableIndexedNamedGeneration.source row.named := by
  change code.view = _
  rw [site.view, same, row.sameNamed]

include same in
/-- The lambda the closure was formed from is a lambda site of its row without
C4, by the row's sweep. -/
theorem code_site_nested :
    Nonempty (CellAwareInvocationAcceptedLambdaSites.LambdaSite whole.indexed row.named
      (CallableIndexedNamedGeneration.source row.named) code.id) := by
  have found := code.sourceFound
  rw [source_eq_nested row site same] at found
  rcases row.nodes code.id code.sourceNode found with nodeChecked | lambdaSite
  · exact (CellAwareInvocationAcceptedLambdaChecks.Checked.not_lambda_form nodeChecked found code.sourceForm).elim
  · exact lambdaSite

include same in
/-- The whole-row checks without C4 of the closure's row hold. -/
theorem whole_checks_nested :
    CellAwareInvocationAcceptedLambdaChecks.WholeNested (CallableIndexedNamedGeneration.source row.named) :=
  row.lambdas ⟨code.id, code_site_nested row site same⟩

include same in
/-- The initial scope of the closure's body holds copied binders of its row's
Source: the lambda's parameters are declared binders, which C1 copies, and the
creation scope's binders are copied by the leaf (`AcceptedCode.copiedScope`). -/
theorem initial_nested : Copied (CallableIndexedNamedGeneration.source row.named) (lambdaIndex site).scope := by
  have checks := whole_checks_nested row site same
  have sourceEq := source_eq_nested row site same
  change Copied _ (code.receipt.loweredParameters.reverse.map (fun binding => (binding.1.id, binding.2)) ++ scope)
  refine CellAwareInvocationAcceptedLambdaTrees.Copied.append
    (CellAwareInvocationAcceptedLambdaTrees.Copied.declared checks.copied fun binding member => ?_) ?_
  · have present : binding.1 ∈ function.parameters := by
      rw [CallableIndexedLambdaEntryPrefix.parameters (values := .initial whole.compatible.checked) code]
      exact List.mem_map.mpr ⟨binding, member, rfl⟩
    rw [← sourceEq]
    apply List.mem_append_right
    apply List.mem_flatMap.mpr
    refine ⟨.expression code.sourceNode, (lookupExpression?_sound code.sourceFound).1, ?_⟩
    simpa [CaptureBinders.nodeBinders, code.sourceForm] using present
  · intro entry member
    rw [← sourceEq]
    exact site.copiedScope entry member

include same in
/-- Every child the trees of the closure's body reach is a nested site or a
lambda site of the closure's row without C4: the sweep makes it one of these or
a reference the compiler rejects. -/
theorem reached_sites_nested {fuel : Nat} {childScope : SourceCoreLocalCell.Scope} {id : ExpressionId}
    {lowered : SourceCoreBasic.LoweredExpr}
    (certified : CellAwareInvocationAcceptedInputs.reached (lambdaIndex site) fuel childScope id lowered) :
    Nested whole.indexed row.named (CallableIndexedNamedGeneration.source row.named) called id ∨
      Nonempty (CellAwareInvocationAcceptedLambdaSites.LambdaSite whole.indexed row.named
        (CallableIndexedNamedGeneration.source row.named) id) := by
  have view := view_eq_nested row site same
  have accepted := CellAwareInvocationAcceptedInputs.reached_children certified
  obtain ⟨node, found⟩ := CellAwareInvocationAcceptedExpressions.found_of_children (lambdaIndex site) accepted
  rw [view] at found
  have namedEq : site.caller.named = row.named := by rw [same, row.sameNamed]
  change SourceCoreFunctions.lowerExpressionWithPolicy code.policy code.lowerBody (min fuel code.fuel)
    code.compilation code.view childScope id code.reasonAt = .ok lowered at accepted
  rw [site.policy, site.lowerBody, site.compilation, site.view] at accepted
  rcases row.nodes _ node found with (nested | reference | reference) | lambdaSite
  · exact .inl nested
  · obtain ⟨reference⟩ := reference
    have reference' : CellAwareInvocationAcceptedCallSubsetCheck.ReferenceSite whole.indexed site.caller.named
        (CallableIndexedNamedGeneration.source site.caller.named) id := by
      rw [namedEq]
      exact reference
    exact (CellAwareInvocationAcceptedCallSubsetCheck.reference_rejected site.generation reference' site.rootFuel
      accepted).elim
  · obtain ⟨reference⟩ := reference
    have reference' : CellAwareInvocationAcceptedConversionSites.ConversionReference whole.indexed site.caller.named
        (CallableIndexedNamedGeneration.source site.caller.named) id := by
      rw [namedEq]
      exact reference
    exact (CellAwareInvocationAcceptedConversionSites.reference_rejected site.generation reference' site.rootFuel
      accepted).elim
  · exact .inr lambdaSite

include row same in
/-- The static receipts of the closure's body for a row without C4: the body's
refined receipt, covered from C5's shape at the lambda's result. -/
theorem bodies_nested : CellAwareInvocationAcceptedLambdaApplication.Bodies site := by
  have checks := whole_checks_nested row site same
  refine ⟨?_⟩
  obtain ⟨body⟩ := (lambdaIndex site).body_receipt
  obtain ⟨_, matchPolicy, admitted⟩ : ∃ matchContext,
      CompatibleMatchAmbientLowering.PolicySuccess (lambdaIndex site).policy matchContext ∧
        CellAwareInvocationAcceptedMatches.Admitted (lambdaIndex site) matchContext :=
    ⟨_, CompatibleMatchAmbientLowering.PolicySuccess.extend (by rfl)
        ⟨_, CallableIndexedAmbient.definitions_exact whole.indexed⟩,
      by rfl, by rfl, Core.DataEnvironment.Extends.refl whole.indexed.layouts.definitions⟩
  obtain ⟨tree, ready, contexts⟩ := body.tree.refine_matches (lambdaIndex site).assignment_policy
    (lambdaIndex site).bitNot_policy matchPolicy admitted
  have lambdaFound := code.sourceFound
  rw [source_eq_nested row site same] at lambdaFound
  have shape := checks.bodiesShaped code.id code.sourceNode function.parameters function.resultType function.body
    lambdaFound code.sourceForm
  rw [← view_eq_nested row site same] at shape
  have sameSource : (lambdaIndex site).compilerSource = (lambdaIndex site).source := by
    change code.view = function.source
    rw [site.view, site.source]
  exact ⟨⟨body.flow, tree, body.emitted⟩, CellAwareInvocationAcceptedBodyShape.covered (lambdaIndex site) sameSource
    tree ready contexts shape⟩

end RowsNested

section BoundsNested
open CallableIndexedOwnedFunctionValues (Header Key OwnedKey)
open CellAwareInvocationAcceptedNestedTrees (Nested IndirectRegime NamedValuesOf)
open CellAwareInvocationAcceptedLambdaApplication (lambdaIndex)
open CellAwareInvocationAcceptedNestedBounds (PreservedBelow ReflectedBelow)
open CellAwareInvocationAcceptedLambdaTrees (Copied)
open CellAwareLambdaCertificates (Receipt)
variable {headers : List (Header whole (Program.ofChecked whole.sourceProgram))}
  {keys : List (Key whole (Program.ofChecked whole.sourceProgram))}
  {bodyRegistry : SourceCoreRawMetadata.Registry} {semanticFaults : FunctionCalls.FaultRep}
  (profile : whole.compatible.checked.catalog.callableContracts = true)
  {completion : CallableIndexedOwnedPublicFaultReceivers.Receiver whole.indexed}
  (receiver : CallableIndexedOwnedPublicFaultReceiverTables.IssuedAt whole.indexed completion.entry
    completion.result.context.registry completion.result.extension completion.result.diagnostics)
  (support : SelectedCompilationNamedSupport.Support whole)
  {workspace : Workspace.RawWorkspace} {checkFuel : Nat} {sourceCompiled : SourceCoreCompiler.Compiled}
  (artifact : sourceCompiled.artifact? = some whole)
  (checked : checkProgram workspace checkFuel = .ok sourceCompiled.program)
  (wellFormed : ProgramWellFormed (Program.ofChecked whole.sourceProgram))
  {regime : IndirectRegime} {called : DeclarationInstantiation → Prop}
  {header : Header whole (Program.ofChecked whole.sourceProgram)}
  (row : CellAwareInvocationAcceptedCallFamily.LambdaRowNested (headers := headers) called header)
  {function : Dynamic.Closure} {scope : SourceCoreLocalCell.Scope} {administrative : Core.Context}
  {code : CallableIndexedLambdaValues.Code whole.indexed function scope administrative}
  (site : CellAwarePhysicalFunctionOrigins.AcceptedCode code) (same : site.caller = header)
  (owner : OwnedKey keys) (keyPhysical : CallableIndexedOwnedNamedPhysicalCaptures.KeyPhysical owner.key headers)

local notation "rootFunctions" =>
  CellAwarePhysicalFunctionOrigins.functions headers keys bodyRegistry semanticFaults profile
local notation "model" =>
  CompatibleAmbientHeap.payloadModel whole.compatible.checked completion.result.context.registry rootFunctions
local notation "stages" => SelectedCompilationPhysicalProgramSupport.stages whole
local notation "faults" => CallableIndexedOwnedPublicDecodedStagedCallFaults.faults completion.result.diagnostics

include artifact checked wellFormed in
/-- Every registry scope of a closure an accepted lambda site formed has the
guard frame of its row's sidecar, for the declarations of this section. -/
theorem lambda_guard_frame_nested {child : Staging.Recursive.Scope} (selected : (stages).Closure function child)
    {sidecar : SourceCoreStageContracts.Sidecar}
    (issued : SourceCoreStageContracts.prepareSidecar whole.indexed.base.plan
      (CallableIndexedNamedGeneration.context whole.indexed site.caller.named).owner = .ok sidecar) :
    child.guards = CallableLedger.frame sidecar := by
  have program : checkProgram workspace checkFuel = .ok whole.sourceProgram := by
    rw [(sourceCompiled.artifact_fields artifact).1]
    exact checked
  have sourceReceipt := site.source_receipt
  rw [site.compilation, site.active] at sourceReceipt
  obtain ⟨signature, signatureMember, sourceOwner⟩ : ∃ signature ∈ whole.sourceProgram.signatures.functions,
      site.caller.function.source.owner = signature.id := by
    have sourceEq := site.caller.frame.source
    cases site.caller.frame.instantiated with
    | @intro signature definition _ signatureMember definitionMember _ ownerEq _ instanceSource _ _ =>
      obtain ⟨generic, genericMember, rfl⟩ := List.mem_map.mp definitionMember
      obtain ⟨_, _, headerWellFormed⟩ := checkedFunctionHeaderWellFormed_ofCheckProgram program genericMember
      refine ⟨signature, signatureMember, ?_⟩
      rw [sourceEq, instanceSource]
      simpa [StructuralSubstitution.applyTypedSource, FunctionDefinition.ofChecked, BodyDefinition.ofChecked]
        using headerWellFormed.source_owner.trans ownerEq
  have callerSource : function.source = site.caller.function.source := by
    rw [site.source]
    exact site.caller.agreement.source.symm
  have functionOwner : function.source.owner = signature.id := by
    rw [callerSource]
    exact sourceOwner
  exact RecursiveNamedPreparedScopeCoherence.selected_frame
    (SelectedCompilationPhysicalProgramSupport.stagePrepared whole)
    (SourceCoreUnifiedPreparationCertificates.compiled_planPrepared whole) wellFormed signatureMember functionOwner
    issued sourceReceipt selected

include profile receiver support artifact checked wellFormed in
/-- Every reached child of the body of a closure an accepted lambda site formed
that is a nested site of the closure's row preserves its staged Source
execution at a grade, given the applications below the grade. -/
theorem nested_sites_preserves [RecursiveStageMeaning.FaultTokens faults]
    [CellAwareInvocationAcceptedConversionFaults.DirtyToken faults]
    (ports : CellAwareInvocationAcceptedCallExpressions.Ports (headers := headers) site.generation
      (CallableIndexedActualNamedSourceReceipts.header_record whole site.caller))
    (valuePorts : NamedValuesOf whole.indexed.base.plan site.caller.named.signature.key →
      CellAwareNamedValuePorts.ValuePorts site.generation headers)
    (fuel : Nat) {context : SourceSemantics.Context} {invocation : Staging.Recursive.Scope}
    (selected : (stages).Closure function invocation)
    (runtime : Dynamic.SourceRuntimeValid (Program.ofChecked whole.sourceProgram) context (lambdaIndex site).source)
    (covers : invocation.evidence.Covers context)
    (sameLedger : context.solvedRequirements = (lambdaIndex site).compilation.solvedRequirements)
    (size : Nat)
    (applications : PreservedBelow (attachment := fun _ _ _ => True) (headers := headers) (keys := keys) model stages
      faults called size) :
    CellAwareInvocationExpressionBounds.PreservesAt (attachment := fun _ _ _ => True)
      (CallableIndexedOwnedPhysicalCanonicalState.ordinaryCaller owner 1 keyPhysical.locations).forgetSlots context
      model (lambdaIndex site) stages invocation
      (fun childScope id lowered => CellAwareInvocationAcceptedInputs.reached (lambdaIndex site) fuel childScope id
        lowered ∧ Nested whole.indexed site.caller.named (CallableIndexedNamedGeneration.source site.caller.named)
          called id)
      faults size := by
  have record := CallableIndexedActualNamedSourceReceipts.header_record whole site.caller
  have sourceEq : invocation.source = CallableIndexedNamedGeneration.source site.caller.named :=
    ((SelectedCompilationPhysicalProgramSupport.stages whole).source selected).trans site.source
  have sourceRuntime :
      Dynamic.SourceRuntimeValid (Program.ofChecked whole.sourceProgram) context invocation.source := by
    rw [sourceEq, ← site.source]
    exact runtime
  have unique : NodeOccurrencesUnique (CallableIndexedNamedGeneration.source site.caller.named) := by
    rw [← sourceEq]
    exact sourceRuntime.graph.nodeOccurrencesUnique
  have reads := CellAwareInvocationAcceptedNamedInvocation.reads site.generation record site.issuer receiver unique
  have uninitialized : ∀ scope id lowered,
      CompatibleExpressionReads.LoweredRead whole.indexed.fuel
        (SourceCoreCompatibleValues.Context.initial whole.compatible.checked) invocation.source context
        (site.diagnostics.reasonAt site.caller.named.signature.key) scope id lowered →
      ∀ location, faults (.semantic (.uninitializedLocation location))
        (site.diagnostics.reasonAt site.caller.named.signature.key id) := by
    intro scope id lowered receipt location
    obtain ⟨certificate, _type, _binding⟩ := receipt
    have rowSource : invocation.source = (CellAwareInvocationAcceptedNamedInvocation.rowIndex site.generation
        record).source := sourceEq
    exact reads id certificate.node certificate.name certificate.binder (rowSource ▸ certificate.metadata.found)
      certificate.form location
  have missing : CellAwareInvocationAcceptedNestedBounds.MissingDefaults whole completion.result.context.registry
      rootFunctions invocation.source (site.diagnostics.reasonAt site.caller.named.signature.key) faults :=
    CellAwareInvocationAcceptedNestedBounds.missingDefaults site.issuer record sourceEq
      sourceRuntime.graph.nodeOccurrencesUnique receiver rootFunctions
  have sidecars : ∀ {sidecar : SourceCoreStageContracts.Sidecar},
      SourceCoreStageContracts.prepareSidecar whole.indexed.base.plan
        (CallableIndexedNamedGeneration.context whole.indexed site.caller.named).owner = .ok sidecar →
      CallableIndexedOwnedContextualDiagnosticSources.SourceView sidecar.source invocation.source ∧
        NodeOccurrencesUnique sidecar.source ∧ invocation.guards = CallableLedger.frame sidecar := by
    intro sidecar issued
    have rowSource : sidecar.source = invocation.source := by
      rw [sourceEq]
      exact congrArg (fun row : SourceSpecialization.SpecializedFunction => row.function.typedBody)
        (RecursiveNamedPreparedStageScopes.sidecar_caller issued record)
    refine ⟨.inl rowSource.symm, ?_, lambda_guard_frame_nested artifact checked wellFormed site selected issued⟩
    rw [rowSource]
    exact sourceRuntime.graph.nodeOccurrencesUnique
  intro childScope id lowered certified node found typed mapping world administrativeContext environment canonical
    actual actualContext before store ξ outcome after
    environments heaps locals agrees actualTyped initial admitted authority physical
  obtain ⟨certified, namedNested⟩ := certified
  have generated := CellAwareInvocationAcceptedInputs.reached_children certified
  change SourceCoreFunctions.lowerExpressionWithPolicy code.policy code.lowerBody (min fuel code.fuel)
    code.compilation code.view childScope id code.reasonAt = .ok lowered at generated
  rw [site.policy, site.lowerBody, site.compilation, site.view, site.reasonAt] at generated
  have declarations : CompatibleExpressionReads.ScopeDeclarations
      (CallableIndexedNamedGeneration.source site.caller.named) childScope context := by
    have declared := physical.declarations
    change CompatibleExpressionReads.ScopeDeclarations function.source childScope context at declared
    rw [site.source] at declared
    exact declared
  rw [sourceEq] at found typed
  have tree := CellAwareInvocationAcceptedNestedTrees.of_nested (headers := headers) site.generation site.rootFuel
    namedNested unique declarations ports valuePorts found typed generated
  rw [← sourceEq] at tree found typed
  exact CellAwareInvocationAcceptedNestedBounds.preserves_nested_tree (attachment := fun _ _ _ => True)
    (compilation := CallableIndexedNamedGeneration.context whole.indexed site.caller.named) owner
    (CallableIndexedOwnedPhysicalCanonicalState.ordinaryCaller owner 1 keyPhysical.locations) keyPhysical
    (fun state => state.physical) rootFunctions (CallableIndexedLambdaValues.identity_faithful whole.indexed)
    (CellAwarePhysicalFunctionOrigins.observations profile) (CellAwarePhysicalFunctionOrigins.runtime_views profile)
    profile (CellAwareBuiltinValueOrigins.included profile) completion.result.extension sameLedger faults
    uninitialized missing support.registryBodies wellFormed sourceRuntime covers
    (CellAwareInvocationNamedValueBounds.included_root profile)
    (fun represented shape => CellAwareInvocationAcceptedIndirectReceipts.origins profile represented shape)
    (fun represented => CellAwareInvocationAcceptedIndirectReceipts.named_origins profile represented)
    (CellAwareInvocationAcceptedNestedBounds.indirectFaults receiver invocation) sidecars tree size applications
    ⟨rfl, rfl, rfl⟩ found typed environments heaps locals agrees actualTyped initial admitted authority physical

include profile receiver support artifact checked wellFormed in
/-- Every completed native run of a reached child of the body of a closure an
accepted lambda site formed that is a nested site of the closure's row
reconstructs a Source grade, outcome and heap, given the native applications
below the native grade. -/
theorem nested_sites_reflects [RecursiveStageMeaning.FaultTokens faults]
    [CellAwareInvocationAcceptedConversionFaults.DirtyToken faults]
    (ports : CellAwareInvocationAcceptedCallExpressions.Ports (headers := headers) site.generation
      (CallableIndexedActualNamedSourceReceipts.header_record whole site.caller))
    (valuePorts : NamedValuesOf whole.indexed.base.plan site.caller.named.signature.key →
      CellAwareNamedValuePorts.ValuePorts site.generation headers)
    (fuel : Nat) {context : SourceSemantics.Context} {invocation : Staging.Recursive.Scope}
    (selected : (stages).Closure function invocation)
    (runtime : Dynamic.SourceRuntimeValid (Program.ofChecked whole.sourceProgram) context (lambdaIndex site).source)
    (covers : invocation.evidence.Covers context)
    (sameLedger : context.solvedRequirements = (lambdaIndex site).compilation.solvedRequirements)
    (size : Nat)
    (applications : ReflectedBelow (attachment := fun _ _ _ => True) (headers := headers) (keys := keys) model stages
      faults called size) :
    CellAwareInvocationExpressionBounds.ReflectsAt (attachment := fun _ _ _ => True)
      (CallableIndexedOwnedPhysicalCanonicalState.ordinaryCaller owner 1 keyPhysical.locations).forgetSlots context
      model (lambdaIndex site) stages invocation
      (fun childScope id lowered => CellAwareInvocationAcceptedInputs.reached (lambdaIndex site) fuel childScope id
        lowered ∧ Nested whole.indexed site.caller.named (CallableIndexedNamedGeneration.source site.caller.named)
          called id)
      faults size := by
  have record := CallableIndexedActualNamedSourceReceipts.header_record whole site.caller
  have sourceEq : invocation.source = CallableIndexedNamedGeneration.source site.caller.named :=
    ((SelectedCompilationPhysicalProgramSupport.stages whole).source selected).trans site.source
  have sourceRuntime :
      Dynamic.SourceRuntimeValid (Program.ofChecked whole.sourceProgram) context invocation.source := by
    rw [sourceEq, ← site.source]
    exact runtime
  have unique : NodeOccurrencesUnique (CallableIndexedNamedGeneration.source site.caller.named) := by
    rw [← sourceEq]
    exact sourceRuntime.graph.nodeOccurrencesUnique
  have reads := CellAwareInvocationAcceptedNamedInvocation.reads site.generation record site.issuer receiver unique
  have uninitialized : ∀ scope id lowered,
      CompatibleExpressionReads.LoweredRead whole.indexed.fuel
        (SourceCoreCompatibleValues.Context.initial whole.compatible.checked) invocation.source context
        (site.diagnostics.reasonAt site.caller.named.signature.key) scope id lowered →
      ∀ location, faults (.semantic (.uninitializedLocation location))
        (site.diagnostics.reasonAt site.caller.named.signature.key id) := by
    intro scope id lowered receipt location
    obtain ⟨certificate, _type, _binding⟩ := receipt
    have rowSource : invocation.source = (CellAwareInvocationAcceptedNamedInvocation.rowIndex site.generation
        record).source := sourceEq
    exact reads id certificate.node certificate.name certificate.binder (rowSource ▸ certificate.metadata.found)
      certificate.form location
  have missing : CellAwareInvocationAcceptedNestedBounds.MissingDefaults whole completion.result.context.registry
      rootFunctions invocation.source (site.diagnostics.reasonAt site.caller.named.signature.key) faults :=
    CellAwareInvocationAcceptedNestedBounds.missingDefaults site.issuer record sourceEq
      sourceRuntime.graph.nodeOccurrencesUnique receiver rootFunctions
  have sidecars : ∀ {sidecar : SourceCoreStageContracts.Sidecar},
      SourceCoreStageContracts.prepareSidecar whole.indexed.base.plan
        (CallableIndexedNamedGeneration.context whole.indexed site.caller.named).owner = .ok sidecar →
      CallableIndexedOwnedContextualDiagnosticSources.SourceView sidecar.source invocation.source ∧
        NodeOccurrencesUnique sidecar.source ∧ invocation.guards = CallableLedger.frame sidecar := by
    intro sidecar issued
    have rowSource : sidecar.source = invocation.source := by
      rw [sourceEq]
      exact congrArg (fun row : SourceSpecialization.SpecializedFunction => row.function.typedBody)
        (RecursiveNamedPreparedStageScopes.sidecar_caller issued record)
    refine ⟨.inl rowSource.symm, ?_, lambda_guard_frame_nested artifact checked wellFormed site selected issued⟩
    rw [rowSource]
    exact sourceRuntime.graph.nodeOccurrencesUnique
  intro childScope id lowered certified node found typed mapping world administrativeContext environment canonical
    actual actualContext before store ξ value finalStore
    environments heaps locals agrees actualTyped initial admitted authority physical
  obtain ⟨certified, namedNested⟩ := certified
  have generated := CellAwareInvocationAcceptedInputs.reached_children certified
  change SourceCoreFunctions.lowerExpressionWithPolicy code.policy code.lowerBody (min fuel code.fuel)
    code.compilation code.view childScope id code.reasonAt = .ok lowered at generated
  rw [site.policy, site.lowerBody, site.compilation, site.view, site.reasonAt] at generated
  have declarations : CompatibleExpressionReads.ScopeDeclarations
      (CallableIndexedNamedGeneration.source site.caller.named) childScope context := by
    have declared := physical.declarations
    change CompatibleExpressionReads.ScopeDeclarations function.source childScope context at declared
    rw [site.source] at declared
    exact declared
  rw [sourceEq] at found typed
  have tree := CellAwareInvocationAcceptedNestedTrees.of_nested (headers := headers) site.generation site.rootFuel
    namedNested unique declarations ports valuePorts found typed generated
  rw [← sourceEq] at tree found typed
  exact CellAwareInvocationAcceptedNestedBounds.reflects_nested_tree (attachment := fun _ _ _ => True)
    (compilation := CallableIndexedNamedGeneration.context whole.indexed site.caller.named) owner
    (CallableIndexedOwnedPhysicalCanonicalState.ordinaryCaller owner 1 keyPhysical.locations) keyPhysical
    (fun state => state.physical) rootFunctions (CallableIndexedLambdaValues.identity_faithful whole.indexed)
    (CellAwarePhysicalFunctionOrigins.observations profile) (CellAwarePhysicalFunctionOrigins.runtime_views profile)
    profile (CellAwareBuiltinValueOrigins.included profile) completion.result.extension sameLedger faults
    uninitialized missing support.registryBodies wellFormed sourceRuntime covers
    (CellAwareInvocationNamedValueBounds.included_root profile)
    (fun represented shape => CellAwareInvocationAcceptedIndirectReceipts.origins profile represented shape)
    (fun represented => CellAwareInvocationAcceptedIndirectReceipts.named_origins profile represented)
    (CellAwareInvocationAcceptedNestedBounds.indirectFaults receiver invocation) sidecars tree size applications
    ⟨rfl, rfl, rfl⟩ found typed environments heaps locals agrees actualTyped initial admitted authority physical

include same in
/-- The lambda receipt of a reached lambda child of the closure's body, at the
closure's row: the body's lowering is the row's at the named policy of the
closure's root fuel. -/
theorem lambda_site_receipt {fuel : Nat} {childScope : SourceCoreLocalCell.Scope} {id : ExpressionId}
    {lowered : SourceCoreBasic.LoweredExpr}
    (certified : CellAwareInvocationAcceptedInputs.reached (lambdaIndex site) fuel childScope id lowered)
    (lambdaSite : CellAwareInvocationAcceptedLambdaSites.LambdaSite whole.indexed row.named
      (CallableIndexedNamedGeneration.source row.named) id) :
    ∃ lambdaFuel, Nonempty (Receipt site.generation site.rootFuel lambdaFuel
      (CallableIndexedNamedGeneration.source site.caller.named) childScope id (lambdaIndex site).reasonAt lowered) := by
  have namedEq : site.caller.named = row.named := by rw [same, row.sameNamed]
  have namedSite : CellAwareInvocationAcceptedLambdaSites.LambdaSite whole.indexed site.caller.named
      (CallableIndexedNamedGeneration.source site.caller.named) id := by
    rw [namedEq]
    exact lambdaSite
  have accepted := CellAwareInvocationAcceptedInputs.reached_children certified
  change SourceCoreFunctions.lowerExpressionWithPolicy code.policy code.lowerBody (min fuel code.fuel)
    code.compilation code.view childScope id code.reasonAt = .ok lowered at accepted
  rw [site.policy, site.lowerBody, site.compilation, site.view] at accepted
  cases fuelEq : min fuel code.fuel with
  | zero =>
    rw [fuelEq] at accepted
    simp [SourceCoreFunctions.lowerExpressionWithPolicy] at accepted
  | succ lambdaFuel =>
    rw [fuelEq] at accepted
    exact ⟨lambdaFuel, CellAwareLambdaCertificates.Receipt.of_site site.generation site.rootFuel namedSite accepted⟩

include profile same in
/-- The site premises of the formation heads at a reached lambda child of the
closure's body, from its row's checks without C4: the receipt, the copied
scope, its distinct identifiers and the typing of the emitted code at the
row's native prefix, at which the leaf's `prefixContext` types the body. -/
theorem lambda_site_inputs {invocation : Staging.Recursive.Scope}
    (sourceEq : invocation.source = CallableIndexedNamedGeneration.source site.caller.named)
    {fuel : Nat} {childScope : SourceCoreLocalCell.Scope} {id : ExpressionId} {lowered : SourceCoreBasic.LoweredExpr}
    (certified : CellAwareInvocationAcceptedInputs.reached (lambdaIndex site) fuel childScope id lowered)
    (lambdaSite : CellAwareInvocationAcceptedLambdaSites.LambdaSite whole.indexed row.named
      (CallableIndexedNamedGeneration.source row.named) id)
    (context : SourceSemantics.Context) :
    ∃ lambdaFuel,
      Nonempty (Receipt site.generation site.rootFuel lambdaFuel invocation.source childScope id
        (lambdaIndex site).reasonAt lowered) ∧
      (∀ entry ∈ childScope, ∃ binder, CaptureBinders.copiedBinder? invocation.source entry.1 = some binder) ∧
      (childScope.map Prod.fst).Nodup ∧
      ∃ nativeType, HasType (SourceCoreLocalCell.coreContext childScope ++
          RecursiveNamedLambdaFormationHeads.nativePrefix (values := .initial whole.compatible.checked) site.caller)
        lowered.expression nativeType whole.indexed.layouts.definitions := by
  have namedEq : site.caller.named = row.named := by rw [same, row.sameNamed]
  have checks : CellAwareInvocationAcceptedLambdaChecks.WholeNested
      (CallableIndexedNamedGeneration.source site.caller.named) := namedEq ▸ whole_checks_nested row site same
  have initial : Copied (CallableIndexedNamedGeneration.source site.caller.named) (lambdaIndex site).scope :=
    namedEq ▸ initial_nested row site same
  have lambda : CellAwareInvocationAcceptedLambdaChecks.isLambda
      (CallableIndexedNamedGeneration.source site.caller.named) id = true :=
    namedEq ▸ CellAwareInvocationAcceptedLambdaChecks.isLambda_of_form lambdaSite.found lambdaSite.form
  have native : ∃ nativeType, HasType (SourceCoreLocalCell.coreContext (lambdaIndex site).scope ++
      RecursiveNamedLambdaFormationHeads.nativePrefix (values := .initial whole.compatible.checked) site.caller)
      (lambdaIndex site).body nativeType whole.indexed.layouts.definitions :=
    site.prefixContext ▸ CellAwareInvocationAcceptedLambdaApplication.body_native site
  obtain ⟨lambdaFuel, ⟨receipt⟩⟩ := lambda_site_receipt row site same certified lambdaSite
  obtain ⟨copiedScope, scopeNodup, typed⟩ := CellAwareInvocationAcceptedNestedExpressions.site_premises
    (lambdaIndex site) site.view checks initial native certified lambda receipt profile site.issued rfl context
  rw [← sourceEq] at receipt copiedScope
  exact ⟨lambdaFuel, ⟨receipt⟩, copiedScope, scopeNodup, typed⟩

include profile receiver support artifact checked wellFormed row same in
/-- Every reached child of the body of a closure an accepted lambda site of
a lambda row without C4 formed preserves its staged Source execution at a
grade, given the applications below the grade: a nested site by the nested
bounds, and a lambda site by the formation heads at the body's lambda index,
whose formed closure is the root model's leaf at the closure's header. -/
theorem lambda_preserves_nested [RecursiveStageMeaning.FaultTokens faults]
    [CellAwareInvocationAcceptedConversionFaults.DirtyToken faults] (member : site.caller ∈ headers)
    (ports : CellAwareInvocationAcceptedCallExpressions.Ports (headers := headers) site.generation
      (CallableIndexedActualNamedSourceReceipts.header_record whole site.caller))
    (valuePorts : NamedValuesOf whole.indexed.base.plan site.caller.named.signature.key →
      CellAwareNamedValuePorts.ValuePorts site.generation headers)
    (fuel : Nat) {context : SourceSemantics.Context} {invocation : Staging.Recursive.Scope}
    (selected : (stages).Closure function invocation)
    (runtime : Dynamic.SourceRuntimeValid (Program.ofChecked whole.sourceProgram) context (lambdaIndex site).source)
    (covers : invocation.evidence.Covers context)
    (sameLedger : context.solvedRequirements = (lambdaIndex site).compilation.solvedRequirements)
    (size : Nat)
    (applications : PreservedBelow (attachment := fun _ _ _ => True) (headers := headers) (keys := keys) model stages
      faults called size) :
    CellAwareInvocationExpressionBounds.PreservesAt (attachment := fun _ _ _ => True)
      (CallableIndexedOwnedPhysicalCanonicalState.ordinaryCaller owner 1 keyPhysical.locations).forgetSlots context
      model (lambdaIndex site) stages invocation (CellAwareInvocationAcceptedInputs.reached (lambdaIndex site) fuel)
      faults size := by
  have sourceEq : invocation.source = CallableIndexedNamedGeneration.source site.caller.named :=
    ((SelectedCompilationPhysicalProgramSupport.stages whole).source selected).trans site.source
  have sourceRuntime :
      Dynamic.SourceRuntimeValid (Program.ofChecked whole.sourceProgram) context invocation.source := by
    rw [sourceEq, ← site.source]
    exact runtime
  intro childScope id lowered certified node
  rcases reached_sites_nested row site same certified with nested | lambdaSite
  · have namedEq : site.caller.named = row.named := by rw [same, row.sameNamed]
    have namedNested : Nested whole.indexed site.caller.named
        (CallableIndexedNamedGeneration.source site.caller.named) called id := by
      rw [namedEq]
      exact nested
    exact nested_sites_preserves profile receiver support artifact checked wellFormed site owner keyPhysical ports
      valuePorts fuel selected runtime covers sameLedger size applications ⟨certified, namedNested⟩
  · obtain ⟨lambdaSite⟩ := lambdaSite
    obtain ⟨_, ⟨receipt⟩, copiedScope, scopeNodup, typed⟩ :=
      lambda_site_inputs profile row site same sourceEq certified lambdaSite context
    exact CellAwareInvocationAcceptedLambdaBounds.preserves
      (CallableIndexedOwnedPhysicalCanonicalState.ordinaryCaller owner 1 keyPhysical.locations).forgetSlots
      (fun state => ((CallableIndexedOwnedPhysicalCanonicalState.caller 1).slots state).1) site.generation member
      receipt site.reasonAt copiedScope scopeNodup sameLedger profile site.issued site.issuer sourceEq typed
      (index := lambdaIndex site) rfl rfl rfl site.source faults sourceRuntime.graph.nodeOccurrencesUnique
      sourceRuntime covers size ⟨rfl, rfl, rfl⟩

include profile receiver support artifact checked wellFormed row same in
/-- Every completed native run of a reached child of the body of a closure an
accepted lambda site of a lambda row without C4 formed reconstructs a Source
grade, outcome and heap, given the native applications below the native
grade: a nested site by the nested bounds, and a lambda site by the formation
heads at the body's lambda index. -/
theorem lambda_reflects_nested [RecursiveStageMeaning.FaultTokens faults]
    [CellAwareInvocationAcceptedConversionFaults.DirtyToken faults] (member : site.caller ∈ headers)
    (ports : CellAwareInvocationAcceptedCallExpressions.Ports (headers := headers) site.generation
      (CallableIndexedActualNamedSourceReceipts.header_record whole site.caller))
    (valuePorts : NamedValuesOf whole.indexed.base.plan site.caller.named.signature.key →
      CellAwareNamedValuePorts.ValuePorts site.generation headers)
    (fuel : Nat) {context : SourceSemantics.Context} {invocation : Staging.Recursive.Scope}
    (selected : (stages).Closure function invocation)
    (runtime : Dynamic.SourceRuntimeValid (Program.ofChecked whole.sourceProgram) context (lambdaIndex site).source)
    (covers : invocation.evidence.Covers context)
    (sameLedger : context.solvedRequirements = (lambdaIndex site).compilation.solvedRequirements)
    (size : Nat)
    (applications : ReflectedBelow (attachment := fun _ _ _ => True) (headers := headers) (keys := keys) model stages
      faults called size) :
    CellAwareInvocationExpressionBounds.ReflectsAt (attachment := fun _ _ _ => True)
      (CallableIndexedOwnedPhysicalCanonicalState.ordinaryCaller owner 1 keyPhysical.locations).forgetSlots context
      model (lambdaIndex site) stages invocation (CellAwareInvocationAcceptedInputs.reached (lambdaIndex site) fuel)
      faults size := by
  have sourceEq : invocation.source = CallableIndexedNamedGeneration.source site.caller.named :=
    ((SelectedCompilationPhysicalProgramSupport.stages whole).source selected).trans site.source
  have sourceRuntime :
      Dynamic.SourceRuntimeValid (Program.ofChecked whole.sourceProgram) context invocation.source := by
    rw [sourceEq, ← site.source]
    exact runtime
  intro childScope id lowered certified node
  rcases reached_sites_nested row site same certified with nested | lambdaSite
  · have namedEq : site.caller.named = row.named := by rw [same, row.sameNamed]
    have namedNested : Nested whole.indexed site.caller.named
        (CallableIndexedNamedGeneration.source site.caller.named) called id := by
      rw [namedEq]
      exact nested
    exact nested_sites_reflects profile receiver support artifact checked wellFormed site owner keyPhysical ports
      valuePorts fuel selected runtime covers sameLedger size applications ⟨certified, namedNested⟩
  · obtain ⟨lambdaSite⟩ := lambdaSite
    obtain ⟨_, ⟨receipt⟩, copiedScope, scopeNodup, typed⟩ :=
      lambda_site_inputs profile row site same sourceEq certified lambdaSite context
    exact CellAwareInvocationAcceptedLambdaBounds.reflects
      (CallableIndexedOwnedPhysicalCanonicalState.ordinaryCaller owner 1 keyPhysical.locations).forgetSlots
      (fun state => ((CallableIndexedOwnedPhysicalCanonicalState.caller 1).slots state).1) site.generation member
      receipt site.reasonAt copiedScope scopeNodup sameLedger profile site.issued site.issuer sourceEq typed
      (index := lambdaIndex site) rfl rfl rfl site.source faults sourceRuntime.graph.nodeOccurrencesUnique
      sourceRuntime covers size ⟨rfl, rfl, rfl⟩

include profile receiver support artifact checked wellFormed row same in
/-- The reached-expression input of the lambda application, at a budget, for a
closure an accepted lambda site of a lambda row without C4 formed, given the
applications below every grade below the budget. -/
theorem lambda_reached_nested (member : site.caller ∈ headers)
    (ports : CellAwareInvocationAcceptedCallExpressions.Ports (headers := headers) site.generation
      (CallableIndexedActualNamedSourceReceipts.header_record whole site.caller))
    (valuePorts : NamedValuesOf whole.indexed.base.plan site.caller.named.signature.key →
      CellAwareNamedValuePorts.ValuePorts site.generation headers)
    (budget : Nat)
    (preserved : ∀ size, size < budget → PreservedBelow (attachment := fun _ _ _ => True) (headers := headers)
      (keys := keys) model stages faults called size)
    (reflected : ∀ size, size < budget → ReflectedBelow (attachment := fun _ _ _ => True) (headers := headers)
      (keys := keys) model stages faults called size) :
    ∀ {child : Staging.Recursive.Scope}, (stages).Closure function child →
      CellAwareInvocationAcceptedInputs.ReachedExpressions (attachment := fun _ _ _ => True)
        (receiving := completion.result.context.registry) (functions := rootFunctions)
        (CallableIndexedOwnedPhysicalCanonicalState.ordinaryCaller owner 1 keyPhysical.locations).forgetSlots
        (lambdaIndex site) stages child faults budget := by
  haveI := CallableIndexedOwnedPublicDecodedStagedCallFaults.tokens
    (CallableIndexedOwnedReceivingPreparedShapeInterpretations.issued_panicFree whole receiver)
  haveI := CellAwareInvocationAcceptedConversionFaults.dirtyToken
    (CallableIndexedOwnedReceivingPreparedShapeInterpretations.issued_panicFree whole receiver)
  intro child selected fuel context runtime covers sameLedger
  exact ⟨fun size smaller => lambda_preserves_nested profile receiver support artifact checked wellFormed row site
      same owner keyPhysical member ports valuePorts fuel selected runtime covers sameLedger size
      (preserved size smaller),
    fun size smaller => lambda_reflects_nested profile receiver support artifact checked wellFormed row site same
      owner keyPhysical member ports valuePorts fuel selected runtime covers sameLedger size (reflected size smaller)⟩

end BoundsNested

section RowsArms
open CallableIndexedOwnedFunctionValues (Header)
open CellAwareInvocationAcceptedNestedTrees (Nested IndirectRegime)
open CellAwareInvocationAcceptedLambdaApplication (lambdaIndex)
variable {headers : List (Header whole (Program.ofChecked whole.sourceProgram))}
  {regime : IndirectRegime} {called : DeclarationInstantiation → Prop}
  {header : Header whole (Program.ofChecked whole.sourceProgram)}
  (row : CellAwareInvocationAcceptedCallFamily.LambdaRowArms (headers := headers) called header)
  {function : Dynamic.Closure} {scope : SourceCoreLocalCell.Scope} {administrative : Core.Context}
  {code : CallableIndexedLambdaValues.Code whole.indexed function scope administrative}
  (site : CellAwarePhysicalFunctionOrigins.AcceptedCode code) (same : site.caller = header)

include same in
/-- The closure's Source is its row's, for a row under C2′. -/
theorem source_eq_arms : function.source = CallableIndexedNamedGeneration.source row.named := by
  exact source_eq_nested row.nested site same

include same in
/-- The body's compiler Source is its row's, for a row under C2′. -/
theorem view_eq_arms : (lambdaIndex site).compilerSource = CallableIndexedNamedGeneration.source row.named := by
  exact view_eq_nested row.nested site same

include same in
/-- The lambda the closure was formed from is a lambda site of its row under
C2′, by the row's sweep. -/
theorem code_site_arms :
    Nonempty (CellAwareInvocationAcceptedLambdaSites.LambdaSite whole.indexed row.named
      (CallableIndexedNamedGeneration.source row.named) code.id) := by
  exact code_site_nested row.nested site same

include same in
/-- The whole-row checks with C2′ of the closure's row hold. -/
theorem whole_checks_arms :
    CellAwareInvocationAcceptedLambdaChecks.WholeArms (CallableIndexedNamedGeneration.source row.named) :=
  row.lambdas ⟨code.id, code_site_arms row site same⟩

include same in
/-- Every child the trees of the closure's body reach is a nested site of the
closure's row under C2′: `reached_sites_nested` makes it a nested site or a
lambda site, and the child is reached from the body's statements
(`Tree.children_reaches`), so C4 excludes a lambda site in a lambda's body. -/
theorem reached_nested_arms {fuel : Nat} {childScope : SourceCoreLocalCell.Scope} {id : ExpressionId}
    {lowered : SourceCoreBasic.LoweredExpr}
    (certified : CellAwareInvocationAcceptedInputs.reached (lambdaIndex site) fuel childScope id lowered) :
    Nested whole.indexed row.named (CallableIndexedNamedGeneration.source row.named) called id := by
  have checks := whole_checks_arms row site same
  rcases reached_sites_nested row.nested site same certified with nested | lambdaSite
  · exact nested
  · obtain ⟨lambdaSite⟩ := lambdaSite
    have view := view_eq_arms row site same
    have lambda : CellAwareInvocationAcceptedLambdaChecks.isLambda (CallableIndexedNamedGeneration.source row.named)
        id = true := CellAwareInvocationAcceptedLambdaChecks.isLambda_of_form lambdaSite.found lambdaSite.form
    obtain ⟨body, _, child, member, _, _, childExpression, _⟩ := certified
    have reachedChild : (lambdaIndex site).Reached (.expression child.expression) :=
      CellAwareInvocationAcceptedLambdaTrees.Tree.children_reaches
        (fun read => AcceptedNamedBodyFlow.read_found ((lambdaIndex site).statement_reader ▸ read)) body.tree
        (fun _ inner => (lambdaIndex site).body_root inner) child member
    rw [childExpression] at reachedChild
    have lambdaFound := code.sourceFound
    rw [source_eq_arms row site same] at lambdaFound
    have reach : CallableLambdaBodyReachability.Reaches (CallableIndexedNamedGeneration.source row.named)
        (function.body.map NodeId.statement) (.expression id) := by
      have reached := reachedChild
      unfold ActualBodyInvocation.Index.Reached at reached
      rw [view] at reached
      exact reached
    have free := checks.bodiesFree code.id code.sourceNode function.parameters function.resultType function.body
      lambdaFound code.sourceForm id reach
    rw [lambda] at free
    cases free

include row same in
/-- The static receipts of the closure's body for a row under C2′: the body's
refined receipt, covered from C5's shape at the lambda's result. -/
theorem bodies_arms : CellAwareInvocationAcceptedLambdaApplication.Bodies site := by
  exact bodies_nested row.nested site same

end RowsArms

section BoundsArms
open CallableIndexedOwnedFunctionValues (Header Key OwnedKey)
open CellAwareInvocationAcceptedNestedTrees (Nested IndirectRegime NamedValuesOf)
open CellAwareInvocationAcceptedLambdaApplication (lambdaIndex)
open CellAwareInvocationAcceptedNestedBounds (PreservedBelow ReflectedBelow)
variable {headers : List (Header whole (Program.ofChecked whole.sourceProgram))}
  {keys : List (Key whole (Program.ofChecked whole.sourceProgram))}
  {bodyRegistry : SourceCoreRawMetadata.Registry} {semanticFaults : FunctionCalls.FaultRep}
  (profile : whole.compatible.checked.catalog.callableContracts = true)
  {completion : CallableIndexedOwnedPublicFaultReceivers.Receiver whole.indexed}
  (receiver : CallableIndexedOwnedPublicFaultReceiverTables.IssuedAt whole.indexed completion.entry
    completion.result.context.registry completion.result.extension completion.result.diagnostics)
  (support : SelectedCompilationNamedSupport.Support whole)
  {workspace : Workspace.RawWorkspace} {checkFuel : Nat} {sourceCompiled : SourceCoreCompiler.Compiled}
  (artifact : sourceCompiled.artifact? = some whole)
  (checked : checkProgram workspace checkFuel = .ok sourceCompiled.program)
  (wellFormed : ProgramWellFormed (Program.ofChecked whole.sourceProgram))
  {regime : IndirectRegime} {called : DeclarationInstantiation → Prop}
  {header : Header whole (Program.ofChecked whole.sourceProgram)}
  (row : CellAwareInvocationAcceptedCallFamily.LambdaRowArms (headers := headers) called header)
  {function : Dynamic.Closure} {scope : SourceCoreLocalCell.Scope} {administrative : Core.Context}
  {code : CallableIndexedLambdaValues.Code whole.indexed function scope administrative}
  (site : CellAwarePhysicalFunctionOrigins.AcceptedCode code) (same : site.caller = header)
  (owner : OwnedKey keys) (keyPhysical : CallableIndexedOwnedNamedPhysicalCaptures.KeyPhysical owner.key headers)

local notation "rootFunctions" =>
  CellAwarePhysicalFunctionOrigins.functions headers keys bodyRegistry semanticFaults profile
local notation "model" =>
  CompatibleAmbientHeap.payloadModel whole.compatible.checked completion.result.context.registry rootFunctions
local notation "stages" => SelectedCompilationPhysicalProgramSupport.stages whole
local notation "faults" => CallableIndexedOwnedPublicDecodedStagedCallFaults.faults completion.result.diagnostics

include artifact checked wellFormed in
/-- Every registry scope of a closure an accepted lambda site formed has the
guard frame of its row's sidecar, for the declarations of this section. -/
theorem lambda_guard_frame_arms {child : Staging.Recursive.Scope} (selected : (stages).Closure function child)
    {sidecar : SourceCoreStageContracts.Sidecar}
    (issued : SourceCoreStageContracts.prepareSidecar whole.indexed.base.plan
      (CallableIndexedNamedGeneration.context whole.indexed site.caller.named).owner = .ok sidecar) :
    child.guards = CallableLedger.frame sidecar := by
  exact lambda_guard_frame_nested artifact checked wellFormed site selected issued

include profile receiver support artifact checked wellFormed row same in
/-- Every reached child of the body of a closure an accepted lambda site of
a lambda row under C2′ formed preserves its staged Source execution at a
grade, given the applications below the grade. -/
theorem lambda_preserves_arms [RecursiveStageMeaning.FaultTokens faults]
    [CellAwareInvocationAcceptedConversionFaults.DirtyToken faults]
    (ports : CellAwareInvocationAcceptedCallExpressions.Ports (headers := headers) site.generation
      (CallableIndexedActualNamedSourceReceipts.header_record whole site.caller))
    (valuePorts : NamedValuesOf whole.indexed.base.plan site.caller.named.signature.key →
      CellAwareNamedValuePorts.ValuePorts site.generation headers)
    (fuel : Nat) {context : SourceSemantics.Context} {invocation : Staging.Recursive.Scope}
    (selected : (stages).Closure function invocation)
    (runtime : Dynamic.SourceRuntimeValid (Program.ofChecked whole.sourceProgram) context (lambdaIndex site).source)
    (covers : invocation.evidence.Covers context)
    (sameLedger : context.solvedRequirements = (lambdaIndex site).compilation.solvedRequirements)
    (size : Nat)
    (applications : PreservedBelow (attachment := fun _ _ _ => True) (headers := headers) (keys := keys) model stages
      faults called size) :
    CellAwareInvocationExpressionBounds.PreservesAt (attachment := fun _ _ _ => True)
      (CallableIndexedOwnedPhysicalCanonicalState.ordinaryCaller owner 1 keyPhysical.locations).forgetSlots context
      model (lambdaIndex site) stages invocation (CellAwareInvocationAcceptedInputs.reached (lambdaIndex site) fuel)
      faults size := by
  intro childScope id lowered certified node
  have namedEq : site.caller.named = row.named := by rw [same, row.sameNamed]
  have nested : Nested whole.indexed site.caller.named (CallableIndexedNamedGeneration.source site.caller.named)
      called id := by
    rw [namedEq]
    exact reached_nested_arms row site same certified
  exact nested_sites_preserves profile receiver support artifact checked wellFormed site owner keyPhysical ports
    valuePorts fuel selected runtime covers sameLedger size applications ⟨certified, nested⟩

include profile receiver support artifact checked wellFormed row same in
/-- Every completed native run of a reached child of the body of a closure an
accepted lambda site of a lambda row under C2′ formed reconstructs a Source
grade, outcome and heap, given the native applications below the native
grade. -/
theorem lambda_reflects_arms [RecursiveStageMeaning.FaultTokens faults]
    [CellAwareInvocationAcceptedConversionFaults.DirtyToken faults]
    (ports : CellAwareInvocationAcceptedCallExpressions.Ports (headers := headers) site.generation
      (CallableIndexedActualNamedSourceReceipts.header_record whole site.caller))
    (valuePorts : NamedValuesOf whole.indexed.base.plan site.caller.named.signature.key →
      CellAwareNamedValuePorts.ValuePorts site.generation headers)
    (fuel : Nat) {context : SourceSemantics.Context} {invocation : Staging.Recursive.Scope}
    (selected : (stages).Closure function invocation)
    (runtime : Dynamic.SourceRuntimeValid (Program.ofChecked whole.sourceProgram) context (lambdaIndex site).source)
    (covers : invocation.evidence.Covers context)
    (sameLedger : context.solvedRequirements = (lambdaIndex site).compilation.solvedRequirements)
    (size : Nat)
    (applications : ReflectedBelow (attachment := fun _ _ _ => True) (headers := headers) (keys := keys) model stages
      faults called size) :
    CellAwareInvocationExpressionBounds.ReflectsAt (attachment := fun _ _ _ => True)
      (CallableIndexedOwnedPhysicalCanonicalState.ordinaryCaller owner 1 keyPhysical.locations).forgetSlots context
      model (lambdaIndex site) stages invocation (CellAwareInvocationAcceptedInputs.reached (lambdaIndex site) fuel)
      faults size := by
  intro childScope id lowered certified node
  have namedEq : site.caller.named = row.named := by rw [same, row.sameNamed]
  have nested : Nested whole.indexed site.caller.named (CallableIndexedNamedGeneration.source site.caller.named)
      called id := by
    rw [namedEq]
    exact reached_nested_arms row site same certified
  exact nested_sites_reflects profile receiver support artifact checked wellFormed site owner keyPhysical ports
    valuePorts fuel selected runtime covers sameLedger size applications ⟨certified, nested⟩

include profile receiver support artifact checked wellFormed row same in
/-- The reached-expression input of the lambda application, at a budget, for a
closure an accepted lambda site of a lambda row under C2′ formed, given the
applications below every grade below the budget. -/
theorem lambda_reached_arms
    (ports : CellAwareInvocationAcceptedCallExpressions.Ports (headers := headers) site.generation
      (CallableIndexedActualNamedSourceReceipts.header_record whole site.caller))
    (valuePorts : NamedValuesOf whole.indexed.base.plan site.caller.named.signature.key →
      CellAwareNamedValuePorts.ValuePorts site.generation headers)
    (budget : Nat)
    (preserved : ∀ size, size < budget → PreservedBelow (attachment := fun _ _ _ => True) (headers := headers)
      (keys := keys) model stages faults called size)
    (reflected : ∀ size, size < budget → ReflectedBelow (attachment := fun _ _ _ => True) (headers := headers)
      (keys := keys) model stages faults called size) :
    ∀ {child : Staging.Recursive.Scope}, (stages).Closure function child →
      CellAwareInvocationAcceptedInputs.ReachedExpressions (attachment := fun _ _ _ => True)
        (receiving := completion.result.context.registry) (functions := rootFunctions)
        (CallableIndexedOwnedPhysicalCanonicalState.ordinaryCaller owner 1 keyPhysical.locations).forgetSlots
        (lambdaIndex site) stages child faults budget := by
  haveI := CallableIndexedOwnedPublicDecodedStagedCallFaults.tokens
    (CallableIndexedOwnedReceivingPreparedShapeInterpretations.issued_panicFree whole receiver)
  haveI := CellAwareInvocationAcceptedConversionFaults.dirtyToken
    (CallableIndexedOwnedReceivingPreparedShapeInterpretations.issued_panicFree whole receiver)
  intro child selected fuel context runtime covers sameLedger
  exact ⟨fun size smaller => lambda_preserves_arms profile receiver support artifact checked wellFormed row site same
      owner keyPhysical ports valuePorts fuel selected runtime covers sameLedger size (preserved size smaller),
    fun size smaller => lambda_reflects_arms profile receiver support artifact checked wellFormed row site same
      owner keyPhysical ports valuePorts fuel selected runtime covers sameLedger size (reflected size smaller)⟩

end BoundsArms

section Rows
open CallableIndexedOwnedFunctionValues (Header)
open CellAwareInvocationAcceptedNestedTrees (Nested IndirectRegime)
open CellAwareInvocationAcceptedLambdaApplication (lambdaIndex)
variable {headers : List (Header whole (Program.ofChecked whole.sourceProgram))}
  {regime : IndirectRegime} {called : DeclarationInstantiation → Prop}
  {header : Header whole (Program.ofChecked whole.sourceProgram)}
  (row : CellAwareInvocationAcceptedCallFamily.LambdaRow (headers := headers) called header)
  {function : Dynamic.Closure} {scope : SourceCoreLocalCell.Scope} {administrative : Core.Context}
  {code : CallableIndexedLambdaValues.Code whole.indexed function scope administrative}
  (site : CellAwarePhysicalFunctionOrigins.AcceptedCode code) (same : site.caller = header)

include same in
/-- The closure's Source is its row's. -/
theorem source_eq : function.source = CallableIndexedNamedGeneration.source row.named := by
  exact source_eq_arms row.arms site same

include same in
/-- The body's compiler Source is its row's. -/
theorem view_eq : (lambdaIndex site).compilerSource = CallableIndexedNamedGeneration.source row.named := by
  exact view_eq_arms row.arms site same

include same in
/-- The lambda the closure was formed from is a lambda site of its row, by the
row's sweep. -/
theorem code_site :
    Nonempty (CellAwareInvocationAcceptedLambdaSites.LambdaSite whole.indexed row.named
      (CallableIndexedNamedGeneration.source row.named) code.id) := by
  exact code_site_arms row.arms site same

include same in
/-- The whole-row checks of the closure's row hold. -/
theorem whole_checks :
    CellAwareInvocationAcceptedLambdaChecks.Whole (CallableIndexedNamedGeneration.source row.named) :=
  row.lambdas ⟨code.id, code_site row site same⟩

include same in
/-- Every child the trees of the closure's body reach is a nested site of the
closure's row. -/
theorem reached_nested {fuel : Nat} {childScope : SourceCoreLocalCell.Scope} {id : ExpressionId}
    {lowered : SourceCoreBasic.LoweredExpr}
    (certified : CellAwareInvocationAcceptedInputs.reached (lambdaIndex site) fuel childScope id lowered) :
    Nested whole.indexed row.named (CallableIndexedNamedGeneration.source row.named) called id := by
  exact reached_nested_arms row.arms site same certified

include row same in
/-- The static receipts of the closure's body: the body's refined receipt,
covered from C5's shape at the lambda's result. -/
theorem bodies : CellAwareInvocationAcceptedLambdaApplication.Bodies site := by
  exact bodies_arms row.arms site same

end Rows

section Bounds
open CallableIndexedOwnedFunctionValues (Header Key OwnedKey)
open CellAwareInvocationAcceptedNestedTrees (Nested IndirectRegime NamedValuesOf)
open CellAwareInvocationAcceptedLambdaApplication (lambdaIndex)
open CellAwareInvocationAcceptedNestedBounds (PreservedBelow ReflectedBelow)
variable {headers : List (Header whole (Program.ofChecked whole.sourceProgram))}
  {keys : List (Key whole (Program.ofChecked whole.sourceProgram))}
  {bodyRegistry : SourceCoreRawMetadata.Registry} {semanticFaults : FunctionCalls.FaultRep}
  (profile : whole.compatible.checked.catalog.callableContracts = true)
  {completion : CallableIndexedOwnedPublicFaultReceivers.Receiver whole.indexed}
  (receiver : CallableIndexedOwnedPublicFaultReceiverTables.IssuedAt whole.indexed completion.entry
    completion.result.context.registry completion.result.extension completion.result.diagnostics)
  (support : SelectedCompilationNamedSupport.Support whole)
  {workspace : Workspace.RawWorkspace} {checkFuel : Nat} {sourceCompiled : SourceCoreCompiler.Compiled}
  (artifact : sourceCompiled.artifact? = some whole)
  (checked : checkProgram workspace checkFuel = .ok sourceCompiled.program)
  (wellFormed : ProgramWellFormed (Program.ofChecked whole.sourceProgram))
  {regime : IndirectRegime} {called : DeclarationInstantiation → Prop}
  {header : Header whole (Program.ofChecked whole.sourceProgram)}
  (row : CellAwareInvocationAcceptedCallFamily.LambdaRow (headers := headers) called header)
  {function : Dynamic.Closure} {scope : SourceCoreLocalCell.Scope} {administrative : Core.Context}
  {code : CallableIndexedLambdaValues.Code whole.indexed function scope administrative}
  (site : CellAwarePhysicalFunctionOrigins.AcceptedCode code) (same : site.caller = header)
  (owner : OwnedKey keys) (keyPhysical : CallableIndexedOwnedNamedPhysicalCaptures.KeyPhysical owner.key headers)

local notation "rootFunctions" =>
  CellAwarePhysicalFunctionOrigins.functions headers keys bodyRegistry semanticFaults profile
local notation "model" =>
  CompatibleAmbientHeap.payloadModel whole.compatible.checked completion.result.context.registry rootFunctions
local notation "stages" => SelectedCompilationPhysicalProgramSupport.stages whole
local notation "faults" => CallableIndexedOwnedPublicDecodedStagedCallFaults.faults completion.result.diagnostics

include artifact checked wellFormed in
/-- Every registry scope of a closure an accepted lambda site formed has the
guard frame of its row's sidecar. -/
theorem lambda_guard_frame {child : Staging.Recursive.Scope} (selected : (stages).Closure function child)
    {sidecar : SourceCoreStageContracts.Sidecar}
    (issued : SourceCoreStageContracts.prepareSidecar whole.indexed.base.plan
      (CallableIndexedNamedGeneration.context whole.indexed site.caller.named).owner = .ok sidecar) :
    child.guards = CallableLedger.frame sidecar := by
  exact lambda_guard_frame_arms artifact checked wellFormed site selected issued

include profile receiver support artifact checked wellFormed row same in
/-- Every reached child of the body of a closure an accepted lambda site of
a lambda row formed preserves its staged Source execution at a grade, given
the applications below the grade. -/
theorem lambda_preserves [RecursiveStageMeaning.FaultTokens faults]
    [CellAwareInvocationAcceptedConversionFaults.DirtyToken faults]
    (ports : CellAwareInvocationAcceptedCallExpressions.Ports (headers := headers) site.generation
      (CallableIndexedActualNamedSourceReceipts.header_record whole site.caller))
    (valuePorts : NamedValuesOf whole.indexed.base.plan site.caller.named.signature.key →
      CellAwareNamedValuePorts.ValuePorts site.generation headers)
    (fuel : Nat) {context : SourceSemantics.Context} {invocation : Staging.Recursive.Scope}
    (selected : (stages).Closure function invocation)
    (runtime : Dynamic.SourceRuntimeValid (Program.ofChecked whole.sourceProgram) context (lambdaIndex site).source)
    (covers : invocation.evidence.Covers context)
    (sameLedger : context.solvedRequirements = (lambdaIndex site).compilation.solvedRequirements)
    (size : Nat)
    (applications : PreservedBelow (attachment := fun _ _ _ => True) (headers := headers) (keys := keys) model stages
      faults called size) :
    CellAwareInvocationExpressionBounds.PreservesAt (attachment := fun _ _ _ => True)
      (CallableIndexedOwnedPhysicalCanonicalState.ordinaryCaller owner 1 keyPhysical.locations).forgetSlots context
      model (lambdaIndex site) stages invocation (CellAwareInvocationAcceptedInputs.reached (lambdaIndex site) fuel)
      faults size := by
  exact lambda_preserves_arms profile receiver support artifact checked wellFormed row.arms site same owner
    keyPhysical ports valuePorts fuel selected runtime covers sameLedger size applications

include profile receiver support artifact checked wellFormed row same in
/-- Every completed native run of a reached child of the body of a closure an
accepted lambda site of a lambda row formed reconstructs a Source grade,
outcome and heap, given the native applications below the native grade. -/
theorem lambda_reflects [RecursiveStageMeaning.FaultTokens faults]
    [CellAwareInvocationAcceptedConversionFaults.DirtyToken faults]
    (ports : CellAwareInvocationAcceptedCallExpressions.Ports (headers := headers) site.generation
      (CallableIndexedActualNamedSourceReceipts.header_record whole site.caller))
    (valuePorts : NamedValuesOf whole.indexed.base.plan site.caller.named.signature.key →
      CellAwareNamedValuePorts.ValuePorts site.generation headers)
    (fuel : Nat) {context : SourceSemantics.Context} {invocation : Staging.Recursive.Scope}
    (selected : (stages).Closure function invocation)
    (runtime : Dynamic.SourceRuntimeValid (Program.ofChecked whole.sourceProgram) context (lambdaIndex site).source)
    (covers : invocation.evidence.Covers context)
    (sameLedger : context.solvedRequirements = (lambdaIndex site).compilation.solvedRequirements)
    (size : Nat)
    (applications : ReflectedBelow (attachment := fun _ _ _ => True) (headers := headers) (keys := keys) model stages
      faults called size) :
    CellAwareInvocationExpressionBounds.ReflectsAt (attachment := fun _ _ _ => True)
      (CallableIndexedOwnedPhysicalCanonicalState.ordinaryCaller owner 1 keyPhysical.locations).forgetSlots context
      model (lambdaIndex site) stages invocation (CellAwareInvocationAcceptedInputs.reached (lambdaIndex site) fuel)
      faults size := by
  exact lambda_reflects_arms profile receiver support artifact checked wellFormed row.arms site same owner
    keyPhysical ports valuePorts fuel selected runtime covers sameLedger size applications

include profile receiver support artifact checked wellFormed row same in
/-- The reached-expression input of the lambda application, at a budget, for a
closure an accepted lambda site of a lambda row formed, given the applications
below every grade below the budget. -/
theorem lambda_reached
    (ports : CellAwareInvocationAcceptedCallExpressions.Ports (headers := headers) site.generation
      (CallableIndexedActualNamedSourceReceipts.header_record whole site.caller))
    (valuePorts : NamedValuesOf whole.indexed.base.plan site.caller.named.signature.key →
      CellAwareNamedValuePorts.ValuePorts site.generation headers)
    (budget : Nat)
    (preserved : ∀ size, size < budget → PreservedBelow (attachment := fun _ _ _ => True) (headers := headers)
      (keys := keys) model stages faults called size)
    (reflected : ∀ size, size < budget → ReflectedBelow (attachment := fun _ _ _ => True) (headers := headers)
      (keys := keys) model stages faults called size) :
    ∀ {child : Staging.Recursive.Scope}, (stages).Closure function child →
      CellAwareInvocationAcceptedInputs.ReachedExpressions (attachment := fun _ _ _ => True)
        (receiving := completion.result.context.registry) (functions := rootFunctions)
        (CallableIndexedOwnedPhysicalCanonicalState.ordinaryCaller owner 1 keyPhysical.locations).forgetSlots
        (lambdaIndex site) stages child faults budget := by
  exact lambda_reached_arms profile receiver support artifact checked wellFormed row.arms site same owner
    keyPhysical ports valuePorts budget preserved reflected

end Bounds

end Solcore.SourceSemantics.CoreLowering.CellAwareInvocationAcceptedLambdaBodies
end

section
/-! The size induction across bodies for a family of lambda rows on the route
with lambdas. The indirect sites' application input holds at every grade from
the admitted headers' applications at the grade (`lambda_applications`): a
closure value applies through its body's meaning below the grade, which the
closure bodies' bounds give from the same input below it, by strong induction;
a closure's caller is an admitted header, by `CoversPlan`, and its row's sweep
and checks give the body's receipts. The family's bodies then have their
reached-expression meaning at every grade (`reached_lambda`), as `reached` has
it on the route without lambdas, and the direct-call heads their applications
(`preserves_lambda`, `reflects_lambda`). The call authority and the named-value
authority of every compilation of an admitted row (`ports`, `valuePorts`) are
inputs, since a closure's body runs at its leaf's own compilation. This
section has the induction for a family of rows without C4 (`LambdaRowNested`):
a closure body may form closures, whose formation heads take the closure's
header among the model's headers, which `BodiesAt` gives; the next section's
follows for rows under C2′ through `LambdaRowArms.nested`. -/
set_option autoImplicit false
set_option Elab.async false
namespace Solcore.SourceSemantics.CoreLowering.CellAwareInvocationAcceptedCallFamily
open Core Frontend SourceInference GeneralHeap ReadOnly CompatiblePayload CoreProof
open CallableIndexedOwnedFunctionState
open CallableIndexedOwnedFunctionValues (Header Key OwnedKey)
open CellAwareInvocationAcceptedNamedInvocation (rowIndex)
open CellAwareInvocationAcceptedNestedTrees (NamedValuesOf)
open CellAwareInvocationAcceptedIndirectPremises (CoversPlan)
open CellAwareInvocationAcceptedLambdaLeaves (InstancesEmpty)
open CellAwareInvocationAcceptedNestedBounds (PreservedBelow ReflectedBelow)

variable {whole : SourceCoreUnifiedCompilation.Compiled}
  {headers : List (Header whole (Program.ofChecked whole.sourceProgram))}
  {keys : List (Key whole (Program.ofChecked whole.sourceProgram))}
  {bodyRegistry : SourceCoreRawMetadata.Registry} {semanticFaults : FunctionCalls.FaultRep}
  (profile : whole.compatible.checked.catalog.callableContracts = true)
  {completion : CallableIndexedOwnedPublicFaultReceivers.Receiver whole.indexed}
  (receiver : CallableIndexedOwnedPublicFaultReceiverTables.IssuedAt whole.indexed completion.entry
    completion.result.context.registry completion.result.extension completion.result.diagnostics)
  (support : SelectedCompilationNamedSupport.Support whole)
  {workspace : Workspace.RawWorkspace} {checkFuel : Nat} {sourceCompiled : SourceCoreCompiler.Compiled}
  (artifact : sourceCompiled.artifact? = some whole)
  (checked : checkProgram workspace checkFuel = .ok sourceCompiled.program)
  (wellFormed : ProgramWellFormed (Program.ofChecked whole.sourceProgram))
  {called : DeclarationInstantiation → Prop} {regime : CellAwareInvocationAcceptedNestedTrees.IndirectRegime}
  (rows : ∀ header, header ∈ headers → called header.instantiation →
    LambdaRowNested (headers := headers) called header)
  (ports : ∀ caller, caller ∈ headers → called caller.instantiation →
    ∀ {diagnostics : SourceCoreDataPlaceFaultSites.Program} {code : Expr}
      (generation : CallableIndexedNamedGeneration.Compilation whole.indexed caller.named diagnostics code),
      CellAwareInvocationAcceptedCallExpressions.Ports (headers := headers) generation
        (CallableIndexedActualNamedSourceReceipts.header_record whole caller))
  (valuePorts : ∀ caller, caller ∈ headers → called caller.instantiation →
    ∀ {diagnostics : SourceCoreDataPlaceFaultSites.Program} {code : Expr}
      (generation : CallableIndexedNamedGeneration.Compilation whole.indexed caller.named diagnostics code),
      NamedValuesOf whole.indexed.base.plan caller.named.signature.key →
      CellAwareNamedValuePorts.ValuePorts generation headers)
  (covers : CoversPlan whole.indexed.base.plan called) (empty : InstancesEmpty whole.indexed.base.locals)

local notation "rootFunctions" =>
  CellAwarePhysicalFunctionOrigins.functions headers keys bodyRegistry semanticFaults profile
local notation "model" =>
  CompatibleAmbientHeap.payloadModel whole.compatible.checked completion.result.context.registry rootFunctions
local notation "stages" => SelectedCompilationPhysicalProgramSupport.stages whole
local notation "faults" => CallableIndexedOwnedPublicDecodedStagedCallFaults.faults completion.result.diagnostics

include profile receiver support artifact checked wellFormed rows ports valuePorts covers empty in
/-- The application input of the indirect sites holds at every grade for a
family of lambda rows without C4, from every admitted header's applications at
the grade. -/
theorem lambda_applications_nested (owner : OwnedKey keys)
    (keyPhysical : CallableIndexedOwnedNamedPhysicalCaptures.KeyPhysical owner.key headers) :
    ∀ grade, (∀ header, header ∈ headers → called header.instantiation →
      CellAwareInvocationAcceptedDirectCalls.PreservesBelow (attachment := fun _ _ _ => True) (headers := headers)
        (keys := keys) model stages faults header grade ∧
      CellAwareInvocationAcceptedDirectCalls.ReflectsBelow (attachment := fun _ _ _ => True) (headers := headers)
        (keys := keys) model stages faults header grade) →
    CellAwareInvocationAcceptedIndirectApplication.PreservesBelow (attachment := fun _ _ _ => True)
      (headers := headers) (keys := keys) model stages faults grade ∧
    CellAwareInvocationAcceptedIndirectApplication.ReflectsBelow (attachment := fun _ _ _ => True)
      (headers := headers) (keys := keys) model stages faults grade := by
  intro grade
  induction grade using Nat.strongRecOn with
  | ind grade ih =>
    intro applications
    have sizes : ∀ callee, callee ∈ headers → called callee.instantiation →
        callee.globals = whole.indexed.base.globals.length :=
      fun callee member admitted => (rows callee member admitted).sameGlobals
    have bundles : ∀ size, size < grade →
        PreservedBelow (attachment := fun _ _ _ => True) (headers := headers) (keys := keys) model stages faults
          called size ∧
        ReflectedBelow (attachment := fun _ _ _ => True) (headers := headers) (keys := keys) model stages faults
          called size := by
      intro size smaller
      have restricted : ∀ header, header ∈ headers → called header.instantiation →
          CellAwareInvocationAcceptedDirectCalls.PreservesBelow (attachment := fun _ _ _ => True)
            (headers := headers) (keys := keys) model stages faults header size ∧
          CellAwareInvocationAcceptedDirectCalls.ReflectsBelow (attachment := fun _ _ _ => True)
            (headers := headers) (keys := keys) model stages faults header size :=
        fun header member admitted =>
          ⟨fun lower less => (applications header member admitted).1 lower (Nat.lt_trans less smaller),
            fun lower less => (applications header member admitted).2 lower (Nat.lt_trans less smaller)⟩
      have indirect := ih size smaller restricted
      exact ⟨⟨fun header member admitted => (restricted header member admitted).1, fun _ _ => indirect.1⟩,
        ⟨fun header member admitted => (restricted header member admitted).2, fun _ _ => indirect.2⟩⟩
    have bodiesAt : ∀ size, size < grade →
        CellAwareInvocationAcceptedLambdaLeaves.BodiesAt (headers := headers) (keys := keys)
          (bodyRegistry := bodyRegistry) (semanticFaults := semanticFaults) (completion := completion) profile
          size := by
      intro size smaller function scope administrative code site member
      have admitted : called site.caller.instantiation := covers _ _ site.caller.target
      refine ⟨CellAwareInvocationAcceptedLambdaBodies.bodies_nested (rows site.caller member admitted) site rfl,
        fun selected => ?_⟩
      exact CellAwareInvocationAcceptedLambdaBodies.lambda_reached_nested profile receiver support artifact checked
        wellFormed (rows site.caller member admitted) site rfl owner keyPhysical member
        (ports site.caller member admitted site.generation) (valuePorts site.caller member admitted site.generation)
        size (fun lower less => (bundles lower (Nat.lt_trans less smaller)).1)
        (fun lower less => (bundles lower (Nat.lt_trans less smaller)).2) selected
    exact ⟨CellAwareInvocationAcceptedIndirectLeaves.preserves_application_with profile stages faults owner keyPhysical
        wellFormed covers sizes (fun header member admitted => (applications header member admitted).1)
        (fun size smaller function => CellAwareInvocationAcceptedLambdaLeaves.preserves_closure profile receiver
          support artifact checked empty (bodiesAt size smaller) function),
      CellAwareInvocationAcceptedIndirectLeaves.reflects_application_with profile stages faults owner keyPhysical
        wellFormed covers sizes (fun header member admitted => (applications header member admitted).2)
        (fun size smaller function => CellAwareInvocationAcceptedLambdaLeaves.reflects_closure profile receiver
          support artifact checked empty (bodiesAt size smaller) function)⟩

include profile receiver support artifact checked wellFormed rows ports valuePorts covers empty in
/-- Every body of a family of lambda rows without C4 has its reached-expression
meaning on the slot-retaining protocol at every grade, on the route with
lambdas, for every owner key with physical locations and every registry scope
of its function. -/
theorem reached_lambda_nested (size : Nat) :
    ∀ header (member : header ∈ headers) (admitted : called header.instantiation) (owner : OwnedKey keys)
      (keyPhysical : CallableIndexedOwnedNamedPhysicalCaptures.KeyPhysical owner.key headers)
      {child : Staging.Recursive.Scope}, (stages).Closure header.function child →
      CellAwareInvocationAcceptedInputs.ReachedExpressions (attachment := fun _ _ _ => True)
        (receiving := completion.result.context.registry) (functions := rootFunctions)
        (CallableIndexedOwnedPhysicalCanonicalState.ordinaryCaller owner 1 keyPhysical.locations).forgetSlots
        (rowIndex (rows header member admitted).generation (rows header member admitted).record) stages child faults
        size := by
  haveI := CallableIndexedOwnedPublicDecodedStagedCallFaults.tokens
    (CallableIndexedOwnedReceivingPreparedShapeInterpretations.issued_panicFree whole receiver)
  haveI := CellAwareInvocationAcceptedConversionFaults.dirtyToken
    (CallableIndexedOwnedReceivingPreparedShapeInterpretations.issued_panicFree whole receiver)
  induction size using Nat.strongRecOn with
  | ind size ih =>
    intro header member admitted owner keyPhysical child selected
    have applications : ∀ callee, callee ∈ headers → called callee.instantiation →
        CellAwareInvocationAcceptedDirectCalls.PreservesBelow (attachment := fun _ _ _ => True)
          (headers := headers) (keys := keys) model stages faults callee size ∧
        CellAwareInvocationAcceptedDirectCalls.ReflectsBelow (attachment := fun _ _ _ => True)
          (headers := headers) (keys := keys) model stages faults callee size := by
      intro callee calleeMember calleeAdmitted
      let row := rows callee calleeMember calleeAdmitted
      refine ⟨fun smaller less => ?_, fun smaller less => ?_⟩
      · exact CellAwareInvocationAcceptedNamedApplication.preserves profile receiver callee row.generation row.record
          row.sameNamed row.sameLayouts row.sameGlobals row.sameBindings row.sameBody row.sameSolved row.projection
          support row.issued row.assignments artifact checked row.body row.covered row.native wellFormed smaller
          (fun calleeOwner calleeKey _ calleeSelected =>
            ih smaller less callee calleeMember calleeAdmitted calleeOwner calleeKey calleeSelected)
      · exact CellAwareInvocationAcceptedNamedApplication.reflects profile receiver callee row.generation row.record
          row.sameNamed row.sameLayouts row.sameGlobals row.sameBindings row.sameBody row.sameSolved row.projection
          support row.issued row.assignments artifact checked row.body row.covered row.native smaller row.bodySelected
          (fun calleeOwner calleeKey _ calleeSelected =>
            ih smaller less callee calleeMember calleeAdmitted calleeOwner calleeKey calleeSelected)
    let row := rows header member admitted
    have sourceEq : child.source = (rowIndex row.generation row.record).source := by
      show child.source = CallableIndexedNamedGeneration.source row.named
      rw [← row.sameNamed]
      exact ((SelectedCompilationPhysicalProgramSupport.stages whole).source selected).trans header.agreement.source
    have unique : NodeOccurrencesUnique (CallableIndexedNamedGeneration.source row.named) := by
      obtain ⟨_facts, certificate⟩ := support.certified header
      have functionUnique : NodeOccurrencesUnique header.function.source := by
        rw [header.frame.source]
        exact certificate.graph_closed.wellFormed.nodeOccurrencesUnique
      rw [← row.sameNamed]
      simpa only [CallableIndexedNamedGeneration.source, header.agreement.source] using functionUnique
    have reads := CellAwareInvocationAcceptedNamedInvocation.reads row.generation row.record row.issuer receiver unique
    have missing : CellAwareInvocationAcceptedNestedBounds.MissingDefaults whole completion.result.context.registry
        rootFunctions child.source (rowIndex row.generation row.record).reasonAt faults :=
      CellAwareInvocationAcceptedNestedBounds.missingDefaults row.issuer row.record sourceEq (sourceEq ▸ unique)
        receiver rootFunctions
    intro fuel context runtime evidence sameLedger
    refine ⟨fun grade smaller => ?_, fun grade smaller => ?_⟩
    · have both : ∀ callee, callee ∈ headers → called callee.instantiation →
          CellAwareInvocationAcceptedDirectCalls.PreservesBelow (attachment := fun _ _ _ => True)
            (headers := headers) (keys := keys) model stages faults callee grade ∧
          CellAwareInvocationAcceptedDirectCalls.ReflectsBelow (attachment := fun _ _ _ => True)
            (headers := headers) (keys := keys) model stages faults callee grade :=
        fun callee member admitted =>
          ⟨fun lower less => (applications callee member admitted).1 lower (Nat.lt_trans less smaller),
            fun lower less => (applications callee member admitted).2 lower (Nat.lt_trans less smaller)⟩
      have bundle : PreservedBelow (attachment := fun _ _ _ => True) (headers := headers) (keys := keys) model stages
          faults called grade :=
        ⟨fun callee member admitted => (both callee member admitted).1,
          fun _ _ => (lambda_applications_nested profile receiver support artifact checked wellFormed rows ports
            valuePorts covers empty owner keyPhysical grade both).1⟩
      intro scope id lowered certified
      exact CellAwareInvocationAcceptedNestedExpressions.reached_preserves_nested row.generation row.record called
        row.closed row.lambdas.lambdaChecks header row.sameNamed member row.issued row.issuer row.sourceInputs
        row.native profile owner keyPhysical stages child faults fuel sourceEq runtime evidence sameLedger grade
        (CellAwareInvocationAcceptedNestedExpressions.preserves row.generation row.record called owner keyPhysical
          stages child faults fuel sourceEq completion.result.extension reads
          (CallableIndexedLambdaValues.identity_faithful whole.indexed)
          (CellAwarePhysicalFunctionOrigins.observations profile)
          (CellAwarePhysicalFunctionOrigins.runtime_views profile) profile
          (CellAwareBuiltinValueOrigins.included profile) missing support.registryBodies wellFormed runtime evidence
          sameLedger row.ports grade bundle row.valuePorts (CellAwareInvocationNamedValueBounds.included_root profile)
          (fun represented shape => CellAwareInvocationAcceptedIndirectReceipts.origins profile represented shape)
          (fun represented => CellAwareInvocationAcceptedIndirectReceipts.named_origins profile represented)
          (CellAwareInvocationAcceptedNestedBounds.indirectFaults receiver child)
          (fun issued => guard_frame artifact checked wellFormed header selected (row.sameNamed ▸ issued)))
        certified
    · have both : ∀ callee, callee ∈ headers → called callee.instantiation →
          CellAwareInvocationAcceptedDirectCalls.PreservesBelow (attachment := fun _ _ _ => True)
            (headers := headers) (keys := keys) model stages faults callee grade ∧
          CellAwareInvocationAcceptedDirectCalls.ReflectsBelow (attachment := fun _ _ _ => True)
            (headers := headers) (keys := keys) model stages faults callee grade :=
        fun callee member admitted =>
          ⟨fun lower less => (applications callee member admitted).1 lower (Nat.lt_trans less smaller),
            fun lower less => (applications callee member admitted).2 lower (Nat.lt_trans less smaller)⟩
      have bundle : ReflectedBelow (attachment := fun _ _ _ => True) (headers := headers) (keys := keys) model stages
          faults called grade :=
        ⟨fun callee member admitted => (both callee member admitted).2,
          fun _ _ => (lambda_applications_nested profile receiver support artifact checked wellFormed rows ports
            valuePorts covers empty owner keyPhysical grade both).2⟩
      intro scope id lowered certified
      exact CellAwareInvocationAcceptedNestedExpressions.reached_reflects_nested row.generation row.record called
        row.closed row.lambdas.lambdaChecks header row.sameNamed member row.issued row.issuer row.sourceInputs
        row.native profile owner keyPhysical stages child faults fuel sourceEq runtime evidence sameLedger grade
        (CellAwareInvocationAcceptedNestedExpressions.reflects row.generation row.record called owner keyPhysical stages
          child faults fuel sourceEq completion.result.extension reads
          (CallableIndexedLambdaValues.identity_faithful whole.indexed)
          (CellAwarePhysicalFunctionOrigins.observations profile)
          (CellAwarePhysicalFunctionOrigins.runtime_views profile) profile
          (CellAwareBuiltinValueOrigins.included profile) missing support.registryBodies wellFormed runtime evidence
          sameLedger row.ports grade bundle row.valuePorts (CellAwareInvocationNamedValueBounds.included_root profile)
          (fun represented shape => CellAwareInvocationAcceptedIndirectReceipts.origins profile represented shape)
          (fun represented => CellAwareInvocationAcceptedIndirectReceipts.named_origins profile represented)
          (CellAwareInvocationAcceptedNestedBounds.indirectFaults receiver child)
          (fun issued => guard_frame artifact checked wellFormed header selected (row.sameNamed ▸ issued)))
        certified

include profile receiver support artifact checked wellFormed rows ports valuePorts covers empty in
/-- The direct-call head's application input holds for every admitted header
of a family of lambda rows without C4 at every Source grade, on the route with
lambdas. -/
theorem preserves_lambda_nested (header : Header whole (Program.ofChecked whole.sourceProgram))
    (member : header ∈ headers) (admitted : called header.instantiation) (size : Nat) :
    CellAwareInvocationAcceptedDirectCalls.PreservesAt (attachment := fun _ _ _ => True) (headers := headers)
      (keys := keys) model stages faults header size :=
  let row := rows header member admitted
  CellAwareInvocationAcceptedNamedApplication.preserves profile receiver header row.generation row.record
    row.sameNamed row.sameLayouts row.sameGlobals row.sameBindings row.sameBody row.sameSolved row.projection
    support row.issued row.assignments artifact checked row.body row.covered row.native wellFormed size
    (fun owner keyPhysical _ selected =>
      reached_lambda_nested profile receiver support artifact checked wellFormed rows ports valuePorts covers empty size
        header member admitted owner keyPhysical selected)

include profile receiver support artifact checked wellFormed rows ports valuePorts covers empty in
/-- The direct-call head's native application input holds for every admitted
header of a family of lambda rows without C4 at every native grade, on the route
with lambdas. -/
theorem reflects_lambda_nested (header : Header whole (Program.ofChecked whole.sourceProgram))
    (member : header ∈ headers) (admitted : called header.instantiation) (size : Nat) :
    CellAwareInvocationAcceptedDirectCalls.ReflectsAt (attachment := fun _ _ _ => True) (headers := headers)
      (keys := keys) model stages faults header size :=
  let row := rows header member admitted
  CellAwareInvocationAcceptedNamedApplication.reflects profile receiver header row.generation row.record
    row.sameNamed row.sameLayouts row.sameGlobals row.sameBindings row.sameBody row.sameSolved row.projection
    support row.issued row.assignments artifact checked row.body row.covered row.native size row.bodySelected
    (fun owner keyPhysical _ selected =>
      reached_lambda_nested profile receiver support artifact checked wellFormed rows ports valuePorts covers empty size
        header member admitted owner keyPhysical selected)

end Solcore.SourceSemantics.CoreLowering.CellAwareInvocationAcceptedCallFamily
end

section
/-! The size induction across bodies for a family of lambda rows on the route
with lambdas. The indirect sites' application input holds at every grade from
the admitted headers' applications at the grade (`lambda_applications`): a
closure value applies through its body's meaning below the grade, which the
closure bodies' bounds give from the same input below it, by strong induction;
a closure's caller is an admitted header, by `CoversPlan`, and its row's sweep
and checks give the body's receipts. The family's bodies then have their
reached-expression meaning at every grade (`reached_lambda`), as `reached` has
it on the route without lambdas, and the direct-call heads their applications
(`preserves_lambda`, `reflects_lambda`). The call authority and the named-value
authority of every compilation of an admitted row (`ports`, `valuePorts`) are
inputs, since a closure's body runs at its leaf's own compilation. This
section has the induction for a family of rows under C2′ (`LambdaRowArms`),
from the previous section's through `LambdaRowArms.nested`, and the next
section's follows for lambda rows through `LambdaRow.arms`. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
namespace Solcore.SourceSemantics.CoreLowering.CellAwareInvocationAcceptedCallFamily
open Core Frontend SourceInference GeneralHeap ReadOnly CompatiblePayload CoreProof
open CallableIndexedOwnedFunctionState
open CallableIndexedOwnedFunctionValues (Header Key OwnedKey)
open CellAwareInvocationAcceptedNamedInvocation (rowIndex)
open CellAwareInvocationAcceptedNestedTrees (NamedValuesOf)
open CellAwareInvocationAcceptedIndirectPremises (CoversPlan)
open CellAwareInvocationAcceptedLambdaLeaves (InstancesEmpty)
open CellAwareInvocationAcceptedNestedBounds (PreservedBelow ReflectedBelow)

variable {whole : SourceCoreUnifiedCompilation.Compiled}
  {headers : List (Header whole (Program.ofChecked whole.sourceProgram))}
  {keys : List (Key whole (Program.ofChecked whole.sourceProgram))}
  {bodyRegistry : SourceCoreRawMetadata.Registry} {semanticFaults : FunctionCalls.FaultRep}
  (profile : whole.compatible.checked.catalog.callableContracts = true)
  {completion : CallableIndexedOwnedPublicFaultReceivers.Receiver whole.indexed}
  (receiver : CallableIndexedOwnedPublicFaultReceiverTables.IssuedAt whole.indexed completion.entry
    completion.result.context.registry completion.result.extension completion.result.diagnostics)
  (support : SelectedCompilationNamedSupport.Support whole)
  {workspace : Workspace.RawWorkspace} {checkFuel : Nat} {sourceCompiled : SourceCoreCompiler.Compiled}
  (artifact : sourceCompiled.artifact? = some whole)
  (checked : checkProgram workspace checkFuel = .ok sourceCompiled.program)
  (wellFormed : ProgramWellFormed (Program.ofChecked whole.sourceProgram))
  {called : DeclarationInstantiation → Prop} {regime : CellAwareInvocationAcceptedNestedTrees.IndirectRegime}
  (rows : ∀ header, header ∈ headers → called header.instantiation →
    LambdaRowArms (headers := headers) called header)
  (ports : ∀ caller, caller ∈ headers → called caller.instantiation →
    ∀ {diagnostics : SourceCoreDataPlaceFaultSites.Program} {code : Expr}
      (generation : CallableIndexedNamedGeneration.Compilation whole.indexed caller.named diagnostics code),
      CellAwareInvocationAcceptedCallExpressions.Ports (headers := headers) generation
        (CallableIndexedActualNamedSourceReceipts.header_record whole caller))
  (valuePorts : ∀ caller, caller ∈ headers → called caller.instantiation →
    ∀ {diagnostics : SourceCoreDataPlaceFaultSites.Program} {code : Expr}
      (generation : CallableIndexedNamedGeneration.Compilation whole.indexed caller.named diagnostics code),
      NamedValuesOf whole.indexed.base.plan caller.named.signature.key →
      CellAwareNamedValuePorts.ValuePorts generation headers)
  (covers : CoversPlan whole.indexed.base.plan called) (empty : InstancesEmpty whole.indexed.base.locals)

local notation "rootFunctions" =>
  CellAwarePhysicalFunctionOrigins.functions headers keys bodyRegistry semanticFaults profile
local notation "model" =>
  CompatibleAmbientHeap.payloadModel whole.compatible.checked completion.result.context.registry rootFunctions
local notation "stages" => SelectedCompilationPhysicalProgramSupport.stages whole
local notation "faults" => CallableIndexedOwnedPublicDecodedStagedCallFaults.faults completion.result.diagnostics

include profile receiver support artifact checked wellFormed rows ports valuePorts covers empty in
/-- The application input of the indirect sites holds at every grade for a
family of lambda rows under C2′, from every admitted header's applications at
the grade. -/
theorem lambda_applications_arms (owner : OwnedKey keys)
    (keyPhysical : CallableIndexedOwnedNamedPhysicalCaptures.KeyPhysical owner.key headers) :
    ∀ grade, (∀ header, header ∈ headers → called header.instantiation →
      CellAwareInvocationAcceptedDirectCalls.PreservesBelow (attachment := fun _ _ _ => True) (headers := headers)
        (keys := keys) model stages faults header grade ∧
      CellAwareInvocationAcceptedDirectCalls.ReflectsBelow (attachment := fun _ _ _ => True) (headers := headers)
        (keys := keys) model stages faults header grade) →
    CellAwareInvocationAcceptedIndirectApplication.PreservesBelow (attachment := fun _ _ _ => True)
      (headers := headers) (keys := keys) model stages faults grade ∧
    CellAwareInvocationAcceptedIndirectApplication.ReflectsBelow (attachment := fun _ _ _ => True)
      (headers := headers) (keys := keys) model stages faults grade := by
  exact lambda_applications_nested profile receiver support artifact checked wellFormed
    (fun callee member admitted => (rows callee member admitted).nested) ports valuePorts covers empty owner keyPhysical

include profile receiver support artifact checked wellFormed rows ports valuePorts covers empty in
/-- Every body of a family of lambda rows under C2′ has its reached-expression
meaning on the slot-retaining protocol at every grade, on the route with
lambdas, for every owner key with physical locations and every registry scope
of its function. -/
theorem reached_lambda_arms (size : Nat) :
    ∀ header (member : header ∈ headers) (admitted : called header.instantiation) (owner : OwnedKey keys)
      (keyPhysical : CallableIndexedOwnedNamedPhysicalCaptures.KeyPhysical owner.key headers)
      {child : Staging.Recursive.Scope}, (stages).Closure header.function child →
      CellAwareInvocationAcceptedInputs.ReachedExpressions (attachment := fun _ _ _ => True)
        (receiving := completion.result.context.registry) (functions := rootFunctions)
        (CallableIndexedOwnedPhysicalCanonicalState.ordinaryCaller owner 1 keyPhysical.locations).forgetSlots
        (rowIndex (rows header member admitted).generation (rows header member admitted).record) stages child faults
        size := by
  exact reached_lambda_nested profile receiver support artifact checked wellFormed
    (fun callee member admitted => (rows callee member admitted).nested) ports valuePorts covers empty size

include profile receiver support artifact checked wellFormed rows ports valuePorts covers empty in
/-- The direct-call head's application input holds for every admitted header
of a family of lambda rows under C2′ at every Source grade, on the route with
lambdas. -/
theorem preserves_lambda_arms (header : Header whole (Program.ofChecked whole.sourceProgram))
    (member : header ∈ headers) (admitted : called header.instantiation) (size : Nat) :
    CellAwareInvocationAcceptedDirectCalls.PreservesAt (attachment := fun _ _ _ => True) (headers := headers)
      (keys := keys) model stages faults header size :=
  preserves_lambda_nested profile receiver support artifact checked wellFormed
    (fun callee member admitted => (rows callee member admitted).nested) ports valuePorts covers empty header
    member admitted size

include profile receiver support artifact checked wellFormed rows ports valuePorts covers empty in
/-- The direct-call head's native application input holds for every admitted
header of a family of lambda rows under C2′ at every native grade, on the route
with lambdas. -/
theorem reflects_lambda_arms (header : Header whole (Program.ofChecked whole.sourceProgram))
    (member : header ∈ headers) (admitted : called header.instantiation) (size : Nat) :
    CellAwareInvocationAcceptedDirectCalls.ReflectsAt (attachment := fun _ _ _ => True) (headers := headers)
      (keys := keys) model stages faults header size :=
  reflects_lambda_nested profile receiver support artifact checked wellFormed
    (fun callee member admitted => (rows callee member admitted).nested) ports valuePorts covers empty header
    member admitted size

end Solcore.SourceSemantics.CoreLowering.CellAwareInvocationAcceptedCallFamily
end

section
/-! The size induction across bodies for a family of lambda rows on the route
with lambdas. The indirect sites' application input holds at every grade from
the admitted headers' applications at the grade (`lambda_applications`): a
closure value applies through its body's meaning below the grade, which the
closure bodies' bounds give from the same input below it, by strong induction;
a closure's caller is an admitted header, by `CoversPlan`, and its row's sweep
and checks give the body's receipts. The family's bodies then have their
reached-expression meaning at every grade (`reached_lambda`), as `reached` has
it on the route without lambdas, and the direct-call heads their applications
(`preserves_lambda`, `reflects_lambda`). The call authority and the named-value
authority of every compilation of an admitted row (`ports`, `valuePorts`) are
inputs, since a closure's body runs at its leaf's own compilation. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
namespace Solcore.SourceSemantics.CoreLowering.CellAwareInvocationAcceptedCallFamily
open Core Frontend SourceInference GeneralHeap ReadOnly CompatiblePayload CoreProof
open CallableIndexedOwnedFunctionState
open CallableIndexedOwnedFunctionValues (Header Key OwnedKey)
open CellAwareInvocationAcceptedNamedInvocation (rowIndex)
open CellAwareInvocationAcceptedNestedTrees (NamedValuesOf)
open CellAwareInvocationAcceptedIndirectPremises (CoversPlan)
open CellAwareInvocationAcceptedLambdaLeaves (InstancesEmpty)
open CellAwareInvocationAcceptedNestedBounds (PreservedBelow ReflectedBelow)

variable {whole : SourceCoreUnifiedCompilation.Compiled}
  {headers : List (Header whole (Program.ofChecked whole.sourceProgram))}
  {keys : List (Key whole (Program.ofChecked whole.sourceProgram))}
  {bodyRegistry : SourceCoreRawMetadata.Registry} {semanticFaults : FunctionCalls.FaultRep}
  (profile : whole.compatible.checked.catalog.callableContracts = true)
  {completion : CallableIndexedOwnedPublicFaultReceivers.Receiver whole.indexed}
  (receiver : CallableIndexedOwnedPublicFaultReceiverTables.IssuedAt whole.indexed completion.entry
    completion.result.context.registry completion.result.extension completion.result.diagnostics)
  (support : SelectedCompilationNamedSupport.Support whole)
  {workspace : Workspace.RawWorkspace} {checkFuel : Nat} {sourceCompiled : SourceCoreCompiler.Compiled}
  (artifact : sourceCompiled.artifact? = some whole)
  (checked : checkProgram workspace checkFuel = .ok sourceCompiled.program)
  (wellFormed : ProgramWellFormed (Program.ofChecked whole.sourceProgram))
  {called : DeclarationInstantiation → Prop} {regime : CellAwareInvocationAcceptedNestedTrees.IndirectRegime}
  (rows : ∀ header, header ∈ headers → called header.instantiation → LambdaRow (headers := headers) called header)
  (ports : ∀ caller, caller ∈ headers → called caller.instantiation →
    ∀ {diagnostics : SourceCoreDataPlaceFaultSites.Program} {code : Expr}
      (generation : CallableIndexedNamedGeneration.Compilation whole.indexed caller.named diagnostics code),
      CellAwareInvocationAcceptedCallExpressions.Ports (headers := headers) generation
        (CallableIndexedActualNamedSourceReceipts.header_record whole caller))
  (valuePorts : ∀ caller, caller ∈ headers → called caller.instantiation →
    ∀ {diagnostics : SourceCoreDataPlaceFaultSites.Program} {code : Expr}
      (generation : CallableIndexedNamedGeneration.Compilation whole.indexed caller.named diagnostics code),
      NamedValuesOf whole.indexed.base.plan caller.named.signature.key →
      CellAwareNamedValuePorts.ValuePorts generation headers)
  (covers : CoversPlan whole.indexed.base.plan called) (empty : InstancesEmpty whole.indexed.base.locals)

local notation "rootFunctions" =>
  CellAwarePhysicalFunctionOrigins.functions headers keys bodyRegistry semanticFaults profile
local notation "model" =>
  CompatibleAmbientHeap.payloadModel whole.compatible.checked completion.result.context.registry rootFunctions
local notation "stages" => SelectedCompilationPhysicalProgramSupport.stages whole
local notation "faults" => CallableIndexedOwnedPublicDecodedStagedCallFaults.faults completion.result.diagnostics

include profile receiver support artifact checked wellFormed rows ports valuePorts covers empty in
/-- The application input of the indirect sites holds at every grade for a
family of lambda rows, from every admitted header's applications at the
grade. -/
theorem lambda_applications (owner : OwnedKey keys)
    (keyPhysical : CallableIndexedOwnedNamedPhysicalCaptures.KeyPhysical owner.key headers) :
    ∀ grade, (∀ header, header ∈ headers → called header.instantiation →
      CellAwareInvocationAcceptedDirectCalls.PreservesBelow (attachment := fun _ _ _ => True) (headers := headers)
        (keys := keys) model stages faults header grade ∧
      CellAwareInvocationAcceptedDirectCalls.ReflectsBelow (attachment := fun _ _ _ => True) (headers := headers)
        (keys := keys) model stages faults header grade) →
    CellAwareInvocationAcceptedIndirectApplication.PreservesBelow (attachment := fun _ _ _ => True)
      (headers := headers) (keys := keys) model stages faults grade ∧
    CellAwareInvocationAcceptedIndirectApplication.ReflectsBelow (attachment := fun _ _ _ => True)
      (headers := headers) (keys := keys) model stages faults grade := by
  exact lambda_applications_arms profile receiver support artifact checked wellFormed
    (fun callee member admitted => (rows callee member admitted).arms) ports valuePorts covers empty owner keyPhysical

include profile receiver support artifact checked wellFormed rows ports valuePorts covers empty in
/-- Every body of a family of lambda rows has its reached-expression meaning on
the slot-retaining protocol at every grade, on the route with lambdas, for every
owner key with physical locations and every registry scope of its function. -/
theorem reached_lambda (size : Nat) :
    ∀ header (member : header ∈ headers) (admitted : called header.instantiation) (owner : OwnedKey keys)
      (keyPhysical : CallableIndexedOwnedNamedPhysicalCaptures.KeyPhysical owner.key headers)
      {child : Staging.Recursive.Scope}, (stages).Closure header.function child →
      CellAwareInvocationAcceptedInputs.ReachedExpressions (attachment := fun _ _ _ => True)
        (receiving := completion.result.context.registry) (functions := rootFunctions)
        (CallableIndexedOwnedPhysicalCanonicalState.ordinaryCaller owner 1 keyPhysical.locations).forgetSlots
        (rowIndex (rows header member admitted).generation (rows header member admitted).record) stages child faults
        size := by
  exact reached_lambda_arms profile receiver support artifact checked wellFormed
    (fun callee member admitted => (rows callee member admitted).arms) ports valuePorts covers empty size

include profile receiver support artifact checked wellFormed rows ports valuePorts covers empty in
/-- The direct-call head's application input holds for every admitted header
of a family of lambda rows at every Source grade, on the route with lambdas. -/
theorem preserves_lambda (header : Header whole (Program.ofChecked whole.sourceProgram)) (member : header ∈ headers)
    (admitted : called header.instantiation) (size : Nat) :
    CellAwareInvocationAcceptedDirectCalls.PreservesAt (attachment := fun _ _ _ => True) (headers := headers)
      (keys := keys) model stages faults header size :=
  preserves_lambda_arms profile receiver support artifact checked wellFormed
    (fun callee member admitted => (rows callee member admitted).arms) ports valuePorts covers empty header
    member admitted size

include profile receiver support artifact checked wellFormed rows ports valuePorts covers empty in
/-- The direct-call head's native application input holds for every admitted
header of a family of lambda rows at every native grade, on the route with
lambdas. -/
theorem reflects_lambda (header : Header whole (Program.ofChecked whole.sourceProgram)) (member : header ∈ headers)
    (admitted : called header.instantiation) (size : Nat) :
    CellAwareInvocationAcceptedDirectCalls.ReflectsAt (attachment := fun _ _ _ => True) (headers := headers)
      (keys := keys) model stages faults header size :=
  reflects_lambda_arms profile receiver support artifact checked wellFormed
    (fun callee member admitted => (rows callee member admitted).arms) ports valuePorts covers empty header
    member admitted size

end Solcore.SourceSemantics.CoreLowering.CellAwareInvocationAcceptedCallFamily
end

section
/-! The reached-expression input of the call roots' `_reached` twins on the
route with lambdas, as `reached_of_family` gives it on the route without
lambdas: for a root row whose accepted expressions are nested sites or lambda
sites that call only the admitted instantiations of a family of lambda rows at
a regime, in a program whose local inventory has no materialized instance. The
admitted headers' applications come from `preserves_lambda` and
`reflects_lambda` at every grade, an indirect callee's from
`lambda_applications`, and the root row's reached children have the nested
bounds and the lambda sites' formation heads at the grade. The call authority
and the named-value authority of every compilation of an admitted row are
inputs, as the family takes them. `reached_of_lambda_family_nested` has the
same input without C4 in the root row's checks and the family's rows, so that
their lambda bodies may form closures; `reached_of_lambda_family_arms`, with
C2′ in place of C2, follows from it, and `reached_of_lambda_family` from that.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
namespace Solcore.SourceSemantics.CoreLowering.CellAwarePublicAcceptedCallRoot
open Core Frontend SourceInference GeneralHeap ReadOnly CompatiblePayload CoreProof
open CallableIndexedOwnedFunctionState
open CallableIndexedOwnedFunctionValues (Header OwnedKey)
open CellAwareInvocationAcceptedNamedHeaders (index)
open CellAwareInvocationAcceptedNestedTrees (NamedValuesOf IndirectRegime)
open CellAwareInvocationAcceptedIndirectPremises (CoversPlan)
open CellAwareInvocationAcceptedLambdaLeaves (InstancesEmpty)
open CellAwareInvocationAcceptedNestedBounds (PreservedBelow ReflectedBelow)

variable {whole : SourceCoreUnifiedCompilation.Compiled}
  {headers : List (Header whole (Program.ofChecked whole.sourceProgram))}
  {keys : List (CallableIndexedOwnedFunctionValues.Key whole (Program.ofChecked whole.sourceProgram))}
  {bodyRegistry : SourceCoreRawMetadata.Registry} {semanticFaults : FunctionCalls.FaultRep}
  (callableProfile : whole.compatible.checked.catalog.callableContracts = true)
  {completion : CallableIndexedOwnedPublicFaultReceivers.Receiver whole.indexed}
  (receiver : CallableIndexedOwnedPublicFaultReceiverTables.IssuedAt whole.indexed completion.entry
    completion.result.context.registry completion.result.extension completion.result.diagnostics)
  {row : SourceSpecialization.SpecializedFunction}
  (prepared : RecursiveNamedPublicSpecializationMeaning.Prepared whole row)
  {instantiation : DeclarationInstantiation}
  {header : Header whole (Program.ofChecked whole.sourceProgram)}
  (aligned : RecursiveNamedPreparedHeaders.Prepared.HeaderAt prepared instantiation header)
  {recipe : SourceCoreIndexedSession.Recipe}
  (ready : SourceCoreIndexedSession.Recipe.prepare whole = .ok recipe)
  (diagnostic : CallableIndexedOwnedPublicDiagnosticReceipts.Receipt prepared)
  (support : SelectedCompilationNamedSupport.Support whole)
  {root : SourceCoreIndexedSession.Root whole}
  (selected : RecursiveNamedPublicRootMeaning.RootSelection
    (values := .initial whole.compatible.checked)
    (ambient := CallableIndexedAmbient.ambientDefinitions whole.indexed)
    (program := Program.ofChecked whole.sourceProgram) headers root header)
  {workspace : Workspace.RawWorkspace} {checkFuel : Nat} {sourceCompiled : SourceCoreCompiler.Compiled}
  (artifact : sourceCompiled.artifact? = some whole)
  (checked : checkProgram workspace checkFuel = .ok sourceCompiled.program)

local notation "rootFunctions" =>
  CellAwarePhysicalFunctionOrigins.functions headers keys bodyRegistry semanticFaults callableProfile
local notation "model" =>
  CompatibleAmbientHeap.payloadModel whole.compatible.checked completion.result.context.registry rootFunctions
local notation "stages" => SelectedCompilationPhysicalProgramSupport.stages whole
local notation "faults" => CallableIndexedOwnedPublicDecodedStagedCallFaults.faults completion.result.diagnostics

include callableProfile receiver aligned ready diagnostic support selected artifact checked in
/-- The reached-expression input of the `_reached` call roots at every grade on
the route with lambdas, for a root row whose accepted expressions are nested
sites or lambda sites that call only the admitted instantiations of a family of
lambda rows at a regime, with the checks without C4 in the root row and in the
family's rows: their lambda bodies may form closures, and their Sources may
hold matches whose arm bodies and default bodies reach no lambda. The row
itself need not be admitted. -/
theorem reached_of_lambda_family_nested {regime : IndirectRegime} {called : DeclarationInstantiation → Prop}
    (closed : CellAwareInvocationAcceptedLambdaChecks.ClosedLambda prepared.compilation
      (CellAwareInvocationAcceptedNamedHeaders.record prepared aligned) called)
    (lambdas : CellAwareInvocationAcceptedLambdaChecks.LambdaChecksNested prepared.compilation
      (CellAwareInvocationAcceptedNamedHeaders.record prepared aligned))
    (ports : CellAwareInvocationAcceptedCallExpressions.Ports (headers := headers) prepared.compilation
      (CellAwareInvocationAcceptedNamedHeaders.record prepared aligned))
    (valuePorts : NamedValuesOf whole.indexed.base.plan prepared.named.signature.key →
      CellAwareNamedValuePorts.ValuePorts prepared.compilation headers)
    (wellFormed : ProgramWellFormed (Program.ofChecked whole.sourceProgram))
    (rows : ∀ callee, callee ∈ headers → called callee.instantiation →
      CellAwareInvocationAcceptedCallFamily.LambdaRowNested (headers := headers) called callee)
    (familyPorts : ∀ caller, caller ∈ headers → called caller.instantiation →
      ∀ {diagnostics : SourceCoreDataPlaceFaultSites.Program} {code : Expr}
        (generation : CallableIndexedNamedGeneration.Compilation whole.indexed caller.named diagnostics code),
        CellAwareInvocationAcceptedCallExpressions.Ports (headers := headers) generation
          (CallableIndexedActualNamedSourceReceipts.header_record whole caller))
    (familyValuePorts : ∀ caller, caller ∈ headers → called caller.instantiation →
      ∀ {diagnostics : SourceCoreDataPlaceFaultSites.Program} {code : Expr}
        (generation : CallableIndexedNamedGeneration.Compilation whole.indexed caller.named diagnostics code),
        NamedValuesOf whole.indexed.base.plan caller.named.signature.key →
        CellAwareNamedValuePorts.ValuePorts generation headers)
    (covers : CoversPlan whole.indexed.base.plan called) (empty : InstancesEmpty whole.indexed.base.locals) :
    ∀ (size : Nat) (owner : OwnedKey keys)
      (keyPhysical : CallableIndexedOwnedNamedPhysicalCaptures.KeyPhysical owner.key headers)
      {child : Staging.Recursive.Scope}, (stages).Closure header.function child →
      CellAwareInvocationAcceptedInputs.ReachedExpressions (attachment := fun _ _ _ => True)
        (receiving := completion.result.context.registry) (functions := rootFunctions)
        (CallableIndexedOwnedPhysicalCanonicalState.ordinaryCaller owner 1 keyPhysical.locations).forgetSlots
        (index prepared aligned) stages child faults size := by
  haveI := CallableIndexedOwnedPublicDecodedStagedCallFaults.tokens
    (CallableIndexedOwnedReceivingPreparedShapeInterpretations.issued_panicFree whole receiver)
  haveI := CellAwareInvocationAcceptedConversionFaults.dirtyToken
    (CallableIndexedOwnedReceivingPreparedShapeInterpretations.issued_panicFree whole receiver)
  intro size owner keyPhysical child selectedChild
  have issuer := CellAwareNamedDiagnosticIssuer.of_prepared prepared diagnostic aligned
  rw [aligned.reasonAt, aligned.named] at issuer
  obtain ⟨_facts, certificate⟩ := support.certified header
  have functionUnique : NodeOccurrencesUnique header.function.source := by
    rw [header.frame.source]
    exact certificate.graph_closed.wellFormed.nodeOccurrencesUnique
  have unique : NodeOccurrencesUnique (CallableIndexedNamedGeneration.source prepared.named) := by
    rw [← aligned.named]
    simpa only [CallableIndexedNamedGeneration.source, header.agreement.source] using functionUnique
  have sourceEq : child.source = (index prepared aligned).source := by
    show child.source = CallableIndexedNamedGeneration.source prepared.named
    rw [← aligned.named]
    exact ((SelectedCompilationPhysicalProgramSupport.stages whole).source selectedChild).trans header.agreement.source
  have inputs : (CallableIndexedNamedGeneration.source prepared.named).inputs =
      prepared.named.inputs.map Prod.fst := by
    have headerInputs := header.inputs
    rw [header.agreement.source, aligned.named, aligned.bindings] at headerInputs
    exact headerInputs
  obtain ⟨_entry, entryMember, _shape, _first⟩ := selected.2
  obtain ⟨_source, _signatures, _typing, _projection, native⟩ :=
    CellAwareInvocationAcceptedNamedHeaders.static_inputs prepared aligned ready entryMember (support.certified header)
  have reads := CellAwareInvocationAcceptedNamedInvocation.reads prepared.compilation
    (CellAwareInvocationAcceptedNamedHeaders.record prepared aligned) issuer receiver unique
  have missing : CellAwareInvocationAcceptedNestedBounds.MissingDefaults whole completion.result.context.registry
      rootFunctions child.source (index prepared aligned).reasonAt faults :=
    CellAwareInvocationAcceptedNestedBounds.missingDefaults issuer
      (CellAwareInvocationAcceptedNamedHeaders.record prepared aligned) sourceEq (sourceEq ▸ unique) receiver
      rootFunctions
  have applications : ∀ callee, callee ∈ headers → called callee.instantiation → ∀ grade,
      CellAwareInvocationAcceptedDirectCalls.PreservesBelow (attachment := fun _ _ _ => True) (headers := headers)
        (keys := keys) model stages faults callee grade ∧
      CellAwareInvocationAcceptedDirectCalls.ReflectsBelow (attachment := fun _ _ _ => True) (headers := headers)
        (keys := keys) model stages faults callee grade :=
    fun callee member admitted _ =>
      ⟨fun lower _ => CellAwareInvocationAcceptedCallFamily.preserves_lambda_nested callableProfile receiver support
          artifact checked wellFormed rows familyPorts familyValuePorts covers empty callee member admitted lower,
        fun lower _ => CellAwareInvocationAcceptedCallFamily.reflects_lambda_nested callableProfile receiver support
          artifact checked wellFormed rows familyPorts familyValuePorts covers empty callee member admitted lower⟩
  intro fuel context runtime evidence sameLedger
  refine ⟨fun grade smaller => ?_, fun grade smaller => ?_⟩
  · have bundle : PreservedBelow (attachment := fun _ _ _ => True) (headers := headers) (keys := keys) model stages
        faults called grade :=
      ⟨fun callee member admitted => (applications callee member admitted grade).1,
        fun _ _ => (CellAwareInvocationAcceptedCallFamily.lambda_applications_nested callableProfile receiver support
          artifact checked wellFormed rows familyPorts familyValuePorts covers empty owner keyPhysical grade
          fun callee member admitted => applications callee member admitted grade).1⟩
    intro scope id lowered certified
    exact CellAwareInvocationAcceptedNestedExpressions.reached_preserves_nested prepared.compilation
      (CellAwareInvocationAcceptedNamedHeaders.record prepared aligned) called closed lambdas header aligned.named
      selected.member (CallableIndexedOwnedIssuedAssignmentRecipes.of_prepared prepared diagnostic) issuer inputs
      native callableProfile owner keyPhysical stages child faults fuel sourceEq runtime evidence sameLedger grade
      (CellAwareInvocationAcceptedNestedExpressions.preserves prepared.compilation
        (CellAwareInvocationAcceptedNamedHeaders.record prepared aligned) called owner keyPhysical stages child faults
        fuel sourceEq completion.result.extension reads (CallableIndexedLambdaValues.identity_faithful whole.indexed)
        (CellAwarePhysicalFunctionOrigins.observations callableProfile)
        (CellAwarePhysicalFunctionOrigins.runtime_views callableProfile) callableProfile
        (CellAwareBuiltinValueOrigins.included callableProfile) missing support.registryBodies wellFormed runtime
        evidence sameLedger ports grade bundle valuePorts
        (CellAwareInvocationNamedValueBounds.included_root callableProfile)
        (fun represented shape => CellAwareInvocationAcceptedIndirectReceipts.origins callableProfile represented shape)
        (fun represented => CellAwareInvocationAcceptedIndirectReceipts.named_origins callableProfile represented)
        (CellAwareInvocationAcceptedNestedBounds.indirectFaults receiver child)
        (fun issued => CellAwareInvocationAcceptedCallFamily.guard_frame artifact checked wellFormed header
          selectedChild (aligned.named ▸ issued)))
      certified
  · have bundle : ReflectedBelow (attachment := fun _ _ _ => True) (headers := headers) (keys := keys) model stages
        faults called grade :=
      ⟨fun callee member admitted => (applications callee member admitted grade).2,
        fun _ _ => (CellAwareInvocationAcceptedCallFamily.lambda_applications_nested callableProfile receiver support
          artifact checked wellFormed rows familyPorts familyValuePorts covers empty owner keyPhysical grade
          fun callee member admitted => applications callee member admitted grade).2⟩
    intro scope id lowered certified
    exact CellAwareInvocationAcceptedNestedExpressions.reached_reflects_nested prepared.compilation
      (CellAwareInvocationAcceptedNamedHeaders.record prepared aligned) called closed lambdas header aligned.named
      selected.member (CallableIndexedOwnedIssuedAssignmentRecipes.of_prepared prepared diagnostic) issuer inputs
      native callableProfile owner keyPhysical stages child faults fuel sourceEq runtime evidence sameLedger grade
      (CellAwareInvocationAcceptedNestedExpressions.reflects prepared.compilation
        (CellAwareInvocationAcceptedNamedHeaders.record prepared aligned) called owner keyPhysical stages child faults
        fuel sourceEq completion.result.extension reads (CallableIndexedLambdaValues.identity_faithful whole.indexed)
        (CellAwarePhysicalFunctionOrigins.observations callableProfile)
        (CellAwarePhysicalFunctionOrigins.runtime_views callableProfile) callableProfile
        (CellAwareBuiltinValueOrigins.included callableProfile) missing support.registryBodies wellFormed runtime
        evidence sameLedger ports grade bundle valuePorts
        (CellAwareInvocationNamedValueBounds.included_root callableProfile)
        (fun represented shape => CellAwareInvocationAcceptedIndirectReceipts.origins callableProfile represented shape)
        (fun represented => CellAwareInvocationAcceptedIndirectReceipts.named_origins callableProfile represented)
        (CellAwareInvocationAcceptedNestedBounds.indirectFaults receiver child)
        (fun issued => CellAwareInvocationAcceptedCallFamily.guard_frame artifact checked wellFormed header
          selectedChild (aligned.named ▸ issued)))
      certified

include callableProfile receiver aligned ready diagnostic support selected artifact checked in
/-- The reached-expression input of the `_reached` call roots at every grade on
the route with lambdas, for a root row whose accepted expressions are nested
sites or lambda sites that call only the admitted instantiations of a family of
lambda rows at a regime, with C2′ in place of C2 in the root row's checks and in
the family's rows: their Sources may hold matches whose arm bodies and default
bodies reach no lambda. The row itself need not be admitted. -/
theorem reached_of_lambda_family_arms {regime : IndirectRegime} {called : DeclarationInstantiation → Prop}
    (closed : CellAwareInvocationAcceptedLambdaChecks.ClosedLambda prepared.compilation
      (CellAwareInvocationAcceptedNamedHeaders.record prepared aligned) called)
    (lambdas : CellAwareInvocationAcceptedLambdaChecks.LambdaChecksArms prepared.compilation
      (CellAwareInvocationAcceptedNamedHeaders.record prepared aligned))
    (ports : CellAwareInvocationAcceptedCallExpressions.Ports (headers := headers) prepared.compilation
      (CellAwareInvocationAcceptedNamedHeaders.record prepared aligned))
    (valuePorts : NamedValuesOf whole.indexed.base.plan prepared.named.signature.key →
      CellAwareNamedValuePorts.ValuePorts prepared.compilation headers)
    (wellFormed : ProgramWellFormed (Program.ofChecked whole.sourceProgram))
    (rows : ∀ callee, callee ∈ headers → called callee.instantiation →
      CellAwareInvocationAcceptedCallFamily.LambdaRowArms (headers := headers) called callee)
    (familyPorts : ∀ caller, caller ∈ headers → called caller.instantiation →
      ∀ {diagnostics : SourceCoreDataPlaceFaultSites.Program} {code : Expr}
        (generation : CallableIndexedNamedGeneration.Compilation whole.indexed caller.named diagnostics code),
        CellAwareInvocationAcceptedCallExpressions.Ports (headers := headers) generation
          (CallableIndexedActualNamedSourceReceipts.header_record whole caller))
    (familyValuePorts : ∀ caller, caller ∈ headers → called caller.instantiation →
      ∀ {diagnostics : SourceCoreDataPlaceFaultSites.Program} {code : Expr}
        (generation : CallableIndexedNamedGeneration.Compilation whole.indexed caller.named diagnostics code),
        NamedValuesOf whole.indexed.base.plan caller.named.signature.key →
        CellAwareNamedValuePorts.ValuePorts generation headers)
    (covers : CoversPlan whole.indexed.base.plan called) (empty : InstancesEmpty whole.indexed.base.locals) :
    ∀ (size : Nat) (owner : OwnedKey keys)
      (keyPhysical : CallableIndexedOwnedNamedPhysicalCaptures.KeyPhysical owner.key headers)
      {child : Staging.Recursive.Scope}, (stages).Closure header.function child →
      CellAwareInvocationAcceptedInputs.ReachedExpressions (attachment := fun _ _ _ => True)
        (receiving := completion.result.context.registry) (functions := rootFunctions)
        (CallableIndexedOwnedPhysicalCanonicalState.ordinaryCaller owner 1 keyPhysical.locations).forgetSlots
        (index prepared aligned) stages child faults size := by
  exact reached_of_lambda_family_nested callableProfile receiver prepared aligned ready diagnostic support selected
    artifact checked closed lambdas.nested ports valuePorts wellFormed
    (fun callee member admitted => (rows callee member admitted).nested) familyPorts familyValuePorts covers empty

include callableProfile receiver aligned ready diagnostic support selected artifact checked in
/-- The reached-expression input of the `_reached` call roots at every grade on
the route with lambdas, for a root row whose accepted expressions are nested
sites or lambda sites that call only the admitted instantiations of a family of
lambda rows at a regime. The row itself need not be admitted. -/
theorem reached_of_lambda_family {regime : IndirectRegime} {called : DeclarationInstantiation → Prop}
    (closed : CellAwareInvocationAcceptedLambdaChecks.ClosedLambda prepared.compilation
      (CellAwareInvocationAcceptedNamedHeaders.record prepared aligned) called)
    (lambdas : CellAwareInvocationAcceptedLambdaChecks.LambdaChecks prepared.compilation
      (CellAwareInvocationAcceptedNamedHeaders.record prepared aligned))
    (ports : CellAwareInvocationAcceptedCallExpressions.Ports (headers := headers) prepared.compilation
      (CellAwareInvocationAcceptedNamedHeaders.record prepared aligned))
    (valuePorts : NamedValuesOf whole.indexed.base.plan prepared.named.signature.key →
      CellAwareNamedValuePorts.ValuePorts prepared.compilation headers)
    (wellFormed : ProgramWellFormed (Program.ofChecked whole.sourceProgram))
    (rows : ∀ callee, callee ∈ headers → called callee.instantiation →
      CellAwareInvocationAcceptedCallFamily.LambdaRow (headers := headers) called callee)
    (familyPorts : ∀ caller, caller ∈ headers → called caller.instantiation →
      ∀ {diagnostics : SourceCoreDataPlaceFaultSites.Program} {code : Expr}
        (generation : CallableIndexedNamedGeneration.Compilation whole.indexed caller.named diagnostics code),
        CellAwareInvocationAcceptedCallExpressions.Ports (headers := headers) generation
          (CallableIndexedActualNamedSourceReceipts.header_record whole caller))
    (familyValuePorts : ∀ caller, caller ∈ headers → called caller.instantiation →
      ∀ {diagnostics : SourceCoreDataPlaceFaultSites.Program} {code : Expr}
        (generation : CallableIndexedNamedGeneration.Compilation whole.indexed caller.named diagnostics code),
        NamedValuesOf whole.indexed.base.plan caller.named.signature.key →
        CellAwareNamedValuePorts.ValuePorts generation headers)
    (covers : CoversPlan whole.indexed.base.plan called) (empty : InstancesEmpty whole.indexed.base.locals) :
    ∀ (size : Nat) (owner : OwnedKey keys)
      (keyPhysical : CallableIndexedOwnedNamedPhysicalCaptures.KeyPhysical owner.key headers)
      {child : Staging.Recursive.Scope}, (stages).Closure header.function child →
      CellAwareInvocationAcceptedInputs.ReachedExpressions (attachment := fun _ _ _ => True)
        (receiving := completion.result.context.registry) (functions := rootFunctions)
        (CallableIndexedOwnedPhysicalCanonicalState.ordinaryCaller owner 1 keyPhysical.locations).forgetSlots
        (index prepared aligned) stages child faults size := by
  exact reached_of_lambda_family_arms callableProfile receiver prepared aligned ready diagnostic support selected
    artifact checked closed lambdas.arms ports valuePorts wellFormed
    (fun callee member admitted => (rows callee member admitted).arms) familyPorts familyValuePorts covers empty

end Solcore.SourceSemantics.CoreLowering.CellAwarePublicAcceptedCallRoot
end
