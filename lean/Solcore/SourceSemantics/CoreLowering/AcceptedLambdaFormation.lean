import Solcore.SourceSemantics.CoreLowering.AcceptedLambdaSites

/-!
# Accepted bodies: lambda formation

The formation of the closure a lambda site of a named row creates, on the
cell-aware protocol of the accepted route, and the expression heads of the
site: the copies of the scope's cells and the decorated lambda over them, the
reached caller state and the closure's admission, and the formed closure as the
root function model's accepted leaf.

Main declarations: `CellAwareInvocationAcceptedLambdaFormation.lambda_code`,
the site's static code; `run`, the copies and the decorated lambda over cell
heaps; `formation`, the formation at the accepted protocol; `accepted_member`
and `represents`, the formed closure as the accepted leaf and as the payload
model's value; and `CellAwareInvocationAcceptedLambdaBounds.preserves` and
`reflects`, the heads.
-/
section
/-! The formation of an accepted lambda site. The receipt's code, at the
named policy of the row, first copies the cells of its scope through the
row's marked allocator and then forms the decorated lambda over the copies,
reading the frame cell. Over the cell heaps of the accepted route the copies
extend the heap relation and keep every slot past the scope, the frame cell
and every generalized row, so the caller state reaches the formed state
through its administrative transitions. The Source copies the same cells, and
the closure over them is well typed at the node's type. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
namespace Solcore.SourceSemantics.CoreLowering.CellAwareInvocationAcceptedLambdaFormation
open Core Frontend SourceInference GeneralHeap ReadOnly CompatiblePayload CoreProof
open CallableIndexedOwnedFunctionState CallableIndexedOwnedSourceAdmission
open CallableIndexedHistory CallableIndexedLambdaValues
open CallableIndexedNamedGeneration (Compilation)
open GeneralizedLocalInitializerCompilation (namedPolicy namedLowerBody)
open CellAwareLambdaCertificates (Receipt)
open CellAwareInvocationAcceptedLambdaLifting (closure)
universe u

/-- The decorated lambda forms over every environment the canonical one
embeds in, after reading the frame cell. -/
theorem expression_run {checked : SourceCoreCompatibleCatalog.Checked} {prepared : Prepared checked}
    {function : Dynamic.Closure} {scope : SourceCoreLocalCell.Scope} {administrative : Core.Context}
    (lambda : Code prepared function scope administrative) {embedding : Renaming}
    {canonical actual : Environment} (agrees : EnvironmentsAgree embedding canonical actual)
    {store : Store} {location : Location} {native : NativeFrame}
    (reference : canonical[lambda.referenceIndex]? =
      some (.cellRef prepared.ancestry.layout.frame.type location))
    (read : store.read? location =
      some (SourceCoreCallableIndexedFrames.encode prepared.ancestry.layout.frame native)) :
    Evaluates actual store (lambda.expression.rename embedding)
      (.inRight .word (value lambda embedding native actual)) store :=
  .inRight (.pair (.pair (.inLeft .unit) (.letE (.loadCell (.var (agrees reference)) read) .lambda)) .word)

/-- The copies of a snapshotting lambda's scope and the decorated lambda over
them, in any cell model: the Source copies the same cells, the heap and
lexical relations extend to the copies, every slot past the scope keeps its
value, and the emitted code runs to the lambda over the copies. -/
theorem run {checked : SourceCoreCompatibleCatalog.Checked} {prepared : Prepared checked}
    {function : Dynamic.Closure} {scope : SourceCoreLocalCell.Scope} {administrative : Core.Context}
    (lambda : Code prepared function scope administrative)
    (copied : lambda.policy.snapshotLambda lambda.id = true)
    (referenceIndex : lambda.referenceIndex = scope.length + 1 + prepared.base.globals.length)
    {catalog : SourceCoreDataCatalog.Catalog} {cells : GenericHeap.CellModel prepared.layouts.definitions}
    {mapping : LocationMap} {world : StoreTyping} {administrativeContext actualContext : Core.Context}
    {environment : Dynamic.Environment} {canonical actual : Environment} {heap : Dynamic.Heap}
    {store : Store} {ξ : Renaming} {location : Location} {native : NativeFrame}
    (environments : DataHeap.EnvRepresents catalog mapping world administrativeContext scope environment
      canonical prepared.layouts.definitions)
    (heaps : GenericHeap.CellHeapRepresents cells mapping world heap store)
    (agrees : EnvironmentsAgree ξ canonical actual)
    (actualTyped : RuntimeEnvironmentHasTypes world actual actualContext prepared.layouts.definitions)
    (reference : canonical[scope.length + 1 + prepared.base.globals.length]? =
      some (.cellRef prepared.ancestry.layout.frame.type location))
    (read : store.read? location =
      some (SourceCoreCallableIndexedFrames.encode prepared.ancestry.layout.frame native)) :
    ∃ copies finalHeap finalCanonical finalActual finalActualContext finalStore finalMap finalWorld
      finalEmbedding,
      Dynamic.EnvironmentCopies lambda.view environment heap copies finalHeap ∧
      DataHeap.EnvRepresents catalog finalMap finalWorld administrativeContext scope copies finalCanonical
        prepared.layouts.definitions ∧
      (∀ index, scope.length ≤ index → finalCanonical[index]? = canonical[index]?) ∧
      GenericHeap.CellHeapRepresents cells finalMap finalWorld finalHeap finalStore ∧
      LocationMap.Extends mapping finalMap ∧ WorldExtends world finalWorld ∧
      AdministrativePreserved mapping store finalMap finalStore ∧ (∃ suffix, finalStore = store ++ suffix) ∧
      EnvironmentsAgree finalEmbedding finalCanonical finalActual ∧
      Renaming.Respects finalEmbedding (SourceCoreLocalCell.coreContext scope ++ administrativeContext)
        finalActualContext ∧
      RuntimeEnvironmentHasTypes finalWorld finalActual finalActualContext prepared.layouts.definitions ∧
      Evaluates actual store (lambda.lowered.expression.rename ξ)
        (.inRight .word (value lambda finalEmbedding native finalActual)) finalStore := by
  have accepted := lambda.emitted_copied copied
  have base : (fun index : Nat => index) = (· + ([] : Environment).length) := by
    funext index
    simp
  rw [base] at accepted
  obtain ⟨copies, finalHeap, finalCanonical, finalActual, finalActualContext, finalStore, finalMap, finalWorld,
      finalEmbedding, copy, finalEnvironments, slots, finalHeaps, maps, worlds, frame, suffix, finalRead, lookups,
      types, finalTyped, agreement⟩ :=
    CaptureCopies.marked_copies_prefix_cells (pre := []) (preContext := []) accepted rfl
      (CallableIndexedAmbient.frame_registered prepared) environments heaps agrees rfl
      (TypedLexicalWhile.environment_respects environments.runtime_hasTypes actualTyped agrees) actualTyped
      reference read
  have finalReference : finalCanonical[lambda.referenceIndex]? =
      some (.cellRef prepared.ancestry.layout.frame.type location) := by
    rw [referenceIndex, slots _ (by omega)]
    exact reference
  exact ⟨copies, finalHeap, finalCanonical, finalActual, finalActualContext, finalStore, finalMap, finalWorld,
    finalEmbedding, copy, finalEnvironments, slots, finalHeaps, maps, worlds, frame, suffix, lookups, types,
    finalTyped, agreement.wrap (expression_run lambda lookups finalReference finalRead)⟩

variable {whole : SourceCoreUnifiedCompilation.Compiled} {named : SourceCoreGeneralFunctions.Function}
  {diagnostics : SourceCoreDataPlaceFaultSites.Program} {code : Expr}
  {generation : Compilation whole.indexed named diagnostics code} {rootFuel fuel : Nat}
  {source : TypedSource} {scope : SourceCoreLocalCell.Scope} {id : ExpressionId}
  {reasonAt : ExpressionId → Word} {lowered : SourceCoreBasic.LoweredExpr}

/-- The receipt's static code at a Source context and evidence, from a native
typing of the emitted code: the lambda's lowering at the named policy of the
row's compilation, at the row's own Source and the site's reason words, which
copies its captures at creation. -/
theorem lambda_code (receipt : Receipt generation rootFuel fuel source scope id reasonAt lowered)
    (profile : whole.compatible.checked.catalog.callableContracts = true)
    (issued : CallableIndexedOwnedContextualLambdaIssuedRecipes.IssuedAt whole.indexed diagnostics)
    (sourceEq : source = CallableIndexedNamedGeneration.source named)
    (sourceContext : SourceSemantics.Context) (evidence : Dynamic.EvidenceEnvironment)
    {administrative : Core.Context}
    (typed : ∃ nativeType, HasType (SourceCoreLocalCell.coreContext scope ++ administrative) lowered.expression
      nativeType whole.indexed.layouts.definitions) :
    ∃ lambda : Code whole.indexed
        (closure receipt.parameters receipt.result receipt.body source [] sourceContext evidence) scope
        administrative,
      lambda.policy = namedPolicy generation rootFuel ∧ lambda.lowerBody = namedLowerBody generation ∧
      lambda.compilation = CallableIndexedNamedGeneration.context whole.indexed named ∧ lambda.active = [] ∧
      lambda.view = source ∧ lambda.id = id ∧ lambda.lowered = lowered ∧ lambda.reasonAt = reasonAt ∧
      lambda.policy.snapshotLambda lambda.id = true := by
  obtain ⟨produced, samePolicy, sameBody, _sameFuel, sameView, sameReason, _sameNode, _sameReceipt⟩ :=
    receipt.produced profile issued sourceEq sourceContext evidence typed
  subst sourceEq
  exact ⟨produced.site.code, samePolicy, sameBody, produced.site.compilation, produced.site.active, sameView,
    produced.identifier, produced.emitted, sameReason, produced.site.snapshots⟩

variable {program : Program}
  {headers : List (CallableIndexedOwnedFunctionValues.Header whole program)}
  {keys : List (CallableIndexedOwnedFunctionValues.Key whole program)}
  {callerProtocol : ProtectedStateTransition.Protocol.{u, 0} (Records keys)}
  (bridge : CallableIndexedOwnedNamedCallerProtocol.Carrier (headers := headers) (fun _ => True) callerProtocol)
  {attachment : optParam
    (Dynamic.GeneralizedClosure → SourceCoreLocalPolymorphism.Binding → TypeSystem.Substitution → Prop)
    (fun _ _ _ => True)}
  {bodyRelation : ActualBodyInvocation.BodyRelation} {index : ActualBodyInvocation.Index whole bodyRelation}
  {catalog : SourceCoreDataCatalog.Catalog} {projects : GenericHeap.Projection}
  {model : GenericHeap.PayloadModel catalog projects whole.indexed.layouts.definitions}
  {context : SourceSemantics.Context} {invocation : Staging.Recursive.Scope}

local notation "cells" => GeneralizedLocalDescriptorHeap.cellModel model
  (GeneralizedLocalAcceptedInstances.modelWith whole.indexed attachment)

include bridge in
/-- The formation of an accepted lambda site at the accepted protocol, from
the receipt and a native typing of the emitted code: the Source copies of the
creation environment, the site's static code over the copies, the run of the
emitted code to the lambda over the native copies, the copies' lexical
relation, the extended cell heap, the effect on every generalized row, the
reached caller state and the closure's admission at the node's type. -/
theorem formation (receipt : Receipt generation rootFuel fuel invocation.source scope id reasonAt lowered)
    (profile : whole.compatible.checked.catalog.callableContracts = true)
    (issued : CallableIndexedOwnedContextualLambdaIssuedRecipes.IssuedAt whole.indexed diagnostics)
    (sourceEq : invocation.source = CallableIndexedNamedGeneration.source named)
    {administrative : Core.Context}
    (typed : ∃ nativeType, HasType (SourceCoreLocalCell.coreContext scope ++ administrative) lowered.expression
      nativeType whole.indexed.layouts.definitions)
    (runtime : Dynamic.SourceRuntimeValid program context invocation.source)
    (covers : invocation.evidence.Covers context)
    {node : ExpressionNode} (found : invocation.source.lookupExpression? id = some node)
    (nodeTyped : ExpressionHasType invocation.source context id node.type)
    {mapping : LocationMap} {world : StoreTyping} {administrativeContext actualContext : Core.Context}
    {environment : Dynamic.Environment} {canonical actual : Environment} {before : Dynamic.Heap} {store : Store}
    {ξ : Renaming}
    (environments : DataHeap.EnvRepresents catalog mapping world administrativeContext scope environment canonical
      whole.indexed.layouts.definitions)
    (heaps : GenericHeap.CellHeapRepresents cells mapping world before store)
    (locals : Dynamic.EnvironmentAgrees before context.locals environment)
    (agrees : EnvironmentsAgree ξ canonical actual)
    (actualTyped : RuntimeEnvironmentHasTypes world actual actualContext whole.indexed.layouts.definitions)
    (initial : callerProtocol.State ⟨scope, mapping, world, before, store, canonical⟩)
    (admitted : Admission bridge context initial)
    (physical : CellAwareInvocationPhysical.Physical (attachment := attachment) whole index context scope canonical
      mapping world before store environment) :
    ∃ captured after, Dynamic.EnvironmentCopies invocation.source environment before captured after ∧
    ∃ lambda : Code whole.indexed (closure receipt.parameters receipt.result receipt.body invocation.source captured
        context invocation.evidence) scope administrative,
      lambda.policy = namedPolicy generation rootFuel ∧ lambda.lowerBody = namedLowerBody generation ∧
      lambda.compilation = CallableIndexedNamedGeneration.context whole.indexed named ∧ lambda.active = [] ∧
      lambda.view = invocation.source ∧ lambda.id = id ∧ lambda.lowered = lowered ∧ lambda.reasonAt = reasonAt ∧
    ∃ finalStore finalMap finalWorld finalCanonical finalActual finalActualContext finalEmbedding,
      Evaluates actual store (lowered.expression.rename ξ)
        (.inRight .word (value lambda finalEmbedding physical.native finalActual)) finalStore ∧
      DataHeap.EnvRepresents catalog finalMap finalWorld administrativeContext scope captured finalCanonical
        whole.indexed.layouts.definitions ∧
      (∀ slot, scope.length ≤ slot → finalCanonical[slot]? = canonical[slot]?) ∧
      EnvironmentsAgree finalEmbedding finalCanonical finalActual ∧
      Renaming.Respects finalEmbedding (SourceCoreLocalCell.coreContext scope ++ administrativeContext)
        finalActualContext ∧
      RuntimeEnvironmentHasTypes finalWorld finalActual finalActualContext whole.indexed.layouts.definitions ∧
      GenericHeap.CellHeapRepresents cells finalMap finalWorld after finalStore ∧
      LocationMap.Extends mapping finalMap ∧ WorldExtends world finalWorld ∧
      AdministrativePreserved mapping store finalMap finalStore ∧ Dynamic.HeapMetadataExtend before after ∧
      CellAwareScopeAuthority.Effect (GeneralizedLocalAcceptedInstances.modelWith whole.indexed attachment)
        mapping world before store finalMap finalWorld after finalStore ∧
      ∃ reached : callerProtocol.State ⟨scope, finalMap, finalWorld, after, finalStore, canonical⟩,
        callerProtocol.Relates initial reached ∧
        CallableIndexedOwnedAdmittedStagedExpressionBounds.PostAdmission bridge context node.type
          (.value (.closure (closure receipt.parameters receipt.result receipt.body invocation.source captured
            context invocation.evidence))) reached := by
  obtain ⟨lambda, samePolicy, sameBody, sameCompilation, sameActive, sameView, sameId, sameLowered, sameReason,
      copied⟩ :=
    lambda_code receipt profile issued sourceEq context invocation.evidence typed
  have referenceIndex : lambda.referenceIndex = scope.length + 1 + whole.indexed.base.globals.length := by
    unfold Code.referenceIndex
    rw [sameCompilation]
    rfl
  obtain ⟨captured, after, finalCanonical, finalActual, finalActualContext, finalStore, finalMap, finalWorld,
      finalEmbedding, copy, finalEnvironments, slots, finalHeaps, maps, worlds, frame, ⟨suffix, storeEq⟩, lookups,
      types, finalTyped, evaluated⟩ :=
    run lambda copied referenceIndex environments heaps agrees actualTyped physical.reference physical.read
  rw [sameView] at copy
  rw [sameLowered] at evaluated
  have metadata := copy.metadata_extends
  have effect : CellAwareScopeAuthority.Effect (GeneralizedLocalAcceptedInstances.modelWith whole.indexed attachment)
      mapping world before store finalMap finalWorld after finalStore := by
    rw [storeEq]
    exact CellAwareScopeAuthority.Effect.append store suffix metadata maps worlds
  obtain ⟨reached, related⟩ := CellAwareInvocationGeneralizedPrefix.transitions bridge initial maps worlds frame
    metadata
  have sameNode := Option.some.inj (found.symm.trans receipt.metadata.found)
  subst sameNode
  have closureTyped := SelectedCompilationLambdaAdmission.value_typed runtime covers (copy.agrees locals)
    receipt.metadata.found receipt.form receipt.metadata.coercions nodeTyped
  refine ⟨captured, after, copy, lambda.recapture captured, samePolicy, sameBody, sameCompilation, sameActive,
    sameView, sameId, sameLowered, sameReason, finalStore, finalMap, finalWorld, finalCanonical, finalActual,
    finalActualContext, finalEmbedding, evaluated, finalEnvironments, slots, lookups, types, finalTyped,
    finalHeaps, maps, worlds, frame, metadata, effect, reached, related, ?_⟩
  exact ⟨CallableIndexedOwnedIndirectExpressionHeads.StableRows.after_administrative (bridge.pool initial)
      (bridge.pool reached) admitted.rows frame,
    fun value same => by
      cases same
      exact ⟨closureTyped, admitted.heap.copy copy⟩⟩

end Solcore.SourceSemantics.CoreLowering.CellAwareInvocationAcceptedLambdaFormation
end

section
/-! The closure an accepted lambda site forms as the root model's accepted
leaf. The body's physical evidence keeps the row's packed parameter bundle just
past the scope and the frame's metadata at the row's own Source; with the global
slots of the canonical environment and its frame cell they fix the
administrative prefix of the closure's captures to the row's native prefix, and
the frame's history is the code's history. The leaf then represents the site's
value at the node's type and the emitted code's type. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
namespace Solcore.SourceSemantics.CoreLowering.CellAwareInvocationAcceptedLambdaFormation
open Core Frontend SourceInference GeneralHeap ReadOnly CompatiblePayload CompatibleEquality CoreProof
open CallableIndexedHistory CallableIndexedLambdaValues
open CallableIndexedNamedGeneration (Compilation)
open GeneralizedLocalInitializerCompilation (namedPolicy namedLowerBody)
open CallableIndexedOwnedFunctionValues (Header Key OwnedKey)
open RecursiveNamedLambdaFormationHeads (nativePrefix)

variable {whole : SourceCoreUnifiedCompilation.Compiled}
  {caller : Header whole (Program.ofChecked whole.sourceProgram)}

local notation "rowPrefix" =>
  nativePrefix (values := SourceCoreCompatibleValues.Context.initial whole.compatible.checked) caller

/-- A canonical environment of the row's body with the packed bundle just
past the scope, every global slot and the frame cell has an administrative
context that begins with the row's native prefix. -/
theorem prefix_agrees {mapping : LocationMap} {world : StoreTyping} {administrativeContext : Core.Context}
    {scope : SourceCoreLocalCell.Scope} {environment : Dynamic.Environment} {canonical : Environment}
    (environments : DataHeap.EnvRepresents (storageCatalog whole.compatible.checked.catalog) mapping world
      administrativeContext scope environment canonical whole.indexed.layouts.definitions)
    (bundle : (canonical.map Value.type)[scope.length]? = some caller.named.signature.parameterType)
    (slots : CallableIndexedOwnedPhysicalGlobals.Slots whole 1 scope canonical) {location : Location}
    (reference : canonical[scope.length + 1 + whole.indexed.base.globals.length]? =
      some (.cellRef whole.indexed.ancestry.layout.frame.type location)) :
    NativeExpressionContextSupport.Agrees (rowPrefix).length rowPrefix
      administrativeContext := by
  have typed := environments.runtime_hasTypes.type_tags
  have tag {index : Nat} {value : Value} (found : canonical[index]? = some value) :
      (SourceCoreLocalCell.coreContext scope ++ administrativeContext)[index]? = some value.type := by
    rw [← typed]
    simp [found]
  intro index smaller
  cases index with
  | zero =>
    rw [typed] at bundle
    simpa [SourceCoreLocalCell.coreContext, nativePrefix, List.getElem?_append] using bundle
  | succ slot =>
    have bound : slot < whole.indexed.base.globals.length + 1 := by
      simp only [nativePrefix, List.length_cons, List.length_append, List.length_map,
        List.length_nil] at smaller
      omega
    by_cases globalSlot : slot < whole.indexed.base.globals.length
    · let signature := whole.indexed.base.globals[slot]
      have selected : whole.indexed.base.globals[slot]? = some signature :=
        List.getElem?_eq_some_iff.mpr ⟨globalSlot, rfl⟩
      have atType := tag (slots slot signature selected)
      have outside : ¬ scope.length + 1 + slot < scope.length := by omega
      have offset : scope.length + 1 + slot - scope.length = slot + 1 := by omega
      simpa [SourceCoreLocalCell.coreContext, nativePrefix, List.getElem?_append, outside, offset,
        globalSlot, selected, signature, SourceCoreCalls.Signature.referenceType,
        OptionalCell.referenceType, Value.type] using atType
    · have last : slot = whole.indexed.base.globals.length := by omega
      have atType := tag reference
      have outside : ¬ scope.length + 1 + whole.indexed.base.globals.length < scope.length := by omega
      have offset : scope.length + 1 + whole.indexed.base.globals.length - scope.length =
          whole.indexed.base.globals.length + 1 := by omega
      simpa [SourceCoreLocalCell.coreContext, nativePrefix, List.getElem?_append, outside, offset,
        last, Value.type] using atType

/-- The captures of a canonical environment at the row's native prefix: the
environment up to the prefix, at the same embedding. -/
def prefixCaptures {mapping : LocationMap} {world : StoreTyping} {administrativeContext actualContext : Core.Context}
    {scope : SourceCoreLocalCell.Scope} {environment : Dynamic.Environment} {canonical actual : Environment}
    {ξ : Renaming}
    (environments : DataHeap.EnvRepresents (storageCatalog whole.compatible.checked.catalog) mapping world
      administrativeContext scope environment canonical whole.indexed.layouts.definitions)
    (agreesPrefix : NativeExpressionContextSupport.Agrees (rowPrefix).length rowPrefix
      administrativeContext)
    (agrees : EnvironmentsAgree ξ canonical actual)
    (actualTyped : RuntimeEnvironmentHasTypes world actual actualContext whole.indexed.layouts.definitions) :
    Captures whole.indexed mapping world scope environment actual :=
  let represented := RecursiveNamedLambdaFormationHeads.environments_prefix environments rowPrefix
    agreesPrefix
  let same : EnvironmentsAgree ξ (canonical.take (scope.length + (rowPrefix).length)) actual :=
    RecursiveNamedLambdaFormationHeads.agrees_prefix agrees (scope.length + (rowPrefix).length)
  { administrative := rowPrefix
    canonical := canonical.take (scope.length + (rowPrefix).length)
    actualContext := actualContext
    embedding := ξ
    represented := represented
    agrees := same
    respects := TypedLexicalWhile.environment_respects represented.runtime_hasTypes actualTyped same
    typed := actualTyped }

private theorem lookup_mem {scope : SourceCoreLocalCell.Scope} {id : Resolved.LocalId} {index : Nat}
    {payload : Core.Ty} (found : SourceCoreLocalCell.lookup? scope id = some (index, payload)) :
    (id, payload) ∈ scope := by
  induction scope generalizing index with
  | nil => cases found
  | cons head rest ih =>
    obtain ⟨other, type⟩ := head
    by_cases same : other = id
    · subst same
      have same : some ((0 : Nat), type) = some (index, payload) := by
        simpa [SourceCoreLocalCell.lookup?] using found
      cases same
      exact List.mem_cons_self ..
    · simp only [SourceCoreLocalCell.lookup?, ite_eq_right same] at found
      obtain ⟨⟨restIndex, restPayload⟩, restFound, same⟩ := Option.map_eq_some_iff.mp found
      cases same
      exact List.mem_cons_of_mem _ (ih restFound)

private theorem lookup_functional {α : Type} {scope : Resolved.LocalScope α} {id : Resolved.LocalId}
    {left right : α} (first : Resolved.LocalScope.Lookup scope id left)
    (second : Resolved.LocalScope.Lookup scope id right) : left = right := by
  induction first with
  | head => cases second with
    | head => rfl
    | tail different _ => exact absurd rfl different
  | tail different _ ih => cases second with
    | head => exact absurd rfl different
    | tail _ found => exact ih found

private theorem agrees_ids {heap : Dynamic.Heap} {scope : Resolved.LocalScope TypeSystem.Scheme}
    {environment : Dynamic.Environment} (agrees : Dynamic.EnvironmentAgrees heap scope environment) :
    scope.map Prod.fst = environment.map Prod.fst := by
  induction agrees with
  | nil => rfl
  | cons _ _ _ _ ih => simp [ih]

private theorem represents_ids {catalog : SourceCoreDataCatalog.Catalog} {definitions : DataEnvironment}
    {mapping : LocationMap} {world : StoreTyping} {administrativeContext : Core.Context}
    {scope : SourceCoreLocalCell.Scope} {environment : Dynamic.Environment} {canonical : Environment}
    (environments : DataHeap.EnvRepresents catalog mapping world administrativeContext scope environment canonical
      definitions) :
    (environment.map Prod.fst).Sublist (scope.map Prod.fst) := by
  induction environments with
  | nil => exact .slnil
  | cons _ _ ih => exact ih.cons_cons _
  | internal _ _ _ ih => exact ih.cons _

private theorem lookup_of_mem {α : Type} {scope : Resolved.LocalScope α} {id : Resolved.LocalId} {value : α}
    (nodup : (scope.map Prod.fst).Nodup) (member : (id, value) ∈ scope) :
    Resolved.LocalScope.Lookup scope id value := by
  induction scope with
  | nil => cases member
  | cons head rest ih =>
    obtain ⟨candidate, headValue⟩ := head
    rw [List.map_cons, List.nodup_cons] at nodup
    rcases List.mem_cons.mp member with same | member
    · cases same
      exact .head
    · have different : candidate ≠ id := by
        intro same
        subst same
        exact nodup.1 (List.mem_map.mpr ⟨_, member, rfl⟩)
      exact .tail different (ih nodup.2 member)

/-- At a site whose scope holds only copied binders of the Source, the closure
copies only copied binders and its context's locals are monomorphic. -/
theorem site_captures {catalog : SourceCoreDataCatalog.Catalog} {definitions : DataEnvironment}
    {source : TypedSource} {scope : SourceCoreLocalCell.Scope}
    (copiedScope : ∀ entry ∈ scope, ∃ binder, CaptureBinders.copiedBinder? source entry.1 = some binder)
    (scopeNodup : (scope.map Prod.fst).Nodup)
    {mapping : LocationMap} {world : StoreTyping} {administrativeContext : Core.Context}
    {environment : Dynamic.Environment} {canonical : Environment}
    (environments : DataHeap.EnvRepresents catalog mapping world administrativeContext scope environment canonical
      definitions)
    {context : SourceSemantics.Context} {before : Dynamic.Heap}
    (locals : Dynamic.EnvironmentAgrees before context.locals environment)
    (full : CellAwareScopeDeclarations.Full source scope context)
    {captured : Dynamic.Environment} {after : Dynamic.Heap}
    (copy : Dynamic.EnvironmentCopies source environment before captured after) :
    (∀ id location, Dynamic.Environment.LooksUp captured id location →
      ∃ binder, CaptureBinders.copiedBinder? source id = some binder) ∧
    (∀ id scheme, (id, scheme) ∈ context.locals → scheme.quantified = []) := by
  refine ⟨fun id location found => ?_, fun id scheme member => ?_⟩
  · obtain ⟨original, originalFound, _⟩ := copy.looksUp found
    obtain ⟨_, _, _, slot, _⟩ := environments.lookup_source originalFound
    exact copiedScope _ (lookup_mem slot)
  · have nodup : (context.locals.map Prod.fst).Nodup := by
      rw [agrees_ids locals]
      exact (represents_ids environments).nodup scopeNodup
    have staticLookup := lookup_of_mem nodup member
    obtain ⟨location, _, envLookup, _⟩ := locals.lookup staticLookup
    obtain ⟨index, payload, _, slot, _⟩ := environments.lookup_source envLookup
    obtain ⟨declared, copied⟩ := copiedScope _ (lookup_mem slot)
    dsimp only at copied
    unfold CaptureBinders.copiedBinder? at copied
    cases found : (CaptureBinders.declaredBinders source).filter (fun binder => decide (binder.id = id)) with
    | nil => simp [found] at copied
    | cons binder rest =>
      cases rest with
      | cons _ _ => simp [found] at copied
      | nil =>
        simp only [found] at copied
        split at copied
        · rename_i monomorphic
          have declaredEq : CaptureBinders.declaredBinders source = SourceCoreDataPlaces.declaredBinders source := rfl
          have lookup := full id binder index payload slot (by rw [← declaredEq]; exact found)
          rw [lookup_functional staticLookup lookup]
          simpa using monomorphic
        · cases copied

variable {headers : List (Header whole (Program.ofChecked whole.sourceProgram))}
  {keys : List (Key whole (Program.ofChecked whole.sourceProgram))}
  {bodyRegistry : SourceCoreRawMetadata.Registry} {faults : FunctionCalls.FaultRep}
  {diagnostics : SourceCoreDataPlaceFaultSites.Program} {code : Expr}

/-- The closure an accepted lambda site formed is the root model's accepted
leaf in the formed state. The body's physical evidence gives the packed bundle
just past the scope, the frame cell and the frame's metadata and pairing at the
row's own Source; the caller state's slots give the global cells. The code's
reason words are the row's. -/
theorem accepted_member (generation : Compilation whole.indexed caller.named diagnostics code) (rootFuel : Nat)
    {function : Dynamic.Closure} {scope : SourceCoreLocalCell.Scope}
    (lambda : Code whole.indexed function scope rowPrefix)
    (samePolicy : lambda.policy = namedPolicy generation rootFuel)
    (sameBody : lambda.lowerBody = namedLowerBody generation)
    (sameCompilation : lambda.compilation = CallableIndexedNamedGeneration.context whole.indexed caller.named)
    (sameActive : lambda.active = [])
    (sameView : lambda.view = CallableIndexedNamedGeneration.source caller.named)
    (sameReason : lambda.reasonAt = diagnostics.reasonAt caller.named.signature.key)
    (sourceEq : function.source = CallableIndexedNamedGeneration.source caller.named)
    (unique : NodeOccurrencesUnique function.source)
    (runtimeParameters : ∀ parameter ∈ function.parameters,
      CellAwareInvocationAcceptedLambdaSites.RuntimeParameter parameter)
    (runtimeResult : ¬ Staging.ComptimeOnlyType function.resultType)
    (copiedCaptures : ∀ id location, Dynamic.Environment.LooksUp function.captured id location →
      ∃ binder, CaptureBinders.copiedBinder? function.source id = some binder)
    (monomorphicLocals : ∀ id scheme, (id, scheme) ∈ function.context.locals → scheme.quantified = [])
    (ledger : function.context.solvedRequirements =
      (CallableIndexedNamedGeneration.context whole.indexed caller.named).solvedRequirements)
    (declarations : CellAwareScopeDeclarations.Full function.source scope function.context)
    (copiedScope : ∀ entry ∈ scope, ∃ binder, CaptureBinders.copiedBinder? function.source entry.1 = some binder)
    (member : caller ∈ headers)
    (issued : CallableIndexedOwnedContextualLambdaIssuedRecipes.IssuedAt whole.indexed diagnostics)
    (issuer : CellAwareNamedDiagnosticIssuer.Named whole.indexed caller.named
      (diagnostics.reasonAt caller.named.signature.key))
    {attachment : optParam
      (Dynamic.GeneralizedClosure → SourceCoreLocalPolymorphism.Binding → TypeSystem.Substitution → Prop)
      (fun _ _ _ => True)}
    {bodyRelation : ActualBodyInvocation.BodyRelation} {index : ActualBodyInvocation.Index whole bodyRelation}
    (ownerIndex : index.owner = caller.named.signature.key) (activeIndex : index.active = [])
    (parameterIndex : index.parameterType = caller.named.signature.parameterType)
    (sourceIndex : index.source = CallableIndexedNamedGeneration.source caller.named)
    {context : SourceSemantics.Context}
    {mapping : LocationMap} {world : StoreTyping} {administrativeContext actualContext : Core.Context}
    {environment : Dynamic.Environment} {canonical actual : Environment} {heap : Dynamic.Heap} {store : Store}
    {ξ : Renaming}
    (environments : DataHeap.EnvRepresents (storageCatalog whole.compatible.checked.catalog) mapping world
      administrativeContext scope environment canonical whole.indexed.layouts.definitions)
    (agrees : EnvironmentsAgree ξ canonical actual)
    (actualTyped : RuntimeEnvironmentHasTypes world actual actualContext whole.indexed.layouts.definitions)
    (stored : RuntimeStoreHasTypes world store whole.indexed.layouts.definitions)
    (physical : CellAwareInvocationPhysical.Physical (attachment := attachment) whole index context scope canonical
      mapping world heap store environment)
    (slots : CallableIndexedOwnedPhysicalGlobals.Slots whole 1 scope canonical)
    (owner : OwnedKey keys) (ownerFrame : owner.key.frameLocation = physical.location)
    {finalMap : LocationMap} {finalWorld : StoreTyping} {finalActualContext : Core.Context}
    {finalCanonical finalActual : Environment} {finalStore : Store} {finalEmbedding : Renaming}
    (evaluated : Evaluates actual store (lambda.lowered.expression.rename ξ)
      (.inRight .word (value lambda finalEmbedding physical.native finalActual)) finalStore)
    (finalEnvironments : DataHeap.EnvRepresents (storageCatalog whole.compatible.checked.catalog) finalMap finalWorld
      administrativeContext scope function.captured finalCanonical whole.indexed.layouts.definitions)
    (kept : ∀ slot, scope.length ≤ slot → finalCanonical[slot]? = canonical[slot]?)
    (lookups : EnvironmentsAgree finalEmbedding finalCanonical finalActual)
    (finalTyped : RuntimeEnvironmentHasTypes finalWorld finalActual finalActualContext
      whole.indexed.layouts.definitions)
    (finalStored : RuntimeStoreHasTypes finalWorld finalStore whole.indexed.layouts.definitions)
    (profile : whole.compatible.checked.catalog.callableContracts = true) {registry : SourceCoreRawMetadata.Registry} :
    (CellAwarePhysicalFunctionOrigins.functions headers keys bodyRegistry faults profile).Represents registry
      finalMap finalWorld (FunctionValues.sourceType function) (.closure function)
      (value lambda finalEmbedding physical.native finalActual)
      (CallableContract.functionType lambda.receipt.parameterCore lambda.receipt.resultCore) := by
  have reference : canonical[scope.length + 1 + whole.indexed.base.globals.length]? =
      some (.cellRef whole.indexed.ancestry.layout.frame.type owner.key.frameLocation) := by
    rw [ownerFrame]
    exact physical.reference
  have bundle : (canonical.map Value.type)[scope.length]? = some caller.named.signature.parameterType := by
    rw [← parameterIndex]
    exact physical.bundle
  have agreesPrefix := prefix_agrees environments bundle slots reference
  have respects : Renaming.Respects ξ (SourceCoreLocalCell.coreContext scope ++ rowPrefix) actualContext :=
    (prefixCaptures environments agreesPrefix agrees actualTyped).respects
  obtain ⟨future, _, futureStored, resultTyped⟩ :=
    evaluation_preserves_type evaluated (lambda.typed.rename respects) actualTyped stored
  have same : future = finalWorld := futureStored.world_eq.trans finalStored.world_eq.symm
  subst future
  have referenceIndex : lambda.referenceIndex = scope.length + 1 + whole.indexed.base.globals.length := by
    unfold Code.referenceIndex
    rw [sameCompilation]
    rfl
  have historySource : physical.frame.metadata.metadata.source = function.source :=
    (physical.frameSource.trans sourceIndex).trans sourceEq.symm
  have historyOwner : physical.frame.metadata.metadata.owner = lambda.compilation.owner := by
    rw [physical.frame.owner, ownerIndex, sameCompilation]
    rfl
  have historyActive : physical.frame.metadata.nativeActive = lambda.active :=
    (physical.frame.active.trans activeIndex).trans sameActive.symm
  have paired : CallableAppliedDynamicSourceMaterialization.Pair whole.indexed.ancestry.graph.inputs
      physical.ghost physical.frame.metadata function.source := by
    rw [sourceEq, ← sourceIndex]
    exact physical.frame.paired
  have count : scope.length + (rowPrefix).length = scope.length + 1 + whole.indexed.base.globals.length + 1 := by
    simp only [nativePrefix, List.length_cons, List.length_append, List.length_map, List.length_nil]
    omega
  have observed : CallableIndexedLambdaCatalogEntries.CaptureGlobals (prepared := whole.indexed)
      (values := .initial whole.compatible.checked) (program := Program.ofChecked whole.sourceProgram)
      headers (fun header => CallableIndexedOwnedPhysicalGlobals.location whole header.slot) 1 scope canonical
      owner.key.frameLocation :=
    ⟨fun header _ => slots header.slot header.named.signature
      (CallableIndexedPreparedInventories.cached_global_at whole header.selected), reference⟩
  have globals : CallableIndexedLambdaCatalogEntries.CaptureGlobals (prepared := whole.indexed)
      (values := .initial whole.compatible.checked) (program := Program.ofChecked whole.sourceProgram)
      headers (fun header => CallableIndexedOwnedPhysicalGlobals.location whole header.slot) 1 scope
      (finalCanonical.take (scope.length + (rowPrefix).length)) owner.key.frameLocation := by
    apply (observed.of_slots kept).take
    · intro header member
      have bound := (List.getElem?_eq_some_iff.mp
        (CallableIndexedPreparedInventories.cached_global_at whole header.selected)).1
      omega
    · omega
  have formedSlots : CallableIndexedOwnedPhysicalGlobals.Slots whole 1 scope
      (finalCanonical.take (scope.length + (rowPrefix).length)) := by
    intro slot signature found
    have bound := (List.getElem?_eq_some_iff.mp found).1
    rw [List.getElem?_take, ite_eq_left (by omega), kept _ (by omega)]
    exact slots slot signature found
  cases resultTyped with
  | inRight typed =>
    exact .accepted owner (prefixCaptures finalEnvironments agreesPrefix lookups finalTyped) lambda
      ⟨physical.native, physical.ghost, physical.frame.metadata, physical.frame.carried, historySource,
        historyOwner, historyActive⟩
      ⟨caller, diagnostics, code, generation, rootFuel, samePolicy, sameBody, sameCompilation, sameActive, sameView,
        sameReason, sourceEq, unique, runtimeParameters, runtimeResult, copiedCaptures, monomorphicLocals,
        ledger, declarations, issued, issuer, copiedScope, rfl⟩
      rfl globals referenceIndex typed formedSlots paired member

/-- The emitted code of a lambda has its function type. -/
theorem lowered_type {checked : SourceCoreCompatibleCatalog.Checked} {prepared : Prepared checked}
    {function : Dynamic.Closure} {scope : SourceCoreLocalCell.Scope} {administrative : Core.Context}
    (lambda : Code prepared function scope administrative) :
    lambda.lowered.type = CallableContract.functionType lambda.receipt.parameterCore lambda.receipt.resultCore := by
  have ensured := lambda.receipt.checked
  rw [lambda.callables] at ensured
  unfold SourceCoreBasic.ensureType at ensured
  have reported : lambda.reported =
      CallableContract.functionType lambda.receipt.parameterCore lambda.receipt.resultCore := by
    split at ensured
    · assumption
    · cases ensured
  exact (congrArg SourceCoreBasic.LoweredExpr.type lambda.receipt.emitted).trans reported

variable {named : SourceCoreGeneralFunctions.Function} {rootFuel fuel : Nat} {source : TypedSource}
  {id : ExpressionId} {reasonAt : ExpressionId → Word} {lowered : SourceCoreBasic.LoweredExpr}

/-- A function model's closure of the site's header, at the site's code, is
the payload model's value at the node's type and the emitted code's type. -/
theorem represents {generation : Compilation whole.indexed named diagnostics code} {scope : SourceCoreLocalCell.Scope}
    (receipt : CellAwareLambdaCertificates.Receipt generation rootFuel fuel source scope id reasonAt lowered)
    {function : Dynamic.Closure} (parameters : function.parameters = receipt.parameters)
    (result : function.resultType = receipt.result) {administrative : Core.Context}
    {lambda : Code whole.indexed function scope administrative} (sameLowered : lambda.lowered = lowered)
    {functions : FunctionModel whole.compatible.checked.catalog
      (CallableIndexedAmbient.ambientDefinitions whole.indexed)}
    {registry : SourceCoreRawMetadata.Registry} {mapping : LocationMap} {world : StoreTyping} {native : Value}
    (member : functions.Represents registry mapping world (FunctionValues.sourceType function) (.closure function)
      native (CallableContract.functionType lambda.receipt.parameterCore lambda.receipt.resultCore)) :
    (CompatibleAmbientHeap.payloadModel whole.compatible.checked registry functions).Represents mapping world
      receipt.node.type (.closure function) native lowered.type := by
  rw [receipt.source_type parameters result, ← sameLowered, lowered_type lambda]
  exact .function member

end Solcore.SourceSemantics.CoreLowering.CellAwareInvocationAcceptedLambdaFormation
end

section
/-! The heads of an accepted lambda site, on the cell-aware protocol at the
root function model. The Source's lambda rule is the only staged trace of the
site and copies the creation environment; the emitted code copies the same
cells natively and forms the decorated lambda over them, and the formed closure
is the root model's accepted leaf, at the owner whose frame the body's physical
evidence reads, given that the site's reason words are the row's. The site may
stand at any body index that keeps the row's owner, empty substitution,
parameter type and Source: the row's own or the lambda index of a closure body
the row formed. Native completion reconstructs the lambda rule as the staged
atomic value. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
namespace Solcore.SourceSemantics.CoreLowering.CellAwareInvocationAcceptedLambdaBounds
open Core Frontend SourceInference GeneralHeap ReadOnly CompatiblePayload CoreProof
open CallableIndexedOwnedFunctionState
open CallableIndexedOwnedFunctionValues (Header Key OwnedKey)
open CallableIndexedOwnedPreparedStagedPhysicalDirectHeadBounds (Point)
open CallableIndexedNamedGeneration (Compilation)
open CellAwareLambdaCertificates (Receipt)
open CellAwareInvocationAcceptedLambdaFormation
open CellAwareInvocationAcceptedLambdaLifting (closure)
universe u

variable {whole : SourceCoreUnifiedCompilation.Compiled}
  {attachment : optParam
    (Dynamic.GeneralizedClosure → SourceCoreLocalPolymorphism.Binding → TypeSystem.Substitution → Prop)
    (fun _ _ _ => True)}
  {headers : List (Header whole (Program.ofChecked whole.sourceProgram))}
  {keys : List (Key whole (Program.ofChecked whole.sourceProgram))}
  {callerProtocol : ProtectedStateTransition.Protocol.{u, 0} (Records keys)}
  (bridge : CallableIndexedOwnedNamedCallerProtocol.Carrier (headers := headers) (fun _ => True) callerProtocol)
  (slots : ∀ {current}, callerProtocol.State current →
    CallableIndexedOwnedPhysicalGlobals.Slots whole 1 current.scope current.canonical)
  {caller : Header whole (Program.ofChecked whole.sourceProgram)}
  {diagnostics : SourceCoreDataPlaceFaultSites.Program} {code : Expr}
  (generation : Compilation whole.indexed caller.named diagnostics code)
  (member : caller ∈ headers)
  {rootFuel fuel : Nat} {context : SourceSemantics.Context} {invocation : Staging.Recursive.Scope}
  {scope : SourceCoreLocalCell.Scope} {id : ExpressionId} {reasonAt : ExpressionId → Word}
  {lowered : SourceCoreBasic.LoweredExpr}
  (receipt : Receipt generation rootFuel fuel invocation.source scope id reasonAt lowered)
  (reasonEq : reasonAt = diagnostics.reasonAt caller.named.signature.key)
  (copiedScope : ∀ entry ∈ scope, ∃ binder, CaptureBinders.copiedBinder? invocation.source entry.1 = some binder)
  (scopeNodup : (scope.map Prod.fst).Nodup)
  (sameLedger : context.solvedRequirements =
    (CallableIndexedNamedGeneration.context whole.indexed caller.named).solvedRequirements)
  (profile : whole.compatible.checked.catalog.callableContracts = true)
  (issued : CallableIndexedOwnedContextualLambdaIssuedRecipes.IssuedAt whole.indexed diagnostics)
  (issuer : CellAwareNamedDiagnosticIssuer.Named whole.indexed caller.named
    (diagnostics.reasonAt caller.named.signature.key))
  (sourceEq : invocation.source = CallableIndexedNamedGeneration.source caller.named)
  (typed : ∃ nativeType, HasType (SourceCoreLocalCell.coreContext scope ++
      RecursiveNamedLambdaFormationHeads.nativePrefix (values := .initial whole.compatible.checked) caller)
    lowered.expression nativeType whole.indexed.layouts.definitions)
  {bodyRelation : ActualBodyInvocation.BodyRelation} {index : ActualBodyInvocation.Index whole bodyRelation}
  (ownerIndex : index.owner = caller.named.signature.key) (activeIndex : index.active = [])
  (parameterIndex : index.parameterType = caller.named.signature.parameterType)
  (sourceIndex : index.source = CallableIndexedNamedGeneration.source caller.named)
  {bodyRegistry rawRegistry : SourceCoreRawMetadata.Registry} {semanticFaults : FunctionCalls.FaultRep}
  {registry : Staging.Recursive.Registry} (faults : RecursiveStageMeaning.FaultRep)
  (unique : NodeOccurrencesUnique invocation.source)
  (runtime : Dynamic.SourceRuntimeValid (Program.ofChecked whole.sourceProgram) context invocation.source)
  (covers : invocation.evidence.Covers context)

local notation "model" => CompatibleAmbientHeap.payloadModel whole.compatible.checked rawRegistry
  (CellAwarePhysicalFunctionOrigins.functions headers keys bodyRegistry semanticFaults profile)

include bridge slots generation member receipt reasonEq copiedScope scopeNodup sameLedger issued issuer sourceEq
  typed ownerIndex activeIndex parameterIndex sourceIndex unique runtime covers in
/-- An accepted lambda site preserves its staged execution: the Source's lambda
rule is the only staged trace, and the emitted code forms the closure over the
same copies as the root model's accepted leaf. -/
theorem preserves (size : Nat) :
    CellAwareInvocationExpressionBounds.PreservesAt (attachment := attachment) bridge context model index registry
      invocation (Point scope id lowered) faults size := by
  intro current child emitted point node found nodeTyped mapping world administrativeContext environment canonical
    actual actualContext before store ξ outcome after environments heaps locals agrees actualTyped initial admitted
    _authority physical owner ownerFrame trace
  obtain ⟨rfl, rfl, rfl⟩ := point
  obtain ⟨captured, formedHeap, copy, lambda, samePolicy, sameBody, sameCompilation, sameActive, sameView, _sameId,
      sameLowered, sameReason, finalStore, finalMap, finalWorld, finalCanonical, finalActual, finalActualContext,
      finalEmbedding, evaluated, finalEnvironments, kept, lookups, _types, finalTyped, finalHeaps, maps, worlds,
      frame, metadata, effect, reached, related, post⟩ :=
    formation bridge receipt profile issued sourceEq typed runtime covers found nodeTyped environments heaps locals
      agrees actualTyped initial admitted physical
  have sameNode := Option.some.inj (found.symm.trans receipt.metadata.found)
  subst sameNode
  obtain ⟨traced, rfl, tracedCopy⟩ := CellAwareInvocationAcceptedLambdaLifting.staged unique receipt.metadata.found
    receipt.form receipt.metadata.coercions trace.sound
  obtain ⟨rfl, rfl⟩ := Dynamic.EnvironmentCopies.functional tracedCopy copy
  have full : CellAwareScopeDeclarations.Full invocation.source current context := by
    have declarations := physical.sourceDeclarations
    rw [sourceIndex] at declarations
    rw [sourceEq]
    exact declarations
  have captures := site_captures copiedScope scopeNodup environments locals full copy
  have leaf := accepted_member (headers := headers) (bodyRegistry := bodyRegistry) (faults := semanticFaults)
    generation rootFuel lambda samePolicy sameBody sameCompilation sameActive (sameView.trans sourceEq)
    (sameReason.trans reasonEq) sourceEq unique receipt.runtimeParameters receipt.runtimeResult captures.1
    captures.2 sameLedger full copiedScope member issued issuer ownerIndex activeIndex parameterIndex sourceIndex
    environments agrees actualTyped heaps.runtime_hasTypes physical (slots initial)
    owner ownerFrame
    (by rw [sameLowered]; exact evaluated) finalEnvironments kept lookups finalTyped finalHeaps.runtime_hasTypes
    profile (registry := rawRegistry)
  exact ⟨_, finalStore, finalMap, finalWorld, evaluated, .value (represents receipt rfl rfl sameLowered leaf),
    finalHeaps, maps, worlds, frame, metadata, effect, reached, related, post⟩

include bridge slots generation member receipt reasonEq copiedScope scopeNodup sameLedger issued issuer sourceEq
  typed ownerIndex activeIndex parameterIndex sourceIndex unique runtime covers in
/-- Native completion of an accepted lambda site reconstructs the Source's
lambda rule as the staged atomic value over the copies the emitted code made. -/
theorem reflects (size : Nat) :
    CellAwareInvocationExpressionBounds.ReflectsAt (attachment := attachment) bridge context model index registry
      invocation (Point scope id lowered) faults size := by
  intro current child emitted point node found nodeTyped mapping world administrativeContext environment canonical
    actual actualContext before store ξ value completedStore environments heaps locals agrees actualTyped initial
    admitted _authority physical owner ownerFrame completed
  obtain ⟨rfl, rfl, rfl⟩ := point
  obtain ⟨captured, after, copy, lambda, samePolicy, sameBody, sameCompilation, sameActive, sameView, _sameId,
      sameLowered, sameReason, finalStore, finalMap, finalWorld, finalCanonical, finalActual, finalActualContext,
      finalEmbedding, evaluated, finalEnvironments, kept, lookups, _types, finalTyped, finalHeaps, maps, worlds,
      frame, metadata, effect, reached, related, post⟩ :=
    formation bridge receipt profile issued sourceEq typed runtime covers found nodeTyped environments heaps locals
      agrees actualTyped initial admitted physical
  obtain ⟨rfl, rfl⟩ := evaluation_deterministic evaluated completed.sound
  have sameNode := Option.some.inj (found.symm.trans receipt.metadata.found)
  subst sameNode
  have full : CellAwareScopeDeclarations.Full invocation.source current context := by
    have declarations := physical.sourceDeclarations
    rw [sourceIndex] at declarations
    rw [sourceEq]
    exact declarations
  have captures := site_captures copiedScope scopeNodup environments locals full copy
  have leaf := accepted_member (headers := headers) (bodyRegistry := bodyRegistry) (faults := semanticFaults)
    generation rootFuel lambda samePolicy sameBody sameCompilation sameActive (sameView.trans sourceEq)
    (sameReason.trans reasonEq) sourceEq unique receipt.runtimeParameters receipt.runtimeResult captures.1
    captures.2 sameLedger full copiedScope member issued issuer ownerIndex activeIndex parameterIndex sourceIndex
    environments agrees actualTyped heaps.runtime_hasTypes physical (slots initial)
    owner ownerFrame
    (by rw [sameLowered]; exact evaluated) finalEnvironments kept lookups finalTyped finalHeaps.runtime_hasTypes
    profile (registry := rawRegistry)
  exact ⟨Staging.Recursive.Size.stepSize [], _, after, finalMap, finalWorld,
    CellAwareInvocationAcceptedLambdaLifting.lambda_rule receipt.metadata.found receipt.form
      receipt.metadata.coercions receipt.metadata.requirements copy,
    .value (represents receipt rfl rfl sameLowered leaf), finalHeaps, maps, worlds, frame, metadata, effect,
    reached, related, post⟩

end Solcore.SourceSemantics.CoreLowering.CellAwareInvocationAcceptedLambdaBounds
end
