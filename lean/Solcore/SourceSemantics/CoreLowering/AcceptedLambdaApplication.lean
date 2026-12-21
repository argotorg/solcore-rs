import Solcore.SourceSemantics.CoreLowering.AcceptedLambdaFormation
import Solcore.SourceSemantics.CoreLowering.AcceptedIndirectCalls

/-!
# Accepted bodies: lambda application

The application of a closure that an accepted lambda site formed, on the
cell-aware protocol of the accepted route: the entry of the closure's body over
cell heaps, which installs the lambda frame, copies the captured cells and
allocates the parameter cells, and the application, which runs the body at its
own lambda index through the accepted body's meaning, in both directions.

Main declarations: `CellAwareLambdaOrdinaryEntry.entry_exists_with_spine`, the
entry, whose native completion unwraps to a strictly smaller body completion;
`CellAwareInvocationAcceptedLambdaApplication.physical`, the body's physical
scope at `Index.lambda`; and `preserves` and `reflects`, the application.
-/
section
/-! The entry of an ordinary application of a closure value over cell heaps.
It writes the dispatched lambda frame, copies the closure's captured cells
through the marked allocator and allocates its parameter cells, as
`CellAwareLambdaViewPrefix.Stateful.entry_of_accepted_with_spine_of_copies`
does, but through the sized parameter prefix of the named entry, so that a
native completion of the closure's code unwraps to a strictly smaller
completion of its body. -/
set_option autoImplicit false
set_option Elab.async false
namespace Solcore.SourceSemantics.CoreLowering.CellAwareLambdaOrdinaryEntry
open Core Frontend SourceInference GeneralHeap ReadOnly CoreProof CompatiblePayload
open CallableIndexedHistory CallableIndexedLambdaValues SourceCoreCallableIndexedFrames
open CallableIndexedLambdaEntryPrefix (parameters prefix_accepted copies_accepted bodyEmbedding body_respects)
open CallableIndexedParameterCertificates CallableIndexedParameterMeaning

private theorem body_agrees {canonical actual : Environment} {embedding : Renaming}
    (agrees : EnvironmentsAgree embedding canonical actual) (argument lexical saved : Value) :
    EnvironmentsAgree (bodyEmbedding embedding) (argument :: canonical)
      (.unit :: saved :: argument :: lexical :: actual) := by
  intro index value found
  cases index with
  | zero => exact found
  | succ index => exact agrees found

private theorem reference_typed {definitions : DataEnvironment} {world : StoreTyping}
    {environment : Environment} {context : Core.Context} {index location : Nat} {type : Ty}
    (typed : RuntimeEnvironmentHasTypes world environment context definitions)
    (found : environment[index]? = some (.cellRef type location)) : world[location]? = some type := by
  have atType : context[index]? = some (.cell type) := by
    rw [← typed.type_tags]
    simp [List.getElem?_map, found, Value.type]
  obtain ⟨value, selected, related⟩ := typed.lookup atType
  have same := Option.some.inj (selected.symm.trans found)
  subst value
  cases related with | cellRef typed => exact typed

private theorem body_rename (body : Expr) (embedding : Renaming) :
    (((body.weakenAt 1).rename embedding.lift.lift).weakenAt 0).weakenAt 0 = body.rename (bodyEmbedding embedding) := by
  simp only [← Expr.rename_insertion, Expr.rename_comp, bodyEmbedding]
  congr 1
  funext index
  cases index <;> rfl

/-- The cell-aware lambda prefix with a sized agreement: the copies and the
parameter cells of `CellAwareLambdaViewPrefix.Entry`, whose native completion
unwraps to a body completion no larger. -/
structure Prefix (layout : SourceCoreCallableIndexedFrames.Layout) (globals : Nat)
    (contextLocation : Location) (native : SourceCoreCallableIndexedFrames.Frame)
    (values : SourceCoreCompatibleValues.Context)
    {ambient : AmbientDefinitions values.checked.catalog.definitions}
    (functions : FunctionModel values.checked.catalog ambient) (registry : SourceCoreRawMetadata.Registry)
    (cells : GenericHeap.CellModel ambient.definitions)
    (function : Dynamic.Closure) (context : SourceSemantics.Context) (scope : Scope) (bindings : List Binding)
    (arguments : List Dynamic.Value) (before : Dynamic.Heap) (initialStore : Store)
    (initialMap : LocationMap) (initialWorld : StoreTyping) (administrative actualContext : Core.Context)
    (actual : Environment) (ξ : Renaming) (parameterCode body : Expr) where private mk ::
  copies : Dynamic.Environment
  copiedHeap : Dynamic.Heap
  copiedContext : Core.Context
  environment : Dynamic.Environment
  heap : Dynamic.Heap
  canonical : Environment
  actualBody : Environment
  store : Store
  mapping : LocationMap
  world : StoreTyping
  embedding : Renaming
  copy : Dynamic.EnvironmentCopies function.source function.captured before copies copiedHeap
  allocation : Dynamic.BindersAllocate copies copiedHeap function.parameters arguments environment heap
  environments : DataHeap.EnvRepresents (CompatibleEquality.storageCatalog values.checked.catalog) mapping world
    administrative
    (bindings.reverse.map (fun binding => (binding.1.id, binding.2)) ++ scope) environment canonical ambient.definitions
  heaps : GenericHeap.CellHeapRepresents cells mapping world heap store
  locals : Dynamic.EnvironmentAgrees heap context.locals environment
  maps : LocationMap.Extends initialMap mapping
  worlds : WorldExtends initialWorld world
  frame : AdministrativePreserved initialMap initialStore mapping store
  storeExtension : ∃ suffix, store = initialStore ++ suffix
  metadata : Dynamic.HeapMetadataExtend before heap
  lookups : EnvironmentsAgree embedding canonical actualBody
  actualTyped : RuntimeEnvironmentHasTypes world actualBody
    (CellAwareParameterTyped.prefixContext bindings copiedContext) ambient.definitions
  reference : canonical[(bindings.reverse.map (fun binding => (binding.1.id, binding.2)) ++ scope).length + 1 +
    globals]? =
    some (.cellRef layout.type contextLocation)
  read : store.read? contextLocation = some (SourceCoreCallableIndexedFrames.encode layout native)
  unmapped : contextLocation ∉ mapping
  agreement : CellAwareInvocationAcceptedNamedEntry.SizedAgreement actual initialStore (parameterCode.rename ξ)
    actualBody store (body.rename embedding)

private theorem liftMany_insertion (count cutoff : Nat) :
    DataMatchCoreAllocation.liftMany count (Renaming.insertion cutoff) = Renaming.insertion (cutoff + count) := by
  induction count generalizing cutoff with
  | zero => rfl
  | succ count ih =>
    simp only [DataMatchCoreAllocation.liftMany, Renaming.lift_insertion, ih]
    congr 1
    omega

/-- `CellAwareLambdaViewPrefix.Stateful.entry_of_accepted_with_spine_of_copies`
through the sized parameter prefix `CellAwareInvocationAcceptedNamedEntry.prefix_sized`. -/
theorem prefix_exists
    {values : SourceCoreCompatibleValues.Context} {ambient : AmbientDefinitions values.checked.catalog.definitions}
    (functions : FunctionModel values.checked.catalog ambient) {registry : SourceCoreRawMetadata.Registry}
    {cells : GenericHeap.CellModel ambient.definitions}
    (ordinaryCells : GenericHeap.OrdinaryCells
      (CompatibleAmbientHeap.payloadModel values.checked registry functions) cells)
    {layouts : SourceCoreAllocationLayouts.Prepared} {owner : SourceSpecialization.SpecializationKey}
    {active : TypeSystem.Substitution} {layout : SourceCoreCallableIndexedFrames.Layout} {globals : Nat}
    (onError : SourceCoreAllocationLayouts.Error → SourceCoreBasic.Error)
    {Records : Type} (protocol : ProtectedStateTransition.Protocol Records)
    (producer : ProtectedStateTransition.CellAllocation.Producer
      (catalog := CompatibleEquality.storageCatalog values.checked.catalog) protocol layouts layout cells)
    (transport : ProtectedStateTransition.AdministrativeTransport protocol)
    (rebinds : ProtectedStateTransition.Rebinds protocol)
    {function : Dynamic.Closure} {view : TypedSource} {context : SourceSemantics.Context} {types : List TypeSystem.Ty}
    {scope : Scope} {bindings : List Binding} {output : Ty} {body allocatedCode parameterCode : Expr}
    (inputIds : function.source.inputs.map TypedBinder.id = view.inputs.map TypedBinder.id)
    (copies : ∀ id, (SourceSemantics.CaptureBinders.copiedBinder? function.source id).isSome =
      (SourceSemantics.CaptureBinders.copiedBinder? view id).isSome)
    (accepted : SourceCoreSourceCells.bindParameters
      (SourceCoreCallableIndexedAllocationFrames.allocator layout globals (layouts.allocatorAt owner active onError))
      view scope bindings output SourceCoreFunctions.argumentProjection (body.weakenAt bindings.length) =
        .ok allocatedCode)
    (copied : SourceCoreSourceCells.copyScope
      (some (SourceCoreCallableIndexedAllocationFrames.allocator layout globals
        (layouts.allocatorAt owner active onError)))
      view scope (· + 1) allocatedCode = .ok parameterCode)
    (parameters : function.parameters = bindings.map Prod.fst)
    (kinds : ∀ binding ∈ bindings,
      function.source.inputs.any (fun input => decide (input.id = binding.1.id)) = false)
    (extended : MonoBindersExtend function.source.owner function.context function.parameters types context)
    (definitions : layouts.definitions = ambient.definitions) (registered : layout.Registered ambient.definitions)
    {mapping : LocationMap} {world : StoreTyping} {arguments : List Dynamic.Value} {nativeArguments : List Value}
    (represented : Arguments (CompatibleAmbientHeap.payloadModel values.checked registry functions)
      mapping world bindings arguments nativeArguments)
    {administrative actualContext : Core.Context} {canonical actual : Environment} {before : Dynamic.Heap}
    {store : Store}
    {ξ : Renaming} {contextLocation : Location} {native : SourceCoreCallableIndexedFrames.Frame}
    (environments : DataHeap.EnvRepresents (CompatibleEquality.storageCatalog values.checked.catalog) mapping world
      administrative scope function.captured canonical ambient.definitions)
    (heaps : GenericHeap.CellHeapRepresents cells mapping world before store)
    (initialLocals : Dynamic.EnvironmentAgrees before function.context.locals function.captured)
    (actualLayout : EnvironmentsAgree ξ (DataPatternValues.packValues nativeArguments :: canonical) actual)
    (types : Renaming.Respects ξ (SourceCoreCompatibleCatalog.packTypes (bindings.map Prod.snd) ::
      (SourceCoreLocalCell.coreContext scope ++ administrative)) actualContext)
    (actualTyped : RuntimeEnvironmentHasTypes world actual actualContext ambient.definitions)
    (reference : canonical[scope.length + 1 + globals]? = some (.cellRef layout.type contextLocation))
    (read : store.read? contextLocation = some (SourceCoreCallableIndexedFrames.encode layout native))
    (unmapped : contextLocation ∉ mapping)
    (initial : protocol.State ⟨scope, mapping, world, before, store, canonical⟩)
    (readyAt : ProtectedStateTransition.CellAllocation.ReadyAt producer contextLocation native) :
    ∃ entry : Prefix layout globals contextLocation native values functions registry cells function context scope
      bindings arguments before store mapping world
      administrative actualContext actual ξ parameterCode body,
      ∃ added copied : Environment, added.length = bindings.length ∧ entry.canonical = added ++ copied ∧
        (∀ slot, scope.length ≤ slot → copied[slot]? = canonical[slot]?) ∧
        ProtectedStateTransition.Transition protocol initial
          ⟨bindings.reverse.map (fun binding => (binding.1.id, binding.2)) ++ scope,
            entry.mapping, entry.world, entry.heap, entry.store, entry.canonical⟩ := by
  obtain ⟨copiesEnvironment, copiedHeap, copiedCanonical, copiedActual, copiedContext, copiedStore, copiedMap,
      copiedWorld, copiedEmbedding, copy, copiedEnvironments, slots, copiedHeaps, copiedMaps, copiedWorlds,
      copiedFrame, ⟨copiedSuffix, copiedStoreEq⟩, copiedRead, copiedLookups, _copiedTypes, copiedTyped,
      copyAgreement⟩ :=
    CaptureCopies.marked_copies_prefix_cells (pre := [DataPatternValues.packValues nativeArguments])
      (preContext := [SourceCoreCompatibleCatalog.packTypes (bindings.map Prod.snd)])
      copied definitions registered environments heaps actualLayout rfl types actualTyped reference read
  have sourceCopy := copy.of_copiedIds fun id => (copies id).symm
  obtain ⟨copiedUnmapped, _⟩ := copiedFrame contextLocation unmapped (List.getElem?_eq_some_iff.mp read).1
  obtain ⟨extendedState, extendedRelated⟩ := ProtectedStateTransition.AdministrativeTransport.transition protocol
    transport initial copiedMaps copiedWorlds copiedFrame sourceCopy.metadata_extends
  obtain ⟨reboundState, reboundRelated⟩ := rebinds extendedState copiedCanonical slots
  have copiedReference : copiedCanonical[scope.length + 1 + globals]? =
      some (.cellRef layout.type contextLocation) := by
    rw [slots _ (by omega)]
    exact reference
  have tree := CallableIndexedParameterCertificates.of_accepted onError accepted
  have sourceLayout : EnvironmentsAgree (Renaming.insertion 0) copiedCanonical
      (DataPatternValues.packValues nativeArguments :: copiedCanonical) := by
    intro index value found; exact found
  have length : (bindings.map Prod.snd).length = nativeArguments.length := by simpa using represented.length.2
  obtain ⟨environment, heap, finalCanonical, finalLogical, finalActual, finalStore, finalMap, finalWorld, embedding,
      allocated, finalEnvironments, finalHeaps, maps, worlds, preservation, storeExtension, sourceLayout, lookups,
      spine, finalTyped, agreement, transition⟩ :=
    CellAwareInvocationAcceptedNamedEntry.prefix_sized tree ordinaryCells protocol producer definitions registered
      (represented.extend copiedMaps copiedWorlds) copiedEnvironments copiedHeaps
      sourceLayout copiedLookups copiedTyped (allTypes := bindings.map Prod.snd) (named := false) rfl (by simp) length
      (fun {_ _} found => by simpa using found)
      (by
        intro binding member
        have same := congrArg (fun ids : List Resolved.LocalId =>
          ids.any (fun id => decide (id = binding.1.id))) inputIds
        simp only [List.any_map] at same
        exact same.symm.trans (kinds binding member))
      (by simpa using copiedReference) copiedRead copiedUnmapped reboundState readyAt
  obtain ⟨added, prefixLength, canonicalEq, logicalEq⟩ := spine
  have finalReference : finalCanonical[(bindings.reverse.map (fun binding => (binding.1.id, binding.2)) ++
      scope).length + 1 + globals]? =
      some (.cellRef layout.type contextLocation) := by
    rw [canonicalEq]
    simp only [List.length_append, List.length_map, List.length_reverse]
    have index : bindings.length + scope.length + 1 + globals = added.length + (scope.length + 1 + globals) := by omega
    rw [index, List.getElem?_append_right (by omega)]
    simpa using copiedReference
  have finalLookups : EnvironmentsAgree (Renaming.comp embedding (Renaming.insertion bindings.length))
      finalCanonical finalActual := by
    intro index value found
    apply lookups
    have transported := sourceLayout found
    simpa only [liftMany_insertion, Nat.zero_add] using transported
  have bodyEq : (body.weakenAt bindings.length).rename embedding =
      body.rename (Renaming.comp embedding (Renaming.insertion bindings.length)) := by
    rw [← Expr.rename_insertion, Expr.rename_comp]
  rw [bodyEq] at agreement
  obtain ⟨finalUnmapped, unchanged⟩ := preservation contextLocation copiedUnmapped
    (List.getElem?_eq_some_iff.mp copiedRead).1
  rw [← parameters] at allocated
  have mono := FunctionCallBody.mono_binders extended
  have copiedLocals := Dynamic.EnvironmentCopies.agrees initialLocals sourceCopy
  have finalStoreExtension : ∃ suffix, finalStore = store ++ suffix := by
    obtain ⟨suffix, storeEq⟩ := storeExtension
    exact ⟨copiedSuffix ++ suffix, by rw [storeEq, copiedStoreEq, List.append_assoc]⟩
  refine ⟨⟨copiesEnvironment, copiedHeap, copiedContext, environment, heap, finalCanonical, finalActual, finalStore,
    finalMap, finalWorld, Renaming.comp embedding (Renaming.insertion bindings.length),
    sourceCopy, allocated, by simpa [CallableIndexedParameters.scope_eq] using finalEnvironments, finalHeaps,
    GenericLexicalContext.binders_agree mono.1 mono.2 copiedLocals allocated,
    copiedMaps.trans maps, copiedWorlds.trans worlds, copiedFrame.trans preservation, finalStoreExtension,
    sourceCopy.metadata_extends.trans (GenericLexicalContext.binders_metadata allocated), finalLookups, finalTyped,
    finalReference, unchanged.trans copiedRead, finalUnmapped,
    CellAwareInvocationAcceptedNamedEntry.SizedAgreement.trans
      ⟨copyAgreement.wrap, copyAgreement.unwrap⟩ agreement⟩,
    added, copiedCanonical, prefixLength, canonicalEq, slots, ?_⟩
  have composed : ProtectedStateTransition.Transition protocol initial
      ⟨bindings.foldl (fun scope binding => (binding.1.id, binding.2) :: scope) scope,
        finalMap, finalWorld, heap, finalStore, finalCanonical⟩ := by
    obtain ⟨reached, related⟩ := transition
    exact ⟨reached, protocol.trans (protocol.trans extendedRelated reboundRelated) related⟩
  simpa only [CallableIndexedParameters.scope_eq] using composed

private theorem sized_of_continuation {environment nextEnvironment : Environment} {store nextStore : Store}
    {whole next : Expr} (continuation : ContinuationSize true environment store whole nextEnvironment nextStore next) :
    CellAwareInvocationAcceptedNamedEntry.SizedAgreement environment store whole nextEnvironment nextStore next := by
  refine ⟨continuation.wrap, ?_⟩
  intro size result finalStore evaluation
  obtain ⟨child, less, next⟩ := continuation.remaining evaluation
  exact ⟨child, Nat.le_of_lt (by simpa using less), next⟩

/-- The entry of an ordinary application of a closure value over the cells: the
dispatched lambda frame and its history, the copies and parameters of the
closure's code, and the body's evaluation around the frame, whose native
completion unwraps to a strictly smaller completion of the body. -/
structure Entry {values : SourceCoreCompatibleValues.Context} {prepared : Prepared values.checked}
    {function : Dynamic.Closure} {scope : Scope} {mapping : LocationMap} {world : StoreTyping}
    {capturedActual : Environment}
    (captured : Captures prepared mapping world scope function.captured capturedActual)
    (code : Code prepared function scope captured.administrative) (history : History code)
    (inputs : CallableIndexedLambdaEntryPrefix.Context code)
    (functions : FunctionModel values.checked.catalog (CallableIndexedAmbient.ambientDefinitions prepared))
    (registry : SourceCoreRawMetadata.Registry) (cells : GenericHeap.CellModel prepared.layouts.definitions)
    (arguments : List Dynamic.Value) (nativeArguments : List Value)
    (before : Dynamic.Heap) (store : Store) (location : Location) (current : NativeFrame) where private mk ::
  next : NativeFrame
  nextHistory : Carries prepared.ancestry.graph.inputs prepared.ancestry.graph.table next
    (.lambda code.descriptor.id history.ghost) (some history.metadata)
  actual : Environment
  actualContext : Core.Context
  embedding : Renaming
  entry : Prefix prepared.ancestry.layout.frame prepared.base.globals.length
    location next values functions registry cells function inputs.context scope code.receipt.loweredParameters
    arguments before (store.set location (encode prepared.ancestry.layout.frame next)) mapping world
    captured.administrative actualContext actual embedding code.receipt.copiedBody code.receipt.body
  wrap : ∀ {result bodyStore}, Evaluates entry.actualBody entry.store
      (code.receipt.body.rename entry.embedding) result bodyStore →
    Evaluates (DataPatternValues.packValues nativeArguments :: encode prepared.ancestry.layout.frame history.native ::
      capturedActual) store (code.body.rename captured.embedding.lift.lift) result
      (bodyStore.set location (encode prepared.ancestry.layout.frame current))
  unwrap : ∀ {size result finalStore},
    EvaluationSize size (DataPatternValues.packValues nativeArguments ::
      encode prepared.ancestry.layout.frame history.native :: capturedActual) store
      (code.body.rename captured.embedding.lift.lift) result finalStore →
    ∃ child bodyStore, child < size ∧
      EvaluationSize child entry.actualBody entry.store (code.receipt.body.rename entry.embedding) result bodyStore ∧
      finalStore = bodyStore.set location (encode prepared.ancestry.layout.frame current)
  referenceTyped : world[location]? = some prepared.ancestry.layout.frame.type

/-- The entry exists at the current frame of the closure's owner: its frame is
the dispatched one, its canonical environment keeps every slot past the creation
scope behind the parameter cells, and the protocol reaches the body's scope. -/
theorem entry_exists_with_spine {values : SourceCoreCompatibleValues.Context} {prepared : Prepared values.checked}
    {function : Dynamic.Closure} {scope : Scope} {mapping : LocationMap} {world : StoreTyping}
    {capturedActual : Environment}
    (captured : Captures prepared mapping world scope function.captured capturedActual)
    (code : Code prepared function scope captured.administrative) (history : History code)
    (inputs : CallableIndexedLambdaEntryPrefix.Context code)
    (functions : FunctionModel values.checked.catalog (CallableIndexedAmbient.ambientDefinitions prepared))
    {registry : SourceCoreRawMetadata.Registry} {cells : GenericHeap.CellModel prepared.layouts.definitions}
    (ordinaryCells : GenericHeap.OrdinaryCells
      (CompatibleAmbientHeap.payloadModel values.checked registry functions) cells)
    {Records : Type} (protocol : ProtectedStateTransition.Protocol Records)
    (producer : ProtectedStateTransition.CellAllocation.Producer
      (catalog := CompatibleEquality.storageCatalog values.checked.catalog) protocol prepared.layouts
      prepared.ancestry.layout.frame cells)
    (transport : ProtectedStateTransition.AdministrativeTransport protocol)
    (rebinds : ProtectedStateTransition.Rebinds protocol)
    {arguments : List Dynamic.Value} {nativeArguments : List Value}
    (represented : Arguments (CompatibleAmbientHeap.payloadModel values.checked registry functions)
      mapping world code.receipt.loweredParameters arguments nativeArguments)
    {before : Dynamic.Heap} {store : Store} {location : Location}
    {current : NativeFrame} {currentGhost : GhostFrame} {currentMetadata : Option MetadataState}
    (currentCarried : Carries prepared.ancestry.graph.inputs prepared.ancestry.graph.table current currentGhost
      currentMetadata)
    (heaps : GenericHeap.CellHeapRepresents cells mapping world before store)
    (locals : Dynamic.EnvironmentAgrees before function.context.locals function.captured)
    (reference : captured.canonical[code.referenceIndex]? =
      some (.cellRef prepared.ancestry.layout.frame.type location))
    (read : store.read? location = some (encode prepared.ancestry.layout.frame current))
    (unmapped : location ∉ mapping)
    (initial : protocol.State ⟨scope, mapping, world, before,
      store.set location (encode prepared.ancestry.layout.frame
        (SourceCoreCallableIndexedDispatch.selectedFrame prepared.ancestry.graph.table code.descriptor.id
          history.native current)), captured.canonical⟩)
    (readyAt : ProtectedStateTransition.CellAllocation.ReadyAt producer location
      (SourceCoreCallableIndexedDispatch.selectedFrame prepared.ancestry.graph.table code.descriptor.id
        history.native current)) :
    ∃ entry : Entry captured code history inputs functions registry cells arguments nativeArguments before store
      location current,
      entry.next = SourceCoreCallableIndexedDispatch.selectedFrame prepared.ancestry.graph.table code.descriptor.id
        history.native current ∧
      ∃ added copied : Environment, added.length = code.receipt.loweredParameters.length ∧
        entry.entry.canonical = added ++ copied ∧
        (∀ slot, scope.length ≤ slot → copied[slot]? = captured.canonical[slot]?) ∧
        ProtectedStateTransition.Transition protocol initial
          ⟨code.receipt.loweredParameters.reverse.map (fun binding => (binding.1.id, binding.2)) ++ scope,
            entry.entry.mapping, entry.entry.world, entry.entry.heap, entry.entry.store, entry.entry.canonical⟩ := by
  let layout := prepared.ancestry.layout.frame
  let argument := DataPatternValues.packValues nativeArguments
  let saved := encode layout current
  let lexicalValue := encode layout history.native
  let next := SourceCoreCallableIndexedDispatch.selectedFrame prepared.ancestry.graph.table code.descriptor.id
    history.native current
  have registered := CallableIndexedAmbient.frame_registered prepared
  have nextHistory := CallableIndexedLambdaTemplatePermission.ordinary_history code history currentCarried
  have refTyped := reference_typed captured.represented.runtime_hasTypes reference
  have written : store.write? location (encode layout next) = some (store.set location (encode layout next)) :=
    Store.write?_eq_some_iff.mpr ⟨(List.getElem?_eq_some_iff.mp read).1, rfl⟩
  have installedHeaps := heaps.write_administrative
    (fun found => unmapped (List.mem_of_getElem? found)) refTyped
    (encode_runtime_typed world registered next) written
  have installedRead := Store.write?_reads_written written
  have hook := code.receipt.bodyHook
  rw [code.manifest] at hook
  obtain ⟨manifestDescriptor, fields, emitted⟩ := CallableIndexedLambdaManifest.of_hook hook
  let actual := .unit :: saved :: argument :: lexicalValue :: capturedActual
  have actualLayout : EnvironmentsAgree (bodyEmbedding captured.embedding) (argument :: captured.canonical) actual :=
    body_agrees captured.agrees argument lexicalValue saved
  have actualTyped : RuntimeEnvironmentHasTypes world actual
      (.unit :: layout.type :: SourceCoreCompatibleCatalog.packTypes (code.receipt.loweredParameters.map Prod.snd) ::
        layout.type :: captured.actualContext) prepared.layouts.definitions :=
    .cons .unit (.cons (encode_runtime_typed world registered current)
      (.cons (CallableIndexedParameters.Arguments.pack_typed represented)
        (.cons (encode_runtime_typed world registered history.native) captured.typed)))
  obtain ⟨manifest, manifestTyped, manifestSize⟩ := CallableIndexedLambdaEntryBounds.manifest_prefix
    captured.represented actualLayout manifestDescriptor fields code.receipt.copiedBody
      (store.set location (encode layout next))
  obtain ⟨entry, added, copiedCanonical, prefixLength, canonicalEq, slots, transition⟩ :=
    prefix_exists functions ordinaryCells
      code.allocationError protocol producer transport rebinds
      (congrArg (List.map TypedBinder.id) code.viewOfSource.inputs)
      (fun id => by rw [LambdaMetadataViews.MetadataView.copiedBinder code.viewOfSource]) (prefix_accepted code)
      (copies_accepted code) (parameters code) inputs.kinds inputs.extended
      rfl registered represented captured.represented installedHeaps locals
      (GenericExpressionMeaning.agree_prefix actualLayout manifest) (body_respects captured.respects _ layout.type _)
      (.cons manifestTyped actualTyped) (inputs.referenceIndex ▸ reference) installedRead unmapped initial readyAt
  have agreement : CellAwareInvocationAcceptedNamedEntry.SizedAgreement actual
      (store.set location (encode layout next))
      (code.receipt.rawBody.rename (bodyEmbedding captured.embedding)) entry.actualBody entry.store
      (code.receipt.body.rename entry.embedding) := by
    rw [emitted]
    exact (sized_of_continuation manifestSize).trans entry.agreement
  have selectedReference : (argument :: lexicalValue :: capturedActual)[captured.embedding code.referenceIndex + 2]? =
      some (.cellRef layout.type location) := by simpa using captured.agrees reference
  have selected : DataEquality.Selects (argument :: lexicalValue :: capturedActual)
      (.var (captured.embedding code.referenceIndex + 2)) (.cellRef layout.type location) := .var selectedReference
  have nextEvaluation : Evaluates (saved :: argument :: lexicalValue :: capturedActual) store
      ((SourceCoreCallableIndexedDispatch.lambdaFrame prepared.ancestry.graph.table layout code.descriptor.id (.var 1)
        (.loadCell (.var (captured.embedding code.referenceIndex + 2)))).weakenAt 0)
      (encode layout next) store := by
    obtain ⟨position, nativeEq, _⟩ := history.carried.state_shape
    dsimp only [next, lexicalValue]
    rw [nativeEq, CallableIndexedRenaming.lambdaFrame_weaken]
    simpa only [Expr.weakenAt, Nat.zero_le, ↓reduceIte] using
      (CallableIndexedProtocol.lambdaFrame_load (layout := layout)
        (environment := saved :: argument :: encode layout (.state (Int.ofNat position)) :: capturedActual)
        (lexical := .var 2) (referenceIndex := captured.embedding code.referenceIndex + 3)
        prepared.ancestry.graph.table code.descriptor.id (.var rfl)
        (by simpa [Nat.add_assoc] using captured.agrees reference) read)
  have wrapper : code.body.rename captured.embedding.lift.lift =
      withFrame (.var (captured.embedding code.referenceIndex + 2))
        (SourceCoreCallableIndexedDispatch.lambdaFrame prepared.ancestry.graph.table layout code.descriptor.id (.var 1)
          (.loadCell (.var (captured.embedding code.referenceIndex + 2))))
        ((code.receipt.rawBody.weakenAt 1).rename captured.embedding.lift.lift) := by
    simp only [Code.body, NamedCalls.withFrame_rename, CallableIndexedRenaming.lambdaFrame, Expr.rename, Renaming.lift]
    rfl
  refine ⟨⟨next, nextHistory, _, _, _, entry, ?_, ?_, refTyped⟩, rfl, added, copiedCanonical, prefixLength,
    canonicalEq, slots, transition⟩
  · intro result bodyStore evaluated
    rw [wrapper]
    apply CallableContextFrames.withFrame_evaluates selected read nextEvaluation
    rw [body_rename]
    exact agreement.wrap evaluated
  · intro size result finalStore evaluated
    rw [wrapper] at evaluated
    obtain ⟨_nextSize, rawSize, nextValue, nextStore, bodyStore, nextEval, rawEval, _, rawLess, finalEq⟩ :=
      RecursiveNamedCallBounds.with_frame selected read evaluated
    obtain ⟨rfl, rfl⟩ := evaluation_deterministic nextEval.sound nextEvaluation
    rw [body_rename] at rawEval
    obtain ⟨child, childLe, bodyEval⟩ := agreement.unwrap rawEval
    exact ⟨child, bodyStore, Nat.lt_of_le_of_lt childLe rawLess, bodyEval, finalEq⟩

end Solcore.SourceSemantics.CoreLowering.CellAwareLambdaOrdinaryEntry

end

section
/-! The application of a closure an accepted lambda site formed. The leaf's
receipts give the body its lambda index and its entry frame, and the entry its
physical scope; the body runs on the slot-retaining protocol through
`CellAwareInvocationAcceptedFlow.body_preserves` and `body_reflects`, and the
caller's row is restored. The body's accepted-expression meaning at the grade,
its static receipts (`Bodies`) and, for reflection, its staged scope are
inputs. -/
set_option autoImplicit false
set_option Elab.async false
namespace Solcore.SourceSemantics.CoreLowering.CellAwareInvocationAcceptedLambdaApplication
open Core Frontend SourceInference GeneralHeap ReadOnly CompatiblePayload CoreProof
open CallableIndexedOwnedFunctionState CallableIndexedHistory CallableIndexedLambdaValues
open CallableIndexedOwnedIndirectExpressionHeads (StableRows)
open CallableIndexedOwnedFunctionValues (Header Key OwnedKey)
open SourceCoreCallableIndexedFrames

private theorem monomorphic_context {owner : Resolved.DeclarationId} {context final : SourceSemantics.Context}
    {parameters : List TypedBinder} {types : List TypeSystem.Ty}
    (extended : MonoBindersExtend owner context parameters types final)
    (initial : ∀ id scheme, (id, scheme) ∈ context.locals → scheme.quantified = []) :
    ∀ id scheme, (id, scheme) ∈ final.locals → scheme.quantified = [] := by
  induction extended with
  | nil => exact initial
  | @cons context binder next rest types final payload mono head tail ih =>
    apply ih
    cases head
    intro id scheme member
    rcases List.mem_cons.mp member with same | member
    · cases same
      simp only [mono, TypeSystem.Scheme.mono]
    · exact initial id scheme member

private theorem binder_projection {checked : SourceCoreCompatibleCatalog.Checked}
    {source : TypedSource} {scope : SourceCoreLocalCell.Scope} {binder : TypedBinder} {type : Ty}
    (accepted : SourceCoreCompatibleDataExpressions.lowerBinder checked source scope binder = .ok type) :
    checked.catalog.project binder.scheme.body = .ok type := by
  apply CompatibleExpressionReads.projectType_of_accepted
  simp only [SourceCoreCompatibleDataExpressions.lowerBinder, bind, Except.bind,
    throw, throwThe, MonadExceptOf.throw] at accepted
  repeat' first | split at accepted | contradiction
  exact accepted

private theorem parameter_projections {checked : SourceCoreCompatibleCatalog.Checked}
    {representation : SourceCoreGeneralFunctions.Representation} {locals : SourceCoreLocalPolymorphism.Catalog}
    {owner : SourceSpecialization.SpecializationKey} {active : TypeSystem.Substitution}
    {policy : SourceCoreFunctions.Policy} {source : TypedSource} {scope finalScope : SourceCoreLocalCell.Scope}
    {parameters : List TypedBinder} {bindings : List CallableIndexedParameterCertificates.Binding}
    (accepted : SourceCoreFunctions.lambdaParameters policy source scope parameters = .ok (bindings, finalScope))
    (binderPolicy : policy.lowerBinder = SourceCoreGeneralFunctions.contextualBinder representation locals owner active)
    (ordinaryPolicy : representation.expressions.lowerBinder = SourceCoreCompatibleDataExpressions.lowerBinder checked)
    (monomorphic : ∀ binder ∈ parameters, binder.scheme.quantified = []) :
    ∀ binding ∈ bindings, checked.catalog.project binding.1.scheme.body = .ok binding.2 := by
  have tree := FunctionCode.Parameters.of_accepted accepted
  clear accepted
  induction tree with
  | nil => simp
  | @cons scope finalScope parameter parameters type bindings head tail ih =>
    rw [binderPolicy, SourceCoreGeneralFunctions.contextualBinder,
      monomorphic parameter (by simp), List.isEmpty_nil, ite_eq_left rfl, ordinaryPolicy] at head
    intro binding member
    rcases List.mem_cons.mp member with rfl | member
    · exact binder_projection head
    · exact ih (fun binder h => monomorphic binder (List.mem_cons_of_mem _ h)) binding member

private theorem frame_monomorphic {program : Program} {function : Dynamic.Closure}
    (frame : Dynamic.TypedClosureFrame program function) :
    ∀ binder ∈ function.parameters, binder.scheme.quantified = [] := by
  obtain ⟨id, node, contains, form, raw, typing⟩ := frame.code.occurrence
  rw [form] at typing
  generalize rawEq : TypeSystem.Ty.function
    (TypeSystem.Ty.productMany (function.parameters.map (fun binder => binder.scheme.body)))
      function.resultType = rawType at typing
  generalize planEq : ExpressionRequirementPlan.ordinary [] = plan at typing
  cases typing with
  | lambda unique extended bodyTyped completes =>
    exact CallableIndexedOwnedLambdaBinderProjections.monomorphic extended

private theorem reversed_scope (bindings : List (TypedBinder × Core.Ty)) (scope : SourceCoreLocalCell.Scope) :
    bindings.foldl (fun current binding => (binding.1.id, binding.2) :: current) scope =
      bindings.reverse.map (fun binding => (binding.1.id, binding.2)) ++ scope := by
  induction bindings generalizing scope with
  | nil => rfl
  | cons binding rest ih => simp only [List.foldl_cons, ih, List.reverse_cons, List.map_append, List.map_cons,
      List.map_nil, List.append_assoc, List.cons_append, List.nil_append]

private theorem slots_append {compiled : SourceCoreUnifiedCompilation.Compiled} {callerPrefix : Nat}
    {extra scope : SourceCoreLocalCell.Scope} {added copied : Environment}
    (length : added.length = extra.length)
    (slots : CallableIndexedOwnedPhysicalGlobals.Slots compiled callerPrefix scope copied) :
    CallableIndexedOwnedPhysicalGlobals.Slots compiled callerPrefix (extra ++ scope) (added ++ copied) := by
  intro slot signature found
  have offset : (extra ++ scope).length + callerPrefix + slot =
      added.length + (scope.length + callerPrefix + slot) := by
    simp only [List.length_append]
    omega
  rw [offset, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
  exact slots slot signature found

private theorem bundle_at {catalog : SourceCoreDataCatalog.Catalog} {definitions : DataEnvironment}
    {mapping : LocationMap} {world : StoreTyping} {administrative : Core.Context} {head : Core.Ty}
    {rest : Core.Context} {scope : SourceCoreLocalCell.Scope} {environment : Dynamic.Environment}
    {canonical : Core.Environment}
    (environments : DataHeap.EnvRepresents catalog mapping world administrative scope environment canonical
      definitions)
    (prefixEq : administrative = head :: rest) :
    (canonical.map Value.type)[scope.length]? = some head := by
  subst prefixEq
  exact CellAwareInvocationPhysical.bundle_of_environment environments

private theorem scope_declarations {source : TypedSource} {scope : SourceCoreLocalCell.Scope}
    {context : SourceSemantics.Context} (full : CellAwareScopeDeclarations.Full source scope context) :
    CompatibleExpressionReads.ScopeDeclarations source scope context :=
  fun binder declared index type selected accepted =>
    full binder declared index type selected (CompatibleMatchArmScopes.rootBinder_filter accepted)

private theorem parameters_declared {function : Dynamic.Closure} {id : ExpressionId} {node : ExpressionNode}
    (found : function.source.lookupExpression? id = some node)
    (form : node.form = .lambda function.parameters function.resultType function.body)
    {bindings : List (TypedBinder × Core.Ty)}
    (binders : function.parameters = bindings.map Prod.fst) :
    ∀ binding ∈ bindings, binding.1 ∈ SourceCoreDataPlaces.declaredBinders function.source := by
  have contains := lookupExpression?_sound found
  intro binding member
  have present : binding.1 ∈ function.parameters := by
    rw [binders]
    exact List.mem_map.mpr ⟨binding, member, rfl⟩
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  refine ⟨.expression node, contains.1, ?_⟩
  simpa only [form] using present

/-- Source heap typing at the closure body: the caller's heap at the closure's
context, the copies and the parameter cells at the extended context. -/
private theorem body_heap_typed {program : Program} {function : Dynamic.Closure}
    {context bodyContext : SourceSemantics.Context} {source : TypedSource}
    {before copied heap : Dynamic.Heap} {copies environment : Dynamic.Environment}
    {arguments : List Dynamic.Value} {types : List TypeSystem.Ty}
    (frame : Dynamic.TypedClosureFrame program function)
    (runtime : Dynamic.SourceRuntimeValid program context source)
    (heapTyped : Dynamic.HeapWellTyped context before)
    (argumentsTyped : Dynamic.ValuesHaveTypes context before arguments
      (function.parameters.map (fun binder => binder.scheme.body)))
    (extended : MonoBindersExtend function.source.owner function.context function.parameters types bodyContext)
    (copy : Dynamic.EnvironmentCopies function.source function.captured before copies copied)
    (allocation : Dynamic.BindersAllocate copies copied function.parameters arguments environment heap) :
    Dynamic.HeapWellTyped bodyContext heap := by
  have signatures := frame.signatures.trans runtime.signatures.symm
  have closureHeap := heapTyped.transportClosed signatures runtime.closed frame.code.closed
    runtime.variables_closed frame.code.residual_variables_open
  have closureArguments := argumentsTyped.transportClosed signatures runtime.closed frame.code.closed
    runtime.variables_closed frame.code.residual_variables_open
  have reached := Dynamic.BindersAllocate.preservesHeapTyping (closureHeap.copy copy)
    (closureArguments.mono copy.metadata_extends) allocation
  have fields := Dynamic.MonoBindersExtend.runtimeContextFields extended
  exact reached.transportClosed fields.signatures frame.code.closed (fields.targetClosed frame.code.closed)
    frame.code.variables_closed (fields.targetResidualVariablesOpen frame.code.residual_variables_open)

variable {whole : SourceCoreUnifiedCompilation.Compiled}

/-- The lambda index of the body of a closure an accepted lambda site formed:
the row's compilation and plan record and the closure's static code. -/
def lambdaBody {function : Dynamic.Closure} {scope : SourceCoreLocalCell.Scope} {administrative : Core.Context}
    {code : CallableIndexedLambdaValues.Code whole.indexed function scope administrative}
    (site : CellAwarePhysicalFunctionOrigins.AcceptedCode code) : ActualBodyInvocation.LambdaBody whole :=
  ⟨site.generation, CallableIndexedActualNamedSourceReceipts.header_record whole site.caller, code, site.rootFuel,
    site.policy, site.lowerBody, site.compilation, site.active, site.view, site.source⟩

/-- The lambda index of the body of a closure an accepted lambda site formed. -/
abbrev lambdaIndex {function : Dynamic.Closure} {scope : SourceCoreLocalCell.Scope} {administrative : Core.Context}
    {code : CallableIndexedLambdaValues.Code whole.indexed function scope administrative}
    (site : CellAwarePhysicalFunctionOrigins.AcceptedCode code) :
    ActualBodyInvocation.Index whole ActualBodyInvocation.ReachedView :=
  .lambda (lambdaBody site)

/-- The static receipts of the body of a closure an accepted lambda site formed:
a covered accepted tree of the body. The row's issued diagnostics are the leaf's
(`AcceptedCode.issued`), and its assignment inventory follows from them
(`CallableIndexedOwnedIssuedAssignmentRecipes.assignments_prepared`). -/
structure Bodies {function : Dynamic.Closure} {scope : SourceCoreLocalCell.Scope} {administrative : Core.Context}
    {code : CallableIndexedLambdaValues.Code whole.indexed function scope administrative}
    (site : CellAwarePhysicalFunctionOrigins.AcceptedCode code) : Prop where
  covered : ∃ receipt : AcceptedNamedBodyFlow.Body (lambdaIndex site).policy (lambdaIndex site).fuel
      (lambdaIndex site).compilerSource (lambdaIndex site).scope (lambdaIndex site).statements
      (lambdaIndex site).result (lambdaIndex site).reasonAt (lambdaIndex site).fellThrough
      (lambdaIndex site).escaped (lambdaIndex site).body,
    CellAwareInvocationAcceptedFlow.Covered (lambdaIndex site).source function.resultType
      (CellAwareInvocationAcceptedMatches.Admitted (lambdaIndex site))
      (CellAwareInvocationAcceptedInputs.Generalized (attachment := fun _ _ _ => True) (lambdaIndex site))
      receipt.tree

/-- The native typing of the body at its lambda index, from the typing of the
closure's code (`CallableIndexedOwnedPreparedLambdaBodyNativeInversion.body_native`). -/
theorem body_native {function : Dynamic.Closure} {scope : SourceCoreLocalCell.Scope} {administrative : Core.Context}
    {code : CallableIndexedLambdaValues.Code whole.indexed function scope administrative}
    (site : CellAwarePhysicalFunctionOrigins.AcceptedCode code) :
    ∃ nativeType, HasType (SourceCoreLocalCell.coreContext (lambdaIndex site).scope ++ administrative)
      (lambdaIndex site).body nativeType whole.indexed.layouts.definitions :=
  ⟨_, CallableIndexedOwnedPreparedLambdaBodyNativeInversion.body_native code⟩

/-- The body's entry frame at its lambda index: the dispatched frame and its
history, paired with the closure's Source through the lambda's permission. -/
def frame {function : Dynamic.Closure} {scope : SourceCoreLocalCell.Scope} {administrative : Core.Context}
    {code : CallableIndexedLambdaValues.Code whole.indexed function scope administrative}
    (site : CellAwarePhysicalFunctionOrigins.AcceptedCode code) (history : History code)
    (paired : CallableAppliedDynamicSourceMaterialization.Pair whole.indexed.ancestry.graph.inputs
      history.ghost history.metadata function.source)
    {next : NativeFrame}
    (carried : Carries whole.indexed.ancestry.graph.inputs whole.indexed.ancestry.graph.table next
      (.lambda code.descriptor.id history.ghost) (some history.metadata)) :
    ActualBodyInvocation.Frame (lambdaIndex site) :=
  ⟨next, .lambda code.descriptor.id history.ghost, history.metadata, carried,
    .lambda paired (CallableIndexedLambdaTemplatePermission.lambda_allowed code history),
    history.owner.trans (by rw [site.compilation]; rfl), history.active.trans site.active⟩

private theorem full_scope {function : Dynamic.Closure} {scope : SourceCoreLocalCell.Scope}
    {administrative : Core.Context}
    {code : CallableIndexedLambdaValues.Code whole.indexed function scope administrative}
    (site : CellAwarePhysicalFunctionOrigins.AcceptedCode code)
    (inputs : CallableIndexedLambdaEntryPrefix.Context (values := .initial whole.compatible.checked) code) :
    CellAwareScopeDeclarations.Full function.source
      (code.receipt.loweredParameters.reverse.map (fun binding => (binding.1.id, binding.2)) ++ scope)
      inputs.context := by
  have extended := inputs.extended
  rw [CallableIndexedLambdaEntryPrefix.parameters (values := .initial whole.compatible.checked) code] at extended
  have full := CellAwareScopeDeclarations.parameters
    (parameters_declared code.sourceFound code.sourceForm
      (CallableIndexedLambdaEntryPrefix.parameters (values := .initial whole.compatible.checked) code))
    extended site.declarations
  rwa [reversed_scope] at full

/-- The physical scope of a closure body at its lambda index, after the
cell-aware entry: the entry frame, the declarations of the creation scope
extended by the lambda's parameters, the copied bundle and frame reference, and
the monomorphic locals of the extended context. -/
def physical {program : Program} {function : Dynamic.Closure} {scope : SourceCoreLocalCell.Scope}
    {mapping : LocationMap} {world : StoreTyping} {capturedActual : Environment}
    {captured : CallableIndexedLambdaValues.Captures whole.indexed mapping world scope function.captured
      capturedActual}
    {code : CallableIndexedLambdaValues.Code whole.indexed function scope captured.administrative}
    (site : CellAwarePhysicalFunctionOrigins.AcceptedCode code) {history : History code}
    (paired : CallableAppliedDynamicSourceMaterialization.Pair whole.indexed.ancestry.graph.inputs
      history.ghost history.metadata function.source)
    (prefixContext : captured.administrative = RecursiveNamedLambdaFormationHeads.nativePrefix
      (values := .initial whole.compatible.checked) site.caller)
    {inputs : CallableIndexedLambdaEntryPrefix.Context (values := .initial whole.compatible.checked) code}
    {functions : FunctionModel whole.compatible.checked.catalog
      (CallableIndexedAmbient.ambientDefinitions whole.indexed)}
    {registry : SourceCoreRawMetadata.Registry} {cells : GenericHeap.CellModel whole.indexed.layouts.definitions}
    {arguments : List Dynamic.Value} {nativeArguments : List Value} {before : Dynamic.Heap} {store : Store}
    {location : Location} {current : NativeFrame}
    (entry : CellAwareLambdaOrdinaryEntry.Entry (values := .initial whole.compatible.checked) captured code history
      inputs functions registry cells arguments nativeArguments before store location current)
    (_frameValid : Dynamic.ClosureFrame program function) (ownership : LocalIdentityOwnership function.source)
    (heapTyped : Dynamic.HeapWellTyped inputs.context entry.entry.heap) :
    CellAwareInvocationPhysical.Physical (attachment := fun _ _ _ => True) whole (lambdaIndex site)
      inputs.context (code.receipt.loweredParameters.reverse.map (fun binding => (binding.1.id, binding.2)) ++ scope)
      entry.entry.canonical entry.entry.mapping entry.entry.world entry.entry.heap entry.entry.store
      entry.entry.environment :=
  CellAwareInvocationPhysical.Physical.of_monomorphic (attachment := fun _ _ _ => True)
    (frame site history paired entry.nextHistory) history.source
    (scope_declarations (full_scope site inputs)) ownership (full_scope site inputs) location
    (bundle_at entry.entry.environments prefixContext) entry.entry.reference entry.entry.read entry.entry.unmapped
    entry.entry.locals heapTyped (monomorphic_context inputs.extended site.monomorphicLocals)

private theorem result_projection {function : Dynamic.Closure} {scope : SourceCoreLocalCell.Scope}
    {administrative : Core.Context}
    {code : CallableIndexedLambdaValues.Code whole.indexed function scope administrative}
    (site : CellAwarePhysicalFunctionOrigins.AcceptedCode code) :
    whole.compatible.checked.catalog.project function.resultType = .ok code.receipt.resultCore := by
  have projector : code.policy.projectType =
      SourceCoreCompatibleDataExpressions.projectType whole.compatible.checked := by
    rw [site.policy]
    rfl
  have resultProjected := code.receipt.resultProjected
  rw [projector] at resultProjected
  exact CompatibleExpressionReads.projectType_of_accepted resultProjected

private theorem body_signatures {function : Dynamic.Closure} {scope : SourceCoreLocalCell.Scope}
    {administrative : Core.Context}
    {code : CallableIndexedLambdaValues.Code whole.indexed function scope administrative}
    (site : CellAwarePhysicalFunctionOrigins.AcceptedCode code) {context : SourceSemantics.Context}
    {source : TypedSource}
    (runtime : Dynamic.SourceRuntimeValid (Program.ofChecked whole.sourceProgram) context source) :
    context.signatures = whole.compatible.checked.signatures :=
  runtime.signatures.trans
    ((RecursiveNamedSelectedExpressionFactory.header_program_signatures
      (ambient := CallableIndexedAmbient.ambientDefinitions whole.indexed)
      (values := .initial whole.compatible.checked) (prepared := whole.indexed.ancestry)
      (program := Program.ofChecked whole.sourceProgram) site.caller).symm.trans
      (RecursiveNamedPreparedHeaderPolicies.Prepared.header_signatures (header := site.caller)))

private theorem parameters_extend {program : Program} {function : Dynamic.Closure}
    (frame : Dynamic.TypedClosureFrame program function) :
    ∃ types bodyContext,
      MonoBindersExtend function.source.owner function.context function.parameters types bodyContext := by
  obtain ⟨_id, _node, _contains, form, _raw, typing⟩ := frame.code.occurrence
  rw [form] at typing
  generalize rawEq : TypeSystem.Ty.function
    (TypeSystem.Ty.productMany (function.parameters.map (fun binder => binder.scheme.body)))
      function.resultType = rawType at typing
  generalize planEq : ExpressionRequirementPlan.ordinary [] = plan at typing
  cases typing with
  | lambda _unique extended _bodyTyped _completes => exact ⟨_, _, extended⟩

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

local notation "rootFunctions" =>
  CellAwarePhysicalFunctionOrigins.functions headers keys bodyRegistry semanticFaults profile
local notation "model" =>
  CompatibleAmbientHeap.payloadModel whole.compatible.checked completion.result.context.registry rootFunctions
local notation "accepted" => GeneralizedLocalDescriptorHeap.cellModel model
  (GeneralizedLocalAcceptedInstances.modelWith whole.indexed (fun _ _ _ => True))
local notation "stages" => SelectedCompilationPhysicalProgramSupport.stages whole
local notation "faults" => CallableIndexedOwnedPublicDecodedStagedCallFaults.faults completion.result.diagnostics
set_option quotPrecheck false in
local notation "bridge" =>
  (CallableIndexedOwnedPhysicalCanonicalState.caller (headers := headers) (keys := keys) 1).forgetSlots

private theorem row_read {index : ProtectedStateTransition.Index} (caller : State headers keys index)
    (owner : OwnedKey keys) :
    index.store.read? owner.key.frameLocation = some
      (encode whole.indexed.ancestry.layout.frame (caller.rows owner.position).authority.current) := by
  have read := (caller.rows owner.position).authority.frame.read
  rwa [(caller.rows owner.position).frame_eq] at read

include support in
private theorem site_ownership {function : Dynamic.Closure} {scope : SourceCoreLocalCell.Scope}
    {administrative : Core.Context}
    {code : CallableIndexedLambdaValues.Code whole.indexed function scope administrative}
    (site : CellAwarePhysicalFunctionOrigins.AcceptedCode code) : LocalIdentityOwnership function.source := by
  obtain ⟨_facts, certificate⟩ := support.certified site.caller
  rw [site.source]
  change LocalIdentityOwnership site.caller.named.specialized.function.typedBody
  rw [← site.caller.agreement.source, site.caller.frame.source]
  exact certificate.local_identity_ownership

/-- The write inputs at the lambda index are the row's: the assignment table,
place diagnostics and owner of `Index.lambda` are those of the row. -/
def writes {function : Dynamic.Closure} {scope : SourceCoreLocalCell.Scope} {administrative : Core.Context}
    {code : CallableIndexedLambdaValues.Code whole.indexed function scope administrative}
    (site : CellAwarePhysicalFunctionOrigins.AcceptedCode code) {invocation : Staging.Recursive.Scope}
    (sourceEq : invocation.source = function.source) :
    CellAwareInvocationAcceptedInputs.Writes (receiving := completion.result.context.registry)
      (functions := rootFunctions) (protocol := CallableIndexedOwnedPhysicalCanonicalState.protocol headers keys 1)
      (lambdaIndex site) invocation faults :=
  { CellAwareInvocationAcceptedNamedInvocation.writes (headers := headers) (bodyRegistry := bodyRegistry)
      (semanticFaults := semanticFaults) profile site.generation
      (CallableIndexedActualNamedSourceReceipts.header_record whole site.caller) site.issued
      (CallableIndexedOwnedIssuedAssignmentRecipes.assignments_prepared site.caller.selected site.generation
        site.issued)
      receiver
      (protocol := CallableIndexedOwnedPhysicalCanonicalState.protocol headers keys 1) (sourceEq.trans site.source)
      (site.source ▸ site.unique) with }

/-- The cell-aware entry of the application of a closure an accepted lambda
site formed, from the caller's row at the closure's owner: the reached pool
and its relation to the caller, its stable rows, the global slots of the body's
canonical scope, Source heap typing at the body's context, the entry's effect,
and readiness of the slot-retaining producer at the entry frame. -/
private theorem prepare
    {scope : SourceCoreLocalCell.Scope} {mapping : LocationMap} {world : StoreTyping} {before : Dynamic.Heap}
    {store : Store} {canonical : Environment}
    (caller : State headers keys ⟨scope, mapping, world, before, store, canonical⟩) (stable : StableRows caller)
    {context : SourceSemantics.Context} {source : TypedSource}
    (runtime : Dynamic.SourceRuntimeValid (Program.ofChecked whole.sourceProgram) context source)
    (heapTyped : Dynamic.HeapWellTyped context before)
    {function : Dynamic.Closure} (valid : Dynamic.TypedClosureFrame (Program.ofChecked whole.sourceProgram) function)
    (captures : Dynamic.EnvironmentAgrees before function.context.locals function.captured)
    {capturedScope : SourceCoreLocalCell.Scope} {capturedActual : Environment}
    (owner : OwnedKey keys)
    (captured : CallableIndexedLambdaValues.Captures whole.indexed mapping world capturedScope function.captured
      capturedActual)
    (code : CallableIndexedLambdaValues.Code whole.indexed function capturedScope captured.administrative)
    (history : CallableIndexedLambdaValues.History code) (site : CellAwarePhysicalFunctionOrigins.AcceptedCode code)
    (globals : CallableIndexedLambdaCatalogEntries.CaptureGlobals (prepared := whole.indexed)
      (values := .initial whole.compatible.checked) (program := Program.ofChecked whole.sourceProgram)
      headers (fun header => CallableIndexedOwnedPhysicalGlobals.location whole header.slot) 1 capturedScope
      captured.canonical owner.key.frameLocation)
    (slots : CallableIndexedOwnedPhysicalGlobals.Slots whole 1 capturedScope captured.canonical)
    (inputs : CallableIndexedLambdaEntryPrefix.Context (values := .initial whole.compatible.checked) code)
    {sourceTypes : List TypeSystem.Ty} {nativeTypes : List Ty} {sources : List Dynamic.Value}
    {payloads : List Value}
    (bundle : TypeSystem.Ty.productMany sourceTypes =
      TypeSystem.Ty.productMany (function.parameters.map (fun binder => binder.scheme.body)))
    (nativeBundle : SourceCoreCompatibleCatalog.packTypes nativeTypes = code.receipt.parameterCore)
    (sourcesTyped : Dynamic.ValuesHaveTypes context before sources sourceTypes)
    (values : DataExpressionSequence.Values model mapping world sourceTypes nativeTypes sources payloads)
    (arity : RecursivePublicCallableArity.Arity (Program.ofChecked whole.sourceProgram) (.closure function)
      sources.length)
    (heaps : GenericHeap.CellHeapRepresents accepted mapping world before store) :
    ∃ entry : CellAwareLambdaOrdinaryEntry.Entry (values := .initial whole.compatible.checked) captured code history
        inputs rootFunctions completion.result.context.registry accepted sources payloads before store
        owner.key.frameLocation (caller.rows owner.position).authority.current,
      ∃ reached : State headers keys
          ⟨code.receipt.loweredParameters.reverse.map (fun binding => (binding.1.id, binding.2)) ++ capturedScope,
            entry.entry.mapping, entry.entry.world, entry.entry.heap, entry.entry.store, entry.entry.canonical⟩,
        Relates caller reached ∧ StableRows reached ∧
        CallableIndexedOwnedPhysicalGlobals.Slots whole 1
          (code.receipt.loweredParameters.reverse.map (fun binding => (binding.1.id, binding.2)) ++ capturedScope)
          entry.entry.canonical ∧
        Dynamic.HeapWellTyped inputs.context entry.entry.heap ∧
        CellAwareScopeAuthority.Effect (GeneralizedLocalAcceptedInstances.modelWith whole.indexed (fun _ _ _ => True))
          mapping world before store entry.entry.mapping entry.entry.world entry.entry.heap entry.entry.store ∧
        ProtectedStateTransition.CellAllocation.ReadyAt
          (CellAwareInvocationAcceptedGlobalSlots.producer
            (catalog := CompatibleEquality.storageCatalog whole.compatible.checked.catalog) (headers := headers)
            (keys := keys) 1 accepted)
          owner.key.frameLocation entry.next := by
  let row := caller.rows owner.position
  have rowLocation : row.authority.frameLocation = owner.key.frameLocation := row.frame_eq
  have unmapped : owner.key.frameLocation ∉ mapping := by simpa only [rowLocation] using row.authority.unmapped
  have currentRead : store.read? owner.key.frameLocation =
      some (encode whole.indexed.ancestry.layout.frame row.authority.current) := by
    simpa only [rowLocation] using row.authority.frame.read
  obtain ⟨_currentMetadata, currentCarried⟩ := stable owner.position
  have nextHistory := CallableIndexedLambdaTemplatePermission.ordinary_history code history currentCarried
  let installed := install caller owner.position (.stable nextHistory)
  let entryProducer := CallableIndexedOwnedCellAllocationProducer.producer
    (catalog := CompatibleEquality.storageCatalog whole.compatible.checked.catalog) headers keys accepted
  have readyAt : ProtectedStateTransition.CellAllocation.ReadyAt entryProducer owner.key.frameLocation
      (SourceCoreCallableIndexedDispatch.selectedFrame whole.indexed.ancestry.graph.table code.descriptor.id
        history.native row.authority.current) := by
    intro index reached read
    exact CallableIndexedOwnedAllocationProducer.ready_of_stable_read reached owner.position read nextHistory
  have reference : captured.canonical[code.referenceIndex]? =
      some (.cellRef whole.indexed.ancestry.layout.frame.type owner.key.frameLocation) :=
    (congrArg (fun index => captured.canonical[index]?) inputs.referenceIndex).trans globals.reference
  have represented : CallableIndexedParameterMeaning.Arguments model mapping world code.receipt.loweredParameters
      sources payloads := by
    have binderPolicy : code.policy.lowerBinder = SourceCoreGeneralFunctions.contextualBinder
        ((CallableIndexedNamedGeneration.representation whole.indexed).atContext site.caller.named.signature.key [])
        whole.indexed.base.locals site.caller.named.signature.key [] := by
      rw [site.policy]
      rfl
    have projections := parameter_projections code.receipt.parametersCompiled binderPolicy rfl (frame_monomorphic valid)
    have core := CallableIndexedOwnedStoredNativePackReceipts.code_binding_pack code profile projections
      (result_projection site)
    have binders := CallableIndexedLambdaEntryPrefix.parameters (values := .initial whole.compatible.checked) code
    have lengths := congrArg List.length binders
    simp only [List.length_map] at lengths
    have sourceRow := congrArg (fun parameters : List TypedBinder =>
      TypeSystem.Ty.productMany (parameters.map (fun binder => binder.scheme.body))) binders
    simp only [List.map_map] at sourceRow
    exact CallableIndexedOwnedStoredArgumentAlignment.arguments_of_bundles code.receipt.loweredParameters values
      (arity.closure_count.symm.trans lengths) (bundle.trans sourceRow) (nativeBundle.trans core)
  obtain ⟨entry, _nextEq, added, copiedCanonical, prefixLength, canonicalEq, copiedSlots, transition⟩ :=
    CellAwareLambdaOrdinaryEntry.entry_exists_with_spine (values := .initial whole.compatible.checked) captured code
      history inputs rootFunctions GeneralizedLocalDescriptorHeap.ordinary_cells (protocol headers keys)
      entryProducer (administrativeTransport headers keys) (rebinds headers keys) represented currentCarried heaps
      captures reference currentRead unmapped installed readyAt
  obtain ⟨reached, related⟩ := transition
  have typesEq : sourceTypes = function.parameters.map (fun binder => binder.scheme.body) :=
    TypeSystem.Ty.productMany_inj
      (by rw [← sourcesTyped.length_eq, List.length_map]; exact arity.closure_count.symm) bundle
  have argumentsTyped : Dynamic.ValuesHaveTypes context before sources
      (function.parameters.map (fun binder => binder.scheme.body)) := typesEq ▸ sourcesTyped
  refine ⟨entry, reached, (install_related caller owner.position (.stable nextHistory)).trans related, ?_, ?_, ?_,
    ?_, ?_⟩
  · exact GeneralizedLocalParameterAdmission.after_parameters caller reached owner.position (fun i _ => stable i)
      entry.nextHistory entry.entry.frame
  · rw [canonicalEq]
    exact slots_append (by simpa only [List.length_map, List.length_reverse] using prefixLength)
      (slots.of_slots copiedSlots)
  · exact body_heap_typed valid runtime heapTyped argumentsTyped inputs.extended entry.entry.copy
      entry.entry.allocation
  · obtain ⟨suffix, extended⟩ := entry.entry.storeExtension
    rw [extended]
    exact (CellAwareScopeAuthority.Effect.set_unmapped store
      (encode whole.indexed.ancestry.layout.frame entry.next) unmapped).trans
        (.append _ suffix entry.entry.metadata entry.entry.maps entry.entry.worlds)
  · intro index state read
    have result := CallableIndexedOwnedAllocationProducer.ready_of_stable_read state.base.val owner.position
      (by simpa only [OwnedKey.key] using read) entry.nextHistory
    simpa only [CellAwareInvocationAcceptedGlobalSlots.producer,
      CellAwareInvocationAcceptedGlobalSlots.slotsProducer, CallableIndexedOwnedCellAllocationProducer.producer,
      OwnedKey.key] using result

include profile receiver support artifact checked in
/-- Applying a closure an accepted lambda site formed agrees with the staged
Source application: the closure's body runs at its own lambda index on the
slot-retaining protocol, given its accepted-expression meaning at the grade. -/
theorem preserves (size : Nat)
    {scope : SourceCoreLocalCell.Scope} {mapping : LocationMap} {world : StoreTyping} {before : Dynamic.Heap}
    {store : Store} {canonical : Environment}
    (caller : State headers keys ⟨scope, mapping, world, before, store, canonical⟩)
    (cache : CallableIndexedOwnedPhysicalGlobals.Authority whole mapping store) (stable : StableRows caller)
    {context : SourceSemantics.Context} {invocation : Staging.Recursive.Scope}
    (runtime : Dynamic.SourceRuntimeValid (Program.ofChecked whole.sourceProgram) context invocation.source)
    (heapTyped : Dynamic.HeapWellTyped context before)
    {function : Dynamic.Closure} {parameter result : TypeSystem.Ty}
    (calleeTyped : Dynamic.ValueHasType context before (.closure function) (.function parameter result))
    {capturedScope : SourceCoreLocalCell.Scope} {capturedActual : Environment}
    (owner : OwnedKey keys)
    (captured : CallableIndexedLambdaValues.Captures whole.indexed mapping world capturedScope function.captured
      capturedActual)
    (code : CallableIndexedLambdaValues.Code whole.indexed function capturedScope captured.administrative)
    (history : CallableIndexedLambdaValues.History code) (site : CellAwarePhysicalFunctionOrigins.AcceptedCode code)
    (prefixContext : captured.administrative = RecursiveNamedLambdaFormationHeads.nativePrefix
      (values := .initial whole.compatible.checked) site.caller)
    (globals : CallableIndexedLambdaCatalogEntries.CaptureGlobals (prepared := whole.indexed)
      (values := .initial whole.compatible.checked) (program := Program.ofChecked whole.sourceProgram)
      headers (fun header => CallableIndexedOwnedPhysicalGlobals.location whole header.slot) 1 capturedScope
      captured.canonical owner.key.frameLocation)
    (referenceIndex : code.referenceIndex = capturedScope.length + 1 + whole.indexed.base.globals.length)
    (slots : CallableIndexedOwnedPhysicalGlobals.Slots whole 1 capturedScope captured.canonical)
    (paired : CallableAppliedDynamicSourceMaterialization.Pair whole.indexed.ancestry.graph.inputs
      history.ghost history.metadata function.source)
    (bodies : Bodies site)
    (expressions : ∀ {child : Staging.Recursive.Scope}, (stages).Closure function child →
      CellAwareInvocationAcceptedInputs.ReachedExpressions (attachment := fun _ _ _ => True)
        (receiving := completion.result.context.registry) (functions := rootFunctions) bridge (lambdaIndex site)
        stages child faults size)
    {sourceTypes : List TypeSystem.Ty} {nativeTypes : List Ty} {sources : List Dynamic.Value}
    {payloads : List Value}
    (bundle : TypeSystem.Ty.productMany sourceTypes = parameter)
    (nativeBundle : SourceCoreCompatibleCatalog.packTypes nativeTypes = code.receipt.parameterCore)
    (sourcesTyped : Dynamic.ValuesHaveTypes context before sources sourceTypes)
    (values : DataExpressionSequence.Values model mapping world sourceTypes nativeTypes sources payloads)
    (arity : RecursivePublicCallableArity.Arity (Program.ofChecked whole.sourceProgram) (.closure function)
      sources.length)
    (heaps : GenericHeap.CellHeapRepresents accepted mapping world before store)
    {outcome : Staging.Recursive.Outcome} {after : Dynamic.Heap}
    (trace : Staging.Recursive.Size.Applies (Program.ofChecked whole.sourceProgram) stages size invocation
      context before (.closure function) sources outcome after) :
    ∃ value finalStore finalMap finalWorld,
      Evaluates [CallableIndexedLambdaValues.value code captured.embedding history.native capturedActual,
        DataPatternValues.packValues payloads] store CallableIndexedLambdaCalls.applyPayload value finalStore ∧
      RecursiveStageMeaning.ResultRepresentsFor model finalMap finalWorld result code.receipt.resultCore faults
        outcome value ∧
      GenericHeap.CellHeapRepresents accepted finalMap finalWorld after finalStore ∧
      LocationMap.Extends mapping finalMap ∧ WorldExtends world finalWorld ∧
      AdministrativePreserved mapping store finalMap finalStore ∧ Dynamic.HeapMetadataExtend before after ∧
      CellAwareScopeAuthority.Effect (GeneralizedLocalAcceptedInstances.modelWith whole.indexed (fun _ _ _ => True))
        mapping world before store finalMap finalWorld after finalStore ∧
      ∃ returned : State headers keys ⟨scope, finalMap, finalWorld, after, finalStore, canonical⟩,
        Relates caller returned := by
  haveI := CallableIndexedOwnedPublicDecodedStagedCallFaults.tokens
    (CallableIndexedOwnedReceivingPreparedShapeInterpretations.issued_panicFree whole receiver)
  cases trace with
  | closureArity mismatch => exact absurd arity.closure_count mismatch
  | @closure bodySize _ _ _ copied bound _ _ _ copies environment _ _ _ child bodyOutcome _ selected valid
      parameters copy allocate bodyTrace resultRule =>
  obtain ⟨parameterEq, resultEq, _sameSignatures, codeValid, _evidenceCovers, captures⟩ :=
    calleeTyped.closure_function_inv
  subst parameterEq resultEq
  have typedValid := valid.typed codeValid
  have ownership := site_ownership support site
  obtain ⟨_occurrence, _node, contains, form, _raw, _typing⟩ := codeValid.occurrence
  let inputs : CallableIndexedLambdaEntryPrefix.Context (values := .initial whole.compatible.checked) code :=
    ⟨_, _, parameters, CallableIndexedOwnedLocalIdentityFreshness.lowered_parameter_kinds
      (values := .initial whole.compatible.checked) code ownership contains form, referenceIndex⟩
  obtain ⟨entry, reached, related, rows, slotsFact, bodyHeap, prefixEffect, ready⟩ :=
    prepare profile caller stable runtime heapTyped typedValid captures owner captured code history
      site globals slots inputs bundle nativeBundle sourcesTyped values arity heaps
  -- the staged copies and parameter cells are the entry's
  obtain ⟨sameCopies, sameCopied⟩ := Dynamic.EnvironmentCopies.functional entry.entry.copy copy
  rw [← sameCopies, ← sameCopied] at allocate
  obtain ⟨sameEnvironment, sameHeap⟩ := FunctionCallBody.allocations_same entry.entry.allocation allocate
  rw [← sameEnvironment, ← sameHeap] at bodyTrace
  -- the body at its lambda index on the slot-retaining protocol
  have bodyRuntime := CallableIndexedOwnedLambdaSourceAdmission.runtime_at_parameters typedValid inputs.extended
  obtain ⟨typingFinal, typingFacts, functionTyped, _completes⟩ :=
    CallableIndexedOwnedLambdaSourceAdmission.body_typed_at_parameters typedValid inputs.extended
  have sourceEq : child.source = function.source := (stages).source selected
  have covers : child.evidence.Covers inputs.context := by
    simpa only [(stages).evidence selected] using bodyRuntime.2
  let initial : (CallableIndexedOwnedPhysicalCanonicalState.protocol headers keys 1).State
      ⟨code.receipt.loweredParameters.reverse.map (fun binding => (binding.1.id, binding.2)) ++ capturedScope,
        entry.entry.mapping, entry.entry.world, entry.entry.heap, entry.entry.store, entry.entry.canonical⟩ :=
    ⟨⟨reached, slotsFact⟩, (cache.install (row_read caller owner) entry.next).extend entry.entry.frame⟩
  obtain ⟨receipt, covered⟩ := bodies.covered
  have meaning := CellAwareInvocationAcceptedFlow.body_preserves (attachment := fun _ _ _ => True) bridge
    (CallableIndexedOwnedPhysicalCanonicalState.bindings 1)
    (CallableIndexedOwnedPhysicalCanonicalState.administrativeTransport 1) (lambdaIndex site)
    (CellAwareInvocationAcceptedGlobalSlots.producer
      (catalog := CompatibleEquality.storageCatalog whole.compatible.checked.catalog) (headers := headers)
      (keys := keys) 1 accepted)
    (CallableIndexedAmbient.frame_registered whole.indexed) stages child faults captured.administrative
    (Staging.Recursive.Size.stepSize [bodySize]) (expressions selected)
    (writes profile receiver site sourceEq) support.registryBodies artifact checked sourceEq
    (sourceEq ▸ site.unique) (control := {returnType := function.resultType})
    (expected := function.resultType) rfl rfl
    (body_signatures site bodyRuntime.1) functionTyped (result_projection site) receipt
    covered (body_native site) (Nat.le_succ bodySize)
    (mapping := entry.entry.mapping) (world := entry.entry.world)
    (actualContext := CellAwareParameterTyped.prefixContext code.receipt.loweredParameters entry.entry.copiedContext)
    (environment := entry.entry.environment) (canonical := entry.entry.canonical) (actual := entry.entry.actualBody)
    (before := entry.entry.heap) (store := entry.entry.store) (embedding := entry.entry.embedding)
  obtain ⟨value, bodyStore, finalMap, finalWorld, evaluated, resultRepresented, bodyHeaps, bodyMaps, bodyWorlds,
      bodyFrame, bodyMetadata, bodyEffect, bodyState, bodyRelated, _bodyPost⟩ :=
    meaning entry.entry.environments entry.entry.heaps entry.entry.locals entry.entry.lookups entry.entry.actualTyped
      bodyRuntime.1 covers ((Dynamic.MonoBindersExtend.runtimeContextFields inputs.extended).solvedRequirements.trans
        site.ledger) ⟨_, typingFinal, typingFacts, functionTyped⟩ initial ⟨bodyHeap, rows⟩
      (CellAwareScopeAuthority.At.of_monomorphic entry.entry.locals bodyHeap
        (monomorphic_context inputs.extended site.monomorphicLocals))
      (physical site paired prefixContext entry valid ownership bodyHeap) owner rfl ready bodyTrace
  rw [← CallableIndexedOwnedAdmittedStagedLexicalFooter.outcome_eq resultRule] at resultRepresented
  -- the native application and the restored caller
  have applied : Evaluates [CallableIndexedLambdaValues.value code captured.embedding history.native capturedActual,
      DataPatternValues.packValues payloads] store CallableIndexedLambdaCalls.applyPayload value
      (bodyStore.set owner.key.frameLocation
        (encode whole.indexed.ancestry.layout.frame (caller.rows owner.position).authority.current)) :=
    .apply (.second (.first (.var rfl))) (.var rfl) (entry.wrap evaluated)
  have worlds := entry.entry.worlds.trans bodyWorlds
  obtain ⟨restoredHeaps, restoredFrame, _cell, restoredRelated⟩ :=
    CellAwareOwnedBodyRestoration.restore_return caller bodyState.base.val owner.position bodyHeaps worlds
      (entry.entry.frame.trans bodyFrame) (related.trans bodyRelated)
  have effect := CellAwareOwnedBodyRestoration.restored_effect caller bodyState.base.val owner.position
    (GeneralizedLocalAcceptedInstances.modelWith whole.indexed (fun _ _ _ => True)) (prefixEffect.trans bodyEffect)
  exact ⟨value, _, finalMap, finalWorld, applied, resultRepresented, restoredHeaps,
    entry.entry.maps.trans bodyMaps, worlds, restoredFrame, entry.entry.metadata.trans bodyMetadata, effect,
    CallableIndexedOwnedBodyRestoration.returned caller bodyState.base.val owner.position, restoredRelated⟩

include profile receiver support artifact checked in
/-- Native completion of the application of a closure an accepted lambda site
formed reconstructs a staged Source application at an independent grade, given
the closure body's staged scope and its accepted-expression meaning at the
native grade. -/
theorem reflects (size : Nat)
    {scope : SourceCoreLocalCell.Scope} {mapping : LocationMap} {world : StoreTyping} {before : Dynamic.Heap}
    {store : Store} {canonical : Environment}
    (caller : State headers keys ⟨scope, mapping, world, before, store, canonical⟩)
    (cache : CallableIndexedOwnedPhysicalGlobals.Authority whole mapping store) (stable : StableRows caller)
    {context : SourceSemantics.Context} {invocation : Staging.Recursive.Scope}
    (runtime : Dynamic.SourceRuntimeValid (Program.ofChecked whole.sourceProgram) context invocation.source)
    (heapTyped : Dynamic.HeapWellTyped context before)
    {function : Dynamic.Closure} {parameter result : TypeSystem.Ty}
    (calleeTyped : Dynamic.ValueHasType context before (.closure function) (.function parameter result))
    {capturedScope : SourceCoreLocalCell.Scope} {capturedActual : Environment}
    (owner : OwnedKey keys)
    (captured : CallableIndexedLambdaValues.Captures whole.indexed mapping world capturedScope function.captured
      capturedActual)
    (code : CallableIndexedLambdaValues.Code whole.indexed function capturedScope captured.administrative)
    (history : CallableIndexedLambdaValues.History code) (site : CellAwarePhysicalFunctionOrigins.AcceptedCode code)
    (prefixContext : captured.administrative = RecursiveNamedLambdaFormationHeads.nativePrefix
      (values := .initial whole.compatible.checked) site.caller)
    (globals : CallableIndexedLambdaCatalogEntries.CaptureGlobals (prepared := whole.indexed)
      (values := .initial whole.compatible.checked) (program := Program.ofChecked whole.sourceProgram)
      headers (fun header => CallableIndexedOwnedPhysicalGlobals.location whole header.slot) 1 capturedScope
      captured.canonical owner.key.frameLocation)
    (referenceIndex : code.referenceIndex = capturedScope.length + 1 + whole.indexed.base.globals.length)
    (slots : CallableIndexedOwnedPhysicalGlobals.Slots whole 1 capturedScope captured.canonical)
    (paired : CallableAppliedDynamicSourceMaterialization.Pair whole.indexed.ancestry.graph.inputs
      history.ghost history.metadata function.source)
    (bodies : Bodies site)
    (expressions : ∀ {child : Staging.Recursive.Scope}, (stages).Closure function child →
      CellAwareInvocationAcceptedInputs.ReachedExpressions (attachment := fun _ _ _ => True)
        (receiving := completion.result.context.registry) (functions := rootFunctions) bridge (lambdaIndex site)
        stages child faults size)
    {child : Staging.Recursive.Scope} (selected : (stages).Closure function child)
    {sourceTypes : List TypeSystem.Ty} {nativeTypes : List Ty} {sources : List Dynamic.Value}
    {payloads : List Value}
    (bundle : TypeSystem.Ty.productMany sourceTypes = parameter)
    (nativeBundle : SourceCoreCompatibleCatalog.packTypes nativeTypes = code.receipt.parameterCore)
    (sourcesTyped : Dynamic.ValuesHaveTypes context before sources sourceTypes)
    (values : DataExpressionSequence.Values model mapping world sourceTypes nativeTypes sources payloads)
    (arity : RecursivePublicCallableArity.Arity (Program.ofChecked whole.sourceProgram) (.closure function)
      sources.length)
    (heaps : GenericHeap.CellHeapRepresents accepted mapping world before store)
    {value : Value} {finalStore : Store}
    (completed : EvaluationSize size
      [CallableIndexedLambdaValues.value code captured.embedding history.native capturedActual,
        DataPatternValues.packValues payloads] store CallableIndexedLambdaCalls.applyPayload value finalStore) :
    ∃ sourceSize outcome after finalMap finalWorld,
      Staging.Recursive.Size.Applies (Program.ofChecked whole.sourceProgram) stages sourceSize invocation
        context before (.closure function) sources outcome after ∧
      RecursiveStageMeaning.ResultRepresentsFor model finalMap finalWorld result code.receipt.resultCore faults
        outcome value ∧
      GenericHeap.CellHeapRepresents accepted finalMap finalWorld after finalStore ∧
      LocationMap.Extends mapping finalMap ∧ WorldExtends world finalWorld ∧
      AdministrativePreserved mapping store finalMap finalStore ∧ Dynamic.HeapMetadataExtend before after ∧
      CellAwareScopeAuthority.Effect (GeneralizedLocalAcceptedInstances.modelWith whole.indexed (fun _ _ _ => True))
        mapping world before store finalMap finalWorld after finalStore ∧
      ∃ returned : State headers keys ⟨scope, finalMap, finalWorld, after, finalStore, canonical⟩,
        Relates caller returned := by
  haveI := CallableIndexedOwnedPublicDecodedStagedCallFaults.tokens
    (CallableIndexedOwnedReceivingPreparedShapeInterpretations.issued_panicFree whole receiver)
  obtain ⟨parameterEq, resultEq, sameSignatures, codeValid, evidenceCovers, captures⟩ :=
    calleeTyped.closure_function_inv
  subst parameterEq resultEq
  have valid : Dynamic.TypedClosureFrame (Program.ofChecked whole.sourceProgram) function :=
    ⟨sameSignatures.trans runtime.signatures, codeValid.owner, codeValid, codeValid.requirement_ledger.idsUnique,
      evidenceCovers⟩
  have ownership := site_ownership support site
  obtain ⟨_occurrence, _node, contains, form, _raw, _typing⟩ := valid.code.occurrence
  obtain ⟨_types, _bodyContext, extended⟩ := parameters_extend valid
  let inputs : CallableIndexedLambdaEntryPrefix.Context (values := .initial whole.compatible.checked) code :=
    ⟨_, _, extended, CallableIndexedOwnedLocalIdentityFreshness.lowered_parameter_kinds
      (values := .initial whole.compatible.checked) code ownership contains form, referenceIndex⟩
  obtain ⟨entry, reached, related, rows, slotsFact, bodyHeap, prefixEffect, ready⟩ :=
    prepare profile caller stable runtime heapTyped valid captures owner captured code history site globals slots
      inputs bundle nativeBundle sourcesTyped values arity heaps
  obtain ⟨bodySize, smaller, applied⟩ := completed.apply_body (.second (.first (.var rfl))) (.var rfl)
  obtain ⟨nativeSize, bodyStore, nativeLess, bodyEvaluation, finalEq⟩ := entry.unwrap applied
  subst finalEq
  -- the body at its lambda index on the slot-retaining protocol
  have bodyRuntime := CallableIndexedOwnedLambdaSourceAdmission.runtime_at_parameters valid inputs.extended
  obtain ⟨typingFinal, typingFacts, functionTyped, _completes⟩ :=
    CallableIndexedOwnedLambdaSourceAdmission.body_typed_at_parameters valid inputs.extended
  have sourceEq : child.source = function.source := (stages).source selected
  have covers : child.evidence.Covers inputs.context := by
    simpa only [(stages).evidence selected] using bodyRuntime.2
  let initial : (CallableIndexedOwnedPhysicalCanonicalState.protocol headers keys 1).State
      ⟨code.receipt.loweredParameters.reverse.map (fun binding => (binding.1.id, binding.2)) ++ capturedScope,
        entry.entry.mapping, entry.entry.world, entry.entry.heap, entry.entry.store, entry.entry.canonical⟩ :=
    ⟨⟨reached, slotsFact⟩, (cache.install (row_read caller owner) entry.next).extend entry.entry.frame⟩
  obtain ⟨receipt, covered⟩ := bodies.covered
  have meaning := CellAwareInvocationAcceptedFlow.body_reflects (attachment := fun _ _ _ => True) bridge
    (CallableIndexedOwnedPhysicalCanonicalState.bindings 1)
    (CallableIndexedOwnedPhysicalCanonicalState.administrativeTransport 1) (lambdaIndex site)
    (CellAwareInvocationAcceptedGlobalSlots.producer
      (catalog := CompatibleEquality.storageCatalog whole.compatible.checked.catalog) (headers := headers)
      (keys := keys) 1 accepted)
    (CallableIndexedAmbient.frame_registered whole.indexed) stages child faults captured.administrative size
    (expressions selected) (writes profile receiver site sourceEq) support.registryBodies
    artifact checked sourceEq (sourceEq ▸ site.unique) (control := {returnType := function.resultType})
    (expected := function.resultType) rfl rfl (body_signatures site bodyRuntime.1) functionTyped
    (result_projection site) receipt covered (body_native site)
    (Nat.le_of_lt (Nat.lt_trans nativeLess smaller))
    (mapping := entry.entry.mapping) (world := entry.entry.world)
    (actualContext := CellAwareParameterTyped.prefixContext code.receipt.loweredParameters entry.entry.copiedContext)
    (environment := entry.entry.environment) (canonical := entry.entry.canonical) (actual := entry.entry.actualBody)
    (before := entry.entry.heap) (store := entry.entry.store) (embedding := entry.entry.embedding)
  obtain ⟨_sourceSize, _finalContext, bodyOutcome, after, finalMap, finalWorld, bodyTrace, matched,
      resultRepresented, bodyHeaps, bodyMaps, bodyWorlds, bodyFrame, bodyMetadata, bodyEffect, bodyState,
      bodyRelated, _bodyPost⟩ :=
    meaning entry.entry.environments entry.entry.heaps entry.entry.locals entry.entry.lookups entry.entry.actualTyped
      bodyRuntime.1 covers ((Dynamic.MonoBindersExtend.runtimeContextFields inputs.extended).solvedRequirements.trans
        site.ledger) ⟨_, typingFinal, typingFacts, functionTyped⟩ initial ⟨bodyHeap, rows⟩
      (CellAwareScopeAuthority.At.of_monomorphic entry.entry.locals bodyHeap
        (monomorphic_context inputs.extended site.monomorphicLocals))
      (physical site paired prefixContext entry valid.toFrame ownership bodyHeap) owner rfl ready bodyEvaluation
  have applies : Staging.Recursive.Size.Applies (Program.ofChecked whole.sourceProgram) stages _ invocation context
      before (.closure function) sources _ after :=
    .closure selected valid inputs.extended entry.entry.copy entry.entry.allocation bodyTrace matched
  -- the restored caller
  have worlds := entry.entry.worlds.trans bodyWorlds
  obtain ⟨restoredHeaps, restoredFrame, _cell, restoredRelated⟩ :=
    CellAwareOwnedBodyRestoration.restore_return caller bodyState.base.val owner.position bodyHeaps worlds
      (entry.entry.frame.trans bodyFrame) (related.trans bodyRelated)
  have effect := CellAwareOwnedBodyRestoration.restored_effect caller bodyState.base.val owner.position
    (GeneralizedLocalAcceptedInstances.modelWith whole.indexed (fun _ _ _ => True)) (prefixEffect.trans bodyEffect)
  exact ⟨_, _, after, finalMap, finalWorld, applies, resultRepresented, restoredHeaps,
    entry.entry.maps.trans bodyMaps, worlds, restoredFrame, entry.entry.metadata.trans bodyMetadata, effect,
    CallableIndexedOwnedBodyRestoration.returned caller bodyState.base.val owner.position, restoredRelated⟩

end Solcore.SourceSemantics.CoreLowering.CellAwareInvocationAcceptedLambdaApplication
end
