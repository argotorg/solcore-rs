import Solcore.Test.SourceSemantics.CoreLowering.Accepted.OneCall

/-!
# Chained public calls at the accepted-body call root

Four public calls on one session of the program of `Tests.SourceCoreAcceptedOneCall`: `relay` at 7 on a fresh
session, then `twice` at 2^256−1, `relay` at 0 and `narrow` at 256, each on the session the call before returned.
`relay` and `twice` return their argument; `narrow` faults at 256, a word outside `uint8`.

The first call's plan is the call root's `_reached` twins at the initial start (`accepted_first`). After its actual
resume, the reflection at the observed completion and the observed output give the call's public history in the
accepted cell model, and so a session state over the accepted cell family (`AcceptedFirst.retained`). Every later
call starts from such a state through `CellAwarePublicNextStart`; its plan is the `_accepted` variants of the call
root and the forwards `after_value_selected_reached` and `after_fault_selected_reached` at the state's history
(`accepted_next`), and after a successful resume the variants' reflection gives the next state
(`AcceptedNext.retained`). Every staged trace these theorems take is the one the reflection reconstructs; no Source
execution is lifted.

Main declarations: `Tests.SourceCoreAcceptedChained.cells`, `Tests.SourceCoreAcceptedChained.accepted_first`,
`Tests.SourceCoreAcceptedChained.AcceptedFirst.retained`, `Tests.SourceCoreAcceptedChained.accepted_next`,
`Tests.SourceCoreAcceptedChained.AcceptedNext.retained` and the runtime check
`Tests.SourceCoreAcceptedChained.AcceptedChainedRuntime.run`.
-/

section
/-! The first call. Its start, receiver and initial state are the ones OneCall's first calls use; the call root's
`_reached` twins give its output at every staged trace and its reflection at every native completion. After an
observed success, the reflection at the observed completion gives the call's result in the accepted cell model,
which the observed output turns into a public history, the history of a session state over the accepted cell
family. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
namespace Tests.SourceCoreAcceptedChained
open Solcore Core Frontend SourceInference SourceSemantics CoreLowering
open Tests.SourceCoreAcceptedFixture
open Tests.SourceCoreAcceptedOneCall (workspace options word_parameter)
open CallableIndexedOwnedPreparedFiniteNamedInventories (headers)
open CallableIndexedOwnedPreparedBootstrapRootState (keys owner)

variable {fixture : CompiledFixture workspace options} {whole : WholeInventory fixture} {row : Row fixture}

/-- The accepted cell family over a session's function model: the cells the call roots' results and histories
are in. -/
abbrev cells (whole : WholeInventory fixture)
    (origin : CallableIndexedOwnedPublicFaultReceivers.Receiver fixture.recipe.compiled.indexed)
    (callableProfile : fixture.recipe.compiled.compatible.checked.catalog.callableContracts = true) :=
  CellAwarePublicCells.generalized (CellAwareSelectedPublicSessionState.functions whole.rows origin callableProfile)
    (GeneralizedLocalAcceptedInstances.modelWith fixture.recipe.compiled.indexed (fun _ _ _ => True))

/-- The first public call of a row, on a fresh session: its start, its receiver and initial state, the selected
stage closure of its header, and the conclusions of the call root's `_reached` twins at that closure's scope: the
output theorem at every staged trace that returns a value, and the reflection at every native completion. -/
structure AcceptedFirst (selected : SelectedInventory whole row) (word : Word)
    (started : Started fixture row.original.key [.word word])
    (callableProfile : fixture.recipe.compiled.compatible.checked.catalog.callableContracts = true) where
  start : SelectedCompilationPublicSessionInitial.Started whole.rows fixture.ready selected.packet.header started.call
  origin : CallableIndexedOwnedPublicFaultReceivers.Receiver fixture.recipe.compiled.indexed
  initial : CellAwarePublicInitialStart.Ready callableProfile origin.result.context.registry
    (CallableIndexedOwnedPublicDecodedCallFaults.faults origin.result.diagnostics) start [.word word]
  sidecar : SourceCoreStageContracts.Sidecar
  bodySelected : (SelectedCompilationPhysicalProgramSupport.stages fixture.recipe.compiled).Closure
    selected.packet.header.function (RecursiveStageRegistry.scope sidecar [] selected.packet.header.function)
  output : ∀ (size : Nat) (environment : Dynamic.Environment) (bound : Dynamic.Heap)
      (finalContext : SourceSemantics.Context) (source : Dynamic.Value) (after : Dynamic.Heap),
    Dynamic.BindersAllocate [] ⟨[]⟩ selected.packet.header.function.parameters [.word word] environment bound →
    Staging.Recursive.Size.Statements (Program.ofChecked fixture.recipe.compiled.sourceProgram)
      (SelectedCompilationPhysicalProgramSupport.stages fixture.recipe.compiled) size
      (RecursiveStageRegistry.scope sidecar [] selected.packet.header.function) selected.packet.header.context
      environment bound selected.packet.header.function.body finalContext (.returned source) after →
    ∃ requiredExecution requiredOutput, ∀ executionFuel outputFuel
        (outcome : SourceCoreExecution.Outcome started.artifact),
      requiredExecution ≤ executionFuel → requiredOutput ≤ outputFuel →
      started.call.checkpoint.ResumeAt executionFuel outputFuel outcome →
      ∃ (returned : SourceCoreExecution.Completion started.artifact)
        (actual : SourceCoreIndexedSession.Completion start.artifact)
        (generation : SourceCorePublicValues.ExportGeneration) (value : Value) (finalStore : Store),
        outcome = .succeeded returned ∧
        start.checkpoint.SucceededResultAt executionFuel outputFuel generation value finalStore actual ∧
        returned.IndexedAt actual
  reflects : ∀ fuel (value : Value) (finalStore : Store), start.checkpoint.NativeDone fuel value finalStore →
    ∃ (size : Nat) (environment : Dynamic.Environment) (bound : Dynamic.Heap)
      (finalContext : SourceSemantics.Context) (outcome : Staging.Recursive.BodyOutcome) (after : Dynamic.Heap),
      Dynamic.BindersAllocate [] ⟨[]⟩ selected.packet.header.function.parameters [.word word] environment bound ∧
      Staging.Recursive.Size.Statements (Program.ofChecked fixture.recipe.compiled.sourceProgram)
        (SelectedCompilationPhysicalProgramSupport.stages fixture.recipe.compiled) size
        (RecursiveStageRegistry.scope sidecar [] selected.packet.header.function) selected.packet.header.context
        environment bound selected.packet.header.function.body finalContext outcome after ∧
      Staging.Recursive.BodyResult selected.packet.header.function.resultType outcome
        (CallableIndexedOwnedAdmittedStagedLexicalFlow.result outcome)

/-- Every premise is an original checked or static observation, a runtime check of the program's rows, or an
actual public start, as at OneCall's first calls. -/
theorem accepted_first (selected : SelectedInventory whole row) {called : DeclarationInstantiation → Prop}
    (calls : CallRows fixture called fixture.recipe.compiled.indexed.base.functions) (word : Word)
    (wellFormed : ProgramWellFormed (Program.ofChecked fixture.recipe.compiled.sourceProgram))
    (started : Started fixture row.original.key [.word word])
    (callableProfile : fixture.recipe.compiled.compatible.checked.catalog.callableContracts = true)
    {binder : TypedBinder} (inputs : row.original.function.typedBody.inputs = [binder])
    (scheme : binder.scheme = .mono .word) :
    Nonempty (AcceptedFirst selected word started callableProfile) := by
  obtain ⟨types, _allocated⟩ := word_parameter selected inputs scheme ⟨[]⟩ word
  have support := SelectedCompilationNamedSupport.Support.of_program wellFormed
  obtain ⟨start⟩ := CellAwarePublicInitialSelectedStart.from_selected_call
    (rows := whole.rows) (prepared := fixture.ready) (header := selected.packet.header) (call := started.call)
    fixture.accepted fixture.selected started.opened started.bootstrap started.fresh
    started.authority (.single started.ready) (fun _ member key => selected.root_selection member key)
  have inputTypes : RecursiveNamedPublicDataArgumentReceipts.PublicDataTypes
      selected.packet.header.function.context [.word word] selected.packet.header.types := by
    rw [types]
    exact .cons ⟨.word word, by simp [SourceCoreIndexedSession.DataInput.publicValue], .word word⟩ .nil
  have inputMeanings : RecursiveNamedPublicDataInputs.Meanings [.word word] [.word word] :=
    .cons ⟨.word word, by simp [SourceCoreIndexedSession.DataInput.publicValue], .word word⟩ .nil
  obtain ⟨origin, _contextAt, _issued, _extension⟩ := CellAwarePublicInitialStart.receiver start
  obtain ⟨initial⟩ := CellAwarePublicInitialStart.of_started whole.distinct callableProfile
    origin.result.context.registry (CallableIndexedOwnedPublicDecodedCallFaults.faults origin.result.diagnostics)
    support.bodyTyping start inputTypes inputMeanings
  let prepared :=
    CallableIndexedOwnedSelectedNamedHeaderReceipts.reissued selected.input.prepared selected.packet.selected
  have diagnostic : CallableIndexedOwnedPublicDiagnosticReceipts.Receipt prepared :=
    ⟨selected.packet.selected.diagnostics, selected.packet.selected.found, rfl⟩
  obtain ⟨sidecar, _sidecarIssued, bodySelected⟩ := whole.invocation selected.packet selected.retained
  obtain ⟨body, covered, closed, ports⟩ := whole.call_inputs calls selected.packet
  obtain ⟨_sourceCompiled, artifact, checked⟩ := CellAwarePublicAcceptedNamedRoot.compilation_receipts
    fixture.checked fixture.accepted fixture.selected
  obtain ⟨_entry, entryMember, _shape, _first⟩ := start.selected.2
  let rows : ∀ header, header ∈ headers whole.rows → called header.instantiation →
      CellAwareInvocationAcceptedCallFamily.Row (headers := headers whole.rows) called header :=
    fun _header member _ => Classical.choice (whole.family_row calls support entryMember member)
  have expressions := CellAwarePublicAcceptedCallRoot.expressions_of_family (keys := keys fixture.recipe.compiled)
    (bodyRegistry := origin.result.context.registry)
    (semanticFaults := CallableIndexedOwnedPublicDecodedCallFaults.faults origin.result.diagnostics)
    callableProfile initial.issued prepared selected.packet.aligned diagnostic support artifact checked closed ports
    (fun _ => CellAwareNamedValuePorts.ports whole.rows whole.complete prepared.compilation) wellFormed rows
  refine ⟨⟨start, origin, initial, sidecar, bodySelected, ?_, ?_⟩⟩
  · intro size environment bound finalContext source after allocated trace
    obtain ⟨_capture, _value, _finalStore, _finalMap, _finalWorld, requiredExecution, requiredOutput, _result,
        output⟩ :=
      CellAwarePublicAcceptedCallForward.first_value_selected_reached callableProfile initial.issued prepared
        selected.packet.aligned fixture.ready diagnostic support start.selected (owner fixture.recipe.compiled)
        initial.caller.base.val initial.globalReference initial.keyPhysical initial.caller.physical initial.stable
        initial.heapTyped initial.argumentsTyped bodySelected artifact checked body covered initial.represented
        initial.heaps rfl start.started start.atCheckpoint
        (congrArg SourceCoreCompatibleValues.Context.registry initial.contextAt) initial.exportsReady allocated trace
        (fun owner keyPhysical _ child => (expressions size owner keyPhysical child).reached)
    refine ⟨requiredExecution, requiredOutput, ?_⟩
    intro executionFuel outputFuel outcome enoughExecution enoughOutput resumed
    obtain ⟨returned, actual, generation, _reached, same, succeeded, indexed, _⟩ :=
      output executionFuel outputFuel outcome enoughExecution enoughOutput resumed
    exact ⟨returned, actual, generation, _, _, same, succeeded, indexed⟩
  · intro fuel completedValue completedStore completed
    obtain ⟨_capture, size, environment, bound, finalContext, outcome, after, _finalMap, _finalWorld,
        allocated, staged, result, _named⟩ :=
      CellAwarePublicAcceptedCallRoot.checkpoint_reflects_selected_reached callableProfile initial.issued prepared
        selected.packet.aligned fixture.ready diagnostic support start.selected (owner fixture.recipe.compiled)
        initial.caller.base.val initial.globalReference initial.keyPhysical initial.caller.physical initial.stable
        initial.heapTyped initial.argumentsTyped bodySelected artifact checked body covered initial.represented
        initial.heaps rfl start.started completed
        (fun size owner keyPhysical _ child => (expressions size owner keyPhysical child).reached)
    exact ⟨size, environment, bound, finalContext, outcome, after, allocated, staged, result⟩

variable {selected : SelectedInventory whole row} {word : Word}
  {started : Started fixture row.original.key [.word word]}
  {callableProfile : fixture.recipe.compiled.compatible.checked.catalog.callableContracts = true}

/-- A session state after the first call: its history in the accepted cell family of the first call's function
model, anchored at the first call's header, and ready exports. -/
structure AcceptedFirst.Retained (first : AcceptedFirst selected word started callableProfile)
    {artifact : SourceCoreExecution.Artifact} (session : SourceCoreExecution.Session artifact)
    (entries : List RecursiveNamedPublicFunctionHistory.Entry) where
  state : CellAwarePublicSessionState.State whole.rows
    (CellAwareSelectedPublicSessionState.functions whole.rows first.origin callableProfile)
    (cells whole first.origin callableProfile) selected.packet.header first.initial.receiving fixture.recipe
    session entries
  exportsReady : state.session.ExportsReady

/-- An observed success of the first call retains its session: the reflection at the observed completion gives the
call's result in the accepted cell model, a value since the export succeeded, and the observed output its public
history. -/
theorem AcceptedFirst.retained (first : AcceptedFirst selected word started callableProfile)
    {called : DeclarationInstantiation → Prop}
    (calls : CallRows fixture called fixture.recipe.compiled.indexed.base.functions)
    (wellFormed : ProgramWellFormed (Program.ofChecked fixture.recipe.compiled.sourceProgram))
    {executionFuel outputFuel : Nat} {returned : SourceCoreExecution.Completion started.artifact}
    (resumed : started.call.checkpoint.ResumeAt executionFuel outputFuel (.succeeded returned)) :
    Nonempty (first.Retained returned.session []) := by
  have support := SelectedCompilationNamedSupport.Support.of_program wellFormed
  let prepared :=
    CallableIndexedOwnedSelectedNamedHeaderReceipts.reissued selected.input.prepared selected.packet.selected
  have diagnostic : CallableIndexedOwnedPublicDiagnosticReceipts.Receipt prepared :=
    ⟨selected.packet.selected.diagnostics, selected.packet.selected.found, rfl⟩
  obtain ⟨body, covered, closed, ports⟩ := whole.call_inputs calls selected.packet
  obtain ⟨_sourceCompiled, artifact, checked⟩ := CellAwarePublicAcceptedNamedRoot.compilation_receipts
    fixture.checked fixture.accepted fixture.selected
  obtain ⟨_entry, entryMember, _shape, _first⟩ := first.start.selected.2
  let rows : ∀ header, header ∈ headers whole.rows → called header.instantiation →
      CellAwareInvocationAcceptedCallFamily.Row (headers := headers whole.rows) called header :=
    fun _header member _ => Classical.choice (whole.family_row calls support entryMember member)
  obtain ⟨_actual, _generation, value, finalStore, done, exported, _same⟩ :=
    resumed.indexed_succeeded first.start.atCheckpoint
  obtain ⟨_capture, _size, _environment, _bound, _finalContext, outcome, after, finalMap, finalWorld,
      _allocated, _staged, _result, named⟩ :=
    CellAwarePublicAcceptedCallRoot.checkpoint_reflects_selected_reached callableProfile first.initial.issued prepared
      selected.packet.aligned fixture.ready diagnostic support first.start.selected (owner fixture.recipe.compiled)
      first.initial.caller.base.val first.initial.globalReference first.initial.keyPhysical
      first.initial.caller.physical first.initial.stable first.initial.heapTyped first.initial.argumentsTyped
      first.bodySelected artifact checked body covered first.initial.represented first.initial.heaps rfl
      first.start.started done
      (fun size owner keyPhysical _ child => (CellAwarePublicAcceptedCallRoot.expressions_of_family callableProfile
        first.initial.issued prepared selected.packet.aligned diagnostic support artifact checked closed ports
        (fun _ => CellAwareNamedValuePorts.ports whole.rows whole.complete prepared.compilation) wellFormed rows size
        owner keyPhysical child).reached)
  generalize resultEq : CallableIndexedOwnedAdmittedStagedLexicalFlow.result outcome = result at named
  cases result with
  | value source =>
    have publicResult := named.context
      (SelectedCompilationPublicReturnedValues.header_context_supports selected.packet.header selected.packet.header
        support.bodyTyping).2
    obtain ⟨actual, _generation, caller, _exported, atReturned, _related, history, registry, exportsReady⟩ :=
      CellAwarePublicNamedObservedOutput.first_success _ _ first.start.selected first.start.started
        (congrArg SourceCoreCompatibleValues.Context.registry first.initial.contextAt) first.initial.exportsReady
        first.start.atCheckpoint publicResult done resumed first.initial.caller.physical
    exact ⟨⟨{
      artifact := first.start.artifact, session := actual.session, mapping := finalMap, world := finalWorld,
      heap := after, store := finalStore, caller := caller, atSession := atReturned.2.2.2,
      atRecipe := first.start.started.recipe_eq, receiving := first.initial.receiving,
      issued := first.initial.issued, extension := .refl _, registry := registry, history := history }, exportsReady⟩⟩
  | fault _ =>
    obtain ⟨_payload, _extension, _slots, _encoded, decoded, _rest⟩ := exported.2
    have represented := named.2.1
    cases represented with
    | fault _ => cases decoded

end Tests.SourceCoreAcceptedChained
end

section
/-! A later call, from a session state the calls before left. `CellAwarePublicNextStart` gives its start and its
receiver, heap and arguments at the state, with the state's history moved to the new receiving metadata; the
history's heap is in the accepted cell model, so the call root's `_accepted` variants apply, and the forwards
`after_value_selected_reached` and `after_fault_selected_reached` extend the history at every staged trace. After an
observed success, the variants' reflection and the observed output give the next session state. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
namespace Tests.SourceCoreAcceptedChained
open Solcore Core Frontend SourceInference SourceSemantics CoreLowering
open Tests.SourceCoreAcceptedFixture
open Tests.SourceCoreAcceptedOneCall (workspace options word_parameter)
open CallableIndexedOwnedPreparedFiniteNamedInventories (headers)
open CallableIndexedOwnedPreparedBootstrapRootState (keys owner)
open SelectedCompilationPublicSessionState (StartedCall)

variable {fixture : CompiledFixture workspace options} {whole : WholeInventory fixture} {row : Row fixture}
  {selected : SelectedInventory whole row} {word : Word} {started : Started fixture row.original.key [.word word]}
  {callableProfile : fixture.recipe.compiled.compatible.checked.catalog.callableContracts = true}
  {first : AcceptedFirst selected word started callableProfile}
  {artifact : SourceCoreExecution.Artifact} {session : SourceCoreExecution.Session artifact}
  {entries : List RecursiveNamedPublicFunctionHistory.Entry} {nextRow : Row fixture}

/-- A later public call of a row from a retained session state: its start and receiver at the state, the selected
stage closure of its header, and the conclusions at that closure's scope of the forwards at a later call, at every
staged trace that returns a value or faults, and of the `_accepted` reflection at every native completion. -/
structure AcceptedNext (retained : first.Retained session entries) (next : SelectedInventory whole nextRow)
    (nextWord : Word) (call : StartedCall session nextRow.original.key [.word nextWord] runOptions) where
  start : CellAwarePublicNextStart.Started (header := next.packet.header) retained.state call
  ready : CellAwarePublicNextStart.Ready retained.state call start [.word nextWord]
  sidecar : SourceCoreStageContracts.Sidecar
  bodySelected : (SelectedCompilationPhysicalProgramSupport.stages fixture.recipe.compiled).Closure
    next.packet.header.function (RecursiveStageRegistry.scope sidecar [] next.packet.header.function)
  value : ∀ (size : Nat) (environment : Dynamic.Environment) (bound : Dynamic.Heap)
      (finalContext : SourceSemantics.Context) (source : Dynamic.Value) (after : Dynamic.Heap),
    Dynamic.BindersAllocate [] retained.state.heap next.packet.header.function.parameters [.word nextWord]
      environment bound →
    Staging.Recursive.Size.Statements (Program.ofChecked fixture.recipe.compiled.sourceProgram)
      (SelectedCompilationPhysicalProgramSupport.stages fixture.recipe.compiled) size
      (RecursiveStageRegistry.scope sidecar [] next.packet.header.function) next.packet.header.context
      environment bound next.packet.header.function.body finalContext (.returned source) after →
    ∃ requiredExecution requiredOutput, ∀ executionFuel outputFuel (outcome : SourceCoreExecution.Outcome artifact),
      requiredExecution ≤ executionFuel → requiredOutput ≤ outputFuel →
      call.checkpoint.ResumeAt executionFuel outputFuel outcome →
      ∃ (returned : SourceCoreExecution.Completion artifact)
        (actual : SourceCoreIndexedSession.Completion retained.state.artifact)
        (generation : SourceCorePublicValues.ExportGeneration) (value : Value) (finalStore : Store),
        outcome = .succeeded returned ∧
        start.checkpoint.SucceededResultAt executionFuel outputFuel generation value finalStore actual ∧
        returned.IndexedAt actual
  fault : ∀ (size : Nat) (environment : Dynamic.Environment) (bound : Dynamic.Heap)
      (finalContext : SourceSemantics.Context) (failure : Staging.Recursive.Failure) (after : Dynamic.Heap),
    Dynamic.BindersAllocate [] retained.state.heap next.packet.header.function.parameters [.word nextWord]
      environment bound →
    Staging.Recursive.Size.Statements (Program.ofChecked fixture.recipe.compiled.sourceProgram)
      (SelectedCompilationPhysicalProgramSupport.stages fixture.recipe.compiled) size
      (RecursiveStageRegistry.scope sidecar [] next.packet.header.function) next.packet.header.context
      environment bound next.packet.header.function.body finalContext (.fault failure) after →
    ∃ (required : Nat) (token : Word) (value : Value) (finalStore : Store),
      ∀ executionFuel outputFuel (outcome : SourceCoreExecution.Outcome artifact),
      required ≤ executionFuel → call.checkpoint.ResumeAt executionFuel outputFuel outcome →
      ∃ (returned : SourceCoreExecution.Session artifact) (actual : SourceCoreIndexedSession.Session
          retained.state.artifact),
        outcome = .failed token returned ∧ start.checkpoint.FailedResultAt executionFuel value finalStore token actual ∧
        returned.IndexedAt actual
  reflects : ∀ fuel (value : Value) (finalStore : Store), start.checkpoint.NativeDone fuel value finalStore →
    ∃ (size : Nat) (environment : Dynamic.Environment) (bound : Dynamic.Heap)
      (finalContext : SourceSemantics.Context) (outcome : Staging.Recursive.BodyOutcome) (after : Dynamic.Heap),
      Dynamic.BindersAllocate [] retained.state.heap next.packet.header.function.parameters [.word nextWord]
        environment bound ∧
      Staging.Recursive.Size.Statements (Program.ofChecked fixture.recipe.compiled.sourceProgram)
        (SelectedCompilationPhysicalProgramSupport.stages fixture.recipe.compiled) size
        (RecursiveStageRegistry.scope sidecar [] next.packet.header.function) next.packet.header.context
        environment bound next.packet.header.function.body finalContext outcome after ∧
      Staging.Recursive.BodyResult next.packet.header.function.resultType outcome
        (CallableIndexedOwnedAdmittedStagedLexicalFlow.result outcome)

/-- Every premise is a retained session state, an original checked or static observation, a runtime check of the
program's rows, or an actual public start on the state's session. The state's history supplies the heap in the
accepted cell model, its physical cache and the call's history premise. -/
theorem accepted_next (retained : first.Retained session entries) (next : SelectedInventory whole nextRow)
    {called : DeclarationInstantiation → Prop}
    (calls : CallRows fixture called fixture.recipe.compiled.indexed.base.functions) (nextWord : Word)
    (wellFormed : ProgramWellFormed (Program.ofChecked fixture.recipe.compiled.sourceProgram))
    (call : StartedCall session nextRow.original.key [.word nextWord] runOptions)
    {binder : TypedBinder} (inputs : nextRow.original.function.typedBody.inputs = [binder])
    (scheme : binder.scheme = .mono .word) :
    Nonempty (AcceptedNext retained next nextWord call) := by
  obtain ⟨types, _allocated⟩ := word_parameter next inputs scheme ⟨[]⟩ nextWord
  have support := SelectedCompilationNamedSupport.Support.of_program wellFormed
  obtain ⟨start⟩ := CellAwarePublicNextStart.from_call (prepared := fixture.ready) (header := next.packet.header)
    retained.state call
    (fun _ found => next.root_selection (List.mem_of_find?_eq_some found) (by simpa using List.find?_some found))
  have inputTypes : RecursiveNamedPublicDataArgumentReceipts.PublicDataTypes
      next.packet.header.function.context [.word nextWord] next.packet.header.types := by
    rw [types]
    exact .cons ⟨.word nextWord, by simp [SourceCoreIndexedSession.DataInput.publicValue], .word nextWord⟩ .nil
  have inputMeanings : RecursiveNamedPublicDataInputs.Meanings [.word nextWord] [.word nextWord] :=
    .cons ⟨.word nextWord, by simp [SourceCoreIndexedSession.DataInput.publicValue], .word nextWord⟩ .nil
  obtain ⟨ready⟩ := CellAwarePublicNextStart.of_started retained.state call
    (CellAwarePublicCells.generalized_extends_registry _ _) support.bodyTyping start inputTypes inputMeanings
  let prepared := CallableIndexedOwnedSelectedNamedHeaderReceipts.reissued next.input.prepared next.packet.selected
  have diagnostic : CallableIndexedOwnedPublicDiagnosticReceipts.Receipt prepared :=
    ⟨next.packet.selected.diagnostics, next.packet.selected.found, rfl⟩
  obtain ⟨sidecar, _sidecarIssued, bodySelected⟩ := whole.invocation next.packet next.retained
  obtain ⟨body, covered, closed, ports⟩ := whole.call_inputs calls next.packet
  obtain ⟨_sourceCompiled, artifact, checked⟩ := CellAwarePublicAcceptedNamedRoot.compilation_receipts
    fixture.checked fixture.accepted fixture.selected
  obtain ⟨_entry, entryMember, _shape, _first⟩ := start.selected.2
  let rows : ∀ header, header ∈ headers whole.rows → called header.instantiation →
      CellAwareInvocationAcceptedCallFamily.Row (headers := headers whole.rows) called header :=
    fun _header member _ => Classical.choice (whole.family_row calls support entryMember member)
  have expressions := CellAwarePublicAcceptedCallRoot.expressions_of_family (keys := keys fixture.recipe.compiled)
    (bodyRegistry := first.origin.result.context.registry)
    (semanticFaults := CallableIndexedOwnedPublicDecodedCallFaults.faults first.origin.result.diagnostics)
    callableProfile ready.issued prepared next.packet.aligned diagnostic support artifact checked closed ports
    (fun _ => CellAwareNamedValuePorts.ports whole.rows whole.complete prepared.compilation) wellFormed rows
  refine ⟨⟨start, ready, sidecar, bodySelected, ?_, ?_, ?_⟩⟩
  · intro size environment bound finalContext source after allocated trace
    obtain ⟨_capture, _value, _finalStore, _finalMap, _finalWorld, requiredExecution, requiredOutput, _result,
        output⟩ :=
      CellAwarePublicAcceptedCallForward.after_value_selected_reached callableProfile ready.issued prepared
        next.packet.aligned fixture.ready diagnostic support start.selected (owner fixture.recipe.compiled)
        retained.state.caller ready.globalReference (CallableIndexedOwnedPreparedPhysicalBootstrap.key_physical _ _)
        ready.history.physical ready.stable ready.heapTyped ready.argumentsTyped bodySelected artifact checked body
        covered ready.represented rfl start.started start.atCheckpoint
        (congrArg SourceCoreCompatibleValues.Context.registry ready.contextAt) retained.exportsReady
        ready.history.semantic.current.2.1 ready.history allocated trace
        (fun owner keyPhysical _ child => (expressions size owner keyPhysical child).reached)
    refine ⟨requiredExecution, requiredOutput, ?_⟩
    intro executionFuel outputFuel outcome enoughExecution enoughOutput resumed
    obtain ⟨returned, actual, generation, _reached, same, succeeded, indexed, _⟩ :=
      output executionFuel outputFuel outcome enoughExecution enoughOutput resumed
    exact ⟨returned, actual, generation, _, _, same, succeeded, indexed⟩
  · intro size environment bound finalContext failure after allocated trace
    obtain ⟨_capture, value, finalStore, _finalMap, _finalWorld, required, token, _result, _represented, output⟩ :=
      CellAwarePublicAcceptedCallForward.after_fault_selected_reached callableProfile ready.issued prepared
        next.packet.aligned fixture.ready diagnostic support start.selected (owner fixture.recipe.compiled)
        retained.state.caller ready.globalReference (CallableIndexedOwnedPreparedPhysicalBootstrap.key_physical _ _)
        ready.history.physical ready.stable ready.heapTyped ready.argumentsTyped bodySelected artifact checked body
        covered ready.represented rfl start.started start.atCheckpoint
        (congrArg SourceCoreCompatibleValues.Context.registry ready.contextAt) retained.exportsReady
        ready.history.semantic.current.2.1 ready.history allocated trace
        (fun owner keyPhysical _ child => (expressions size owner keyPhysical child).reached)
    refine ⟨required, token, value, finalStore, ?_⟩
    intro executionFuel outputFuel outcome enough resumed
    obtain ⟨returned, actual, _reached, same, failed, indexed, _⟩ :=
      output executionFuel outputFuel outcome enough resumed
    exact ⟨returned, actual, same, failed, indexed⟩
  · intro fuel completedValue completedStore completed
    obtain ⟨_capture, size, environment, bound, finalContext, outcome, after, _finalMap, _finalWorld,
        allocated, staged, result, _named⟩ :=
      CellAwarePublicAcceptedCallRoot.checkpoint_reflects_selected_reached_accepted callableProfile ready.issued
        prepared next.packet.aligned fixture.ready diagnostic support start.selected (owner fixture.recipe.compiled)
        retained.state.caller ready.globalReference (CallableIndexedOwnedPreparedPhysicalBootstrap.key_physical _ _)
        ready.history.physical ready.stable ready.heapTyped ready.argumentsTyped bodySelected artifact checked body
        covered ready.represented ready.history.semantic.current.2.1 rfl start.started completed
        (fun size owner keyPhysical _ child => (expressions size owner keyPhysical child).reached)
    exact ⟨size, environment, bound, finalContext, outcome, after, allocated, staged, result⟩

/-- An observed success of a later call retains its session: the `_accepted` reflection at the observed completion
gives the call's result in the accepted cell model, a value since the export succeeded, and the observed output
extends the state's history. -/
theorem AcceptedNext.retained {retained : first.Retained session entries} {next : SelectedInventory whole nextRow}
    {nextWord : Word} {call : StartedCall session nextRow.original.key [.word nextWord] runOptions}
    (planned : AcceptedNext retained next nextWord call) {called : DeclarationInstantiation → Prop}
    (calls : CallRows fixture called fixture.recipe.compiled.indexed.base.functions)
    (wellFormed : ProgramWellFormed (Program.ofChecked fixture.recipe.compiled.sourceProgram))
    {executionFuel outputFuel : Nat} {returned : SourceCoreExecution.Completion artifact}
    (resumed : call.checkpoint.ResumeAt executionFuel outputFuel (.succeeded returned)) :
    Nonempty (first.Retained returned.session entries) := by
  have support := SelectedCompilationNamedSupport.Support.of_program wellFormed
  let prepared := CallableIndexedOwnedSelectedNamedHeaderReceipts.reissued next.input.prepared next.packet.selected
  have diagnostic : CallableIndexedOwnedPublicDiagnosticReceipts.Receipt prepared :=
    ⟨next.packet.selected.diagnostics, next.packet.selected.found, rfl⟩
  obtain ⟨body, covered, closed, ports⟩ := whole.call_inputs calls next.packet
  obtain ⟨_sourceCompiled, artifact, checked⟩ := CellAwarePublicAcceptedNamedRoot.compilation_receipts
    fixture.checked fixture.accepted fixture.selected
  obtain ⟨_entry, entryMember, _shape, _first⟩ := planned.start.selected.2
  let rows : ∀ header, header ∈ headers whole.rows → called header.instantiation →
      CellAwareInvocationAcceptedCallFamily.Row (headers := headers whole.rows) called header :=
    fun _header member _ => Classical.choice (whole.family_row calls support entryMember member)
  obtain ⟨_actual, _generation, value, finalStore, done, exported, _same⟩ :=
    resumed.indexed_succeeded planned.start.atCheckpoint
  obtain ⟨_capture, _size, _environment, _bound, _finalContext, outcome, after, finalMap, finalWorld,
      _allocated, _staged, _result, named⟩ :=
    CellAwarePublicAcceptedCallRoot.checkpoint_reflects_selected_reached_accepted callableProfile planned.ready.issued
      prepared next.packet.aligned fixture.ready diagnostic support planned.start.selected
      (owner fixture.recipe.compiled) retained.state.caller planned.ready.globalReference
      (CallableIndexedOwnedPreparedPhysicalBootstrap.key_physical _ _) planned.ready.history.physical
      planned.ready.stable planned.ready.heapTyped planned.ready.argumentsTyped planned.bodySelected artifact checked
      body covered planned.ready.represented planned.ready.history.semantic.current.2.1 rfl planned.start.started done
      (fun size owner keyPhysical _ child => (CellAwarePublicAcceptedCallRoot.expressions_of_family
        (bodyRegistry := first.origin.result.context.registry)
        (semanticFaults := CallableIndexedOwnedPublicDecodedCallFaults.faults first.origin.result.diagnostics)
        callableProfile planned.ready.issued prepared next.packet.aligned diagnostic support artifact checked closed
        ports (fun _ => CellAwareNamedValuePorts.ports whole.rows whole.complete prepared.compilation) wellFormed rows
        size owner keyPhysical child).reached)
  generalize resultEq : CallableIndexedOwnedAdmittedStagedLexicalFlow.result outcome = result at named
  cases result with
  | value source =>
    have publicResult := named.context
      (SelectedCompilationPublicReturnedValues.header_context_supports next.packet.header selected.packet.header
        support.bodyTyping).2
    obtain ⟨actual, _generation, caller, _exported, atReturned, _related, history, registry, exportsReady⟩ :=
      CellAwarePublicNamedObservedOutput.after_success _ _ planned.start.selected planned.start.started
        (congrArg SourceCoreCompatibleValues.Context.registry planned.ready.contextAt) retained.exportsReady
        planned.start.atCheckpoint publicResult done resumed planned.ready.history
    exact ⟨⟨{
      artifact := retained.state.artifact, session := actual.session, mapping := finalMap, world := finalWorld,
      heap := after, store := finalStore, caller := caller, atSession := atReturned.2.2.2,
      atRecipe := retained.state.atRecipe, receiving := planned.ready.receiving,
      issued := planned.ready.issued, extension := planned.ready.extension, registry := registry,
      history := history }, exportsReady⟩⟩
  | fault _ =>
    obtain ⟨_payload, _extension, _slots, _encoded, decoded, _rest⟩ := exported.2
    have represented := named.2.1
    cases represented with
    | fault _ => cases decoded

end Tests.SourceCoreAcceptedChained
end

section
/-! The runtime check: four calls on one session, each planned before its resume against whatever the observed
compile, check, row, start and earlier receipts are. -/
set_option autoImplicit false
set_option Elab.async false
namespace Tests.SourceCoreAcceptedChained.AcceptedChainedRuntime
open Solcore Core Frontend SourceInference SourceSemantics CoreLowering
open Tests.SourceCoreAcceptedFixture
open Tests.SourceCoreAcceptedOneCall (workspace options Observed observe)
open SelectedCompilationPublicSessionState (StartedCall)

/-- A row's only parameter, a `word`. -/
structure WordInput (source : TypedSource) where
  binder : TypedBinder
  inputs : source.inputs = [binder]
  scheme : binder.scheme = .mono .word

def observeWordInput (source : TypedSource) : IO (WordInput source) := do
  let [binder] := source.inputs | throw (IO.userError "accepted chained row input")
  let ⟨inputs⟩ ← observed (source.inputs = [binder]) "accepted chained row inputs"
  let ⟨scheme⟩ ← observed (binder.scheme = .mono .word) "accepted chained row word parameter"
  return ⟨binder, inputs, scheme⟩

/-- A call on an existing session. -/
def observeCall {artifact : SourceCoreExecution.Artifact} (session : SourceCoreExecution.Session artifact)
    (key : SourceCoreIndexedSession.Key) (word : Word) : IO (StartedCall session key [.word word] runOptions) := do
  match started : session.start key [.word word] runOptions.inputValidationFuel with
  | .error error => throw (IO.userError (reprStr error))
  | .ok checkpoint => pure ⟨checkpoint, started⟩

/-- A session that a call left: a retained state of a first call's plan on the session of the observed program. -/
def Certified (observed : Observed) (first : Row observed.fixture) {artifact : SourceCoreExecution.Artifact}
    (session : SourceCoreExecution.Session artifact) : Prop :=
  ∃ (whole : WholeInventory observed.fixture) (selected : SelectedInventory whole first) (word : Word)
    (started : Started observed.fixture first.original.key [.word word])
    (plan : AcceptedFirst selected word started observed.callableProfile), Nonempty (plan.Retained session [])

/-- The plan of a later call from a certified session. -/
theorem planned {observed : Observed} {first next : Row observed.fixture} {artifact : SourceCoreExecution.Artifact}
    {session : SourceCoreExecution.Session artifact} (certified : Certified observed first session)
    (input : WordInput next.original.function.typedBody) (word : Word)
    (call : StartedCall session next.original.key [.word word] runOptions) :
    ∃ (whole : WholeInventory observed.fixture) (selected : SelectedInventory whole first) (firstWord : Word)
      (started : Started observed.fixture first.original.key [.word firstWord])
      (plan : AcceptedFirst selected firstWord started observed.callableProfile) (retained : plan.Retained session [])
      (nextSelected : SelectedInventory whole next), Nonempty (AcceptedNext retained nextSelected word call) := by
  obtain ⟨whole, selected, firstWord, started, plan, ⟨retained⟩⟩ := certified
  obtain ⟨nextSelected⟩ := whole.select next
  exact ⟨whole, selected, firstWord, started, plan, retained, nextSelected,
    accepted_next retained nextSelected observed.calls word observed.wellFormed call input.inputs input.scheme⟩

/-- An observed success of a planned later call certifies the session it returned. -/
theorem certified {observed : Observed} {first next : Row observed.fixture} {artifact : SourceCoreExecution.Artifact}
    {session : SourceCoreExecution.Session artifact} {word : Word}
    {call : StartedCall session next.original.key [.word word] runOptions}
    (plan : ∃ (whole : WholeInventory observed.fixture) (selected : SelectedInventory whole first) (firstWord : Word)
      (started : Started observed.fixture first.original.key [.word firstWord])
      (plan : AcceptedFirst selected firstWord started observed.callableProfile) (retained : plan.Retained session [])
      (nextSelected : SelectedInventory whole next), Nonempty (AcceptedNext retained nextSelected word call))
    {executionFuel outputFuel : Nat} {returned : SourceCoreExecution.Completion artifact}
    (resumed : call.checkpoint.ResumeAt executionFuel outputFuel (.succeeded returned)) :
    Certified observed first returned.session := by
  obtain ⟨whole, selected, firstWord, started, first, _retained, _nextSelected, ⟨next⟩⟩ := plan
  exact ⟨whole, selected, firstWord, started, first, next.retained observed.calls observed.wellFormed resumed⟩

/-- The actual resumption returned the word `expected`. -/
def expect {artifact : SourceCoreExecution.Artifact} (outcome : SourceCoreExecution.Outcome artifact)
    (expected : Word) (row : String) : IO Unit :=
  match outcome with
  | .succeeded returned =>
    unless returned.value == .word expected do throw (IO.userError s!"accepted chained output of {row} changed")
  | _ => throw (IO.userError s!"accepted chained call of {row} did not succeed")

/-- `relay` at 7 on a fresh session, then `twice` at 2^256−1, `relay` at 0 and `narrow` at 256, each on the
session the call before returned; every call is planned before its resume. -/
def run : IO Unit := do
  let observed ← observe
  let relay ← observeRow observed.fixture "relay"
  let twice ← observeRow observed.fixture "twice"
  let narrow ← observeRow observed.fixture "narrow"
  let relayInput ← observeWordInput relay.original.function.typedBody
  let twiceInput ← observeWordInput twice.original.function.typedBody
  let narrowInput ← observeWordInput narrow.original.function.typedBody
  let firstWord := Word.ofNatModulo 7
  let firstStarted ← observeStarted observed.fixture relay.original.key [.word firstWord]
  have firstPlan : ∃ (whole : WholeInventory observed.fixture) (selected : SelectedInventory whole relay),
      Nonempty (AcceptedFirst selected firstWord firstStarted observed.callableProfile) := by
    obtain ⟨whole⟩ := observed.fixture.inventory observed.cache observed.wellFormed
    obtain ⟨selected⟩ := whole.select relay
    exact ⟨whole, selected, accepted_first selected observed.calls firstWord observed.wellFormed firstStarted
      observed.callableProfile relayInput.inputs relayInput.scheme⟩
  let firstObserved ← firstStarted.call.checkpoint.resumeWithReceipt runOptions.executionFuel
    runOptions.outputValidationFuel
  match firstResult : firstObserved.val with
  | .succeeded firstReturned =>
    have firstReceipt := firstResult ▸ firstObserved.property
    have firstCertified : Certified observed relay firstReturned.session := by
      obtain ⟨whole, selected, ⟨first⟩⟩ := firstPlan
      exact ⟨whole, selected, firstWord, firstStarted, first, first.retained observed.calls observed.wellFormed
        firstReceipt⟩
    expect firstObserved.val firstWord "relay"
    let secondCall ← observeCall firstReturned.session twice.original.key Word.maximum
    have secondPlan := planned firstCertified twiceInput Word.maximum secondCall
    let secondObserved ← secondCall.checkpoint.resumeWithReceipt runOptions.executionFuel
      runOptions.outputValidationFuel
    match secondResult : secondObserved.val with
    | .succeeded secondReturned =>
      have secondCertified := certified secondPlan (secondResult ▸ secondObserved.property)
      expect secondObserved.val Word.maximum "twice"
      let thirdCall ← observeCall secondReturned.session relay.original.key Word.zero
      have thirdPlan := planned secondCertified relayInput Word.zero thirdCall
      let thirdObserved ← thirdCall.checkpoint.resumeWithReceipt runOptions.executionFuel
        runOptions.outputValidationFuel
      match thirdResult : thirdObserved.val with
      | .succeeded thirdReturned =>
        have thirdCertified := certified thirdPlan (thirdResult ▸ thirdObserved.property)
        expect thirdObserved.val Word.zero "relay"
        let fourthCall ← observeCall thirdReturned.session narrow.original.key (Word.ofNatModulo 256)
        have _fourthPlan := planned thirdCertified narrowInput (Word.ofNatModulo 256) fourthCall
        let fourthObserved ← fourthCall.checkpoint.resumeWithReceipt runOptions.executionFuel
          runOptions.outputValidationFuel
        Tests.SourceCoreAcceptedOneCall.AcceptedFaultRuntime.failsWith fourthObserved.val
          SourceCorePanics.dirtyReason "narrow"
        IO.println "ACCEPTED_CHAINED_PUBLIC_PASS: relay(7), twice(2^256-1), relay(0) and narrow(256) on one session"
      | _ => throw (IO.userError "accepted chained third call did not succeed")
    | _ => throw (IO.userError "accepted chained second call did not succeed")
  | _ => throw (IO.userError "accepted chained first call did not succeed")

end Tests.SourceCoreAcceptedChained.AcceptedChainedRuntime
end
