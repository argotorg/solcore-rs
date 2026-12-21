import Solcore.SourceSemantics.CoreLowering.Internal.CellAware.InvocationForLoops
import Solcore.SourceSemantics.CoreLowering.Internal.CellAware.InvocationElementPreserveFlows

/-!
# Cell-aware invocations: writes to an element in a `for` header

The header items that write to one element of a local memory array, an assignment `a[i] = v` or `a[i] op= v`
and an in-place `~` `a[i] ~=;` in a `for` loop's initial or post header, as companions of the statement-level
element flows and of the header's projected items. Each preserve flow inverts the Source's sized header trace at
one element (`ElementAssignmentSourceInversion.item_child_and_tail`,
`ElementBitNotSourceInversion.item_child_and_tail`) and runs each case on the committed heads, the plain one for
`=` and the compound one otherwise; each reflect flow builds the Source's element rules from the actual Core run
of the code. The write is followed by the remaining items' bounds, and at the initial header by the loop's. Main
declarations: `preserves` and `reflects` in `CellAwareInvocationForPostElementAssignment`,
`CellAwareInvocationForPostElementBitNot`, `CellAwareInvocationForInitialElementAssignment` and
`CellAwareInvocationForInitialElementBitNot`.
-/

section
/-! A post header's assignment to one element of a local array: the element target's faults, the right side's
fault, the compound write's fault, or the write, then the remaining items under the write's binders. -/
set_option autoImplicit false
set_option Elab.async false
namespace Solcore.SourceSemantics.CoreLowering.CellAwareInvocationForPostElementAssignment
open Core Frontend SourceInference GeneralHeap ReadOnly CompatiblePayload CompatibleEquality CoreProof
open CallableIndexedOwnedFunctionState CallableIndexedOwnedSourceAdmission
open CallableIndexedOwnedAdmittedStagedFlowOutcomes (Represents Post)
open CallableIndexedOwnedAdmittedStagedImperativeFlow (fault_post)
universe u

variable {compiled : SourceCoreUnifiedCompilation.Compiled} {program : Program}
  {headers : List (CallableIndexedOwnedFunctionValues.Header compiled program)}
  {keys : List (CallableIndexedOwnedFunctionValues.Key compiled program)}
  {protocol : ProtectedStateTransition.Protocol.{u, 0} (Records keys)}
  (bridge : CallableIndexedOwnedNamedCallerProtocol.Carrier (headers := headers) (fun _ => True) protocol)
  (functions : FunctionModel compiled.compatible.checked.catalog
    (CallableIndexedAmbient.ambientDefinitions compiled.indexed))
  {registry : SourceCoreRawMetadata.Registry} {bodyRelation : ActualBodyInvocation.BodyRelation}
  {attachment : optParam
    (Dynamic.GeneralizedClosure → SourceCoreLocalPolymorphism.Binding → TypeSystem.Substitution → Prop)
    (fun _ _ _ => True)}
  {bodyIndex : ActualBodyInvocation.Index compiled bodyRelation}
  {context : SourceSemantics.Context} {stages : Staging.Recursive.Registry} {invocation : Staging.Recursive.Scope}
  {certificate : GenericExpressionMeaning.Certificate} {faults : RecursiveStageMeaning.FaultRep}
  {administrative : Core.Context} {scope : SourceCoreLocalCell.Scope}
  {expected : TypeSystem.Ty} {type : Ty}
  {assignment : AssignmentResolution} {operator : Syntax.ValueAssignOp} {rhs : ExpressionId}
  {rest : List ForItemForm} {body : Expr}
variable
  (producer : ProtectedStateTransition.CellAllocation.Producer
    (catalog := CompatibleEquality.storageCatalog compiled.compatible.checked.catalog) protocol compiled.indexed.layouts
    compiled.indexed.ancestry.layout.frame
    (GeneralizedLocalDescriptorHeap.cellModel
      (CompatibleAmbientHeap.payloadModel compiled.compatible.checked registry functions)
      (GeneralizedLocalAcceptedInstances.modelWith compiled.indexed attachment)))
  (sourceEq : invocation.source = bodyIndex.source)
  (unique : NodeOccurrencesUnique invocation.source)
  (head : CellAwareElementWriteHeads.Head (.initial compiled.compatible.checked) invocation.source context certificate
    scope assignment operator rhs)
  {identities : Dynamic.Value → Word → Prop}
  (observations : FunctionObservations compiled.compatible.checked.catalog functions identities)
  (selectedBodies : Staging.Recursive.SelectedPreservation.SelectedBodies program stages)
  (uninitializedReason : ∀ location, faults (.semantic (.uninitializedLocation location)) head.invalidProjection)

include sourceEq unique observations uninitializedReason in
/-- A post header's assignment to one element of a local array, `a[i] = v` or `a[i] op= v`, preserved: from the
Source's sized header trace, the element target's fault (a root not yet initialized, the index's fault at a root
that holds its array, or `0x32` from the array's length on), the right side's fault, the compound write's fault,
or the write, by the plain head for `=` and the compound head otherwise; the remaining items' preserved run
continues from the write's binders. The root's own faults are excluded by its writable binder, the index's type
fault by the Core type `.word` of the index's code (`head.keyType`), and a plain write has no write fault.
`uninitializedReason` is the site's token at a root not yet initialized. -/
theorem preserves [RecursiveStageMeaning.FaultTokens faults] (budget : Nat)
    (children : CellAwareInvocationExpressionBounds.PreservesBelow (attachment := attachment) bridge context
      (CompatibleAmbientHeap.payloadModel compiled.compatible.checked registry functions) bodyIndex stages invocation
      certificate faults budget)
    (tail : CellAwareInvocationForPostBounds.PreservesAtMost (attachment := attachment) bridge context
      (CompatibleAmbientHeap.payloadModel compiled.compatible.checked registry functions) bodyIndex producer stages
      invocation faults administrative scope rest expected type body budget) :
    ∀ size, size ≤ budget → CellAwareInvocationForPostBounds.PreservesAt (attachment := attachment) bridge context
      (CompatibleAmbientHeap.payloadModel compiled.compatible.checked registry functions) bodyIndex producer stages
      invocation faults administrative scope (.assignValue assignment operator rhs :: rest) expected type
      (head.emit body (LocalLoop.controlType type)) size := by
  intro size within mapping world actualContext environment canonical actual before store embedding
    environments heaps locals agrees actualTyped runtime covers sameLedger sourceTyped
    initial admitted authority physical owner sameLocation ready finalContext outcome after trace
  obtain ⟨control, final, original⟩ := sourceTyped
  have facts := CallableIndexedOwnedPreparedStagedForItemsTyping.assignment ⟨final, original⟩
  have assignmentTyped := sourceEq.symm ▸ facts.1
  have suffix : ∃ control final, ForItemsHaveType bodyIndex.source control context rest final :=
    ⟨control, facts.2⟩
  have element : Staging.Recursive.ElementPlace assignment.target.projections := ⟨[], head.key, head.single⟩
  -- The Source types: the right side's at its node's, and the index's at its node's.
  have rhsTyped := CallableIndexedOwnedAssignmentAdmission.rhs_typed unique head.found assignmentTyped
  obtain ⟨_, targetTyped⟩ := CallableIndexedOwnedPlaceAdmission.assignment_target_typed assignmentTyped
  obtain ⟨_, _, indexTyped⟩ := Staging.Recursive.SelectedPreservation.element_place_typed (leading := [])
    (index := head.key) targetTyped head.single
  have keyTyped : ExpressionHasType invocation.source context head.key head.keyNode.type :=
    CellAwareArraySourceInversion.typed_type unique head.keyFound indexTyped ▸ indexTyped
  cases ElementAssignmentSourceInversion.item_child_and_tail element trace with
  | rootFault failed => exact False.elim (failed.excluded head.writable locals)
  | keysFault _ keyTrace =>
    exact (ElementAssignmentSourceInversion.single_keys_absurd head.single keyTrace).elim
  | targetFault failed =>
    cases ElementAssignmentSourceInversion.single_fault head.single failed with
    | root rootFailed => exact False.elim (rootFailed.excluded head.writable locals)
    | uninitialized lookup read initialValue =>
      obtain ⟨token, finalStore, finalMap, finalWorld, evaluated, matched, finalHeaps, maps, worlds, frame,
          metadata, effect, reached, related, stable⟩ :=
        CellAwareElementWriteHeads.preserves_uninitialized bridge functions head environments heaps agrees initial
          admitted lookup read initialValue uninitializedReason body (LocalLoop.controlType type)
      exact ⟨_, finalStore, finalMap, finalWorld, evaluated, .fault matched, finalHeaps, maps, worlds, frame,
        metadata, effect, reached, related,
        fault_post bridge (context := context) (expected := expected) (failure := .semantic _) reached stable⟩
    | @index _ _ _ rootValue _ _ lookup read initialValue indexed =>
      simp only [Staging.Recursive.Size.stepSize, List.sum_cons, List.sum_nil, Nat.add_zero] at within
      obtain ⟨arrayElement, arrayLocation, rfl⟩ := CellAwareElementWriteRoots.holds_reference environments
        heaps agrees head.slotEq lookup read (CellAwareElementWriteHeads.root_cell_type head locals lookup read)
        initialValue
      obtain ⟨token, finalStore, finalMap, finalWorld, evaluated, matched, finalHeaps, maps, worlds, frame,
          metadata, effect, reached, related, stable⟩ :=
        CellAwareElementWriteHeads.preserves_index_fault bridge functions head environments heaps locals agrees
          actualTyped initial admitted authority physical owner sameLocation budget children lookup read
          initialValue keyTyped indexed (by omega) body (LocalLoop.controlType type)
      exact ⟨_, finalStore, finalMap, finalWorld, evaluated, .fault matched, finalHeaps, maps, worlds, frame,
        metadata, effect, reached, related, fault_post bridge reached stable⟩
    | indexType _ _ _ indexed notWord _ =>
      -- The index's Core code is of `.word`, so its represented value is a word.
      simp only [Staging.Recursive.Size.stepSize, List.sum_cons, List.sum_nil, Nat.add_zero] at within
      obtain ⟨_, _, _, _, _, represented, _⟩ :=
        children _ (by omega) head.keyChild head.keyFound keyTyped environments heaps locals agrees actualTyped
          initial admitted authority physical owner sameLocation indexed
      cases represented with
      | value indexPayload =>
        rw [head.keyType] at indexPayload
        obtain ⟨_, rfl, _⟩ := CompatibleExpressionPrimitives.word_fields indexPayload
        exact (notWord trivial).elim
    | outOfBounds lookup read initialValue indexed arrayRead stored beyond =>
      simp only [Staging.Recursive.Size.stepSize, List.sum_cons, List.sum_nil, Nat.add_zero] at within
      obtain ⟨token, finalStore, finalMap, finalWorld, evaluated, matched, finalHeaps, maps, worlds, frame,
          metadata, effect, reached, related, stable⟩ :=
        CellAwareElementWriteHeads.preserves_outOfBounds bridge functions head environments heaps locals agrees
          actualTyped initial admitted authority physical owner sameLocation budget children lookup read
          initialValue keyTyped indexed (by omega) arrayRead stored beyond body (LocalLoop.controlType type)
      exact ⟨_, finalStore, finalMap, finalWorld, evaluated, .fault matched, finalHeaps, maps, worlds, frame,
        metadata, effect, reached, related,
        fault_post bridge (context := context) (expected := expected) (failure := .semantic _) reached stable⟩
  | rhsFault resolved childTrace =>
    cases ElementAssignmentSourceInversion.single_resolved head.single resolved with
    | intro lookup read initialValue indexed arrayRead arrayValue selection =>
    simp only [Staging.Recursive.Size.stepSize, List.sum_cons, List.sum_nil, Nat.add_zero] at within
    by_cases plain : operator = .equal
    · obtain ⟨token, finalStore, finalMap, finalWorld, evaluated, matched, finalHeaps, maps, worlds, frame,
          metadata, effect, reached, related, stable⟩ :=
        CellAwareElementWriteHeads.preserves_plain_rhs_fault bridge functions head environments heaps locals agrees
          actualTyped initial admitted authority physical owner sameLocation budget children plain lookup read
          initialValue keyTyped indexed (by omega) arrayRead arrayValue selection rhsTyped childTrace
          (by omega) body (LocalLoop.controlType type)
      exact ⟨_, finalStore, finalMap, finalWorld, evaluated, .fault matched, finalHeaps, maps, worlds, frame,
        metadata, effect, reached, related, fault_post bridge reached stable⟩
    · obtain ⟨token, finalStore, finalMap, finalWorld, evaluated, matched, finalHeaps, maps, worlds, frame,
          metadata, effect, reached, related, stable⟩ :=
        CellAwareElementWriteHeads.preserves_compound_rhs_fault bridge functions head environments heaps locals
          agrees actualTyped initial admitted authority physical owner sameLocation budget children plain lookup
          read initialValue keyTyped indexed (by omega) arrayRead arrayValue selection rhsTyped childTrace (by omega)
          body (LocalLoop.controlType type)
      exact ⟨_, finalStore, finalMap, finalWorld, evaluated, .fault matched, finalHeaps, maps, worlds, frame,
        metadata, effect, reached, related, fault_post bridge reached stable⟩
  | writeFault resolved childTrace failed =>
    simp only [Staging.Recursive.Size.stepSize, List.sum_cons, List.sum_nil, Nat.add_zero] at within
    by_cases plain : operator = .equal
    · subst plain
      cases ElementAssignmentSourceInversion.single_resolved head.single resolved with
      | intro _ _ _ _ _ _ _ => exact (ElementAssignmentSourceInversion.plain_writeFault_absurd failed rfl).elim
    · obtain ⟨token, finalStore, finalMap, finalWorld, evaluated, matched, finalHeaps, maps, worlds, frame,
          metadata, effect, reached, related, stable⟩ :=
        CellAwareElementWriteHeads.preserves_compound_write_fault bridge functions observations head environments
          heaps locals agrees actualTyped initial admitted authority physical owner sameLocation unique
          assignmentTyped budget plain children resolved (by omega) childTrace (by omega) failed body
          (LocalLoop.controlType type)
      exact ⟨_, finalStore, finalMap, finalWorld, evaluated, .fault matched, finalHeaps, maps, worlds, frame,
        metadata, effect, reached, related,
        fault_post bridge (context := context) (expected := expected) (failure := .semantic _) reached stable⟩
  | success resolved childTrace write remainingTrace =>
    simp only [Staging.Recursive.Size.stepSize, List.sum_cons, List.sum_nil, Nat.add_zero] at within
    by_cases plain : operator = .equal
    · obtain ⟨middleStore, middleMap, middleWorld, slots, middleHeaps, maps, worlds, frame, metadata, effect, count,
          typed, ⟨reached, related, nextAdmitted⟩, continuation⟩ :=
        CellAwareElementWriteHeads.preserves_plain bridge functions head environments heaps locals agrees actualTyped
          initial admitted authority physical owner sameLocation unique assignmentTyped budget plain children
          resolved (by omega) childTrace (by omega) write
      obtain ⟨value, finalStore, finalMap, finalWorld, evaluated, represented, finalHeaps, finalMaps, finalWorlds,
          finalFrame, finalMetadata, finalEffect, last, lastRelated, post⟩ :=
        tail _ (by omega) (environments.extend maps worlds) middleHeaps (locals.mono metadata)
          (DataPlaceChildExpressions.prefix_agrees agrees slots) typed runtime covers sameLedger suffix reached
          nextAdmitted (authority.transport effect) (physical.transport effect frame) owner sameLocation ready
          remainingTrace
      have native := continuation body (LocalLoop.controlType type) (by
        simpa only [DataPlaceChildExpressions.rename_prefix, count, SourceCoreCompatibleDataPlaces.shift,
          SourceCoreDataPlaces.shift] using evaluated)
      exact ⟨value, finalStore, finalMap, finalWorld, native, represented, finalHeaps, maps.trans finalMaps,
        worlds.trans finalWorlds, frame.trans finalFrame, metadata.trans finalMetadata, effect.trans finalEffect,
        last, protocol.trans related lastRelated, post⟩
    · obtain ⟨middleStore, middleMap, middleWorld, slots, middleHeaps, maps, worlds, frame, metadata, effect, count,
          typed, ⟨reached, related, nextAdmitted⟩, continuation⟩ :=
        CellAwareElementWriteHeads.preserves_compound bridge functions observations head environments heaps locals
          agrees actualTyped initial admitted authority physical owner sameLocation unique assignmentTyped budget
          plain children resolved (by omega) childTrace (by omega) write
      obtain ⟨value, finalStore, finalMap, finalWorld, evaluated, represented, finalHeaps, finalMaps, finalWorlds,
          finalFrame, finalMetadata, finalEffect, last, lastRelated, post⟩ :=
        tail _ (by omega) (environments.extend maps worlds) middleHeaps (locals.mono metadata)
          (DataPlaceChildExpressions.prefix_agrees agrees slots) typed runtime covers sameLedger suffix reached
          nextAdmitted (authority.transport effect) (physical.transport effect frame) owner sameLocation ready
          remainingTrace
      have native := continuation body (LocalLoop.controlType type) (by
        simpa only [DataPlaceChildExpressions.rename_prefix, count, SourceCoreCompatibleDataPlaces.shift,
          SourceCoreDataPlaces.shift] using evaluated)
      exact ⟨value, finalStore, finalMap, finalWorld, native, represented, finalHeaps, maps.trans finalMaps,
        worlds.trans finalWorlds, frame.trans finalFrame, metadata.trans finalMetadata, effect.trans finalEffect,
        last, protocol.trans related lastRelated, post⟩

include sourceEq unique observations selectedBodies uninitializedReason in
/-- A post header's assignment to one element of a local array, `a[i] = v` or `a[i] op= v`, reflected: the plain
head for `=` and the compound head otherwise give, from the actual Core run of the code, the Source's element
target, right side and write, or the fault at the target, at the right side or at the compound write; the
remaining items' reflected trace continues from the write's binders. `selectedBodies` keeps the array's length
across the right side, and `uninitializedReason` is the site's token at a root not yet initialized. -/
theorem reflects [RecursiveStageMeaning.FaultTokens faults] (budget : Nat)
    (children : CellAwareInvocationExpressionBounds.ReflectsBelow (attachment := attachment) bridge context
      (CompatibleAmbientHeap.payloadModel compiled.compatible.checked registry functions) bodyIndex stages invocation
      certificate faults budget)
    (tail : CellAwareInvocationForPostBounds.ReflectsAtMost (attachment := attachment) bridge context
      (CompatibleAmbientHeap.payloadModel compiled.compatible.checked registry functions) bodyIndex producer stages
      invocation faults administrative scope rest expected type body budget) :
    ∀ size, size ≤ budget → CellAwareInvocationForPostBounds.ReflectsAt (attachment := attachment) bridge context
      (CompatibleAmbientHeap.payloadModel compiled.compatible.checked registry functions) bodyIndex producer stages
      invocation faults administrative scope (.assignValue assignment operator rhs :: rest) expected type
      (head.emit body (LocalLoop.controlType type)) size := by
  intro size within mapping world actualContext environment canonical actual before store embedding value finalStore
    environments heaps locals agrees actualTyped runtime covers sameLedger sourceTyped
    initial admitted authority physical owner sameLocation ready completed
  obtain ⟨control, final, original⟩ := sourceTyped
  have facts := CallableIndexedOwnedPreparedStagedForItemsTyping.assignment ⟨final, original⟩
  have assignmentTyped := sourceEq.symm ▸ facts.1
  have suffix : ∃ control final, ForItemsHaveType bodyIndex.source control context rest final :=
    ⟨control, facts.2⟩
  have sourceRuntime : Dynamic.SourceRuntimeValid program context invocation.source := sourceEq ▸ runtime
  have element : Staging.Recursive.ElementPlace assignment.target.projections := ⟨[], head.key, head.single⟩
  by_cases plain : operator = .equal
  · have result := CellAwareElementWriteHeads.reflects_plain_bounded bridge functions head environments heaps
      locals agrees actualTyped initial admitted authority physical owner sameLocation unique assignmentTyped budget
      plain children selectedBodies sourceRuntime covers uninitializedReason completed within
    cases result with
    | uninitialized failed same matched finalHeaps maps worlds frame metadata effect reached related stable =>
      cases same
      refine ⟨_, context, _, _, _, _, .elementAssignmentTargetFault element failed, .fault matched,
        finalHeaps, maps, worlds, frame, metadata, effect, reached, related, ?_⟩
      exact fault_post bridge (context := context) (expected := expected) (failure := .semantic _) reached stable
    | indexFault failed same matched finalHeaps maps worlds frame metadata effect reached related stable =>
      cases same
      refine ⟨_, context, _, _, _, _, .elementAssignmentTargetFault element failed, .fault matched,
        finalHeaps, maps, worlds, frame, metadata, effect, reached, related, ?_⟩
      exact fault_post bridge reached stable
    | outOfBounds failed same matched finalHeaps maps worlds frame metadata effect reached related stable =>
      cases same
      refine ⟨_, context, _, _, _, _, .elementAssignmentTargetFault element failed, .fault matched,
        finalHeaps, maps, worlds, frame, metadata, effect, reached, related, ?_⟩
      exact fault_post bridge (context := context) (expected := expected) (failure := .semantic _) reached stable
    | rhsFault resolved childTrace same matched finalHeaps maps worlds frame metadata effect reached related stable =>
      cases same
      refine ⟨_, context, _, _, _, _, .elementAssignmentRhsFault element resolved childTrace, .fault matched,
        finalHeaps, maps, worlds, frame, metadata, effect, reached, related, ?_⟩
      exact fault_post bridge reached stable
    | success resolved childTrace write middleHeaps maps worlds frame metadata effect count typed reached related
        nextAdmitted strict remaining =>
      obtain ⟨sourceSize, finalContext, outcome, after, finalMap, finalWorld, trace, represented,
          finalHeaps, finalMaps, finalWorlds, finalFrame, finalMetadata, finalEffect, last, lastRelated, post⟩ :=
        tail _ (Nat.le_trans (Nat.le_of_lt strict) within)
          (environments.extend maps worlds) middleHeaps (locals.mono metadata)
          (DataPlaceChildExpressions.prefix_agrees agrees _) typed runtime covers sameLedger suffix
          reached nextAdmitted (authority.transport effect) (physical.transport effect frame) owner sameLocation ready
          (by simpa only [DataPlaceChildExpressions.rename_prefix, count, SourceCoreCompatibleDataPlaces.shift,
            SourceCoreDataPlaces.shift] using remaining)
      exact ⟨Staging.Recursive.Size.stepSize [_, _, sourceSize], finalContext, outcome, after, finalMap, finalWorld,
        .elementAssignment element resolved childTrace write trace, represented,
        finalHeaps, maps.trans finalMaps, worlds.trans finalWorlds, frame.trans finalFrame,
        metadata.trans finalMetadata, effect.trans finalEffect, last, protocol.trans related lastRelated, post⟩
  · have result := CellAwareElementWriteHeads.reflects_compound_bounded bridge functions observations head
      environments heaps locals agrees actualTyped initial admitted authority physical owner sameLocation unique
      assignmentTyped budget plain children selectedBodies sourceRuntime covers uninitializedReason completed within
    cases result with
    | uninitialized failed same matched finalHeaps maps worlds frame metadata effect reached related stable =>
      cases same
      refine ⟨_, context, _, _, _, _, .elementAssignmentTargetFault element failed, .fault matched,
        finalHeaps, maps, worlds, frame, metadata, effect, reached, related, ?_⟩
      exact fault_post bridge (context := context) (expected := expected) (failure := .semantic _) reached stable
    | indexFault failed same matched finalHeaps maps worlds frame metadata effect reached related stable =>
      cases same
      refine ⟨_, context, _, _, _, _, .elementAssignmentTargetFault element failed, .fault matched,
        finalHeaps, maps, worlds, frame, metadata, effect, reached, related, ?_⟩
      exact fault_post bridge reached stable
    | outOfBounds failed same matched finalHeaps maps worlds frame metadata effect reached related stable =>
      cases same
      refine ⟨_, context, _, _, _, _, .elementAssignmentTargetFault element failed, .fault matched,
        finalHeaps, maps, worlds, frame, metadata, effect, reached, related, ?_⟩
      exact fault_post bridge (context := context) (expected := expected) (failure := .semantic _) reached stable
    | rhsFault resolved childTrace same matched finalHeaps maps worlds frame metadata effect reached related stable =>
      cases same
      refine ⟨_, context, _, _, _, _, .elementAssignmentRhsFault element resolved childTrace, .fault matched,
        finalHeaps, maps, worlds, frame, metadata, effect, reached, related, ?_⟩
      exact fault_post bridge reached stable
    | writeFault resolved childTrace failed same matched finalHeaps maps worlds frame metadata effect reached related
        stable =>
      cases same
      refine ⟨_, context, _, _, _, _, .elementAssignmentWriteFault element resolved childTrace failed, .fault matched,
        finalHeaps, maps, worlds, frame, metadata, effect, reached, related, ?_⟩
      exact fault_post bridge (context := context) (expected := expected) (failure := .semantic _) reached stable
    | success resolved childTrace write middleHeaps maps worlds frame metadata effect count typed reached related
        nextAdmitted strict remaining =>
      obtain ⟨sourceSize, finalContext, outcome, after, finalMap, finalWorld, trace, represented,
          finalHeaps, finalMaps, finalWorlds, finalFrame, finalMetadata, finalEffect, last, lastRelated, post⟩ :=
        tail _ (Nat.le_trans (Nat.le_of_lt strict) within)
          (environments.extend maps worlds) middleHeaps (locals.mono metadata)
          (DataPlaceChildExpressions.prefix_agrees agrees _) typed runtime covers sameLedger suffix
          reached nextAdmitted (authority.transport effect) (physical.transport effect frame) owner sameLocation ready
          (by simpa only [DataPlaceChildExpressions.rename_prefix, count, SourceCoreCompatibleDataPlaces.shift,
            SourceCoreDataPlaces.shift] using remaining)
      exact ⟨Staging.Recursive.Size.stepSize [_, _, sourceSize], finalContext, outcome, after, finalMap, finalWorld,
        .elementAssignment element resolved childTrace write trace, represented,
        finalHeaps, maps.trans finalMaps, worlds.trans finalWorlds, frame.trans finalFrame,
        metadata.trans finalMetadata, effect.trans finalEffect, last, protocol.trans related lastRelated, post⟩

end Solcore.SourceSemantics.CoreLowering.CellAwareInvocationForPostElementAssignment
end

section
/-! A post header's in-place `~` at one element of a local array: the element target's faults, or the write,
then the remaining items under the write's binders. -/
set_option autoImplicit false
set_option Elab.async false
namespace Solcore.SourceSemantics.CoreLowering.CellAwareInvocationForPostElementBitNot
open Core Frontend SourceInference GeneralHeap ReadOnly CompatiblePayload CompatibleEquality CoreProof
open CallableIndexedOwnedFunctionState CallableIndexedOwnedSourceAdmission
open CallableIndexedOwnedAdmittedStagedFlowOutcomes (Represents Post)
open CallableIndexedOwnedAdmittedStagedImperativeFlow (fault_post)
universe u

variable {compiled : SourceCoreUnifiedCompilation.Compiled} {program : Program}
  {headers : List (CallableIndexedOwnedFunctionValues.Header compiled program)}
  {keys : List (CallableIndexedOwnedFunctionValues.Key compiled program)}
  {protocol : ProtectedStateTransition.Protocol.{u, 0} (Records keys)}
  (bridge : CallableIndexedOwnedNamedCallerProtocol.Carrier (headers := headers) (fun _ => True) protocol)
  (functions : FunctionModel compiled.compatible.checked.catalog
    (CallableIndexedAmbient.ambientDefinitions compiled.indexed))
  {registry : SourceCoreRawMetadata.Registry} {bodyRelation : ActualBodyInvocation.BodyRelation}
  {attachment : optParam
    (Dynamic.GeneralizedClosure → SourceCoreLocalPolymorphism.Binding → TypeSystem.Substitution → Prop)
    (fun _ _ _ => True)}
  {bodyIndex : ActualBodyInvocation.Index compiled bodyRelation}
  {context : SourceSemantics.Context} {stages : Staging.Recursive.Registry} {invocation : Staging.Recursive.Scope}
  {certificate : GenericExpressionMeaning.Certificate} {faults : RecursiveStageMeaning.FaultRep}
  {administrative : Core.Context} {scope : SourceCoreLocalCell.Scope}
  {expected : TypeSystem.Ty} {type : Ty} {assignment : AssignmentResolution}
  {rest : List ForItemForm} {body : Expr}
variable
  (producer : ProtectedStateTransition.CellAllocation.Producer
    (catalog := CompatibleEquality.storageCatalog compiled.compatible.checked.catalog) protocol compiled.indexed.layouts
    compiled.indexed.ancestry.layout.frame
    (GeneralizedLocalDescriptorHeap.cellModel
      (CompatibleAmbientHeap.payloadModel compiled.compatible.checked registry functions)
      (GeneralizedLocalAcceptedInstances.modelWith compiled.indexed attachment)))
  (sourceEq : invocation.source = bodyIndex.source)
  (unique : NodeOccurrencesUnique invocation.source)
  (head : CellAwareElementWriteHeads.BitNotHead (.initial compiled.compatible.checked) invocation.source context
    certificate scope assignment)
  (uninitializedReason : ∀ location, faults (.semantic (.uninitializedLocation location)) head.invalidProjection)

include sourceEq unique uninitializedReason in
/-- A post header's in-place `~` at one element of a local array, `a[i] ~=;`, preserved: from the Source's sized
header trace, the element target's fault (a root not yet initialized, the index's fault at a root that holds its
array, or `0x32` from the array's length on), or the write; the remaining items' preserved run continues from the
write's eight binders. The root's own faults are excluded by its writable binder, the index's type fault by the
Core type `.word` of the index's code (`head.keyType`), and the operand's fault by
`preserves_bitNot_operand_fault`. `uninitializedReason` is the site's token at a root not yet initialized. -/
theorem preserves [RecursiveStageMeaning.FaultTokens faults] (budget : Nat)
    (children : CellAwareInvocationExpressionBounds.PreservesBelow (attachment := attachment) bridge context
      (CompatibleAmbientHeap.payloadModel compiled.compatible.checked registry functions) bodyIndex stages invocation
      certificate faults budget)
    (tail : CellAwareInvocationForPostBounds.PreservesAtMost (attachment := attachment) bridge context
      (CompatibleAmbientHeap.payloadModel compiled.compatible.checked registry functions) bodyIndex producer stages
      invocation faults administrative scope rest expected type body budget) :
    ∀ size, size ≤ budget → CellAwareInvocationForPostBounds.PreservesAt (attachment := attachment) bridge context
      (CompatibleAmbientHeap.payloadModel compiled.compatible.checked registry functions) bodyIndex producer stages
      invocation faults administrative scope (.assignBitNot assignment :: rest) expected type
      (head.emit body (LocalLoop.controlType type)) size := by
  intro size within mapping world actualContext environment canonical actual before store embedding
    environments heaps locals agrees actualTyped runtime covers sameLedger sourceTyped
    initial admitted authority physical owner sameLocation ready finalContext outcome after trace
  obtain ⟨control, final, original⟩ := sourceTyped
  have facts := CallableIndexedOwnedPreparedStagedForItemsTyping.bitNot ⟨final, original⟩
  have assignmentTyped := sourceEq.symm ▸ facts.1
  have suffix : ∃ control final, ForItemsHaveType bodyIndex.source control context rest final :=
    ⟨control, facts.2⟩
  have element : Staging.Recursive.ElementPlace assignment.target.projections := ⟨[], head.key, head.single⟩
  -- The index's Source type, at its node's.
  have keyTyped : ExpressionHasType invocation.source context head.key head.keyNode.type := by
    cases assignmentTyped with
    | intro targetTyped _ _ =>
      obtain ⟨_, _, indexTyped⟩ := Staging.Recursive.SelectedPreservation.element_place_typed (leading := [])
        (index := head.key) targetTyped head.single
      exact CellAwareArraySourceInversion.typed_type unique head.keyFound indexTyped ▸ indexTyped
  cases ElementBitNotSourceInversion.item_child_and_tail element trace with
  | rootFault failed => exact False.elim (failed.excluded head.writable locals)
  | keysFault _ keyTrace =>
    exact (ElementAssignmentSourceInversion.single_keys_absurd head.single keyTrace).elim
  | targetFault failed =>
    cases ElementAssignmentSourceInversion.single_fault head.single failed with
    | root rootFailed => exact False.elim (rootFailed.excluded head.writable locals)
    | uninitialized lookup read initialValue =>
      obtain ⟨token, finalStore, finalMap, finalWorld, evaluated, matched, finalHeaps, maps, worlds, frame,
          metadata, effect, reached, related, stable⟩ :=
        CellAwareElementWriteHeads.preserves_bitNot_uninitialized bridge functions head environments heaps agrees
          initial admitted lookup read initialValue uninitializedReason body (LocalLoop.controlType type)
      exact ⟨_, finalStore, finalMap, finalWorld, evaluated, .fault matched, finalHeaps, maps, worlds, frame,
        metadata, effect, reached, related,
        fault_post bridge (context := context) (expected := expected) (failure := .semantic _) reached stable⟩
    | @index _ _ _ rootValue _ _ lookup read initialValue indexed =>
      simp only [Staging.Recursive.Size.stepSize, List.sum_cons, List.sum_nil, Nat.add_zero] at within
      obtain ⟨arrayElement, arrayLocation, rfl⟩ := CellAwareElementWriteRoots.holds_reference environments
        heaps agrees head.slotEq lookup read
        (CellAwareElementWriteHeads.bitNot_root_cell_type head locals lookup read) initialValue
      obtain ⟨token, finalStore, finalMap, finalWorld, evaluated, matched, finalHeaps, maps, worlds, frame,
          metadata, effect, reached, related, stable⟩ :=
        CellAwareElementWriteHeads.preserves_bitNot_index_fault bridge functions head environments heaps locals
          agrees actualTyped initial admitted authority physical owner sameLocation budget children lookup read
          initialValue keyTyped indexed (by omega) body (LocalLoop.controlType type)
      exact ⟨_, finalStore, finalMap, finalWorld, evaluated, .fault matched, finalHeaps, maps, worlds, frame,
        metadata, effect, reached, related, fault_post bridge reached stable⟩
    | indexType _ _ _ indexed notWord _ =>
      -- The index's Core code is of `.word`, so its represented value is a word.
      simp only [Staging.Recursive.Size.stepSize, List.sum_cons, List.sum_nil, Nat.add_zero] at within
      obtain ⟨_, _, _, _, _, represented, _⟩ :=
        children _ (by omega) head.keyChild head.keyFound keyTyped environments heaps locals agrees actualTyped
          initial admitted authority physical owner sameLocation indexed
      cases represented with
      | value indexPayload =>
        rw [head.keyType] at indexPayload
        obtain ⟨_, rfl, _⟩ := CompatibleExpressionPrimitives.word_fields indexPayload
        exact (notWord trivial).elim
    | outOfBounds lookup read initialValue indexed arrayRead stored beyond =>
      simp only [Staging.Recursive.Size.stepSize, List.sum_cons, List.sum_nil, Nat.add_zero] at within
      obtain ⟨token, finalStore, finalMap, finalWorld, evaluated, matched, finalHeaps, maps, worlds, frame,
          metadata, effect, reached, related, stable⟩ :=
        CellAwareElementWriteHeads.preserves_bitNot_outOfBounds bridge functions head environments heaps locals
          agrees actualTyped initial admitted authority physical owner sameLocation budget children lookup read
          initialValue keyTyped indexed (by omega) arrayRead stored beyond body (LocalLoop.controlType type)
      exact ⟨_, finalStore, finalMap, finalWorld, evaluated, .fault matched, finalHeaps, maps, worlds, frame,
        metadata, effect, reached, related,
        fault_post bridge (context := context) (expected := expected) (failure := .semantic _) reached stable⟩
  | operandFault resolved selected invalid =>
    simp only [Staging.Recursive.Size.stepSize, List.sum_cons, List.sum_nil, Nat.add_zero] at within
    exact (CellAwareElementWriteHeads.preserves_bitNot_operand_fault bridge functions head environments heaps locals
      agrees actualTyped initial admitted authority physical owner sameLocation unique assignmentTyped budget children
      resolved (by omega) selected invalid).elim
  | success resolved write remainingTrace =>
    simp only [Staging.Recursive.Size.stepSize, List.sum_cons, List.sum_nil, Nat.add_zero] at within
    obtain ⟨middleStore, middleMap, middleWorld, slots, middleHeaps, maps, worlds, frame, metadata, effect, count,
        typed, ⟨reached, related, nextAdmitted⟩, continuation⟩ :=
      CellAwareElementWriteHeads.preserves_bitNot bridge functions head environments heaps locals agrees actualTyped
        initial admitted authority physical owner sameLocation unique assignmentTyped budget children resolved
        (by omega) write
    obtain ⟨value, finalStore, finalMap, finalWorld, evaluated, represented, finalHeaps, finalMaps, finalWorlds,
        finalFrame, finalMetadata, finalEffect, last, lastRelated, post⟩ :=
      tail _ (by omega) (environments.extend maps worlds) middleHeaps (locals.mono metadata)
        (DataPlaceChildExpressions.prefix_agrees agrees slots) typed runtime covers sameLedger suffix reached
        nextAdmitted (authority.transport effect) (physical.transport effect frame) owner sameLocation ready
        remainingTrace
    have native := continuation body (LocalLoop.controlType type) (by
      simpa only [DataPlaceChildExpressions.rename_prefix, count, SourceCoreCompatibleDataPlaces.shift,
        SourceCoreDataPlaces.shift] using evaluated)
    exact ⟨value, finalStore, finalMap, finalWorld, native, represented, finalHeaps, maps.trans finalMaps,
      worlds.trans finalWorlds, frame.trans finalFrame, metadata.trans finalMetadata, effect.trans finalEffect,
      last, protocol.trans related lastRelated, post⟩

include sourceEq unique uninitializedReason in
/-- A post header's in-place `~` at one element of a local array, `a[i] ~=;`, reflected: the head gives, from the
actual Core run of the code, the Source's element target and write, or the target's fault; the remaining items'
reflected trace continues from the write's eight binders. `uninitializedReason` is the site's token at a root not
yet initialized. -/
theorem reflects [RecursiveStageMeaning.FaultTokens faults] (budget : Nat)
    (children : CellAwareInvocationExpressionBounds.ReflectsBelow (attachment := attachment) bridge context
      (CompatibleAmbientHeap.payloadModel compiled.compatible.checked registry functions) bodyIndex stages invocation
      certificate faults budget)
    (tail : CellAwareInvocationForPostBounds.ReflectsAtMost (attachment := attachment) bridge context
      (CompatibleAmbientHeap.payloadModel compiled.compatible.checked registry functions) bodyIndex producer stages
      invocation faults administrative scope rest expected type body budget) :
    ∀ size, size ≤ budget → CellAwareInvocationForPostBounds.ReflectsAt (attachment := attachment) bridge context
      (CompatibleAmbientHeap.payloadModel compiled.compatible.checked registry functions) bodyIndex producer stages
      invocation faults administrative scope (.assignBitNot assignment :: rest) expected type
      (head.emit body (LocalLoop.controlType type)) size := by
  intro size within mapping world actualContext environment canonical actual before store embedding value finalStore
    environments heaps locals agrees actualTyped runtime covers sameLedger sourceTyped
    initial admitted authority physical owner sameLocation ready completed
  obtain ⟨control, final, original⟩ := sourceTyped
  have facts := CallableIndexedOwnedPreparedStagedForItemsTyping.bitNot ⟨final, original⟩
  have assignmentTyped := sourceEq.symm ▸ facts.1
  have suffix : ∃ control final, ForItemsHaveType bodyIndex.source control context rest final :=
    ⟨control, facts.2⟩
  have element : Staging.Recursive.ElementPlace assignment.target.projections := ⟨[], head.key, head.single⟩
  have result := CellAwareElementWriteHeads.reflects_bitNot_bounded bridge functions head environments heaps locals
    agrees actualTyped initial admitted authority physical owner sameLocation unique assignmentTyped budget children
    uninitializedReason completed within
  cases result with
  | targetFault failed same matched finalHeaps maps worlds frame metadata effect reached related stable =>
    cases same
    refine ⟨_, context, _, _, _, _, .elementBitNotTargetFault element failed, .fault matched,
      finalHeaps, maps, worlds, frame, metadata, effect, reached, related, ?_⟩
    exact fault_post bridge reached stable
  | success resolved write middleHeaps maps worlds frame metadata effect count typed reached related nextAdmitted
      strict remaining =>
    obtain ⟨sourceSize, finalContext, outcome, after, finalMap, finalWorld, trace, represented,
        finalHeaps, finalMaps, finalWorlds, finalFrame, finalMetadata, finalEffect, last, lastRelated, post⟩ :=
      tail _ (Nat.le_trans (Nat.le_of_lt strict) within)
        (environments.extend maps worlds) middleHeaps (locals.mono metadata)
        (DataPlaceChildExpressions.prefix_agrees agrees _) typed runtime covers sameLedger suffix
        reached nextAdmitted (authority.transport effect) (physical.transport effect frame) owner sameLocation ready
        (by simpa only [DataPlaceChildExpressions.rename_prefix, count, SourceCoreCompatibleDataPlaces.shift,
          SourceCoreDataPlaces.shift] using remaining)
    exact ⟨Staging.Recursive.Size.stepSize [_, sourceSize], finalContext, outcome, after, finalMap, finalWorld,
      .elementBitNot element resolved write trace, represented,
      finalHeaps, maps.trans finalMaps, worlds.trans finalWorlds, frame.trans finalFrame,
      metadata.trans finalMetadata, effect.trans finalEffect, last, protocol.trans related lastRelated, post⟩

end Solcore.SourceSemantics.CoreLowering.CellAwareInvocationForPostElementBitNot
end

section
/-! An initial header's assignment to one element of a local array: the element target's faults, the right
side's fault, the compound write's fault, or the write, then the remaining items and the loop under the write's
binders. -/
set_option autoImplicit false
set_option Elab.async false
namespace Solcore.SourceSemantics.CoreLowering.CellAwareInvocationForInitialElementAssignment
open Core Frontend SourceInference GeneralHeap ReadOnly CompatiblePayload CompatibleEquality CoreProof
open CallableIndexedOwnedFunctionState CallableIndexedOwnedSourceAdmission
open CallableIndexedOwnedAdmittedStagedFlowOutcomes (Represents Post)
open CallableIndexedOwnedAdmittedStagedImperativeFlow (fault_post)
open CallableIndexedOwnedAdmittedStagedForHeadContracts (Trace)
universe u

variable {compiled : SourceCoreUnifiedCompilation.Compiled} {program : Program}
  {headers : List (CallableIndexedOwnedFunctionValues.Header compiled program)}
  {keys : List (CallableIndexedOwnedFunctionValues.Key compiled program)}
  {protocol : ProtectedStateTransition.Protocol.{u, 0} (Records keys)}
  (bridge : CallableIndexedOwnedNamedCallerProtocol.Carrier (headers := headers) (fun _ => True) protocol)
  (functions : FunctionModel compiled.compatible.checked.catalog
    (CallableIndexedAmbient.ambientDefinitions compiled.indexed))
  {registry : SourceCoreRawMetadata.Registry} {bodyRelation : ActualBodyInvocation.BodyRelation}
  {attachment : optParam
    (Dynamic.GeneralizedClosure → SourceCoreLocalPolymorphism.Binding → TypeSystem.Substitution → Prop)
    (fun _ _ _ => True)}
  {bodyIndex : ActualBodyInvocation.Index compiled bodyRelation}
  {context : SourceSemantics.Context} {stages : Staging.Recursive.Registry} {invocation : Staging.Recursive.Scope}
  {certificate : GenericExpressionMeaning.Certificate} {faults : RecursiveStageMeaning.FaultRep}
  {administrative : Core.Context} {scope : SourceCoreLocalCell.Scope}
  {expected : TypeSystem.Ty} {type : Ty}
  {assignment : AssignmentResolution} {operator : Syntax.ValueAssignOp} {rhs : ExpressionId}
  {test : ExpressionId} {postItems : List ForItemForm} {statements : List StatementId}
  {rest : List ForItemForm} {body : Expr}
variable
  (producer : ProtectedStateTransition.CellAllocation.Producer
    (catalog := CompatibleEquality.storageCatalog compiled.compatible.checked.catalog) protocol compiled.indexed.layouts
    compiled.indexed.ancestry.layout.frame
    (GeneralizedLocalDescriptorHeap.cellModel
      (CompatibleAmbientHeap.payloadModel compiled.compatible.checked registry functions)
      (GeneralizedLocalAcceptedInstances.modelWith compiled.indexed attachment)))
  (sourceEq : invocation.source = bodyIndex.source)
  (unique : NodeOccurrencesUnique invocation.source)
  (head : CellAwareElementWriteHeads.Head (.initial compiled.compatible.checked) invocation.source context certificate
    scope assignment operator rhs)
  (assignmentTyped : SourceAssignmentHasType invocation.source context assignment operator rhs)
  {identities : Dynamic.Value → Word → Prop}
  (observations : FunctionObservations compiled.compatible.checked.catalog functions identities)
  (selectedBodies : Staging.Recursive.SelectedPreservation.SelectedBodies program stages)
  (uninitializedReason : ∀ location, faults (.semantic (.uninitializedLocation location)) head.invalidProjection)

include unique assignmentTyped observations uninitializedReason in
/-- An initial header's assignment to one element of a local array, `a[i] = v` or `a[i] op= v`, preserved: from
the Source's sized head trace, whose initializer items fault or run before the loop, the element target's fault,
the right side's fault, the compound write's fault, or the write, by the plain head for `=` and the compound head
otherwise; the remaining items' and the loop's preserved run continues from the write's binders. The cases are
the post header's (`CellAwareInvocationForPostElementAssignment.preserves`). -/
theorem preserves [RecursiveStageMeaning.FaultTokens faults] (budget : Nat)
    (children : CellAwareInvocationExpressionBounds.PreservesBelow (attachment := attachment) bridge context
      (CompatibleAmbientHeap.payloadModel compiled.compatible.checked registry functions) bodyIndex stages invocation
      certificate faults budget)
    (tail : CellAwareInvocationForInitialBounds.PreservesAtMost (attachment := attachment) bridge context
      (CompatibleAmbientHeap.payloadModel compiled.compatible.checked registry functions) bodyIndex producer stages
      invocation faults administrative scope rest test postItems statements expected type body budget) :
    ∀ size, size ≤ budget → CellAwareInvocationForInitialBounds.PreservesAt (attachment := attachment) bridge
      context (CompatibleAmbientHeap.payloadModel compiled.compatible.checked registry functions) bodyIndex producer
      stages invocation faults administrative scope (.assignValue assignment operator rhs :: rest) test postItems
      statements expected type (head.emit body (LocalLoop.controlType type)) size := by
  intro size within mapping world actualContext environment canonical actual before store embedding
    environments heaps locals agrees actualTyped runtime covers sameLedger
    initial admitted authority physical owner sameLocation ready outcome after trace
  have element : Staging.Recursive.ElementPlace assignment.target.projections := ⟨[], head.key, head.single⟩
  -- The Source types: the right side's at its node's, and the index's at its node's.
  have rhsTyped := CallableIndexedOwnedAssignmentAdmission.rhs_typed unique head.found assignmentTyped
  obtain ⟨_, targetTyped⟩ := CallableIndexedOwnedPlaceAdmission.assignment_target_typed assignmentTyped
  obtain ⟨_, _, indexTyped⟩ := Staging.Recursive.SelectedPreservation.element_place_typed (leading := [])
    (index := head.key) targetTyped head.single
  have keyTyped : ExpressionHasType invocation.source context head.key head.keyNode.type :=
    CellAwareArraySourceInversion.typed_type unique head.keyFound indexTyped ▸ indexTyped
  cases trace with
  | initializerFault itemsTrace =>
    cases ElementAssignmentSourceInversion.item_child_and_tail element itemsTrace with
    | rootFault failed => exact False.elim (failed.excluded head.writable locals)
    | keysFault _ keyTrace =>
      exact (ElementAssignmentSourceInversion.single_keys_absurd head.single keyTrace).elim
    | targetFault failed =>
      cases ElementAssignmentSourceInversion.single_fault head.single failed with
      | root rootFailed => exact False.elim (rootFailed.excluded head.writable locals)
      | uninitialized lookup read initialValue =>
        obtain ⟨token, finalStore, finalMap, finalWorld, evaluated, matched, finalHeaps, maps, worlds, frame,
            metadata, effect, reached, related, stable⟩ :=
          CellAwareElementWriteHeads.preserves_uninitialized bridge functions head environments heaps agrees initial
            admitted lookup read initialValue uninitializedReason body (LocalLoop.controlType type)
        exact ⟨_, finalStore, finalMap, finalWorld, evaluated, .fault matched, finalHeaps, maps, worlds, frame,
          metadata, effect, reached, related,
          fault_post bridge (context := context) (expected := expected) (failure := .semantic _) reached stable⟩
      | @index _ _ _ rootValue _ _ lookup read initialValue indexed =>
        simp only [Staging.Recursive.Size.stepSize, List.sum_cons, List.sum_nil, Nat.add_zero] at within
        obtain ⟨arrayElement, arrayLocation, rfl⟩ := CellAwareElementWriteRoots.holds_reference environments
          heaps agrees head.slotEq lookup read (CellAwareElementWriteHeads.root_cell_type head locals lookup read)
          initialValue
        obtain ⟨token, finalStore, finalMap, finalWorld, evaluated, matched, finalHeaps, maps, worlds, frame,
            metadata, effect, reached, related, stable⟩ :=
          CellAwareElementWriteHeads.preserves_index_fault bridge functions head environments heaps locals agrees
            actualTyped initial admitted authority physical owner sameLocation budget children lookup read
            initialValue keyTyped indexed (by omega) body (LocalLoop.controlType type)
        exact ⟨_, finalStore, finalMap, finalWorld, evaluated, .fault matched, finalHeaps, maps, worlds, frame,
          metadata, effect, reached, related, fault_post bridge reached stable⟩
      | indexType _ _ _ indexed notWord _ =>
        -- The index's Core code is of `.word`, so its represented value is a word.
        simp only [Staging.Recursive.Size.stepSize, List.sum_cons, List.sum_nil, Nat.add_zero] at within
        obtain ⟨_, _, _, _, _, represented, _⟩ :=
          children _ (by omega) head.keyChild head.keyFound keyTyped environments heaps locals agrees actualTyped
            initial admitted authority physical owner sameLocation indexed
        cases represented with
        | value indexPayload =>
          rw [head.keyType] at indexPayload
          obtain ⟨_, rfl, _⟩ := CompatibleExpressionPrimitives.word_fields indexPayload
          exact (notWord trivial).elim
      | outOfBounds lookup read initialValue indexed arrayRead stored beyond =>
        simp only [Staging.Recursive.Size.stepSize, List.sum_cons, List.sum_nil, Nat.add_zero] at within
        obtain ⟨token, finalStore, finalMap, finalWorld, evaluated, matched, finalHeaps, maps, worlds, frame,
            metadata, effect, reached, related, stable⟩ :=
          CellAwareElementWriteHeads.preserves_outOfBounds bridge functions head environments heaps locals agrees
            actualTyped initial admitted authority physical owner sameLocation budget children lookup read
            initialValue keyTyped indexed (by omega) arrayRead stored beyond body (LocalLoop.controlType type)
        exact ⟨_, finalStore, finalMap, finalWorld, evaluated, .fault matched, finalHeaps, maps, worlds, frame,
          metadata, effect, reached, related,
          fault_post bridge (context := context) (expected := expected) (failure := .semantic _) reached stable⟩
    | rhsFault resolved childTrace =>
      cases ElementAssignmentSourceInversion.single_resolved head.single resolved with
      | intro lookup read initialValue indexed arrayRead arrayValue selection =>
      simp only [Staging.Recursive.Size.stepSize, List.sum_cons, List.sum_nil, Nat.add_zero] at within
      by_cases plain : operator = .equal
      · obtain ⟨token, finalStore, finalMap, finalWorld, evaluated, matched, finalHeaps, maps, worlds, frame,
            metadata, effect, reached, related, stable⟩ :=
          CellAwareElementWriteHeads.preserves_plain_rhs_fault bridge functions head environments heaps locals
            agrees actualTyped initial admitted authority physical owner sameLocation budget children plain lookup
            read initialValue keyTyped indexed (by omega) arrayRead arrayValue selection rhsTyped childTrace
            (by omega) body (LocalLoop.controlType type)
        exact ⟨_, finalStore, finalMap, finalWorld, evaluated, .fault matched, finalHeaps, maps, worlds, frame,
          metadata, effect, reached, related, fault_post bridge reached stable⟩
      · obtain ⟨token, finalStore, finalMap, finalWorld, evaluated, matched, finalHeaps, maps, worlds, frame,
            metadata, effect, reached, related, stable⟩ :=
          CellAwareElementWriteHeads.preserves_compound_rhs_fault bridge functions head environments heaps locals
            agrees actualTyped initial admitted authority physical owner sameLocation budget children plain lookup
            read initialValue keyTyped indexed (by omega) arrayRead arrayValue selection rhsTyped childTrace
            (by omega) body (LocalLoop.controlType type)
        exact ⟨_, finalStore, finalMap, finalWorld, evaluated, .fault matched, finalHeaps, maps, worlds, frame,
          metadata, effect, reached, related, fault_post bridge reached stable⟩
    | writeFault resolved childTrace failed =>
      simp only [Staging.Recursive.Size.stepSize, List.sum_cons, List.sum_nil, Nat.add_zero] at within
      by_cases plain : operator = .equal
      · subst plain
        cases ElementAssignmentSourceInversion.single_resolved head.single resolved with
        | intro _ _ _ _ _ _ _ => exact (ElementAssignmentSourceInversion.plain_writeFault_absurd failed rfl).elim
      · obtain ⟨token, finalStore, finalMap, finalWorld, evaluated, matched, finalHeaps, maps, worlds, frame,
            metadata, effect, reached, related, stable⟩ :=
          CellAwareElementWriteHeads.preserves_compound_write_fault bridge functions observations head environments
            heaps locals agrees actualTyped initial admitted authority physical owner sameLocation unique
            assignmentTyped budget plain children resolved (by omega) childTrace (by omega) failed body
            (LocalLoop.controlType type)
        exact ⟨_, finalStore, finalMap, finalWorld, evaluated, .fault matched, finalHeaps, maps, worlds, frame,
          metadata, effect, reached, related,
          fault_post bridge (context := context) (expected := expected) (failure := .semantic _) reached stable⟩
    | success resolved childTrace write remainingTrace =>
      simp only [Staging.Recursive.Size.stepSize, List.sum_cons, List.sum_nil, Nat.add_zero] at within
      by_cases plain : operator = .equal
      · obtain ⟨middleStore, middleMap, middleWorld, slots, middleHeaps, maps, worlds, frame, metadata, effect,
            count, typed, ⟨reached, related, nextAdmitted⟩, continuation⟩ :=
          CellAwareElementWriteHeads.preserves_plain bridge functions head environments heaps locals agrees
            actualTyped initial admitted authority physical owner sameLocation unique assignmentTyped budget plain
            children resolved (by omega) childTrace (by omega) write
        obtain ⟨value, finalStore, finalMap, finalWorld, evaluated, represented, finalHeaps, finalMaps, finalWorlds,
            finalFrame, finalMetadata, finalEffect, last, lastRelated, post⟩ :=
          tail _ (by simp only [Staging.Recursive.Size.stepSize, List.sum_cons, List.sum_nil, Nat.add_zero]; omega)
            (environments.extend maps worlds) middleHeaps (locals.mono metadata)
            (DataPlaceChildExpressions.prefix_agrees agrees slots) typed runtime covers sameLedger reached
            nextAdmitted (authority.transport effect) (physical.transport effect frame) owner sameLocation ready
            (.initializerFault remainingTrace)
        have native := continuation body (LocalLoop.controlType type) (by
          simpa only [DataPlaceChildExpressions.rename_prefix, count, SourceCoreCompatibleDataPlaces.shift,
            SourceCoreDataPlaces.shift] using evaluated)
        exact ⟨value, finalStore, finalMap, finalWorld, native, represented, finalHeaps, maps.trans finalMaps,
          worlds.trans finalWorlds, frame.trans finalFrame, metadata.trans finalMetadata, effect.trans finalEffect,
          last, protocol.trans related lastRelated, post⟩
      · obtain ⟨middleStore, middleMap, middleWorld, slots, middleHeaps, maps, worlds, frame, metadata, effect,
            count, typed, ⟨reached, related, nextAdmitted⟩, continuation⟩ :=
          CellAwareElementWriteHeads.preserves_compound bridge functions observations head environments heaps
            locals agrees actualTyped initial admitted authority physical owner sameLocation unique assignmentTyped
            budget plain children resolved (by omega) childTrace (by omega) write
        obtain ⟨value, finalStore, finalMap, finalWorld, evaluated, represented, finalHeaps, finalMaps, finalWorlds,
            finalFrame, finalMetadata, finalEffect, last, lastRelated, post⟩ :=
          tail _ (by simp only [Staging.Recursive.Size.stepSize, List.sum_cons, List.sum_nil, Nat.add_zero]; omega)
            (environments.extend maps worlds) middleHeaps (locals.mono metadata)
            (DataPlaceChildExpressions.prefix_agrees agrees slots) typed runtime covers sameLedger reached
            nextAdmitted (authority.transport effect) (physical.transport effect frame) owner sameLocation ready
            (.initializerFault remainingTrace)
        have native := continuation body (LocalLoop.controlType type) (by
          simpa only [DataPlaceChildExpressions.rename_prefix, count, SourceCoreCompatibleDataPlaces.shift,
            SourceCoreDataPlaces.shift] using evaluated)
        exact ⟨value, finalStore, finalMap, finalWorld, native, represented, finalHeaps, maps.trans finalMaps,
          worlds.trans finalWorlds, frame.trans finalFrame, metadata.trans finalMetadata, effect.trans finalEffect,
          last, protocol.trans related lastRelated, post⟩
  | loop itemsTrace loopTrace =>
    -- Items that end in the loop have no fault.
    cases ElementAssignmentSourceInversion.item_child_and_tail element itemsTrace with
    | success resolved childTrace write remainingTrace =>
      simp only [Staging.Recursive.Size.stepSize, List.sum_cons, List.sum_nil, Nat.add_zero] at within
      by_cases plain : operator = .equal
      · obtain ⟨middleStore, middleMap, middleWorld, slots, middleHeaps, maps, worlds, frame, metadata, effect,
            count, typed, ⟨reached, related, nextAdmitted⟩, continuation⟩ :=
          CellAwareElementWriteHeads.preserves_plain bridge functions head environments heaps locals agrees
            actualTyped initial admitted authority physical owner sameLocation unique assignmentTyped budget plain
            children resolved (by omega) childTrace (by omega) write
        obtain ⟨value, finalStore, finalMap, finalWorld, evaluated, represented, finalHeaps, finalMaps, finalWorlds,
            finalFrame, finalMetadata, finalEffect, last, lastRelated, post⟩ :=
          tail _ (by simp only [Staging.Recursive.Size.stepSize, List.sum_cons, List.sum_nil, Nat.add_zero]; omega)
            (environments.extend maps worlds) middleHeaps (locals.mono metadata)
            (DataPlaceChildExpressions.prefix_agrees agrees slots) typed runtime covers sameLedger reached
            nextAdmitted (authority.transport effect) (physical.transport effect frame) owner sameLocation ready
            (.loop remainingTrace loopTrace)
        have native := continuation body (LocalLoop.controlType type) (by
          simpa only [DataPlaceChildExpressions.rename_prefix, count, SourceCoreCompatibleDataPlaces.shift,
            SourceCoreDataPlaces.shift] using evaluated)
        exact ⟨value, finalStore, finalMap, finalWorld, native, represented, finalHeaps, maps.trans finalMaps,
          worlds.trans finalWorlds, frame.trans finalFrame, metadata.trans finalMetadata, effect.trans finalEffect,
          last, protocol.trans related lastRelated, post⟩
      · obtain ⟨middleStore, middleMap, middleWorld, slots, middleHeaps, maps, worlds, frame, metadata, effect,
            count, typed, ⟨reached, related, nextAdmitted⟩, continuation⟩ :=
          CellAwareElementWriteHeads.preserves_compound bridge functions observations head environments heaps
            locals agrees actualTyped initial admitted authority physical owner sameLocation unique assignmentTyped
            budget plain children resolved (by omega) childTrace (by omega) write
        obtain ⟨value, finalStore, finalMap, finalWorld, evaluated, represented, finalHeaps, finalMaps, finalWorlds,
            finalFrame, finalMetadata, finalEffect, last, lastRelated, post⟩ :=
          tail _ (by simp only [Staging.Recursive.Size.stepSize, List.sum_cons, List.sum_nil, Nat.add_zero]; omega)
            (environments.extend maps worlds) middleHeaps (locals.mono metadata)
            (DataPlaceChildExpressions.prefix_agrees agrees slots) typed runtime covers sameLedger reached
            nextAdmitted (authority.transport effect) (physical.transport effect frame) owner sameLocation ready
            (.loop remainingTrace loopTrace)
        have native := continuation body (LocalLoop.controlType type) (by
          simpa only [DataPlaceChildExpressions.rename_prefix, count, SourceCoreCompatibleDataPlaces.shift,
            SourceCoreDataPlaces.shift] using evaluated)
        exact ⟨value, finalStore, finalMap, finalWorld, native, represented, finalHeaps, maps.trans finalMaps,
          worlds.trans finalWorlds, frame.trans finalFrame, metadata.trans finalMetadata, effect.trans finalEffect,
          last, protocol.trans related lastRelated, post⟩

include sourceEq unique assignmentTyped observations selectedBodies uninitializedReason in
/-- An initial header's assignment to one element of a local array, `a[i] = v` or `a[i] op= v`, reflected: the
plain head for `=` and the compound head otherwise give, from the actual Core run of the code, the Source's
element target, right side and write, or the fault at the target, at the right side or at the compound write, as
an initializer's fault; the remaining items' and the loop's reflected trace continues from the write's binders,
and the write is prepended to it. `selectedBodies` keeps the array's length across the right side, and
`uninitializedReason` is the site's token at a root not yet initialized. -/
theorem reflects [RecursiveStageMeaning.FaultTokens faults] (budget : Nat)
    (children : CellAwareInvocationExpressionBounds.ReflectsBelow (attachment := attachment) bridge context
      (CompatibleAmbientHeap.payloadModel compiled.compatible.checked registry functions) bodyIndex stages invocation
      certificate faults budget)
    (tail : CellAwareInvocationForInitialBounds.ReflectsAtMost (attachment := attachment) bridge context
      (CompatibleAmbientHeap.payloadModel compiled.compatible.checked registry functions) bodyIndex producer stages
      invocation faults administrative scope rest test postItems statements expected type body budget) :
    ∀ size, size ≤ budget → CellAwareInvocationForInitialBounds.ReflectsAt (attachment := attachment) bridge
      context (CompatibleAmbientHeap.payloadModel compiled.compatible.checked registry functions) bodyIndex producer
      stages invocation faults administrative scope (.assignValue assignment operator rhs :: rest) test postItems
      statements expected type (head.emit body (LocalLoop.controlType type)) size := by
  intro size within mapping world actualContext environment canonical actual before store embedding value finalStore
    environments heaps locals agrees actualTyped runtime covers sameLedger
    initial admitted authority physical owner sameLocation ready completed
  have sourceRuntime : Dynamic.SourceRuntimeValid program context invocation.source := sourceEq ▸ runtime
  have element : Staging.Recursive.ElementPlace assignment.target.projections := ⟨[], head.key, head.single⟩
  -- The write, then the remaining items' head trace, as the whole head's trace.
  have prepend : ∀ {targetSize childSize tailSize : Nat} {target : Dynamic.ResolvedPlace}
      {right updated : Dynamic.Value} {targetHeap middle written after : Dynamic.Heap}
      {outcome : Staging.Recursive.BodyOutcome},
      Staging.Recursive.Size.ElementTarget program stages targetSize invocation context environment before
        assignment.target (.resolved target) targetHeap →
      Staging.Recursive.Size.Expression program stages childSize invocation context environment targetHeap rhs
        (.value right) middle →
      Dynamic.ResolvedPlaceWrites
        (fun _ replacement =>
          Dynamic.CompoundAssignmentApplies assignment.target.type operator target.selected right replacement)
        middle target updated written →
      Trace program stages invocation context environment written rest test postItems statements tailSize outcome
        after →
      ∃ sourceSize, Trace program stages invocation context environment before
        (.assignValue assignment operator rhs :: rest) test postItems statements sourceSize outcome after := by
    intro _ _ _ _ _ _ _ _ _ _ _ resolved childTrace write next
    cases next with
    | initializerFault items =>
      exact ⟨_, .initializerFault (.elementAssignment element resolved childTrace write items)⟩
    | loop items loop => exact ⟨_, .loop (.elementAssignment element resolved childTrace write items) loop⟩
  by_cases plain : operator = .equal
  · have result := CellAwareElementWriteHeads.reflects_plain_bounded bridge functions head environments heaps
      locals agrees actualTyped initial admitted authority physical owner sameLocation unique assignmentTyped budget
      plain children selectedBodies sourceRuntime covers uninitializedReason completed within
    cases result with
    | uninitialized failed same matched finalHeaps maps worlds frame metadata effect reached related stable =>
      cases same
      refine ⟨_, _, _, _, _, .initializerFault (.elementAssignmentTargetFault element failed), .fault matched,
        finalHeaps, maps, worlds, frame, metadata, effect, reached, related, ?_⟩
      exact fault_post bridge (context := context) (expected := expected) (failure := .semantic _) reached stable
    | indexFault failed same matched finalHeaps maps worlds frame metadata effect reached related stable =>
      cases same
      refine ⟨_, _, _, _, _, .initializerFault (.elementAssignmentTargetFault element failed), .fault matched,
        finalHeaps, maps, worlds, frame, metadata, effect, reached, related, ?_⟩
      exact fault_post bridge reached stable
    | outOfBounds failed same matched finalHeaps maps worlds frame metadata effect reached related stable =>
      cases same
      refine ⟨_, _, _, _, _, .initializerFault (.elementAssignmentTargetFault element failed), .fault matched,
        finalHeaps, maps, worlds, frame, metadata, effect, reached, related, ?_⟩
      exact fault_post bridge (context := context) (expected := expected) (failure := .semantic _) reached stable
    | rhsFault resolved childTrace same matched finalHeaps maps worlds frame metadata effect reached related stable =>
      cases same
      refine ⟨_, _, _, _, _, .initializerFault (.elementAssignmentRhsFault element resolved childTrace),
        .fault matched, finalHeaps, maps, worlds, frame, metadata, effect, reached, related, ?_⟩
      exact fault_post bridge reached stable
    | success resolved childTrace write middleHeaps maps worlds frame metadata effect count typed reached related
        nextAdmitted strict remaining =>
      obtain ⟨sourceSize, outcome, after, finalMap, finalWorld, trace, represented,
          finalHeaps, finalMaps, finalWorlds, finalFrame, finalMetadata, finalEffect, last, lastRelated, post⟩ :=
        tail _ (Nat.le_trans (Nat.le_of_lt strict) within)
          (environments.extend maps worlds) middleHeaps (locals.mono metadata)
          (DataPlaceChildExpressions.prefix_agrees agrees _) typed runtime covers sameLedger
          reached nextAdmitted (authority.transport effect) (physical.transport effect frame) owner sameLocation ready
          (by simpa only [DataPlaceChildExpressions.rename_prefix, count, SourceCoreCompatibleDataPlaces.shift,
            SourceCoreDataPlaces.shift] using remaining)
      obtain ⟨_, whole⟩ := prepend resolved childTrace write trace
      exact ⟨_, outcome, after, finalMap, finalWorld, whole, represented,
        finalHeaps, maps.trans finalMaps, worlds.trans finalWorlds, frame.trans finalFrame,
        metadata.trans finalMetadata, effect.trans finalEffect, last, protocol.trans related lastRelated, post⟩
  · have result := CellAwareElementWriteHeads.reflects_compound_bounded bridge functions observations head
      environments heaps locals agrees actualTyped initial admitted authority physical owner sameLocation unique
      assignmentTyped budget plain children selectedBodies sourceRuntime covers uninitializedReason completed within
    cases result with
    | uninitialized failed same matched finalHeaps maps worlds frame metadata effect reached related stable =>
      cases same
      refine ⟨_, _, _, _, _, .initializerFault (.elementAssignmentTargetFault element failed), .fault matched,
        finalHeaps, maps, worlds, frame, metadata, effect, reached, related, ?_⟩
      exact fault_post bridge (context := context) (expected := expected) (failure := .semantic _) reached stable
    | indexFault failed same matched finalHeaps maps worlds frame metadata effect reached related stable =>
      cases same
      refine ⟨_, _, _, _, _, .initializerFault (.elementAssignmentTargetFault element failed), .fault matched,
        finalHeaps, maps, worlds, frame, metadata, effect, reached, related, ?_⟩
      exact fault_post bridge reached stable
    | outOfBounds failed same matched finalHeaps maps worlds frame metadata effect reached related stable =>
      cases same
      refine ⟨_, _, _, _, _, .initializerFault (.elementAssignmentTargetFault element failed), .fault matched,
        finalHeaps, maps, worlds, frame, metadata, effect, reached, related, ?_⟩
      exact fault_post bridge (context := context) (expected := expected) (failure := .semantic _) reached stable
    | rhsFault resolved childTrace same matched finalHeaps maps worlds frame metadata effect reached related stable =>
      cases same
      refine ⟨_, _, _, _, _, .initializerFault (.elementAssignmentRhsFault element resolved childTrace),
        .fault matched, finalHeaps, maps, worlds, frame, metadata, effect, reached, related, ?_⟩
      exact fault_post bridge reached stable
    | writeFault resolved childTrace failed same matched finalHeaps maps worlds frame metadata effect reached related
        stable =>
      cases same
      refine ⟨_, _, _, _, _, .initializerFault (.elementAssignmentWriteFault element resolved childTrace failed),
        .fault matched, finalHeaps, maps, worlds, frame, metadata, effect, reached, related, ?_⟩
      exact fault_post bridge (context := context) (expected := expected) (failure := .semantic _) reached stable
    | success resolved childTrace write middleHeaps maps worlds frame metadata effect count typed reached related
        nextAdmitted strict remaining =>
      obtain ⟨sourceSize, outcome, after, finalMap, finalWorld, trace, represented,
          finalHeaps, finalMaps, finalWorlds, finalFrame, finalMetadata, finalEffect, last, lastRelated, post⟩ :=
        tail _ (Nat.le_trans (Nat.le_of_lt strict) within)
          (environments.extend maps worlds) middleHeaps (locals.mono metadata)
          (DataPlaceChildExpressions.prefix_agrees agrees _) typed runtime covers sameLedger
          reached nextAdmitted (authority.transport effect) (physical.transport effect frame) owner sameLocation ready
          (by simpa only [DataPlaceChildExpressions.rename_prefix, count, SourceCoreCompatibleDataPlaces.shift,
            SourceCoreDataPlaces.shift] using remaining)
      obtain ⟨_, whole⟩ := prepend resolved childTrace write trace
      exact ⟨_, outcome, after, finalMap, finalWorld, whole, represented,
        finalHeaps, maps.trans finalMaps, worlds.trans finalWorlds, frame.trans finalFrame,
        metadata.trans finalMetadata, effect.trans finalEffect, last, protocol.trans related lastRelated, post⟩

end Solcore.SourceSemantics.CoreLowering.CellAwareInvocationForInitialElementAssignment
end

section
/-! An initial header's in-place `~` at one element of a local array: the element target's faults, or the write,
then the remaining items and the loop under the write's binders. -/
set_option autoImplicit false
set_option Elab.async false
namespace Solcore.SourceSemantics.CoreLowering.CellAwareInvocationForInitialElementBitNot
open Core Frontend SourceInference GeneralHeap ReadOnly CompatiblePayload CompatibleEquality CoreProof
open CallableIndexedOwnedFunctionState CallableIndexedOwnedSourceAdmission
open CallableIndexedOwnedAdmittedStagedFlowOutcomes (Represents Post)
open CallableIndexedOwnedAdmittedStagedImperativeFlow (fault_post)
open CallableIndexedOwnedAdmittedStagedForHeadContracts (Trace)
universe u

variable {compiled : SourceCoreUnifiedCompilation.Compiled} {program : Program}
  {headers : List (CallableIndexedOwnedFunctionValues.Header compiled program)}
  {keys : List (CallableIndexedOwnedFunctionValues.Key compiled program)}
  {protocol : ProtectedStateTransition.Protocol.{u, 0} (Records keys)}
  (bridge : CallableIndexedOwnedNamedCallerProtocol.Carrier (headers := headers) (fun _ => True) protocol)
  (functions : FunctionModel compiled.compatible.checked.catalog
    (CallableIndexedAmbient.ambientDefinitions compiled.indexed))
  {registry : SourceCoreRawMetadata.Registry} {bodyRelation : ActualBodyInvocation.BodyRelation}
  {attachment : optParam
    (Dynamic.GeneralizedClosure → SourceCoreLocalPolymorphism.Binding → TypeSystem.Substitution → Prop)
    (fun _ _ _ => True)}
  {bodyIndex : ActualBodyInvocation.Index compiled bodyRelation}
  {context : SourceSemantics.Context} {stages : Staging.Recursive.Registry} {invocation : Staging.Recursive.Scope}
  {certificate : GenericExpressionMeaning.Certificate} {faults : RecursiveStageMeaning.FaultRep}
  {administrative : Core.Context} {scope : SourceCoreLocalCell.Scope}
  {expected : TypeSystem.Ty} {type : Ty} {assignment : AssignmentResolution}
  {test : ExpressionId} {postItems : List ForItemForm} {statements : List StatementId}
  {rest : List ForItemForm} {body : Expr}
variable
  (producer : ProtectedStateTransition.CellAllocation.Producer
    (catalog := CompatibleEquality.storageCatalog compiled.compatible.checked.catalog) protocol compiled.indexed.layouts
    compiled.indexed.ancestry.layout.frame
    (GeneralizedLocalDescriptorHeap.cellModel
      (CompatibleAmbientHeap.payloadModel compiled.compatible.checked registry functions)
      (GeneralizedLocalAcceptedInstances.modelWith compiled.indexed attachment)))
  (unique : NodeOccurrencesUnique invocation.source)
  (head : CellAwareElementWriteHeads.BitNotHead (.initial compiled.compatible.checked) invocation.source context
    certificate scope assignment)
  (assignmentTyped : SourceBitNotAssignmentValid invocation.source context assignment)
  (uninitializedReason : ∀ location, faults (.semantic (.uninitializedLocation location)) head.invalidProjection)

include unique assignmentTyped uninitializedReason in
/-- An initial header's in-place `~` at one element of a local array, `a[i] ~=;`, preserved: from the Source's
sized head trace, whose initializer items fault or run before the loop, the element target's fault or the write;
the remaining items' and the loop's preserved run continues from the write's eight binders. The cases are the
post header's (`CellAwareInvocationForPostElementBitNot.preserves`). -/
theorem preserves [RecursiveStageMeaning.FaultTokens faults] (budget : Nat)
    (children : CellAwareInvocationExpressionBounds.PreservesBelow (attachment := attachment) bridge context
      (CompatibleAmbientHeap.payloadModel compiled.compatible.checked registry functions) bodyIndex stages invocation
      certificate faults budget)
    (tail : CellAwareInvocationForInitialBounds.PreservesAtMost (attachment := attachment) bridge context
      (CompatibleAmbientHeap.payloadModel compiled.compatible.checked registry functions) bodyIndex producer stages
      invocation faults administrative scope rest test postItems statements expected type body budget) :
    ∀ size, size ≤ budget → CellAwareInvocationForInitialBounds.PreservesAt (attachment := attachment) bridge
      context (CompatibleAmbientHeap.payloadModel compiled.compatible.checked registry functions) bodyIndex producer
      stages invocation faults administrative scope (.assignBitNot assignment :: rest) test postItems statements
      expected type (head.emit body (LocalLoop.controlType type)) size := by
  intro size within mapping world actualContext environment canonical actual before store embedding
    environments heaps locals agrees actualTyped runtime covers sameLedger
    initial admitted authority physical owner sameLocation ready outcome after trace
  have element : Staging.Recursive.ElementPlace assignment.target.projections := ⟨[], head.key, head.single⟩
  -- The index's Source type, at its node's.
  have keyTyped : ExpressionHasType invocation.source context head.key head.keyNode.type := by
    cases assignmentTyped with
    | intro targetTyped _ _ =>
      obtain ⟨_, _, indexTyped⟩ := Staging.Recursive.SelectedPreservation.element_place_typed (leading := [])
        (index := head.key) targetTyped head.single
      exact CellAwareArraySourceInversion.typed_type unique head.keyFound indexTyped ▸ indexTyped
  cases trace with
  | initializerFault itemsTrace =>
    cases ElementBitNotSourceInversion.item_child_and_tail element itemsTrace with
    | rootFault failed => exact False.elim (failed.excluded head.writable locals)
    | keysFault _ keyTrace =>
      exact (ElementAssignmentSourceInversion.single_keys_absurd head.single keyTrace).elim
    | targetFault failed =>
      cases ElementAssignmentSourceInversion.single_fault head.single failed with
      | root rootFailed => exact False.elim (rootFailed.excluded head.writable locals)
      | uninitialized lookup read initialValue =>
        obtain ⟨token, finalStore, finalMap, finalWorld, evaluated, matched, finalHeaps, maps, worlds, frame,
            metadata, effect, reached, related, stable⟩ :=
          CellAwareElementWriteHeads.preserves_bitNot_uninitialized bridge functions head environments heaps agrees
            initial admitted lookup read initialValue uninitializedReason body (LocalLoop.controlType type)
        exact ⟨_, finalStore, finalMap, finalWorld, evaluated, .fault matched, finalHeaps, maps, worlds, frame,
          metadata, effect, reached, related,
          fault_post bridge (context := context) (expected := expected) (failure := .semantic _) reached stable⟩
      | @index _ _ _ rootValue _ _ lookup read initialValue indexed =>
        simp only [Staging.Recursive.Size.stepSize, List.sum_cons, List.sum_nil, Nat.add_zero] at within
        obtain ⟨arrayElement, arrayLocation, rfl⟩ := CellAwareElementWriteRoots.holds_reference environments
          heaps agrees head.slotEq lookup read
          (CellAwareElementWriteHeads.bitNot_root_cell_type head locals lookup read) initialValue
        obtain ⟨token, finalStore, finalMap, finalWorld, evaluated, matched, finalHeaps, maps, worlds, frame,
            metadata, effect, reached, related, stable⟩ :=
          CellAwareElementWriteHeads.preserves_bitNot_index_fault bridge functions head environments heaps locals
            agrees actualTyped initial admitted authority physical owner sameLocation budget children lookup read
            initialValue keyTyped indexed (by omega) body (LocalLoop.controlType type)
        exact ⟨_, finalStore, finalMap, finalWorld, evaluated, .fault matched, finalHeaps, maps, worlds, frame,
          metadata, effect, reached, related, fault_post bridge reached stable⟩
      | indexType _ _ _ indexed notWord _ =>
        -- The index's Core code is of `.word`, so its represented value is a word.
        simp only [Staging.Recursive.Size.stepSize, List.sum_cons, List.sum_nil, Nat.add_zero] at within
        obtain ⟨_, _, _, _, _, represented, _⟩ :=
          children _ (by omega) head.keyChild head.keyFound keyTyped environments heaps locals agrees actualTyped
            initial admitted authority physical owner sameLocation indexed
        cases represented with
        | value indexPayload =>
          rw [head.keyType] at indexPayload
          obtain ⟨_, rfl, _⟩ := CompatibleExpressionPrimitives.word_fields indexPayload
          exact (notWord trivial).elim
      | outOfBounds lookup read initialValue indexed arrayRead stored beyond =>
        simp only [Staging.Recursive.Size.stepSize, List.sum_cons, List.sum_nil, Nat.add_zero] at within
        obtain ⟨token, finalStore, finalMap, finalWorld, evaluated, matched, finalHeaps, maps, worlds, frame,
            metadata, effect, reached, related, stable⟩ :=
          CellAwareElementWriteHeads.preserves_bitNot_outOfBounds bridge functions head environments heaps locals
            agrees actualTyped initial admitted authority physical owner sameLocation budget children lookup read
            initialValue keyTyped indexed (by omega) arrayRead stored beyond body (LocalLoop.controlType type)
        exact ⟨_, finalStore, finalMap, finalWorld, evaluated, .fault matched, finalHeaps, maps, worlds, frame,
          metadata, effect, reached, related,
          fault_post bridge (context := context) (expected := expected) (failure := .semantic _) reached stable⟩
    | operandFault resolved selected invalid =>
      simp only [Staging.Recursive.Size.stepSize, List.sum_cons, List.sum_nil, Nat.add_zero] at within
      exact (CellAwareElementWriteHeads.preserves_bitNot_operand_fault bridge functions head environments heaps
        locals agrees actualTyped initial admitted authority physical owner sameLocation unique assignmentTyped
        budget children resolved (by omega) selected invalid).elim
    | success resolved write remainingTrace =>
      simp only [Staging.Recursive.Size.stepSize, List.sum_cons, List.sum_nil, Nat.add_zero] at within
      obtain ⟨middleStore, middleMap, middleWorld, slots, middleHeaps, maps, worlds, frame, metadata, effect, count,
          typed, ⟨reached, related, nextAdmitted⟩, continuation⟩ :=
        CellAwareElementWriteHeads.preserves_bitNot bridge functions head environments heaps locals agrees
          actualTyped initial admitted authority physical owner sameLocation unique assignmentTyped budget children
          resolved (by omega) write
      obtain ⟨value, finalStore, finalMap, finalWorld, evaluated, represented, finalHeaps, finalMaps, finalWorlds,
          finalFrame, finalMetadata, finalEffect, last, lastRelated, post⟩ :=
        tail _ (by simp only [Staging.Recursive.Size.stepSize, List.sum_cons, List.sum_nil, Nat.add_zero]; omega)
          (environments.extend maps worlds) middleHeaps (locals.mono metadata)
          (DataPlaceChildExpressions.prefix_agrees agrees slots) typed runtime covers sameLedger reached
          nextAdmitted (authority.transport effect) (physical.transport effect frame) owner sameLocation ready
          (.initializerFault remainingTrace)
      have native := continuation body (LocalLoop.controlType type) (by
        simpa only [DataPlaceChildExpressions.rename_prefix, count, SourceCoreCompatibleDataPlaces.shift,
          SourceCoreDataPlaces.shift] using evaluated)
      exact ⟨value, finalStore, finalMap, finalWorld, native, represented, finalHeaps, maps.trans finalMaps,
        worlds.trans finalWorlds, frame.trans finalFrame, metadata.trans finalMetadata, effect.trans finalEffect,
        last, protocol.trans related lastRelated, post⟩
  | loop itemsTrace loopTrace =>
    -- Items that end in the loop have no fault.
    cases ElementBitNotSourceInversion.item_child_and_tail element itemsTrace with
    | success resolved write remainingTrace =>
      simp only [Staging.Recursive.Size.stepSize, List.sum_cons, List.sum_nil, Nat.add_zero] at within
      obtain ⟨middleStore, middleMap, middleWorld, slots, middleHeaps, maps, worlds, frame, metadata, effect, count,
          typed, ⟨reached, related, nextAdmitted⟩, continuation⟩ :=
        CellAwareElementWriteHeads.preserves_bitNot bridge functions head environments heaps locals agrees
          actualTyped initial admitted authority physical owner sameLocation unique assignmentTyped budget children
          resolved (by omega) write
      obtain ⟨value, finalStore, finalMap, finalWorld, evaluated, represented, finalHeaps, finalMaps, finalWorlds,
          finalFrame, finalMetadata, finalEffect, last, lastRelated, post⟩ :=
        tail _ (by simp only [Staging.Recursive.Size.stepSize, List.sum_cons, List.sum_nil, Nat.add_zero]; omega)
          (environments.extend maps worlds) middleHeaps (locals.mono metadata)
          (DataPlaceChildExpressions.prefix_agrees agrees slots) typed runtime covers sameLedger reached
          nextAdmitted (authority.transport effect) (physical.transport effect frame) owner sameLocation ready
          (.loop remainingTrace loopTrace)
      have native := continuation body (LocalLoop.controlType type) (by
        simpa only [DataPlaceChildExpressions.rename_prefix, count, SourceCoreCompatibleDataPlaces.shift,
          SourceCoreDataPlaces.shift] using evaluated)
      exact ⟨value, finalStore, finalMap, finalWorld, native, represented, finalHeaps, maps.trans finalMaps,
        worlds.trans finalWorlds, frame.trans finalFrame, metadata.trans finalMetadata, effect.trans finalEffect,
        last, protocol.trans related lastRelated, post⟩

include unique assignmentTyped uninitializedReason in
/-- An initial header's in-place `~` at one element of a local array, `a[i] ~=;`, reflected: the head gives, from
the actual Core run of the code, the Source's element target and write, or the target's fault, as an
initializer's fault; the remaining items' and the loop's reflected trace continues from the write's eight
binders, and the write is prepended to it. `uninitializedReason` is the site's token at a root not yet
initialized. -/
theorem reflects [RecursiveStageMeaning.FaultTokens faults] (budget : Nat)
    (children : CellAwareInvocationExpressionBounds.ReflectsBelow (attachment := attachment) bridge context
      (CompatibleAmbientHeap.payloadModel compiled.compatible.checked registry functions) bodyIndex stages invocation
      certificate faults budget)
    (tail : CellAwareInvocationForInitialBounds.ReflectsAtMost (attachment := attachment) bridge context
      (CompatibleAmbientHeap.payloadModel compiled.compatible.checked registry functions) bodyIndex producer stages
      invocation faults administrative scope rest test postItems statements expected type body budget) :
    ∀ size, size ≤ budget → CellAwareInvocationForInitialBounds.ReflectsAt (attachment := attachment) bridge
      context (CompatibleAmbientHeap.payloadModel compiled.compatible.checked registry functions) bodyIndex producer
      stages invocation faults administrative scope (.assignBitNot assignment :: rest) test postItems statements
      expected type (head.emit body (LocalLoop.controlType type)) size := by
  intro size within mapping world actualContext environment canonical actual before store embedding value finalStore
    environments heaps locals agrees actualTyped runtime covers sameLedger
    initial admitted authority physical owner sameLocation ready completed
  have element : Staging.Recursive.ElementPlace assignment.target.projections := ⟨[], head.key, head.single⟩
  have result := CellAwareElementWriteHeads.reflects_bitNot_bounded bridge functions head environments heaps locals
    agrees actualTyped initial admitted authority physical owner sameLocation unique assignmentTyped budget children
    uninitializedReason completed within
  cases result with
  | targetFault failed same matched finalHeaps maps worlds frame metadata effect reached related stable =>
    cases same
    refine ⟨_, _, _, _, _, .initializerFault (.elementBitNotTargetFault element failed), .fault matched,
      finalHeaps, maps, worlds, frame, metadata, effect, reached, related, ?_⟩
    exact fault_post bridge reached stable
  | success resolved write middleHeaps maps worlds frame metadata effect count typed reached related nextAdmitted
      strict remaining =>
    obtain ⟨sourceSize, outcome, after, finalMap, finalWorld, trace, represented,
        finalHeaps, finalMaps, finalWorlds, finalFrame, finalMetadata, finalEffect, last, lastRelated, post⟩ :=
      tail _ (Nat.le_trans (Nat.le_of_lt strict) within)
        (environments.extend maps worlds) middleHeaps (locals.mono metadata)
        (DataPlaceChildExpressions.prefix_agrees agrees _) typed runtime covers sameLedger
        reached nextAdmitted (authority.transport effect) (physical.transport effect frame) owner sameLocation ready
        (by simpa only [DataPlaceChildExpressions.rename_prefix, count, SourceCoreCompatibleDataPlaces.shift,
          SourceCoreDataPlaces.shift] using remaining)
    -- The write, then the remaining items' head trace, as the whole head's trace.
    have whole : ∃ sourceSize, Trace program stages invocation context environment before
        (.assignBitNot assignment :: rest) test postItems statements sourceSize outcome after := by
      cases trace with
      | initializerFault items => exact ⟨_, .initializerFault (.elementBitNot element resolved write items)⟩
      | loop items loop => exact ⟨_, .loop (.elementBitNot element resolved write items) loop⟩
    obtain ⟨_, whole⟩ := whole
    exact ⟨_, outcome, after, finalMap, finalWorld, whole, represented,
      finalHeaps, maps.trans finalMaps, worlds.trans finalWorlds, frame.trans finalFrame,
      metadata.trans finalMetadata, effect.trans finalEffect, last, protocol.trans related lastRelated, post⟩

end Solcore.SourceSemantics.CoreLowering.CellAwareInvocationForInitialElementBitNot
end
