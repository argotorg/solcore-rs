import Solcore.SourceSemantics.Dynamic.Fault

/-! Disjoint operator branches after their operands have been compared. -/
namespace Solcore.SourceSemantics.Dynamic

theorem ShortCircuits.excludes_invalid (short : ShortCircuits op v out) (invalid : BinaryLeftOperandInvalid op v) :
    False := by cases short <;> cases invalid <;> simp_all [BooleanValue]

theorem EvaluatesRightOperand.excludes_invalid (right : EvaluatesRightOperand op v)
    (invalid : BinaryLeftOperandInvalid op v) : False := by
  cases invalid <;> cases right with
  | strict classification | panicking classification => cases classification
  | _ => simp_all [BooleanValue]

theorem ExpressionFormEvaluates.binaryShortCircuit_functional
    (leftIH : ∀ {v k}, ExpressionEvaluates p c d s env h left v k → input = v ∧ after = k)
    (short : ShortCircuits op input result)
    (other : ExpressionFormEvaluates p c d s env h (.binary left op right) ids path result' after') :
    result = result' ∧ after = after' := by
  cases other with
  | binaryShortCircuit _ child circuit _ =>
    obtain ⟨rfl, rfl⟩ := leftIH child
    exact ⟨short.functional circuit, rfl⟩
  | binaryEvaluateRight _ child gate _ _ =>
    obtain ⟨rfl, rfl⟩ := leftIH child
    exact (short.excludes_right_operand gate).elim

theorem ExpressionFormEvaluates.binaryShortCircuit_excludes_fault
    (leftIH : ∀ {v k}, ExpressionEvaluates p c d s env h left v k → input = v)
    (leftSafe : ∀ {reason k}, ¬ ExpressionFaults p c d s env h left reason k)
    (short : ShortCircuits op input result)
    (fault : ExpressionFormFaults p c d s env h (.binary left op right) ids path reason k) : False := by
  cases fault with
  | binaryLeft _ bad => exact leftSafe bad
  | binaryLeftOperand _ child invalid => cases leftIH child; exact short.excludes_invalid invalid
  | binaryRight _ child gate _ | binaryApply _ child gate _ _ =>
    cases leftIH child
    exact short.excludes_right_operand gate

theorem AssignmentValueApplies.functional (first : AssignmentValueApplies op current rhs a)
    (second : AssignmentValueApplies op current rhs b) : a = b := by
  cases first <;> cases second <;> first | rfl | apply BinaryPrimitiveApplies.functional <;> assumption

private theorem assignment_primitive (applies : AssignmentValueApplies op (some left) right result)
    (corresponds : AssignmentOperatorBinary op binary) : BinaryPrimitiveApplies binary left right result := by
  cases applies <;> cases corresponds <;> assumption

theorem AssignmentValueApplies.excludes_invalid (applies : AssignmentValueApplies op current rhs result)
    (invalid : AssignmentOperandsInvalid op current rhs) : False := by
  cases invalid with
  | uninitialized different => cases applies; exact different rfl
  | compound corresponds bad => exact bad.excludes_application ⟨_, assignment_primitive applies corresponds⟩

/-- Each compound spelling with a binary counterpart uses its operand-type-indexed operation. -/
theorem CompoundAssignmentApplies.binaryValue (applies : CompoundAssignmentApplies ty op (some left) right result)
    (corresponds : AssignmentOperatorBinary op binary) : BinaryValueApplies (some ty) binary left right result := by
  cases applies with
  | primitive plain opApplies =>
    apply BinaryValueApplies.primitive _ (assignment_primitive opApplies corresponds)
    intro type target own
    apply plain type (Option.some.inj target)
    cases corresponds <;> cases own <;> constructor
  | add target opApplies | subtract target opApplies | multiply target opApplies
  | divide target opApplies | modulo target opApplies | shiftLeft target opApplies | shiftRight target opApplies
  | uncheckedAdd target opApplies | uncheckedSubtract target opApplies | uncheckedMultiply target opApplies
  | uncheckedDivide target opApplies | uncheckedModulo target opApplies =>
    cases corresponds
    exact .fixed (congrArg some target) opApplies

theorem CompoundAssignmentApplies.functional (first : CompoundAssignmentApplies ty op current rhs a)
    (second : CompoundAssignmentApplies ty op current rhs b) : a = b := by
  cases first with
  | primitive plain applies =>
    rw [CompoundAssignmentApplies.eq_of_plain plain] at second
    exact applies.functional second
  | add target applies | subtract target applies | multiply target applies
  | divide target applies | modulo target applies | shiftLeft target applies | shiftRight target applies
  | uncheckedAdd target applies | uncheckedSubtract target applies | uncheckedMultiply target applies
  | uncheckedDivide target applies | uncheckedModulo target applies =>
    exact (BinaryValueApplies.fixed (congrArg some target) applies).functional (second.binaryValue (by constructor))

theorem CompoundAssignmentApplies.excludes_invalid (applies : CompoundAssignmentApplies ty op current rhs result)
    (invalid : AssignmentOperandsInvalid op current rhs) : False := by
  cases invalid with
  | uninitialized different => cases applies with | primitive _ h => cases h; exact different rfl
  | compound corresponds bad => exact bad.excludes_value (applies.binaryValue corresponds)

theorem CompoundAssignmentApplies.excludes_panic (applies : CompoundAssignmentApplies ty op current rhs result)
    (panic : AssignmentOperandsPanic ty op current rhs code) : False := by
  cases panic with | compound corresponds bad => exact bad.excludes_value (applies.binaryValue corresponds)

theorem BitNotAssignmentApplies.initialized (applies : BitNotAssignmentApplies ty current result) :
    ∃ v, current = some v := by
  cases applies with
  | primitive _ snapshot => cases snapshot <;> exact ⟨_, rfl⟩
  | narrow => exact ⟨_, rfl⟩

theorem BitNotAssignmentApplies.unaryValue (applies : BitNotAssignmentApplies ty (some v) result) :
    UnaryValueApplies (some ty) .bitNot v result := by
  cases applies with
  | primitive plain snapshot =>
    apply UnaryValueApplies.primitive (fun type eq => plain type (Option.some.inj eq))
    cases snapshot <;> constructor
  | narrow target fixed => exact .fixed (congrArg some target) fixed

theorem BitNotAssignmentApplies.functional (first : BitNotAssignmentApplies ty current a)
    (second : BitNotAssignmentApplies ty current b) : a = b := by
  obtain ⟨v, rfl⟩ := first.initialized
  exact first.unaryValue.functional second.unaryValue

theorem BitNotAssignmentApplies.excludes_invalid (applies : BitNotAssignmentApplies ty (some v) result)
    (bad : UnaryPrimitiveOperandInvalid .bitNot v) : False :=
  bad.excludes_value applies.unaryValue

private theorem modified_leaf {modify : Value → Prop}
    (update : ProjectionsUpdate (fun _ => modify) current path root) : ∃ leaf, modify leaf := by
  induction update with
  | leaf applied => exact ⟨_, applied⟩
  | indexFound _ _ _ ih | indexDefault _ _ _ _ ih | member _ _ _ ih | element _ _ _ ih => exact ih

theorem ResolvedPlaceWrites.modified_leaf {modify : Value → Prop}
    (write : ResolvedPlaceWrites (fun _ => modify) h target root after) : ∃ leaf, modify leaf := by
  cases write with | intro _ _ _ update _ => exact Dynamic.modified_leaf update

theorem ResolvedPlaceWrites.excludes_projectionFault {modify : Option Value → Value → Prop}
    (write : ResolvedPlaceWrites modify h target root after) (read : Heap.Reads h target.location cell)
    (initial : RootInitialValue cell start) (bad : ProjectionsFaults start target.projections reason) : False := by
  cases write with
  | intro other _ otherInitial update _ =>
    cases read.functional other
    cases initial.functional otherInitial
    exact bad.excludes_update update

theorem SourcePlaceResolves.valueType_eq (resolve : SourcePlaceResolves p c d s env h place target k) :
    target.valueType = place.type := by cases resolve <;> rfl

theorem SourcePlaceAssignment.intro_excludes_fault {target : ResolvedPlace}
    (resolveIH : ∀ {t k}, SourcePlaceResolves p c d s env h place t k → target = t ∧ targetHeap = k)
    (resolveSafe : ∀ {reason k}, ¬ SourcePlaceFaults p c d s env h place reason k)
    (rightIH : ∀ {v k}, ExpressionEvaluates p c d s env targetHeap rhs v k → right = v ∧ rhsHeap = k)
    (rightSafe : ∀ {reason k}, ¬ ExpressionFaults p c d s env targetHeap rhs reason k)
    (write : ResolvedPlaceWrites (fun _ => CompoundAssignmentApplies place.type op target.selected right)
      rhsHeap target root after)
    (fault : SourcePlaceAssignmentFaults p c d s env h place op rhs reason k) : False := by
  cases fault with
  | target bad => exact resolveSafe bad
  | rhs resolve bad =>
    obtain ⟨rfl, rfl⟩ := resolveIH resolve
    exact rightSafe bad
  | operands resolve evaluate _ _ _ _ bad | panic resolve evaluate _ _ _ _ bad =>
    obtain ⟨rfl, rfl⟩ := resolveIH resolve
    obtain ⟨rfl, rfl⟩ := rightIH evaluate
    obtain ⟨_, applies⟩ := write.modified_leaf
    first
    | exact applies.excludes_invalid bad
    | exact applies.excludes_panic (resolve.valueType_eq ▸ bad)
  | structuralUpdate resolve evaluate read _ initial bad =>
    obtain ⟨rfl, rfl⟩ := resolveIH resolve
    obtain ⟨rfl, rfl⟩ := rightIH evaluate
    exact write.excludes_projectionFault read initial bad

theorem SourcePlaceSnapshotUpdate.intro_excludes_bitNotFault {target : ResolvedPlace}
    (resolveIH : ∀ {t k}, SourcePlaceResolves p c d s env h place t k → target = t)
    (resolveSafe : ∀ {reason k}, ¬ SourcePlaceFaults p c d s env h place reason k)
    (write : ResolvedPlaceWrites (fun _ => BitNotAssignmentApplies place.type target.selected)
      targetHeap target root after)
    (fault : SourcePlaceBitNotFaults p c d s env h place reason k) : False := by
  cases fault with
  | target bad => exact resolveSafe bad
  | uninitialized resolve empty =>
    cases resolveIH resolve
    obtain ⟨_, applies⟩ := write.modified_leaf
    obtain ⟨v, selected⟩ := applies.initialized
    cases selected.symm.trans empty
  | operand resolve selected bad =>
    cases resolveIH resolve
    obtain ⟨_, applies⟩ := write.modified_leaf
    rw [selected] at applies
    exact applies.excludes_invalid bad

end Solcore.SourceSemantics.Dynamic
