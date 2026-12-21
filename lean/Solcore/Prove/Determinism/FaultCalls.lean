import Solcore.Prove.Determinism.FaultAdmission

namespace Solcore.Prove.Determinism.FaultCalls
open Frontend Frontend.SourceInference SourceSemantics SourceSemantics.Dynamic

theorem literal_available (frame : CoveredDispatch p c d) (lit : ResolvedIntegerLiteralConstructs c spelling res v)
    (bad : RequirementUnavailable c d res.requirement) : False := by
  have row : RequirementProves c res.requirement (ProgramSignatures.builtinIntPredicate res.targetType) := by
    cases lit <;> assumption
  obtain ⟨_, prod⟩ := RequirementProves.produces_of_covers frame.covers row
  exact prod.excludes_unavailable frame.ledger bad

/-- A requirement that proves a predicate under a covering dictionary is available. -/
theorem row_available (frame : CoveredDispatch p c d) {id : RequirementId} {goal : ProgramPredicate}
    (row : RequirementProves c id goal) (bad : RequirementUnavailable c d id) : False := by
  obtain ⟨_, prod⟩ := RequirementProves.produces_of_covers frame.covers row
  exact prod.excludes_unavailable frame.ledger bad

theorem method_available (ledger : RequirementIdsUnique c) (sel : MethodSelected p c d t m args ids body dict)
    (bad : RequirementListFaults c d ids failed) : False := by
  cases sel; expose_names
  cases selects
  cases bad with
  | head missing => exact RequirementProducesEvidence.excludes_unavailable ledger (by assumption) missing
  | tail _ missing => exact method_requirements.excludes_list_fault ledger missing

theorem int_available {id : RequirementId} (ledger : RequirementIdsUnique c) (sel : FromIntegerMethodSelected p c d id ty body dict)
    (bad : RequirementUnavailable c d id) : False := by
  cases sel; expose_names; cases selects
  exact RequirementProducesEvidence.excludes_unavailable ledger (by assumption) bad

theorem step_primitive (frame : CoveredDispatch p c d)
    (guard : ∀ b e, ¬ OperatorMethodSelected p c d "Coerce" "coerce" step.requirements b e)
    (applies : CoercionApplies c step x v) : NoFault (CoercionStepFaults p c d h step x) := by
  intro _ _ bad
  cases applies with | intro valid primitive =>
    cases bad with
    | method sel _ => exact guard _ _ sel
    | primitiveInput _ invalid _ => exact invalid.excludes_application ⟨_, primitive⟩
    | requirement fault =>
      cases valid with | intro _ req =>
        obtain ⟨_, prod⟩ := RequirementSequenceProves.produces_of_covers frame.covers req
        exact prod.excludes_list_fault frame.ledger fault

private theorem unary_names (a : UnaryTraitDispatch op t m) (b : UnaryTraitDispatch op t' m') : t = t' ∧ m = m' := by
  cases a <;> cases b <;> exact ⟨rfl, rfl⟩

theorem unary_method (cat : FaultCatalog p) (frame : CoveredDispatch p c d)
    (dispatch : UnaryTraitDispatch op t m) (sel : OperatorMethodSelected p c d t m ids body dict)
    (child : NoFault (BodyFaults p body dict h [x])) : NoFault (UnaryOperationFaults p c d h op ids x) := by
  intro _ _ bad; cases bad with
  | primitive => cases sel
  | requirement bad => exact method_available frame.ledger sel bad
  | method names other bad =>
    obtain ⟨rfl, rfl⟩ := unary_names dispatch names
    obtain ⟨rfl, rfl⟩ := MethodSelection.method_functional cat.selection frame.ledger sel other
    exact child bad

private theorem binary_names (a : BinaryTraitDispatch op t m) (b : BinaryTraitDispatch op t' m') : t = t' ∧ m = m' := by
  cases a <;> cases b <;> exact ⟨rfl, rfl⟩

theorem binary_method (cat : FaultCatalog p) (frame : CoveredDispatch p c d)
    (dispatch : BinaryTraitDispatch op t m) (sel : OperatorMethodSelected p c d t m ids body dict)
    (child : NoFault (BodyFaults p body dict h [x,y])) : NoFault (BinaryOperationFaults p c d h op ty ids x y) := by
  intro _ _ bad; cases bad with
  | primitive | panic => cases sel
  | requirement bad => exact method_available frame.ledger sel bad
  | method names other bad =>
    obtain ⟨rfl, rfl⟩ := binary_names dispatch names
    obtain ⟨rfl, rfl⟩ := MethodSelection.method_functional cat.selection frame.ledger sel other
    exact child bad

theorem step_method (cat : FaultCatalog p) (frame : CoveredDispatch p c d)
    (sel : OperatorMethodSelected p c d "Coerce" "coerce" step.requirements body dict)
    (child : NoFault (BodyFaults p body dict h [x])) : NoFault (CoercionStepFaults p c d h step x) := by
  intro _ _ bad; cases bad with
  | primitiveInput guard _ _ => exact guard _ _ sel
  | requirement bad => exact method_available frame.ledger sel bad
  | method other bad =>
    obtain ⟨rfl, rfl⟩ := MethodSelection.method_functional cat.selection frame.ledger sel other
    exact child bad

private theorem words_match (words : List Core.Word) :
    Forall₂ ValueRuntimeTypeMatches (words.map .word) (List.replicate words.length .word) := by
  induction words with
  | nil => exact .nil
  | cons w ws ih => exact .cons (ValueRuntimeType.word w).matches (by simpa using ih)

private theorem builtin_matches (a : BuiltinApplies fn vs v) : Forall₂ ValueRuntimeTypeMatches vs fn.parameterTypes := by
  cases a with
  | wordOpcode applies =>
    obtain ⟨words, _, rfl, len, _⟩ := wordOpcodeValue_inv applies
    simpa [BuiltinFunctionId.parameterTypes, ← len] using words_match words
  | _ => repeat' first | exact .nil | apply Forall₂.cons | exact .intro (.word _) rfl | exact .intro (.integer _) rfl

private theorem types_exclude (matched : Forall₂ ValueRuntimeTypeMatches vs types) (bad : ValuesFirstTypeMismatch vs types ex act) : False := by
  induction bad with
  | head typed ne => cases matched with | cons head _ => exact ne (head.agrees typed)
  | tail _ _ ih => cases matched with | cons _ tail => exact ih tail

theorem builtin (a : BuiltinApplies fn.id vs result) : NoFault (CallableFaults p c d ev h (.builtin fn) vs) := by
  intro _ _ bad; cases bad with
  | notCallable invalid => exact invalid trivial
  | builtinArity ne => exact ne a.argument_count.symm
  | builtinArgumentType _ wrong => exact types_exclude (builtin_matches a) wrong
  | builtinFaults faults => exact faults.excludes_applies a

theorem globalCall (catalog : ComparisonCatalog p) (inst : FunctionInstantiates p fn.instantiation b)
    (child : NoFault (BodyFaults p b fn.evidence h args)) : NoFault (CallableFaults p c d inv h (.global fn) args) := by
  intro _ _ bad; cases bad with
  | notCallable invalid => exact invalid trivial
  | globalSignatureMissing absent => cases inst with | intro sig _ id _ _ _ _ _ => exact absent _ sig id.symm
  | globalBodyMissing absent => cases inst with | intro _ defn id owner _ _ _ _ => exact absent _ defn (owner.trans id.symm)
  | globalArity other wrong => cases function_instance_eq catalog inst other; exact child (.arity wrong)
  | globalBody other ev bad => cases function_instance_eq catalog inst other; exact child (ev ▸ bad)

private theorem exit_excludes (ret : CallCases.ExitValue ctrl v)
    (escape : (∃ e, ctrl = .breaking e) ∨ (∃ e, ctrl = .continuing e)) : False := by
  rcases escape with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases ret

theorem closure (ext : MonoBindersExtend f.source.owner f.context f.parameters tys ctx)
    (copy : EnvironmentCopies f.source f.captured h captured copied) (alloc : BindersAllocate captured copied f.parameters args env bound)
    (exec : ComparedControl (FunctionStatementsExecute p ctx f.evidence f.source env bound f.body)
      (NoFaultFrom (FunctionStatementsFault p ctx f.evidence f.source env bound f.body)) final out k)
    (ret : CallCases.ExitValue out v) : NoFault (CallableFaults p c d inv h (.closure f) args) := by
  intro _ _ bad; cases bad with
  | notCallable invalid => exact invalid trivial
  | closureArity ne => exact ne alloc.length_eq
  | closureBody _ _ ext' snap alloc' bad | closureControlEscape _ _ ext' snap alloc' _ _ =>
    all_goals
      cases Dynamic.MonoBindersExtend.functional ext ext'
      obtain ⟨rfl, rfl⟩ := copy.functional snap
      obtain ⟨rfl, rfl⟩ := alloc.functional alloc'
    first | exact exec.safe (by assumption) | exact exit_excludes ret (by
      rw [(exec.agrees (by assumption)).2.1]; assumption)

theorem body (roots : StatementRoots b.source.roots ids) (ext : MonoBindersExtend b.source.owner b.context b.source.inputs tys ctx)
    (alloc : BindersAllocate [] h b.source.inputs args env bound)
    (exec : ComparedControl (FunctionStatementsExecute p ctx d b.source env bound ids)
      (NoFaultFrom (FunctionStatementsFault p ctx d b.source env bound ids)) final out k) (ret : CallCases.ExitValue out v) :
    NoFault (BodyFaults p b d h args) := by
  intro _ _ bad; cases bad with
  | arity ne => exact ne alloc.length_eq
  | statements roots' ext' alloc' _ | controlEscape roots' ext' alloc' _ _ =>
    cases roots_eq roots roots'
    cases Dynamic.MonoBindersExtend.functional ext ext'
    obtain ⟨rfl, rfl⟩ := alloc.functional alloc'
    first | exact exec.safe (by assumption) | exact exit_excludes ret (by
      rw [(exec.agrees (by assumption)).2.1]; assumption)

end Solcore.Prove.Determinism.FaultCalls
