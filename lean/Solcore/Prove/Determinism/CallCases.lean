import Solcore.Prove.Determinism.ExpressionCases

/-! Comparing place resolution, dispatch and invocation at a shared input. -/
namespace Solcore.Prove.Determinism.CallCases

open Frontend Frontend.SourceInference SourceSemantics SourceSemantics.Dynamic

private theorem asProjections (run : SourceProjectionsEvaluate p c d s env h xs ys k) :
    ProjectionsEvaluate (ExpressionEvaluates p c d s) env h xs ys k :=
  match run with
  | .nil => .nil
  | .member tail => .member (asProjections tail)
  | .index key tail => .index key (asProjections tail)
termination_by structural run

theorem ordinaryPlace (lookup : Environment.LooksUp env place.root loc)
    (projs : SourceProjectionsEvaluate p c d s env h place.projections xs k)
    (projIH : Agrees (SourceProjectionsEvaluate p c d s env h place.projections) xs k)
    (read : Heap.Reads k loc cell) (root : RootInitialValue cell v) (select : ProjectionsRead v xs leaf) :
    Agrees (SourcePlaceResolves p c d s env h place) ⟨loc, cell.type, place.type, xs, leaf⟩ k := by
  intro _ _ other
  cases other with
  | intro lookup' _ projs' read' root' select' =>
    cases lookup.functional lookup'
    obtain ⟨rfl, rfl⟩ := projIH projs'
    cases read.functional read'; cases root.functional root'; cases select.functional select'
    exact ⟨rfl, rfl⟩
  | element eq => exact (ProjectionsEvaluate.no_element (eq ▸ asProjections projs)).elim

theorem elementPlace (eq : place.projections = leading ++ [.element i])
    (baseIH : Agrees (SourcePlaceResolves p c d s env h
      {place with projections := leading, type := .array place.type}) target mid)
    (ref : target.selected = some (.arrayRef elem loc))
    (indexIH : Agrees (ExpressionEvaluates p c d s env mid i) (.word pos) k)
    (read : Heap.Reads k loc cell) (root : RootInitialValue cell (some (.arrayObject elem vals)))
    (select : ValueAt vals pos.val v) :
    Agrees (SourcePlaceResolves p c d s env h place) ⟨loc, cell.type, place.type, [.element pos.val], some v⟩ k := by
  intro _ _ other
  cases other with
  | intro _ _ projs => exact (ProjectionsEvaluate.no_element (eq ▸ asProjections projs)).elim
  | element eq' base ref' index read' root' select' =>
    obtain ⟨rfl, indices⟩ := List.append_inj' (eq.symm.trans eq') rfl
    cases indices
    obtain ⟨rfl, rfl⟩ := baseIH base
    cases ref.symm.trans ref'
    obtain ⟨words, rfl⟩ := indexIH index
    cases words; cases read.functional read'; cases root.functional root'; cases select.functional select'
    exact ⟨rfl, rfl⟩

theorem unaryMethod (laws : SelectionLaws p) (frame : DispatchFrame p c d)
    (dispatch : UnaryTraitDispatch op t m) (sel : OperatorMethodSelected p c d t m ids b e)
    (ih : Agrees (BodyInvokes p b e h [x]) v k) : Agrees (UnaryOperationApplies p c d h op ty ids x) v k := by
  intro _ _ other
  cases other with
  | primitive => cases sel
  | method dispatch' sel' body =>
    have names {t' m'} (z : UnaryTraitDispatch op t' m') : t = t' ∧ m = m' := by
      cases dispatch <;> cases z <;> exact ⟨rfl, rfl⟩
    obtain ⟨rfl, rfl⟩ := names dispatch'
    obtain ⟨rfl, rfl⟩ := laws.method frame sel sel'
    exact ih body

theorem binaryMethod (laws : SelectionLaws p) (frame : DispatchFrame p c d)
    (dispatch : BinaryTraitDispatch op t m) (sel : OperatorMethodSelected p c d t m ids b e)
    (ih : Agrees (BodyInvokes p b e h [x, y]) v k) : Agrees (BinaryOperationApplies p c d h op ty ids x y) v k := by
  intro _ _ other
  cases other with
  | primitive => cases sel
  | method dispatch' sel' body =>
    have names {t' m'} (z : BinaryTraitDispatch op t' m') : t = t' ∧ m = m' := by
      cases dispatch <;> cases z <;> exact ⟨rfl, rfl⟩
    obtain ⟨rfl, rfl⟩ := names dispatch'
    obtain ⟨rfl, rfl⟩ := laws.method frame sel sel'
    exact ih body

theorem stepMethod (laws : SelectionLaws p) (frame : DispatchFrame p c d)
    (sel : OperatorMethodSelected p c d "Coerce" "coerce" step.requirements b e)
    (ih : Agrees (BodyInvokes p b e h [x]) v k) : Agrees (CoercionStepExecutes p c d h step x) v k := by
  intro _ _ other
  cases other with
  | primitive guard _ => exact (guard _ _ sel).elim
  | method sel' body =>
    obtain ⟨rfl, rfl⟩ := laws.method frame sel sel'
    exact ih body

/-- The two ways a successful function statement list supplies a call result. -/
inductive ExitValue : ControlOutcome → Value → Prop where
  | returned : ExitValue (.returned v) v
  | unit : ExitValue (.fallthrough env) .unit

theorem ExitValue.of_return (eq : out = .returned v) : ExitValue out v := eq ▸ .returned
theorem ExitValue.of_fall (eq : ∃ env, out = .fallthrough env) : ExitValue out .unit := by
  obtain ⟨_, rfl⟩ := eq; exact .unit

private theorem ExitValue.unique (a : ExitValue out v) (b : ExitValue out w) : v = w := by cases a <;> cases b <;> rfl

theorem closure (ext : MonoBindersExtend f.source.owner f.context f.parameters tys ctx)
    (copy : EnvironmentCopies f.source f.captured h captured copied)
    (alloc : BindersAllocate captured copied f.parameters args env bound)
    (execIH : AgreesFrom (FunctionStatementsExecute p ctx f.evidence f.source env bound f.body) final out k)
    (ret : ExitValue out v) : Agrees (CallableApplies p c d inv h (.closure f) args) v k := by
  intro _ _ other
  cases other with
  | closure _ _ ext' copy' alloc' exec ret' | closureUnit _ _ _ ext' copy' alloc' exec ret' =>
    cases Dynamic.MonoBindersExtend.functional ext ext'
    obtain ⟨rfl, rfl⟩ := copy.functional copy'
    obtain ⟨rfl, rfl⟩ := alloc.functional alloc'
    obtain ⟨_, rfl, rfl⟩ := execIH exec
    exact ⟨ret.unique (by first | exact .of_return ret' | exact .of_fall ret'), rfl⟩

theorem body (roots : StatementRoots b.source.roots ids) (ext : MonoBindersExtend b.source.owner b.context b.source.inputs tys ctx)
    (alloc : BindersAllocate [] h b.source.inputs args env bound)
    (execIH : AgreesFrom (FunctionStatementsExecute p ctx d b.source env bound ids) final out k)
    (ret : ExitValue out v) : Agrees (BodyInvokes p b d h args) v k := by
  intro _ _ other
  cases other with
  | returned _ roots' ext' alloc' exec ret' | unit _ _ roots' ext' alloc' exec ret' =>
    cases roots_eq roots roots'
    cases Dynamic.MonoBindersExtend.functional ext ext'
    obtain ⟨rfl, rfl⟩ := alloc.functional alloc'
    obtain ⟨_, rfl, rfl⟩ := execIH exec
    exact ⟨ret.unique (by first | exact .of_return ret' | exact .of_fall ret'), rfl⟩

end Solcore.Prove.Determinism.CallCases
