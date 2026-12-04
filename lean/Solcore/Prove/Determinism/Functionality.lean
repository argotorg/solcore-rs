import Solcore.Prove.Determinism.CallCases
import Solcore.Prove.Determinism.ControlCases
import Solcore.Prove.Determinism.FormCases

/-! Equality of every success output, conditional on the four selection laws. -/
namespace Solcore.Prove.Determinism

open Frontend Frontend.SourceInference SourceSemantics SourceSemantics.Dynamic
variable {p : Program}

/-- A combine callback is single-valued at each captured snapshot and right operand. -/
def CombineFunctional (r : Option Value → Value → Value → Prop) : Prop :=
  ∀ old rhs v w, r old rhs v → r old rhs w → v = w

theorem CombineFunctional.compound : CombineFunctional (CompoundAssignmentApplies ty op) :=
  fun _ _ _ _ => CompoundAssignmentApplies.functional

theorem bitNotFunctional : LeafModificationFunctional (BitNotAssignmentApplies ty) :=
  fun _ _ _ => BitNotAssignmentApplies.functional

private theorem headers {i : StatementId} (src : sourceOK s) (mem : ContainsStatement s i n)
    (form : n.form = .forLoop init test post body) : init.all itemOK ∧ post.all itemOK := by
  have h := statementBinders_of_contains src mem
  rw [form] at h
  exact Bool.and_eq_true_iff.mp h

set_option maxHeartbeats 2400000 in
mutual
  theorem expression_functional (cat : ComparisonCatalog p) (laws : SelectionLaws p)
      (run : ExpressionEvaluates p c d s env h i v k) (f : RunFrame p c d s) (hp : heapOK h) :
      Agrees (ExpressionEvaluates p c d s env h i) v k :=
    match run with
    | .intro mem form path =>
      let a := form_preserves cat.bodies form f.source hp
      ExpressionCases.occurrence f.source mem form (form_functional cat laws form f hp (successForm_of_contains f.source mem))
        (path_functional cat laws path f.dispatch a.2 a.1)
    | .generalizedLocal mem form layout l r desc fields inst path =>
      ExpressionCases.generalized laws f hp mem form layout l r desc fields inst
        (path_functional cat laws path f.dispatch hp (generalized_value hp r desc _ _))
  termination_by structural run

  theorem form_functional (cat : ComparisonCatalog p) (laws : SelectionLaws p)
      (run : ExpressionFormEvaluates p c d s env h form ids path v k) (f : RunFrame p c d s) (hp : heapOK h)
      (ok : successFormOK form ids path) :
      Agrees (ExpressionFormEvaluates p c d s env h form ids path) v k :=
    match run with
    | .literal _ lit => by intro other; cases other with | literal _ b => exact ⟨lit.functional b, rfl⟩
    | .integerLiteral _ lit => by intro other; cases other with | integerLiteral _ b => exact ⟨lit.functional b, rfl⟩
    | .«local» _ l r _ val => ExpressionCases.localValue l r val
    | .localEmptyMapping _ l r _ ty empty w => ExpressionCases.emptyMapping l r ty empty w
    | .declaration layout _ prod => ExpressionCases.declaration f.ledger layout prod
    | .builtinFunction _ | .builtinBoolean _ | .proxy _ => by intro other; cases other; exact ⟨rfl, rfl⟩
    | .group _ child => by intro other; cases other with | group _ b => exact expression_functional cat laws child f hp b
    | .stringPrim _ args applies => ExpressionCases.stringPrim (expressions_functional cat laws args f hp) applies
    | .tuple _ args pack => by
      intro other
      cases other with
      | tuple _ b pack' =>
        obtain ⟨rfl, rfl⟩ := expressions_functional cat laws args f hp b
        exact ⟨pack.functional pack', rfl⟩
    | .unary layout child op =>
      let a := expression_preserves cat.bodies child f.source hp
      ExpressionCases.unary layout (expression_functional cat laws child f hp)
        (unary_functional cat laws op f.dispatch a.2 a.1)
    | .binaryShortCircuit _ child short _ =>
      fun other => ExpressionFormEvaluates.binaryShortCircuit_functional (expression_functional cat laws child f hp) short other
    | .binaryEvaluateRight layout left gate right op =>
      let a := expression_preserves cat.bodies left f.source hp
      let b := expression_preserves cat.bodies right f.source a.2
      ExpressionCases.strictBinary layout (expression_functional cat laws left f hp) gate
        (expression_functional cat laws right f a.2) (binary_functional cat laws op f.dispatch b.2 a.1 b.1)
    | .conditionalTrue _ test yes => ExpressionCases.conditional (flag := true) (expression_functional cat laws test f hp)
        (expression_functional cat laws yes f (expression_preserves cat.bodies test f.source hp).2)
    | .conditionalFalse _ test no => ExpressionCases.conditional (flag := false) (expression_functional cat laws test f hp)
        (expression_functional cat laws no f (expression_preserves cat.bodies test f.source hp).2)
    | .lambda _ snapshot => by
      intro other
      cases other with | lambda _ copy => obtain ⟨rfl, rfl⟩ := snapshot.functional copy; exact ⟨rfl, rfl⟩
    | .directCall _ _ _ _ valid args prod call =>
      let a := expressions_preserve cat.bodies args f.source hp
      ExpressionCases.direct laws f.dispatch valid ok (expressions_functional cat laws args f hp) prod
        (callable_functional cat laws call a.2 rfl a.1)
    | .builtinCall _ args call => by
      let a := expressions_preserve cat.bodies args f.source hp
      intro other
      cases other with
      | builtinCall _ args' call' =>
        obtain ⟨rfl, rfl⟩ := expressions_functional cat laws args f hp args'
        exact callable_functional cat laws call a.2 rfl a.1 call'
    | .indirectCall _ fn args before path after _ arity call =>
      let fnGood := expression_preserves cat.bodies fn f.source hp
      let argsGood := expressions_preserve cat.bodies args f.source fnGood.2
      let packed := (packed_values before).mp argsGood.1
      let conv := path_preserves cat.bodies path argsGood.2 packed
      ExpressionCases.indirect (expression_functional cat laws fn f hp) (expressions_functional cat laws args f fnGood.2)
        before (path_functional cat laws path f.dispatch argsGood.2 packed) after arity
        (fun other => callable_functional cat laws call conv.2 fnGood.1 ((packed_values after).mpr conv.1) other)
    | .constructor _ _ args => by
      intro other; cases other with
      | constructor _ _ b => obtain ⟨rfl, rfl⟩ := expressions_functional cat laws args f hp b; exact ⟨rfl, rfl⟩
    | .member _ base selected => by
      intro other; cases other with
      | member _ b sel =>
        obtain ⟨eq, rfl⟩ := expression_functional cat laws base f hp b
        cases eq; exact ⟨selected.functional sel, rfl⟩
    | .indexFound (base_evaluates := base) (index_evaluates := key) (lookup := look) .. =>
      ExpressionCases.index (expression_functional cat laws base f hp)
        (expression_functional cat laws key f (expression_preserves cat.bodies base f.source hp).2) (.inl look)
    | .indexDefault (base_evaluates := base) (index_evaluates := key) (absent := absent) (defaulted := val) .. =>
      ExpressionCases.index (expression_functional cat laws base f hp)
        (expression_functional cat laws key f (expression_preserves cat.bodies base f.source hp).2) (.inr ⟨absent, val⟩)
    | .newArray _ len _ zero alloc => ExpressionCases.newArray (expression_functional cat laws len f hp) zero alloc
    | .arrayLength _ base counted => ExpressionCases.length (expression_functional cat laws base f hp) counted
    | .arrayIndex _ base key read => ExpressionCases.arrayIndex (expression_functional cat laws base f hp)
        (expression_functional cat laws key f (expression_preserves cat.bodies base f.source hp).2) read
    | .arrayLiteral _ args alloc => ExpressionCases.arrayLiteral (expressions_functional cat laws args f hp) alloc
    | .arraySlice _ base bounds counted chosen _ _ => ExpressionCases.slice (expression_functional cat laws base f hp)
        (expressions_functional cat laws bounds f (expression_preserves cat.bodies base f.source hp).2) counted chosen
    | .toArray _ base copy alloc => ExpressionCases.copyArray (expression_functional cat laws base f hp) copy alloc
    | .elementRef _ base key _ _ => ExpressionCases.elementRef (expression_functional cat laws base f hp)
        (expression_functional cat laws key f (expression_preserves cat.bodies base f.source hp).2)
    | .memrefLoad _ ref read => ExpressionCases.load (expression_functional cat laws ref f hp) read
    | .memrefStore _ ref val read stored replace write => ExpressionCases.storeValue (expression_functional cat laws ref f hp)
        (expression_functional cat laws val f (expression_preserves cat.bodies ref f.source hp).2) read stored replace write
    | .methodCall layout args sel call =>
      let a := expressions_preserve cat.bodies args f.source hp
      ExpressionCases.methodCall cat laws f.dispatch layout (expressions_functional cat laws args f hp) sel
        (body_functional cat laws call (selected_frame cat.bodies sel) a.2 a.1)
    | .fromIntegerLiteralBuiltin _ a => ExpressionCases.literalBuiltin a
    | .fromIntegerLiteralMethod _ meaning guard sel call =>
      ExpressionCases.literalMethod laws f.dispatch meaning guard sel (body_functional cat laws call (fromInteger_frame cat.bodies sel) hp rfl)
  termination_by structural run

  theorem expressions_functional (cat : ComparisonCatalog p) (laws : SelectionLaws p)
      (run : ExpressionsEvaluate p c d s env h ids vs k) (f : RunFrame p c d s) (hp : heapOK h) :
      Agrees (ExpressionsEvaluate p c d s env h ids) vs k :=
    match run with
    | .nil => by intro other; cases other; exact ⟨rfl, rfl⟩
    | .cons head tail => by
      let a := expression_preserves cat.bodies head f.source hp
      intro other
      cases other with
      | cons b bs =>
        obtain ⟨rfl, rfl⟩ := expression_functional cat laws head f hp b
        obtain ⟨rfl, rfl⟩ := expressions_functional cat laws tail f a.2 bs
        exact ⟨rfl, rfl⟩
  termination_by structural run

  theorem projections_functional (cat : ComparisonCatalog p) (laws : SelectionLaws p)
      (run : SourceProjectionsEvaluate p c d s env h xs ys k) (f : RunFrame p c d s) (hp : heapOK h) :
      Agrees (SourceProjectionsEvaluate p c d s env h xs) ys k :=
    match run with
    | .nil => by intro other; cases other; exact ⟨rfl, rfl⟩
    | .member tail => by
      intro other; cases other with
      | member bs => obtain ⟨rfl, rfl⟩ := projections_functional cat laws tail f hp bs; exact ⟨rfl, rfl⟩
    | .index key tail => by
      let a := expression_preserves cat.bodies key f.source hp
      intro other; cases other with
      | index key' bs =>
        obtain ⟨rfl, rfl⟩ := expression_functional cat laws key f hp key'
        obtain ⟨rfl, rfl⟩ := projections_functional cat laws tail f a.2 bs
        exact ⟨rfl, rfl⟩
  termination_by structural run

  theorem place_functional (cat : ComparisonCatalog p) (laws : SelectionLaws p)
      (run : SourcePlaceResolves p c d s env h place t k) (f : RunFrame p c d s) (hp : heapOK h) :
      Agrees (SourcePlaceResolves p c d s env h place) t k :=
    match run with
    | .intro lookup _ xs read root sel =>
      CallCases.ordinaryPlace lookup xs (projections_functional cat laws xs f hp) read root sel
    | .element eq base ref index read root sel =>
      CallCases.elementPlace eq (place_functional cat laws base f hp) ref
        (expression_functional cat laws index f (place_preserves cat.bodies base f.source hp).2) read root sel
  termination_by structural run

  theorem assignment_functional (cat : ComparisonCatalog p) (laws : SelectionLaws p)
      (run : SourcePlaceAssignment p c d s op env h place rhs v k) (f : RunFrame p c d s) (hp : heapOK h)
      (unique : CombineFunctional op) : Agrees (SourcePlaceAssignment p c d s op env h place rhs) v k :=
    match run with
    | .intro resolve right write => fun other => SourcePlaceAssignment.intro_functional (place_functional cat laws resolve f hp)
        (expression_functional cat laws right f (place_preserves cat.bodies resolve f.source hp).2) (unique _ _) write other
  termination_by structural run

  theorem snapshot_functional (cat : ComparisonCatalog p) (laws : SelectionLaws p)
      (run : SourcePlaceSnapshotUpdate p c d s op env h place v k) (f : RunFrame p c d s) (hp : heapOK h)
      (unique : LeafModificationFunctional op) : Agrees (SourcePlaceSnapshotUpdate p c d s op env h place) v k :=
    match run with
    | .intro resolve write => fun other => SourcePlaceSnapshotUpdate.intro_functional (place_functional cat laws resolve f hp)
        (unique _) write other
  termination_by structural run

  theorem unary_functional (cat : ComparisonCatalog p) (laws : SelectionLaws p)
      (run : UnaryOperationApplies p c d h op ty ids x v k) (f : DispatchFrame p c d) (hp : heapOK h) (xok : valueOK x) :
      Agrees (UnaryOperationApplies p c d h op ty ids x) v k :=
    match run with
    | .primitive a => by
      intro other; cases other with
      | primitive b => exact ⟨a.functional b, rfl⟩
      | method _ sel _ => cases sel
    | .method dispatch sel call => CallCases.unaryMethod laws f dispatch sel
        (body_functional cat laws call (selected_frame cat.bodies sel) hp (values_cons.mpr ⟨xok, rfl⟩))
  termination_by structural run

  theorem binary_functional (cat : ComparisonCatalog p) (laws : SelectionLaws p)
      (run : BinaryOperationApplies p c d h op ty ids x y v k) (f : DispatchFrame p c d) (hp : heapOK h)
      (xok : valueOK x) (yok : valueOK y) : Agrees (BinaryOperationApplies p c d h op ty ids x y) v k :=
    match run with
    | .primitive a => by
      intro other; cases other with
      | primitive b => exact ⟨a.functional b, rfl⟩
      | method _ sel _ => cases sel
    | .method dispatch sel call => CallCases.binaryMethod laws f dispatch sel
        (body_functional cat laws call (selected_frame cat.bodies sel) hp (values_cons.mpr ⟨xok, values_cons.mpr ⟨yok, rfl⟩⟩))
  termination_by structural run

  theorem step_functional (cat : ComparisonCatalog p) (laws : SelectionLaws p)
      (run : CoercionStepExecutes p c d h step x v k) (f : DispatchFrame p c d) (hp : heapOK h) (xok : valueOK x) :
      Agrees (CoercionStepExecutes p c d h step x) v k :=
    match run with
    | .primitive guard a => by
      intro other; cases other with
      | primitive _ b => exact ⟨a.functional b, rfl⟩
      | method sel _ => exact (guard _ _ sel).elim
    | .method sel call => CallCases.stepMethod laws f sel
        (body_functional cat laws call (selected_frame cat.bodies sel) hp (values_cons.mpr ⟨xok, rfl⟩))
  termination_by structural run

  theorem path_functional (cat : ComparisonCatalog p) (laws : SelectionLaws p)
      (run : CoercionPathExecutes p c d h path x v k) (f : DispatchFrame p c d) (hp : heapOK h) (xok : valueOK x) :
      Agrees (CoercionPathExecutes p c d h path x) v k :=
    match run with
    | .nil => by intro other; cases other; exact ⟨rfl, rfl⟩
    | .cons head tail => by
      let a := step_preserves cat.bodies head hp xok
      intro other; cases other with
      | cons b rest =>
        obtain ⟨rfl, rfl⟩ := step_functional cat laws head f hp xok b
        exact path_functional cat laws tail f a.2 a.1 rest
  termination_by structural run

  /-- An indirect builtin call can leave its invocation dictionary unconstrained.
  Comparing even different invocation dictionaries covers that case. -/
  theorem callable_functional (cat : ComparisonCatalog p) (laws : SelectionLaws p)
      (run : CallableApplies p c d inv h fn args v k) (hp : heapOK h) (fnOK : valueOK fn) (vs : valuesOK args) :
      ∀ {inv'}, Agrees (CallableApplies p c d inv' h fn args) v k :=
    match run with
    | .builtin a => by intro other; cases other with | builtin b => exact ⟨a.functional b, rfl⟩
    | .global inst invEq _ call => by
      intro other
      cases other with
      | global inst' invEq' _ call' =>
        cases function_instance_eq cat inst inst'
        cases invEq.trans invEq'.symm
        exact body_functional cat laws call (function_frame cat.bodies inst) hp vs call'
    | .closure _ frame ext copy alloc exec ret =>
      let f := (closure_frame fnOK frame).bindInputs ext
      let valid := (Dynamic.MonoBindersExtend.runtimeContextFields ext).covers frame.evidence_covers
      CallCases.closure ext copy alloc (functionStatements_functional cat laws exec ⟨f, valid.1⟩
        (bind_heap alloc (copy_heap copy hp) vs)) (.of_return ret)
    | .closureUnit _ frame _ ext copy alloc exec fall =>
      let f := (closure_frame fnOK frame).bindInputs ext
      let valid := (Dynamic.MonoBindersExtend.runtimeContextFields ext).covers frame.evidence_covers
      CallCases.closure ext copy alloc (functionStatements_functional cat laws exec ⟨f, valid.1⟩
        (bind_heap alloc (copy_heap copy hp) vs)) (.of_fall fall)
  termination_by structural run

  theorem body_functional (cat : ComparisonCatalog p) (laws : SelectionLaws p) (run : BodyInvokes p b d h args v k)
      (frame : FrameAdmitted p b.context b.source) (hp : heapOK h) (vs : valuesOK args) : Agrees (BodyInvokes p b d h args) v k :=
    match run with
    | .returned covers roots ext alloc exec ret =>
      let valid := (Dynamic.MonoBindersExtend.runtimeContextFields ext).covers covers
      CallCases.body roots ext alloc (functionStatements_functional cat laws exec ⟨frame.bindInputs ext, valid.1⟩
        (bind_heap alloc hp vs)) (.of_return ret)
    | .unit covers _ roots ext alloc exec fall =>
      let valid := (Dynamic.MonoBindersExtend.runtimeContextFields ext).covers covers
      CallCases.body roots ext alloc (functionStatements_functional cat laws exec ⟨frame.bindInputs ext, valid.1⟩
        (bind_heap alloc hp vs)) (.of_fall fall)
  termination_by structural run

  theorem statement_functional (cat : ComparisonCatalog p) (laws : SelectionLaws p)
      (run : StatementExecutes p c d s env h i c' out k) (f : RunFrame p c d s) (hp : heapOK h) :
      AgreesFrom (StatementExecutes p c d s env h i) c' out k :=
    match run with
    | .letUninitialized mem form _ ext alloc => StatementCases.uninitialized (StatementCases.atForm f.source mem form) ext alloc
    | .letInitialized mem form eval mono ext alloc => StatementCases.initialized (StatementCases.atForm f.source mem form)
        mono (expression_functional cat laws eval f hp) ext alloc
    | .letInitializedGeneralized mem form copy cap poly ext alloc =>
      StatementCases.generalized f.source (StatementCases.atForm f.source mem form) poly copy cap ext alloc
    | .returnUnit mem form => StatementCases.returnUnit (StatementCases.atForm f.source mem form)
    | .returnValue mem form eval => StatementCases.returnValue (StatementCases.atForm f.source mem form)
        (expression_functional cat laws eval f hp)
    | .expression mem form eval => StatementCases.expression (StatementCases.atForm f.source mem form)
        (expression_functional cat laws eval f hp)
    | .assignValue mem form exec => StatementCases.assign (StatementCases.atForm f.source mem form)
        (assignment_functional cat laws exec f hp CombineFunctional.compound)
    | .assignBitNot mem form exec => StatementCases.bitNot (StatementCases.atForm f.source mem form)
        (snapshot_functional cat laws exec f hp bitNotFunctional)
    | .ifTrue mem form test exec => StatementCases.ifTrue (StatementCases.atForm f.source mem form)
        (expression_functional cat laws test f hp)
        (statements_functional cat laws exec f (expression_preserves cat.bodies test f.source hp).2)
    | .ifFalseWithoutElse mem form test => StatementCases.ifNoElse (StatementCases.atForm f.source mem form)
        (expression_functional cat laws test f hp)
    | .ifFalseWithElse mem form test exec => StatementCases.ifFalse (StatementCases.atForm f.source mem form)
        (expression_functional cat laws test f hp)
        (statements_functional cat laws exec f (expression_preserves cat.bodies test f.source hp).2)
    | .block mem form exec => StatementCases.block (StatementCases.atForm f.source mem form) (statements_functional cat laws exec f hp)
    | .matchArm mem form scr eval alloc sel beq veq ext bind exec =>
      let a := expression_preserves cat.bodies eval f.source hp
      let bound := bind_heap bind (alloc_heap alloc a.2 a.1) (veq.symm ▸ selected_values sel a.1 rfl)
      StatementCases.matchArm f.source (StatementCases.atForm f.source mem form) scr (expression_functional cat laws eval f hp)
        alloc sel (beq ▸ ext) (veq ▸ beq ▸ bind)
        (statements_functional cat laws exec (f.extend (Dynamic.BindersExtend.runtimeContextFields ext)) bound)
    | .matchDefault mem form scr eval alloc sel exec =>
      let a := expression_preserves cat.bodies eval f.source hp
      StatementCases.matchDefault f.source (StatementCases.atForm f.source mem form) scr (expression_functional cat laws eval f hp)
        alloc sel (statements_functional cat laws exec f (alloc_heap alloc a.2 a.1))
    | .matchNoBranch mem form scr eval alloc sel => StatementCases.matchNone f.source (StatementCases.atForm f.source mem form)
        scr (expression_functional cat laws eval f hp) alloc sel
    | .forLoop mem form init loop =>
      let items := headers f.source mem form
      let started := forItems_preserve cat.bodies init f.source hp items.1
      StatementCases.forStmt (StatementCases.atForm f.source mem form) (forItems_functional cat laws init f hp items.1)
        (forLoop_functional cat laws loop (f.extend started.1) started.2 items.2)
    | .whileLoop mem form loop => StatementCases.whileStmt (StatementCases.atForm f.source mem form)
        (while_functional cat laws loop f hp)
    | .breakStmt mem form => StatementCases.breakStmt (StatementCases.atForm f.source mem form)
    | .continueStmt mem form => StatementCases.continueStmt (StatementCases.atForm f.source mem form)
    | .assembly mem form exec => StatementCases.assembly (StatementCases.atForm f.source mem form) exec
  termination_by structural run

  theorem statements_functional (cat : ComparisonCatalog p) (laws : SelectionLaws p)
      (run : StatementsExecute p c d s env h ids c' out k) (f : RunFrame p c d s) (hp : heapOK h) :
      AgreesFrom (StatementsExecute p c d s env h ids) c' out k :=
    match run with
    | .nil => by intro other; cases other; exact ⟨rfl, rfl, rfl⟩
    | .cons head tail =>
      let a := statement_preserves cat.bodies head f.source hp
      ControlCases.sequence (statement_functional cat laws head f hp) (statements_functional cat laws tail (f.extend a.fields) a.heap)
    | .terminal head stop => ControlCases.terminal (statement_functional cat laws head f hp) stop
  termination_by structural run

  theorem functionStatements_functional (cat : ComparisonCatalog p) (laws : SelectionLaws p)
      (run : FunctionStatementsExecute p c d s env h ids c' out k) (f : RunFrame p c d s) (hp : heapOK h) :
      AgreesFrom (FunctionStatementsExecute p c d s env h ids) c' out k :=
    match run with
    | .nil => by intro other; cases other; exact ⟨rfl, rfl, rfl⟩
    | .tailExpression mem form eval => ControlCases.implicitReturn (StatementCases.atForm f.source mem form)
        (expression_functional cat laws eval f hp)
    | .singleton mem guard exec => ControlCases.singleton f.source mem guard (statement_functional cat laws exec f hp)
    | .cons head tail =>
      let a := statement_preserves cat.bodies head f.source hp
      ControlCases.functionSequence (statement_functional cat laws head f hp)
        (functionStatements_functional cat laws tail (f.extend a.fields) a.heap)
    | .terminal head stop => ControlCases.functionTerminal (statement_functional cat laws head f hp) stop
  termination_by structural run

  theorem forItem_functional (cat : ComparisonCatalog p) (laws : SelectionLaws p)
      (run : ForItemExecutes p c d s env h item c' env' k) (f : RunFrame p c d s) (hp : heapOK h) :
      AgreesFrom (ForItemExecutes p c d s env h item) c' env' k :=
    match run with
    | .letUninitialized _ ext alloc => by
      intro other; cases other with
      | letUninitialized _ ext' alloc' =>
        obtain ⟨rfl, rfl⟩ := alloc.functional alloc'; exact ⟨Dynamic.BinderExtends.functional ext ext', rfl, rfl⟩
    | .letInitialized eval mono ext alloc => by
      intro other; cases other with
      | letInitialized b _ ext' alloc' =>
        obtain ⟨rfl, rfl⟩ := expression_functional cat laws eval f hp b
        obtain ⟨rfl, rfl⟩ := alloc.functional alloc'; exact ⟨Dynamic.BinderExtends.functional ext ext', rfl, rfl⟩
      | letInitializedGeneralized _ _ poly _ _ => exact (poly mono).elim
    | .letInitializedGeneralized copy cap poly ext alloc => by
      intro other; cases other with
      | letInitialized _ mono _ _ => exact (poly mono).elim
      | letInitializedGeneralized copy' cap' _ ext' alloc' =>
        obtain ⟨rfl, rfl⟩ := copy.functional copy'
        cases captured_eq f.source cap cap'
        obtain ⟨rfl, rfl⟩ := alloc.functional alloc'; exact ⟨Dynamic.BinderExtends.functional ext ext', rfl, rfl⟩
    | .expression eval => by
      intro other; cases other with | expression b => exact ⟨rfl, rfl, (expression_functional cat laws eval f hp b).2⟩
    | .assignValue exec => by
      intro other; cases other with
      | assignValue b => exact ⟨rfl, rfl, (assignment_functional cat laws exec f hp CombineFunctional.compound b).2⟩
    | .assignBitNot exec => by
      intro other; cases other with
      | assignBitNot b => exact ⟨rfl, rfl, (snapshot_functional cat laws exec f hp bitNotFunctional b).2⟩
  termination_by structural run

  theorem forItems_functional (cat : ComparisonCatalog p) (laws : SelectionLaws p)
      (run : ForItemsExecute p c d s env h items c' env' k) (f : RunFrame p c d s) (hp : heapOK h) (checked : items.all itemOK) :
      AgreesFrom (ForItemsExecute p c d s env h items) c' env' k :=
    match run with
    | .nil => by intro other; cases other; exact ⟨rfl, rfl, rfl⟩
    | .cons head tail => by
      let checks := Bool.and_eq_true_iff.mp checked
      let a := forItem_preserves cat.bodies head f.source hp checks.1
      intro other; cases other with
      | cons b bs =>
        obtain ⟨rfl, rfl, rfl⟩ := forItem_functional cat laws head f hp b
        exact forItems_functional cat laws tail (f.extend a.1) a.2 checks.2 bs
  termination_by structural run

  theorem while_functional (cat : ComparisonCatalog p) (laws : SelectionLaws p)
      (run : WhileExecutes p c d s env h test ids c' out k) (f : RunFrame p c d s) (hp : heapOK h) :
      AgreesFrom (WhileExecutes p c d s env h test ids) c' out k :=
    match run with
    | .done eval => ControlCases.whileDone (expression_functional cat laws eval f hp)
    | .nextFallthrough eval body next =>
      let mid := (expression_preserves cat.bodies eval f.source hp).2
      ControlCases.whileNext (expression_functional cat laws eval f hp) (statements_functional cat laws body f mid) .fall
        (while_functional cat laws next f (statements_preserve cat.bodies body f.source mid).heap)
    | .nextContinue eval body next =>
      let mid := (expression_preserves cat.bodies eval f.source hp).2
      ControlCases.whileNext (expression_functional cat laws eval f hp) (statements_functional cat laws body f mid) .next
        (while_functional cat laws next f (statements_preserve cat.bodies body f.source mid).heap)
    | .breaks eval body => ControlCases.whileExit (expression_functional cat laws eval f hp)
        (statements_functional cat laws body f (expression_preserves cat.bodies eval f.source hp).2) .breaks
    | .returns eval body => ControlCases.whileExit (expression_functional cat laws eval f hp)
        (statements_functional cat laws body f (expression_preserves cat.bodies eval f.source hp).2) .returns
  termination_by structural run

  theorem forLoop_functional (cat : ComparisonCatalog p) (laws : SelectionLaws p)
      (run : ForLoopExecutes p c d s env h test post ids c' out k) (f : RunFrame p c d s) (hp : heapOK h)
      (items : post.all itemOK) : AgreesFrom (ForLoopExecutes p c d s env h test post ids) c' out k :=
    match run with
    | .done eval => ControlCases.forDone (expression_functional cat laws eval f hp)
    | .nextFallthrough eval body step next =>
      let mid := (expression_preserves cat.bodies eval f.source hp).2
      let bodyHeap := (statements_preserve cat.bodies body f.source mid).heap
      ControlCases.forNext (expression_functional cat laws eval f hp) (statements_functional cat laws body f mid) .fall
        (forItems_functional cat laws step f bodyHeap items)
        (forLoop_functional cat laws next f (forItems_preserve cat.bodies step f.source bodyHeap items).2 items)
    | .nextContinue eval body step next =>
      let mid := (expression_preserves cat.bodies eval f.source hp).2
      let bodyHeap := (statements_preserve cat.bodies body f.source mid).heap
      ControlCases.forNext (expression_functional cat laws eval f hp) (statements_functional cat laws body f mid) .next
        (forItems_functional cat laws step f bodyHeap items)
        (forLoop_functional cat laws next f (forItems_preserve cat.bodies step f.source bodyHeap items).2 items)
    | .breaks eval body => ControlCases.forExit (expression_functional cat laws eval f hp)
        (statements_functional cat laws body f (expression_preserves cat.bodies eval f.source hp).2) .breaks
    | .returns eval body => ControlCases.forExit (expression_functional cat laws eval f hp)
        (statements_functional cat laws body f (expression_preserves cat.bodies eval f.source hp).2) .returns
  termination_by structural run
end

theorem program_functional (cat : ComparisonCatalog p) (laws : SelectionLaws p)
    (run : ProgramEvaluates p entry h v k) (hp : heapOK h) (vs : valuesOK entry.arguments) :
    Agrees (ProgramEvaluates p entry h) v k := by
  intro _ _ other
  cases run with
  | run _ entry₁ body =>
    cases other with
    | run _ entry₂ body' =>
      cases function_instance_eq cat entry₁.instantiates entry₂.instantiates
      exact body_functional cat laws body (function_frame cat.bodies entry₁.instantiates) hp vs body'

end Solcore.Prove.Determinism
