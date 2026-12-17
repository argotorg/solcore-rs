import Solcore.Prove.Determinism.FaultControl
import Solcore.Prove.Determinism.FaultForms
import Solcore.Prove.Determinism.FaultPlaces

/-! Induction on success. D4 aligns the shared successful prefixes; D3 admits their outputs. -/
namespace Solcore.Prove.Determinism

open Frontend Frontend.SourceInference SourceSemantics SourceSemantics.Dynamic
variable {p : Program}
local instance : FormAdmission := .withFaults

private theorem forHeaders (src : sourceOK s) (mem : ContainsStatement s i n)
    (eq : n.form = .forLoop init test post body) : init.all itemOK ∧ post.all itemOK := by
  have good := statementBinders_of_contains src mem
  rw [eq] at good
  exact Bool.and_eq_true_iff.mp good

local macro "faultCases" : tactic =>
  `(tactic| (intros; rename_i competitor; cases competitor <;> expose_names))

set_option maxHeartbeats 2400000 in
mutual
  theorem expression_determines (cat : FaultCatalog p)
      (run : ExpressionEvaluates p c d s env h i v k) (f : CoveredFrame p c d s) (hp : heapOK h) :
      Compared (ExpressionEvaluates p c d s env h i) (ExpressionFaults p c d s env h i) v k :=
    { agrees := expression_functional cat.success run f.success (heapOK_success hp)
      safe := match run with
        | .intro mem raw path =>
          let a := form_preserves cat.bodies raw f.source hp
          FaultExpressions.occurrence f.source mem raw (form_determines cat raw f hp (admittedForm_of_contains f.source mem))
            (path_determines cat path f.dispatch a.2 a.1).safe
        | .generalizedLocal mem shape layout l r desc _ inst path =>
          FaultExpressions.generalized f hp mem shape layout l r desc inst
            (path_determines cat path f.dispatch hp (generalized_value hp r desc _ _)).safe }
  termination_by structural run

  theorem form_determines (cat : FaultCatalog p)
      (run : ExpressionFormEvaluates p c d s env h form ids path v k) (f : CoveredFrame p c d s) (hp : heapOK h)
      (ok : faultFormOK form ids path) :
      Compared (ExpressionFormEvaluates p c d s env h form ids path) (ExpressionFormFaults p c d s env h form ids path) v k :=
    { agrees := form_functional cat.success run f.success (heapOK_success hp) (admittedForm_success (policy := .withFaults) ok)
      safe := match run with
        | .literal .. | .builtinFunction .. | .builtinBoolean .. | .proxy .. | .lambda .. => by faultCases
        | .integerLiteral _ lit => by faultCases; exact FaultCalls.literal_available f.dispatch lit fault
        | .«local» _ l r _ val => FaultExpressions.localRead l r (.inl ⟨_, val⟩)
        | .localEmptyMapping _ l r _ ty _ _ => FaultExpressions.localRead l r (.inr ⟨_, _, ty⟩)
        | .declaration layout _ prod => by
          faultCases; cases owned_eq layout (by assumption); exact prod.excludes_list_fault f.ledger fault
        | .group _ child => by faultCases; exact (expression_determines cat child f hp).safe fault
        | .stringPrim _ args applies =>
          FaultForms.stringPrim_not_fault (expressions_determines cat args f hp) applies
        | .tuple _ args _ => by faultCases; exact (expressions_determines cat args f hp).safe fault
        | .unary layout child op =>
          let a := expression_preserves cat.bodies child f.source hp
          FaultForms.unary layout (expression_determines cat child f hp) (unary_determines cat op f.dispatch a.2 a.1).safe
        | .binaryShortCircuit _ child short _ =>
          let left := expression_determines cat child f hp
          fun bad => ExpressionFormEvaluates.binaryShortCircuit_excludes_fault (fun other => (left.agrees other).1) left.safe short bad
        | .binaryEvaluateRight layout left gate right op =>
          let a := expression_preserves cat.bodies left f.source hp
          let b := expression_preserves cat.bodies right f.source a.2
          FaultForms.binary layout (expression_determines cat left f hp) gate
            (expression_determines cat right f a.2) (binary_determines cat op f.dispatch b.2 a.1 b.1).safe
        | .conditionalTrue _ test yes => FaultForms.conditional true (expression_determines cat test f hp)
            (expression_determines cat yes f (expression_preserves cat.bodies test f.source hp).2).safe
        | .conditionalFalse _ test no => FaultForms.conditional false (expression_determines cat test f hp)
            (expression_determines cat no f (expression_preserves cat.bodies test f.source hp).2).safe
        | .directCall mem _ _ _ _ args prod call =>
          let a := expressions_preserve cat.bodies args f.source hp
          FaultExpressions.direct f.dispatch ok mem (expressions_determines cat args f hp) prod
            (callable_determines cat call a.2 rfl a.1).safe
        | .builtinCall _ args call => by
          let a := expressions_preserve cat.bodies args f.source hp
          let children := expressions_determines cat args f hp
          faultCases
          case builtinArguments => exact children.safe fault
          case builtinApply =>
            obtain ⟨rfl, rfl⟩ := children.agrees arguments_evaluate
            exact (callable_determines cat call a.2 rfl a.1).safe fault
        | .indirectCall _ fn args before path after srcArity arity call =>
          let fnGood := expression_preserves cat.bodies fn f.source hp
          let argsGood := expressions_preserve cat.bodies args f.source fnGood.2
          let packed := (packed_values before).mp argsGood.1
          let conv := path_preserves cat.bodies path argsGood.2 packed
          FaultExpressions.indirect (expression_determines cat fn f hp) (FaultExpressions.callable_shape call)
            (expressions_determines cat args f fnGood.2) before (path_determines cat path f.dispatch argsGood.2 packed)
            after srcArity arity (fun bad => (callable_determines cat call conv.2 fnGood.1 ((packed_values after).mpr conv.1)).safe bad)
        | .constructor _ valid args => by
          faultCases
          case constructorArgument => exact (expressions_determines cat args f hp).safe fault
          case constructorMetadata => exact CoreLowering.CompatibleExpressionConstructors.metadata_fault_excluded valid fault
        | .member _ base atIndex => FaultForms.member (expression_determines cat base f hp) atIndex
        | .indexFound (base_evaluates := base) (index_evaluates := key) (key_type := guard) (lookup := look) .. =>
          FaultForms.mappingIndex (expression_determines cat base f hp)
            (expression_determines cat key f (expression_preserves cat.bodies base f.source hp).2) guard (.inl look)
        | .indexDefault (base_evaluates := base) (index_evaluates := key) (key_type := guard)
            (defaulted := val) .. =>
          FaultForms.mappingIndex (expression_determines cat base f hp)
            (expression_determines cat key f (expression_preserves cat.bodies base f.source hp).2) guard (.inr val)
        | .newArray _ len fits _ _ => FaultForms.newArray (expression_determines cat len f hp) fits
        | .arrayLength _ base _ => by faultCases; exact (expression_determines cat base f hp).safe fault
        | .arrayIndex _ base key read => FaultForms.arrayIndex (expression_determines cat base f hp)
            (expression_determines cat key f (expression_preserves cat.bodies base f.source hp).2) read
        | .arrayLiteral _ args _ => by faultCases; exact (expressions_determines cat args f hp).safe fault
        | .arraySlice _ base bounds count chosen ordered within => FaultForms.slice (expression_determines cat base f hp)
            (expressions_determines cat bounds f (expression_preserves cat.bodies base f.source hp).2) count chosen ordered within
        | .toArray _ base _ _ => by faultCases; exact (expression_determines cat base f hp).safe fault
        | .elementRef _ base key counted within => FaultForms.elementRef (expression_determines cat base f hp)
            (expression_determines cat key f (expression_preserves cat.bodies base f.source hp).2) counted within
        | .memrefLoad _ ref _ => by faultCases; exact (expression_determines cat ref f hp).safe fault
        | .memrefStore _ ref val _ _ _ _ => by
          let base := expression_determines cat ref f hp
          let mid := (expression_preserves cat.bodies ref f.source hp).2
          faultCases
          case memrefStoreReference => exact base.safe fault
          case memrefStoreValue =>
            cases (base.agrees reference_evaluates).2
            exact (expression_determines cat val f mid).safe fault
        | .methodCall layout args sel call =>
          let a := expressions_preserve cat.bodies args f.source hp
          FaultExpressions.methodCall cat f.dispatch layout (expressions_determines cat args f hp) sel
            (body_determines cat call (selected_frame cat.bodies sel) a.2 a.1).safe
        | .fromIntegerLiteralBuiltin _ lit => by
          faultCases
          case fromIntegerRequirement => exact FaultCalls.literal_available f.dispatch lit fault
          case fromIntegerBody => exact target lit.valid.target_supported
        | .fromIntegerLiteralMethod _ meaning _ _ sel call => FaultExpressions.integerMethod cat f.dispatch meaning sel
            (body_determines cat call (fromInteger_frame cat.bodies sel) hp rfl).safe
        | .fromIntegerLiteralConstant _ _ constant_eq _ => by
          faultCases <;> (rw [constant_eq] at runtime; cases runtime)
        | .fromIntegerBuiltin lay arg row converts => by
          let base := expression_determines cat arg f hp
          faultCases
          case fromIntegerArgument => exact base.safe fault
          case fromIntegerUnavailable =>
            cases owned_eq lay layout
            exact FaultCalls.row_available f.dispatch row fault
          case fromIntegerMethodBody => exact target_kind (integerConversion?_carrier converts)
        | .fromIntegerMethod layout arg _ sel call =>
          FaultExpressions.fromIntegerMethod cat f.dispatch layout (expression_determines cat arg f hp)
            sel (body_determines cat call (fromInteger_frame cat.bodies sel)
              (expression_preserves cat.bodies arg f.source hp).2 rfl).safe }
  termination_by structural run

  theorem expressions_determines (cat : FaultCatalog p)
      (run : ExpressionsEvaluate p c d s env h ids vs k) (f : CoveredFrame p c d s) (hp : heapOK h) :
      Compared (ExpressionsEvaluate p c d s env h ids) (ExpressionsFault p c d s env h ids) vs k :=
    { agrees := expressions_functional cat.success run f.success (heapOK_success hp)
      safe := match run with
        | .nil => by faultCases
        | .cons a rest => by
          let first := expression_determines cat a f hp
          faultCases
          case head => exact first.safe fault
          case tail =>
            cases (first.agrees head).2
            exact (expressions_determines cat rest f (expression_preserves cat.bodies a f.source hp).2).safe fault }
  termination_by structural run

  theorem projections_determines (cat : FaultCatalog p)
      (run : SourceProjectionsEvaluate p c d s env h xs ys k) (f : CoveredFrame p c d s) (hp : heapOK h) :
      Compared (SourceProjectionsEvaluate p c d s env h xs) (SourceProjectionsFault p c d s env h xs) ys k :=
    { agrees := projections_functional cat.success run f.success (heapOK_success hp)
      safe := match run with
        | .nil => by faultCases
        | .member tail => by faultCases; exact (projections_determines cat tail f hp).safe fault
        | .index key rest => by
          let first := expression_determines cat key f hp
          faultCases
          case indexHead => exact first.safe fault
          case indexTail =>
            cases (first.agrees head).2
            exact (projections_determines cat rest f (expression_preserves cat.bodies key f.source hp).2).safe fault }
  termination_by structural run

  theorem place_determines (cat : FaultCatalog p)
      (run : SourcePlaceResolves p c d s env h place t k) (f : CoveredFrame p c d s) (hp : heapOK h) :
      Compared (SourcePlaceResolves p c d s env h place) (SourcePlaceFaults p c d s env h place) t k :=
    { agrees := place_functional cat.success run f.success (heapOK_success hp)
      safe := match run with
        | .intro lookup initial xs read root sel =>
          FaultPlaces.ordinary lookup initial xs (projections_determines cat xs f hp) read root sel
        | .element eq base ref index read root sel => FaultPlaces.element eq (place_determines cat base f hp) ref
            (expression_determines cat index f (place_preserves cat.bodies base f.source hp).2) read root sel }
  termination_by structural run

  theorem assignment_determines (cat : FaultCatalog p)
      (run : SourcePlaceAssignment p c d s combine env h place rhs v k) (f : CoveredFrame p c d s) (hp : heapOK h)
      (op : Syntax.ValueAssignOp) (opEq : combine = CompoundAssignmentApplies place.type op) :
      Compared (SourcePlaceAssignment p c d s combine env h place rhs) (SourcePlaceAssignmentFaults p c d s env h place op rhs) v k :=
    { agrees := assignment_functional cat.success run f.success (heapOK_success hp) (by rw [opEq]; exact CombineFunctional.compound)
      safe := match run with
        | .intro resolve right write =>
          let target := place_determines cat resolve f hp
          let rhs := expression_determines cat right f (place_preserves cat.bodies resolve f.source hp).2
          fun bad => SourcePlaceAssignment.intro_excludes_fault target.agrees target.safe rhs.agrees rhs.safe (opEq ▸ write) bad }
  termination_by structural run

  theorem snapshot_determines (cat : FaultCatalog p)
      (run : SourcePlaceSnapshotUpdate p c d s updateLeaf env h place v k) (f : CoveredFrame p c d s) (hp : heapOK h)
      (opEq : updateLeaf = BitNotAssignmentApplies place.type) :
      Compared (SourcePlaceSnapshotUpdate p c d s updateLeaf env h place) (SourcePlaceBitNotFaults p c d s env h place) v k :=
    { agrees := snapshot_functional cat.success run f.success (heapOK_success hp) (by rw [opEq]; exact bitNotFunctional)
      safe := match run with
        | .intro resolve write =>
          let target := place_determines cat resolve f hp
          fun bad => SourcePlaceSnapshotUpdate.intro_excludes_bitNotFault (fun other => (target.agrees other).1) target.safe (opEq ▸ write) bad }
  termination_by structural run

  theorem unary_determines (cat : FaultCatalog p)
      (run : UnaryOperationApplies p c d h op ty ids x v k) (f : CoveredDispatch p c d) (hp : heapOK h) (xok : valueOK x) :
      Compared (UnaryOperationApplies p c d h op ty ids x) (UnaryOperationFaults p c d h op ids x) v k :=
    { agrees := unary_functional cat.success run f.success (heapOK_success hp) (valueOK_success x xok)
      safe := match run with
        | .primitive a => by
          faultCases
          case primitive => exact invalid.excludes_value a
          case requirement => cases fault
          case method => cases selected
        | .method dispatch sel call => FaultCalls.unary_method cat f dispatch sel
            (body_determines cat call (selected_frame cat.bodies sel) hp (values_cons.mpr ⟨xok, rfl⟩)).safe }
  termination_by structural run

  theorem binary_determines (cat : FaultCatalog p)
      (run : BinaryOperationApplies p c d h op ty ids x y v k) (f : CoveredDispatch p c d) (hp : heapOK h)
      (xok : valueOK x) (yok : valueOK y) :
      Compared (BinaryOperationApplies p c d h op ty ids x y) (BinaryOperationFaults p c d h op ty ids x y) v k :=
    { agrees := binary_functional cat.success run f.success (heapOK_success hp) (valueOK_success x xok) (valueOK_success y yok)
      safe := match run with
        | .primitive a => by
          faultCases
          case primitive => exact invalid.excludes_value a
          case panic => exact panics.excludes_value a
          case requirement => cases fault
          case method => cases selected
        | .method dispatch sel call => FaultCalls.binary_method cat f dispatch sel
            (body_determines cat call (selected_frame cat.bodies sel) hp (values_cons.mpr ⟨xok, values_cons.mpr ⟨yok, rfl⟩⟩)).safe }
  termination_by structural run

  theorem step_determines (cat : FaultCatalog p)
      (run : CoercionStepExecutes p c d h step x v k) (f : CoveredDispatch p c d) (hp : heapOK h) (xok : valueOK x) :
      Compared (CoercionStepExecutes p c d h step x) (CoercionStepFaults p c d h step x) v k :=
    { agrees := step_functional cat.success run f.success (heapOK_success hp) (valueOK_success x xok)
      safe := match run with
        | .primitive guard a => FaultCalls.step_primitive f guard a
        | .method sel call => FaultCalls.step_method cat f sel
            (body_determines cat call (selected_frame cat.bodies sel) hp (values_cons.mpr ⟨xok, rfl⟩)).safe }
  termination_by structural run

  theorem path_determines (cat : FaultCatalog p)
      (run : CoercionPathExecutes p c d h path x v k) (f : CoveredDispatch p c d) (hp : heapOK h) (xok : valueOK x) :
      Compared (CoercionPathExecutes p c d h path x) (CoercionPathFaults p c d h path x) v k :=
    { agrees := path_functional cat.success run f.success (heapOK_success hp) (valueOK_success x xok)
      safe := match run with
        | .nil => by faultCases
        | .cons a rest => by
          let first := step_determines cat a f hp xok
          let good := step_preserves cat.bodies a hp xok
          faultCases
          case head => exact first.safe fault
          case tail =>
            obtain ⟨rfl, rfl⟩ := first.agrees head
            exact (path_determines cat rest f good.2 good.1).safe fault }
  termination_by structural run

  theorem callable_determines (cat : FaultCatalog p)
      (run : CallableApplies p c d inv h fn args v k) (hp : heapOK h) (fnOK : valueOK fn) (vs : valuesOK args) :
      ∀ {inv'}, Compared (CallableApplies p c d inv' h fn args) (CallableFaults p c d inv' h fn args) v k :=
    fun {_} =>
    { agrees := callable_functional cat.success run (heapOK_success hp) (valueOK_success fn fnOK) (valuesOK_success args vs)
      safe := match run with
        | .builtin a => FaultCalls.builtin a
        | .global inst ev _ call =>
          FaultCalls.globalCall cat.success inst (ev ▸ (body_determines cat call (function_frame cat.bodies inst) hp vs).safe)
        | .closure _ frame ext copy alloc exec ret =>
          let f := (closure_frame fnOK frame).bindInputs ext
          let valid := (Dynamic.MonoBindersExtend.runtimeContextFields ext).covers frame.evidence_covers
          FaultCalls.closure ext copy alloc (functionStatements_determines cat exec ⟨f, valid⟩
            (bind_heap alloc (copy_heap copy hp) vs)) (.of_return ret)
        | .closureUnit _ frame _ ext copy alloc exec fall =>
          let f := (closure_frame fnOK frame).bindInputs ext
          let valid := (Dynamic.MonoBindersExtend.runtimeContextFields ext).covers frame.evidence_covers
          FaultCalls.closure ext copy alloc (functionStatements_determines cat exec ⟨f, valid⟩
            (bind_heap alloc (copy_heap copy hp) vs)) (.of_fall fall) }
  termination_by structural run

  theorem body_determines (cat : FaultCatalog p) (run : BodyInvokes p b d h args v k)
      (frame : FrameAdmitted p b.context b.source) (hp : heapOK h) (vs : valuesOK args) :
      Compared (BodyInvokes p b d h args) (BodyFaults p b d h args) v k :=
    { agrees := body_functional cat.success run frame.success (heapOK_success hp) (valuesOK_success args vs)
      safe := match run with
        | .returned covers roots ext alloc exec ret =>
          let valid := (Dynamic.MonoBindersExtend.runtimeContextFields ext).covers covers
          FaultCalls.body roots ext alloc (functionStatements_determines cat exec ⟨frame.bindInputs ext, valid⟩
            (bind_heap alloc hp vs)) (.of_return ret)
        | .unit covers _ roots ext alloc exec fall =>
          let valid := (Dynamic.MonoBindersExtend.runtimeContextFields ext).covers covers
          FaultCalls.body roots ext alloc (functionStatements_determines cat exec ⟨frame.bindInputs ext, valid⟩
            (bind_heap alloc hp vs)) (.of_fall fall) }
  termination_by structural run

  theorem statement_determines (cat : FaultCatalog p)
      (run : StatementExecutes p c d s env h i c' out k) (f : CoveredFrame p c d s) (hp : heapOK h) :
      ComparedControl (StatementExecutes p c d s env h i) (NoFault (StatementFaults p c d s env h i)) c' out k :=
    { agrees := statement_functional cat.success run f.success (heapOK_success hp)
      safe := match run with
        | .letUninitialized mem form mono _ _ => FaultStatements.uninitialized (FaultStatements.site f.source mem form) mono
        | .letInitialized mem form eval mono _ _ => FaultStatements.initialized (FaultStatements.site f.source mem form) mono
            (expression_determines cat eval f hp).safe
        | .letInitializedGeneralized mem form _ cap poly _ _ => FaultStatements.generalized (FaultStatements.site f.source mem form) poly cap
        | .returnUnit mem form => FaultStatements.returnUnit (FaultStatements.site f.source mem form)
        | .returnValue mem form eval => FaultStatements.returnValue (FaultStatements.site f.source mem form)
            (expression_determines cat eval f hp).safe
        | .expression mem form eval => FaultStatements.expression (FaultStatements.site f.source mem form)
            (expression_determines cat eval f hp).safe
        | .assignValue mem form exec => FaultStatements.assign (FaultStatements.site f.source mem form)
            (assignment_determines cat exec f hp _ rfl).safe
        | .assignBitNot mem form exec => FaultStatements.bitNot (FaultStatements.site f.source mem form)
            (snapshot_determines cat exec f hp rfl).safe
        | .ifTrue mem form test exec =>
          let branch := statements_determines cat exec f (expression_preserves cat.bodies test f.source hp).2
          FaultStatements.branch true (FaultStatements.site f.source mem form) (expression_determines cat test f hp)
            (fun _ eq => Option.some.inj eq ▸ branch.safe)
        | .ifFalseWithoutElse mem form test => FaultStatements.branch false (FaultStatements.site f.source mem form)
            (expression_determines cat test f hp) (fun _ eq => by cases eq)
        | .ifFalseWithElse mem form test exec =>
          let branch := statements_determines cat exec f (expression_preserves cat.bodies test f.source hp).2
          FaultStatements.branch false (FaultStatements.site f.source mem form) (expression_determines cat test f hp)
            (fun _ eq => Option.some.inj eq ▸ branch.safe)
        | .block mem form exec => FaultStatements.block (FaultStatements.site f.source mem form)
            (statements_determines cat exec f hp).safe
        | .matchArm mem form scr eval alloc sel beq veq ext bind exec =>
          let a := expression_preserves cat.bodies eval f.source hp
          let bound := bind_heap bind (alloc_heap alloc a.2 a.1) (veq.symm ▸ selected_values sel a.1 rfl)
          FaultStatements.matchArm f.source (FaultStatements.site f.source mem form) scr (expression_determines cat eval f hp)
            alloc sel (beq ▸ ext) (veq ▸ beq ▸ bind)
            (statements_determines cat exec (f.extend (Dynamic.BindersExtend.runtimeContextFields ext)) bound).safe
        | .matchDefault mem form scr eval alloc sel exec =>
          let a := expression_preserves cat.bodies eval f.source hp
          FaultStatements.matchDefault f.source (FaultStatements.site f.source mem form) scr (expression_determines cat eval f hp)
            alloc sel (statements_determines cat exec f (alloc_heap alloc a.2 a.1)).safe
        | .matchNoBranch mem form _ eval _ sel => FaultStatements.matchNone (FaultStatements.site f.source mem form)
            (expression_determines cat eval f hp) sel
        | .forLoop mem form init loop =>
          let items := forHeaders f.source mem form
          let started := forItems_preserve cat.bodies init f.source hp items.1
          FaultStatements.forStmt (FaultStatements.site f.source mem form) (forItems_determines cat init f hp items.1)
            (forLoop_determines cat loop (f.extend started.1) started.2 items.2).safe
        | .whileLoop mem form loop => FaultStatements.whileStmt (FaultStatements.site f.source mem form)
            (while_determines cat loop f hp).safe
        | .breakStmt mem form => FaultStatements.breakStmt (FaultStatements.site f.source mem form)
        | .continueStmt mem form => FaultStatements.continueStmt (FaultStatements.site f.source mem form)
        | .assembly mem form exec => FaultStatements.assembly (FaultStatements.site f.source mem form) exec }
  termination_by structural run

  theorem statements_determines (cat : FaultCatalog p)
      (run : StatementsExecute p c d s env h ids c' out k) (f : CoveredFrame p c d s) (hp : heapOK h) :
      ComparedControl (StatementsExecute p c d s env h ids) (NoFaultFrom (StatementsFault p c d s env h ids)) c' out k :=
    { agrees := statements_functional cat.success run f.success (heapOK_success hp)
      safe := match run with
        | .nil => by faultCases
        | .cons head tail =>
          let a := statement_preserves cat.bodies head f.source hp
          FaultControl.sequence (statement_determines cat head f hp) (statements_determines cat tail (f.extend a.fields) a.heap).safe
        | .terminal head stop => FaultControl.terminal (statement_determines cat head f hp) stop }
  termination_by structural run

  theorem functionStatements_determines (cat : FaultCatalog p)
      (run : FunctionStatementsExecute p c d s env h ids c' out k) (f : CoveredFrame p c d s) (hp : heapOK h) :
      ComparedControl (FunctionStatementsExecute p c d s env h ids) (NoFaultFrom (FunctionStatementsFault p c d s env h ids)) c' out k :=
    { agrees := functionStatements_functional cat.success run f.success (heapOK_success hp)
      safe := match run with
        | .nil => by faultCases
        | .tailExpression mem form eval => FaultControl.implicitReturn (FaultStatements.site f.source mem form)
            (expression_determines cat eval f hp).safe
        | .singleton mem guard exec => FaultControl.singleton f.source mem guard (statement_determines cat exec f hp).safe
        | .cons head tail =>
          let a := statement_preserves cat.bodies head f.source hp
          FaultControl.functionSequence (statement_determines cat head f hp)
            (functionStatements_determines cat tail (f.extend a.fields) a.heap).safe
        | .terminal head stop => FaultControl.functionTerminal (statement_determines cat head f hp) stop }
  termination_by structural run

  theorem forItem_determines (cat : FaultCatalog p)
      (run : ForItemExecutes p c d s env h item c' env' k) (f : CoveredFrame p c d s) (hp : heapOK h) :
      ComparedControl (ForItemExecutes p c d s env h item) (NoFault (ForItemFaults p c d s env h item)) c' env' k :=
    { agrees := forItem_functional cat.success run f.success (heapOK_success hp)
      safe := match run with
        | .letUninitialized mono _ _ => by faultCases; exact polymorphic mono
        | .letInitialized eval mono _ _ => by
          faultCases
          case polymorphicLet => exact polymorphic mono
          case letInitializer => exact (expression_determines cat eval f hp).safe fault
        | .letInitializedGeneralized _ cap poly _ _ => by
          faultCases
          case polymorphicLet => exact unsupported.not_captures cap
          case letInitializer => exact poly monomorphic
        | .expression eval => by faultCases; exact (expression_determines cat eval f hp).safe fault
        | .assignValue exec => by faultCases; exact (assignment_determines cat exec f hp _ rfl).safe fault
        | .assignBitNot exec => by faultCases; exact (snapshot_determines cat exec f hp rfl).safe fault }
  termination_by structural run

  theorem forItems_determines (cat : FaultCatalog p)
      (run : ForItemsExecute p c d s env h items c' env' k) (f : CoveredFrame p c d s) (hp : heapOK h) (checked : items.all itemOK) :
      ComparedControl (ForItemsExecute p c d s env h items) (NoFaultFrom (ForItemsFault p c d s env h items)) c' env' k :=
    { agrees := forItems_functional cat.success run f.success (heapOK_success hp) checked
      safe := match run with
        | .nil => by faultCases
        | .cons a rest => by
          let checks := Bool.and_eq_true_iff.mp checked
          let good := forItem_preserves cat.bodies a f.source hp checks.1
          let first := forItem_determines cat a f hp
          faultCases
          case head => exact first.safe fault
          case tail =>
            obtain ⟨rfl, rfl, rfl⟩ := first.agrees head
            exact (forItems_determines cat rest (f.extend good.1) good.2 checks.2).safe fault }
  termination_by structural run

  theorem while_determines (cat : FaultCatalog p)
      (run : WhileExecutes p c d s env h test ids c' out k) (f : CoveredFrame p c d s) (hp : heapOK h) :
      ComparedControl (WhileExecutes p c d s env h test ids) (NoFault (WhileFaults p c d s env h test ids)) c' out k :=
    { agrees := while_functional cat.success run f.success (heapOK_success hp)
      safe := match run with
        | .done eval => FaultControl.whileDone (expression_determines cat eval f hp)
        | .nextFallthrough eval body next | .nextContinue eval body next =>
          let mid := (expression_preserves cat.bodies eval f.source hp).2
          let bodyHeap := (statements_preserve cat.bodies body f.source mid).heap
          FaultControl.whileNext (expression_determines cat eval f hp) (statements_determines cat body f mid)
            (while_determines cat next f bodyHeap).safe
        | .breaks eval body => FaultControl.whileExit (expression_determines cat eval f hp)
            (statements_determines cat body f (expression_preserves cat.bodies eval f.source hp).2) .breaks
        | .returns eval body => FaultControl.whileExit (expression_determines cat eval f hp)
            (statements_determines cat body f (expression_preserves cat.bodies eval f.source hp).2) .returns }
  termination_by structural run

  theorem forLoop_determines (cat : FaultCatalog p)
      (run : ForLoopExecutes p c d s env h test post ids c' out k) (f : CoveredFrame p c d s) (hp : heapOK h)
      (items : post.all itemOK) :
      ComparedControl (ForLoopExecutes p c d s env h test post ids) (NoFault (ForLoopFaults p c d s env h test post ids)) c' out k :=
    { agrees := forLoop_functional cat.success run f.success (heapOK_success hp) items
      safe := match run with
        | .done eval => FaultControl.forDone (expression_determines cat eval f hp)
        | .nextFallthrough eval body step next | .nextContinue eval body step next =>
          let mid := (expression_preserves cat.bodies eval f.source hp).2
          let bodyHeap := (statements_preserve cat.bodies body f.source mid).heap
          FaultControl.forNext (expression_determines cat eval f hp) (statements_determines cat body f mid)
            (forItems_determines cat step f bodyHeap items)
            (forLoop_determines cat next f (forItems_preserve cat.bodies step f.source bodyHeap items).2 items).safe
        | .breaks eval body => FaultControl.forExit (expression_determines cat eval f hp)
            (statements_determines cat body f (expression_preserves cat.bodies eval f.source hp).2) .breaks
        | .returns eval body => FaultControl.forExit (expression_determines cat eval f hp)
            (statements_determines cat body f (expression_preserves cat.bodies eval f.source hp).2) .returns }
  termination_by structural run

end

/-- A successful program entry fixes both outputs and excludes any fault, including at a different final heap. -/
theorem program_determines (cat : FaultCatalog p)
    (run : ProgramEvaluates p entry h v k) (hp : heapOK h) (vs : valuesOK entry.arguments) :
    Compared (ProgramEvaluates p entry h) (ProgramFaults p entry h) v k := by
  refine ⟨program_functional cat.success run (heapOK_success hp) (valuesOK_success _ vs), ?_⟩
  intro _ _ bad
  cases run with
  | run _ valid body =>
    cases bad with
    | run _ other fault =>
      cases function_instance_eq cat.success valid.instantiates other.instantiates
      exact (body_determines cat body (function_frame cat.bodies valid.instantiates) hp vs).safe fault

end Solcore.Prove.Determinism
