import Solcore.Prove.Determinism.AdmittedHeap
import Solcore.SourceSemantics.Dynamic.Program

/-! Preservation of admitted code and data over the successful source judgments. -/
namespace Solcore.Prove.Determinism

open Frontend Frontend.SourceInference SourceSemantics SourceSemantics.Dynamic

variable [policy : FormAdmission]

def outcomeOK : ControlOutcome → Prop
  | .returned v => valueOK v
  | _ => True

/-- Lexical extension preserves the fields needed for ledger lookup and dictionary coverage. -/
structure StatementResult (c c' : SourceSemantics.Context) (out : ControlOutcome) (h : Heap) : Prop where
  fields : RuntimeContextFields c c'
  outcome : outcomeOK out
  heap : heapOK h

private theorem StatementResult.scope (r : StatementResult inner final out h) (outer : SourceSemantics.Context)
    (env : Environment) : StatementResult outer outer (restoreControl env out) h :=
  ⟨.refl _, by cases out <;> exact r.outcome, r.heap⟩

private theorem StatementResult.thenResult (fields : RuntimeContextFields c c') (r : StatementResult c' c'' out h) :
    StatementResult c c'' out h := ⟨fields.trans r.fields, r.outcome, r.heap⟩

private theorem captured_heap (capt : GeneralizedClosureCaptures c s env b init f)
    (a : Heap.AllocatesGeneralized h f l k) (hp : heapOK h) (src : sourceOK s) (binder : binderOK b) :
    heapOK k := by cases capt; exact generalized_heap a hp binder src

private theorem assembly_stores_heap (stores : AssemblyStores words binder h locations k)
    (hp : heapOK h) : heapOK k := by
  induction stores with
  | nil => exact hp
  | write _ write _ ih => exact ih (write_heap write hp rfl)
  | keep _ _ ih => exact ih hp

private theorem return_result (r : StatementResult c c' outcome h) (eq : outcome = .returned v) :
    valueOK v ∧ heapOK h := by cases eq; exact ⟨r.outcome, r.heap⟩

private theorem headers_ok {id : StatementId} (src : sourceOK s) (mem : ContainsStatement s id n)
    (form : n.form = .forLoop init condition post body) : init.all itemOK ∧ post.all itemOK := by
  have h := statementBinders_of_contains src mem
  rw [form] at h
  exact Bool.and_eq_true_iff.mp h

/-- The builtin's conversion of an integer is a word or an integer. -/
theorem conversion_valueOK {target : TypeSystem.Ty} {integer : Int} {value : Value}
    (converts : integerConversion? target integer = some value) : valueOK value = true := by
  unfold integerConversion? at converts
  split at converts
  · cases converts; simp [valueOK]
  · cases converts; simp [valueOK]
  · split at converts
    · cases converts; simp [valueOK]
    · cases converts
  · cases converts

mutual
  /-- A literal's constant is admitted data: it holds no closure. -/
  theorem constant_valueOK : (constant : ConstantValue) → valueOK constant.toValue = true
    | .unit | .bool _ | .word _ | .integer _ => by simp [ConstantValue.toValue, valueOK]
    | .product left right => by
        simp [ConstantValue.toValue, valueOK, constant_valueOK left, constant_valueOK right]
    | .constructed _ arguments => by
        simp only [ConstantValue.toValue, valueOK]
        exact constants_valuesOK arguments

  theorem constants_valuesOK : (constants : ConstantValues) → valuesOK constants.toValues = true
    | .nil => by simp [ConstantValues.toValues, valuesOK]
    | .cons head tail => by
        simp [ConstantValues.toValues, valuesOK, constant_valueOK head, constants_valuesOK tail]
end

variable {p : Program}

-- Recurse on the success proof. Each child starts at the heap delivered by its preceding siblings.
set_option maxHeartbeats 2400000 in
mutual
  theorem expression_preserves (cat : catalogBodiesOK p) (run : ExpressionEvaluates p c d s env h i v k)
      (src : sourceOK s) (hp : heapOK h) : valueOK v ∧ heapOK k :=
    match run with
    | .intro _ form path =>
      let raw := form_preserves cat form src hp
      path_preserves cat path raw.2 raw.1
    | .generalizedLocal _ _ _ _ read desc _ _ path =>
      path_preserves cat path hp (generalized_value hp read desc _ _)
  termination_by structural run

  theorem form_preserves (cat : catalogBodiesOK p) (run : ExpressionFormEvaluates p c d s env h f ids path v k)
      (src : sourceOK s) (hp : heapOK h) : valueOK v ∧ heapOK k :=
    match run with
    | .literal _ a => ⟨by cases a; rfl, hp⟩
    | .integerLiteral _ a | .fromIntegerLiteralBuiltin _ a => ⟨by cases a <;> rfl, hp⟩
    | .«local» _ _ read _ val => ⟨(heapOK_read hp read).1 _ val, hp⟩
    | .localEmptyMapping _ _ _ _ _ _ w => ⟨rfl, write_heap w hp rfl⟩
    | .declaration .. | .builtinFunction _ | .builtinBoolean _ | .proxy _ => ⟨rfl, hp⟩
    | .group _ child => expression_preserves cat child src hp
    | .stringPrim _ children applies =>
      ⟨applies.valueOK, heapOK_of_cells_eq (expressions_preserve cat children src hp).2 applies.cells_eq⟩
    | .tuple _ children pack =>
      let args := expressions_preserve cat children src hp
      ⟨(packed_values pack).mp args.1, args.2⟩
    | .unary _ child op =>
      let arg := expression_preserves cat child src hp
      unary_preserves cat op arg.2 arg.1
    | .binaryShortCircuit _ child gate _ => ⟨by cases gate <;> rfl, (expression_preserves cat child src hp).2⟩
    | .binaryEvaluateRight _ left _ right op =>
      let a := expression_preserves cat left src hp
      let b := expression_preserves cat right src a.2
      binary_preserves cat op b.2 a.1 b.1
    | .conditionalTrue _ test branch | .conditionalFalse _ test branch =>
      expression_preserves cat branch src (expression_preserves cat test src hp).2
    | .lambda _ snapshot => ⟨src, copy_heap snapshot hp⟩
    | .directCall _ _ _ _ _ args _ call | .builtinCall _ args call =>
      let a := expressions_preserve cat args src hp
      callable_preserves cat call a.2 rfl a.1
    | .indirectCall _ fn args pack₁ path pack₂ _ _ call =>
      let f := expression_preserves cat fn src hp
      let a := expressions_preserve cat args src f.2
      let converted := path_preserves cat path a.2 ((packed_values pack₁).mp a.1)
      callable_preserves cat call converted.2 f.1 ((packed_values pack₂).mpr converted.1)
    | .constructor _ _ args =>
      let a := expressions_preserve cat args src hp
      ⟨a.1, a.2⟩
    | .member _ base selected =>
      let a := expression_preserves cat base src hp
      ⟨value_at selected a.1, a.2⟩
    | .indexFound (base_evaluates := base) (index_evaluates := index) (lookup := look) .. =>
      let a := expression_preserves cat base src hp
      ⟨lookup_value look a.1, (expression_preserves cat index src a.2).2⟩
    | .indexDefault (base_evaluates := base) (index_evaluates := index) (defaulted := deflt) .. =>
      ⟨default_value deflt, (expression_preserves cat index src (expression_preserves cat base src hp).2).2⟩
    | .newArray _ len _ deflt alloc =>
      let elem := new_default deflt (expression_preserves cat len src hp).2
      ⟨rfl, alloc_heap alloc elem.2 (replicate_values elem.1 _)⟩
    | .arrayLength _ base _ => ⟨rfl, (expression_preserves cat base src hp).2⟩
    | .arrayIndex _ base index read =>
      let k := (expression_preserves cat index src (expression_preserves cat base src hp).2).2
      ⟨view_value read k, k⟩
    | .arrayLiteral _ args alloc =>
      let a := expressions_preserve cat args src hp
      ⟨rfl, alloc_heap alloc a.2 a.1⟩
    | .arraySlice _ base bounds _ _ _ _ =>
      let a := expression_preserves cat base src hp
      ⟨a.1, (expressions_preserve cat bounds src a.2).2⟩
    | .toArray _ base copy alloc =>
      let k := (expression_preserves cat base src hp).2
      ⟨rfl, alloc_heap alloc k (view_values copy k)⟩
    | .elementRef _ base index _ _ =>
      ⟨rfl, (expression_preserves cat index src (expression_preserves cat base src hp).2).2⟩
    | .memrefLoad _ ref read =>
      let k := (expression_preserves cat ref src hp).2
      ⟨view_value read k, k⟩
    | .memrefStore _ ref val read stored replace write =>
      let a := expression_preserves cat val src (expression_preserves cat ref src hp).2
      ⟨rfl, write_heap write a.2 (values_replace replace ((heapOK_read a.2 read).1 _ stored) a.1)⟩
    | .methodCall _ args sel invokes =>
      let a := expressions_preserve cat args src hp
      body_preserves cat invokes (selected_frame cat sel).source a.2 a.1
    | .fromIntegerLiteralMethod _ _ _ _ sel invokes =>
      body_preserves cat invokes (fromInteger_frame cat sel).source hp rfl
    | .fromIntegerLiteralConstant _ _ _ _ => ⟨constant_valueOK _, hp⟩
    | .fromIntegerBuiltin _ arg _ converts =>
      ⟨conversion_valueOK converts, (expression_preserves cat arg src hp).2⟩
    | .fromIntegerMethod _ arg _ sel invokes =>
      body_preserves cat invokes (fromInteger_frame cat sel).source
        (expression_preserves cat arg src hp).2 rfl
  termination_by structural run

  theorem expressions_preserve (cat : catalogBodiesOK p) (run : ExpressionsEvaluate p c d s env h ids vs k)
      (src : sourceOK s) (hp : heapOK h) : valuesOK vs ∧ heapOK k :=
    match run with
    | .nil => ⟨rfl, hp⟩
    | .cons head tail =>
      let a := expression_preserves cat head src hp
      let b := expressions_preserve cat tail src a.2
      ⟨values_cons.mpr ⟨a.1, b.1⟩, b.2⟩
  termination_by structural run

  theorem projections_preserve (cat : catalogBodiesOK p) (run : SourceProjectionsEvaluate p c d s env h path xs k)
      (src : sourceOK s) (hp : heapOK h) : xs.all projectionOK ∧ heapOK k :=
    match run with
    | .nil => ⟨rfl, hp⟩
    | .member tail =>
      let b := projections_preserve cat tail src hp
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl, b.1⟩, b.2⟩
    | .index key tail =>
      let a := expression_preserves cat key src hp
      let b := projections_preserve cat tail src a.2
      ⟨Bool.and_eq_true_iff.mpr ⟨a.1, b.1⟩, b.2⟩
  termination_by structural run

  theorem place_preserves (cat : catalogBodiesOK p) (run : SourcePlaceResolves p c d s env h place t k)
      (src : sourceOK s) (hp : heapOK h) : PlaceAdmitted t ∧ heapOK k :=
    match run with
    | .intro _ _ projections read initial selection =>
      let xs := projections_preserve cat projections src hp
      ⟨⟨projections_read selection (root_value read initial xs.2), xs.1⟩, xs.2⟩
    | .element _ base _ index read initial select =>
      let k := (expression_preserves cat index src (place_preserves cat base src hp).2).2
      ⟨⟨value_at select (root_value read initial k), rfl⟩, k⟩
  termination_by structural run

  theorem assignment_preserves (cat : catalogBodiesOK p) {combine : Option Value → Value → Value → Prop}
      (run : SourcePlaceAssignment p c d s combine env h place rhs v k)
      (src : sourceOK s) (hp : heapOK h) (op : CombinePreserves combine) : valueOK v ∧ heapOK k :=
    match run with
    | .intro resolve eval write =>
      let t := place_preserves cat resolve src hp
      let a := expression_preserves cat eval src t.2
      resolved_write (fun _ applied => op t.1.1 a.1 applied) write a.2 t.1.2
  termination_by structural run

  theorem snapshot_preserves (cat : catalogBodiesOK p) {modify : Option Value → Value → Prop}
      (run : SourcePlaceSnapshotUpdate p c d s modify env h place v k)
      (src : sourceOK s) (hp : heapOK h) (op : ModifierPreserves modify) : valueOK v ∧ heapOK k :=
    match run with
    | .intro resolve write =>
      let t := place_preserves cat resolve src hp
      resolved_write (fun _ applied => op t.1.1 applied) write t.2 t.1.2
  termination_by structural run

  theorem unary_preserves (cat : catalogBodiesOK p) (run : UnaryOperationApplies p c d h op ty ids input v k)
      (hp : heapOK h) (arg : valueOK input) : valueOK v ∧ heapOK k :=
    match run with
    | .primitive a => ⟨unary_value a, hp⟩
    | .method _ sel invokes => body_preserves cat invokes (selected_frame cat sel).source hp (values_cons.mpr ⟨arg, rfl⟩)
  termination_by structural run

  theorem binary_preserves (cat : catalogBodiesOK p) (run : BinaryOperationApplies p c d h op ty ids l r v k)
      (hp : heapOK h) (left : valueOK l) (right : valueOK r) : valueOK v ∧ heapOK k :=
    match run with
    | .primitive a => ⟨binary_value a, hp⟩
    | .method _ sel invokes => body_preserves cat invokes (selected_frame cat sel).source hp
        (values_cons.mpr ⟨left, values_cons.mpr ⟨right, rfl⟩⟩)
  termination_by structural run

  theorem step_preserves (cat : catalogBodiesOK p) (run : CoercionStepExecutes p c d h step input v k)
      (hp : heapOK h) (arg : valueOK input) : valueOK v ∧ heapOK k :=
    match run with
    | .primitive _ a => ⟨coercion_value a arg, hp⟩
    | .method sel invokes => body_preserves cat invokes (selected_frame cat sel).source hp (values_cons.mpr ⟨arg, rfl⟩)
  termination_by structural run

  theorem path_preserves (cat : catalogBodiesOK p) (run : CoercionPathExecutes p c d h path input v k)
      (hp : heapOK h) (arg : valueOK input) : valueOK v ∧ heapOK k :=
    match run with
    | .nil => ⟨arg, hp⟩
    | .cons head tail =>
      let a := step_preserves cat head hp arg
      path_preserves cat tail a.2 a.1
  termination_by structural run

  theorem callable_preserves (cat : catalogBodiesOK p) (run : CallableApplies p c d inv h fn args v k)
      (hp : heapOK h) (funOK : valueOK fn) (vs : valuesOK args) : valueOK v ∧ heapOK k :=
    match run with
    | .builtin a => ⟨builtin_value a, hp⟩
    | .global inst _ _ invoke => body_preserves cat invoke (function_frame cat inst).source hp vs
    | .closure _ frame _ copy alloc exec ret =>
      return_result (functionStatements_preserve cat exec (closure_frame funOK frame).source
        (bind_heap alloc (copy_heap copy hp) vs)) ret
    | .closureUnit _ frame _ _ copy alloc exec _ =>
      ⟨rfl, (functionStatements_preserve cat exec (closure_frame funOK frame).source
        (bind_heap alloc (copy_heap copy hp) vs)).heap⟩
  termination_by structural run

  theorem body_preserves (cat : catalogBodiesOK p) (run : BodyInvokes p b d h args v k) (src : sourceOK b.source)
      (hp : heapOK h) (vs : valuesOK args) : valueOK v ∧ heapOK k :=
    match run with
    | .returned _ _ _ alloc exec ret =>
      return_result (functionStatements_preserve cat exec src (bind_heap alloc hp vs)) ret
    | .unit _ _ _ _ alloc exec _ => ⟨rfl, (functionStatements_preserve cat exec src (bind_heap alloc hp vs)).heap⟩
  termination_by structural run

  theorem statement_preserves (cat : catalogBodiesOK p) (run : StatementExecutes p c d s env h i c' out k)
      (src : sourceOK s) (hp : heapOK h) : StatementResult c c' out k :=
    match run with
    | .letUninitialized _ _ _ ext a => ⟨.ofBinderExtends ext, trivial, alloc_heap a hp rfl⟩
    | .letInitialized _ _ eval _ ext alloc =>
      let a := expression_preserves cat eval src hp
      ⟨.ofBinderExtends ext, trivial, alloc_heap alloc a.2 a.1⟩
    | .letInitializedGeneralized mem form copy capt _ ext alloc => by
      have binder := statementBinders_of_contains src mem
      rw [form] at binder
      exact ⟨.ofBinderExtends ext, trivial, captured_heap capt alloc (copy_heap copy hp) src binder⟩
    | .returnUnit .. => ⟨.refl _, rfl, hp⟩
    | .returnValue _ _ eval =>
      let a := expression_preserves cat eval src hp
      ⟨.refl _, a.1, a.2⟩
    | .expression _ _ eval | .ifFalseWithoutElse _ _ eval =>
      ⟨.refl _, trivial, (expression_preserves cat eval src hp).2⟩
    | .assignValue _ _ exec => ⟨.refl _, trivial,
        (assignment_preserves cat exec src hp (fun _ rhs applied => assignment_value applied rhs)).2⟩
    | .assignBitNot _ _ exec => ⟨.refl _, trivial, (snapshot_preserves cat exec src hp (fun _ => bitNot_value)).2⟩
    | .ifTrue _ _ test exec | .ifFalseWithElse _ _ test exec =>
      (statements_preserve cat exec src (expression_preserves cat test src hp).2).scope _ _
    | .block _ _ exec => (statements_preserve cat exec src hp).scope _ _
    | .matchArm _ _ _ eval alloc sel _ vals _ bind exec =>
      let a := expression_preserves cat eval src hp
      let bound := bind_heap bind (alloc_heap alloc a.2 a.1) (vals.symm ▸ selected_values sel a.1 rfl)
      (statements_preserve cat exec src bound).scope _ _
    | .matchDefault _ _ _ eval alloc _ exec =>
      let a := expression_preserves cat eval src hp
      (statements_preserve cat exec src (alloc_heap alloc a.2 a.1)).scope _ _
    | .matchNoBranch _ _ _ eval alloc _ =>
      let a := expression_preserves cat eval src hp
      ⟨.refl _, trivial, alloc_heap alloc a.2 a.1⟩
    | .forLoop mem form init loop =>
      let items := headers_ok src mem form
      let started := forItems_preserve cat init src hp items.1
      (forLoop_preserves cat loop src started.2 items.2).scope _ _
    | .whileLoop _ _ loop => (while_preserves cat loop src hp).scope _ _
    | .breakStmt .. | .continueStmt .. => ⟨.refl _, trivial, hp⟩
    | .assembly _ _ (.intro _ _ _ stores) => ⟨.refl _, trivial, assembly_stores_heap stores hp⟩
  termination_by structural run

  theorem statements_preserve (cat : catalogBodiesOK p) (run : StatementsExecute p c d s env h ids c' out k)
      (src : sourceOK s) (hp : heapOK h) : StatementResult c c' out k :=
    match run with
    | .nil => ⟨.refl _, trivial, hp⟩
    | .cons head tail =>
      let a := statement_preserves cat head src hp
      StatementResult.thenResult a.fields (statements_preserve cat tail src a.heap)
    | .terminal head _ => statement_preserves cat head src hp
  termination_by structural run

  theorem functionStatements_preserve (cat : catalogBodiesOK p) (run : FunctionStatementsExecute p c d s env h ids c' out k)
      (src : sourceOK s) (hp : heapOK h) : StatementResult c c' out k :=
    match run with
    | .nil => ⟨.refl _, trivial, hp⟩
    | .tailExpression _ _ eval =>
      let a := expression_preserves cat eval src hp
      ⟨.refl _, a.1, a.2⟩
    | .singleton _ _ exec | .terminal exec _ => statement_preserves cat exec src hp
    | .cons head tail =>
      let a := statement_preserves cat head src hp
      StatementResult.thenResult a.fields (functionStatements_preserve cat tail src a.heap)
  termination_by structural run

  theorem forItem_preserves (cat : catalogBodiesOK p) (run : ForItemExecutes p c d s env h item c' env' k)
      (src : sourceOK s) (hp : heapOK h) (checked : itemOK item) : RuntimeContextFields c c' ∧ heapOK k :=
    match run with
    | .letUninitialized _ ext a => ⟨.ofBinderExtends ext, alloc_heap a hp rfl⟩
    | .letInitialized eval _ ext alloc =>
      let a := expression_preserves cat eval src hp
      ⟨.ofBinderExtends ext, alloc_heap alloc a.2 a.1⟩
    | .letInitializedGeneralized copy capt _ ext alloc =>
      ⟨.ofBinderExtends ext, captured_heap capt alloc (copy_heap copy hp) src checked⟩
    | .expression eval => ⟨.refl _, (expression_preserves cat eval src hp).2⟩
    | .assignValue exec => ⟨.refl _, (assignment_preserves cat exec src hp (fun _ rhs a => assignment_value a rhs)).2⟩
    | .assignBitNot exec => ⟨.refl _, (snapshot_preserves cat exec src hp (fun _ => bitNot_value)).2⟩
  termination_by structural run

  theorem forItems_preserve (cat : catalogBodiesOK p) (run : ForItemsExecute p c d s env h items c' env' k)
      (src : sourceOK s) (hp : heapOK h) (checked : items.all itemOK) : RuntimeContextFields c c' ∧ heapOK k :=
    match run with
    | .nil => ⟨.refl _, hp⟩
    | .cons head tail =>
      let checks := Bool.and_eq_true_iff.mp checked
      let a := forItem_preserves cat head src hp checks.1
      let b := forItems_preserve cat tail src a.2 checks.2
      ⟨a.1.trans b.1, b.2⟩
  termination_by structural run

  theorem while_preserves (cat : catalogBodiesOK p) (run : WhileExecutes p c d s env h test ids c' out k)
      (src : sourceOK s) (hp : heapOK h) : StatementResult c c' out k :=
    match run with
    | .done eval => ⟨.refl _, trivial, (expression_preserves cat eval src hp).2⟩
    | .nextFallthrough eval body next | .nextContinue eval body next =>
      let b := statements_preserve cat body src (expression_preserves cat eval src hp).2
      while_preserves cat next src b.heap
    | .breaks eval body => ⟨.refl _, trivial, (statements_preserve cat body src (expression_preserves cat eval src hp).2).heap⟩
    | .returns eval body =>
      let b := statements_preserve cat body src (expression_preserves cat eval src hp).2
      ⟨.refl _, b.outcome, b.heap⟩
  termination_by structural run

  theorem forLoop_preserves (cat : catalogBodiesOK p) (run : ForLoopExecutes p c d s env h test post ids c' out k)
      (src : sourceOK s) (hp : heapOK h) (items : post.all itemOK) : StatementResult c c' out k :=
    match run with
    | .done eval => ⟨.refl _, trivial, (expression_preserves cat eval src hp).2⟩
    | .nextFallthrough eval body step next | .nextContinue eval body step next =>
      let b := statements_preserve cat body src (expression_preserves cat eval src hp).2
      forLoop_preserves cat next src (forItems_preserve cat step src b.heap items).2 items
    | .breaks eval body => ⟨.refl _, trivial, (statements_preserve cat body src (expression_preserves cat eval src hp).2).heap⟩
    | .returns eval body =>
      let b := statements_preserve cat body src (expression_preserves cat eval src hp).2
      ⟨.refl _, b.outcome, b.heap⟩
  termination_by structural run
end

theorem program_preserves (cat : catalogBodiesOK p) (run : ProgramEvaluates p entry h v k)
    (hp : heapOK h) (args : valuesOK entry.arguments) : valueOK v ∧ heapOK k := by
  cases run with
  | run _ valid invokes => exact body_preserves cat invokes (function_frame cat valid.instantiates).source hp args

end Solcore.Prove.Determinism
