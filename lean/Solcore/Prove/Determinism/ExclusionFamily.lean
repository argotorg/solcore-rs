import Solcore.Prove.Determinism.Exclusion

/-! Public joint success comparison and fault exclusion for all source judgments. -/
namespace Solcore.Prove.Determinism
open Frontend Frontend.SourceInference SourceSemantics SourceSemantics.Dynamic

local instance : FormAdmission := .withFaults

def Determines (run : α → Heap → Prop) (fault : SemanticFault → Heap → Prop) : Prop :=
  ∀ {v k}, run v k → Compared run fault v k

def DeterminesControl (run : SourceSemantics.Context → α → Heap → Prop) (safe : Prop) : Prop :=
  ∀ {c v k}, run c v k → ComparedControl run safe c v k

/-- The update fields specialize the two operators for which the semantics defines faults. -/
structure ExclusionFamily (p : Program) : Prop where
  expression {c d s e h i} : CoveredFrame p c d s → heapOK h →
    Determines (ExpressionEvaluates p c d s e h i) (ExpressionFaults p c d s e h i)
  form {c d s e h n ids path} : CoveredFrame p c d s → heapOK h → faultFormOK n ids path →
    Determines (ExpressionFormEvaluates p c d s e h n ids path) (ExpressionFormFaults p c d s e h n ids path)
  expressions {c d s e h ids} : CoveredFrame p c d s → heapOK h →
    Determines (ExpressionsEvaluate p c d s e h ids) (ExpressionsFault p c d s e h ids)
  projections {c d s e h xs} : CoveredFrame p c d s → heapOK h →
    Determines (SourceProjectionsEvaluate p c d s e h xs) (SourceProjectionsFault p c d s e h xs)
  place {c d s e h t} : CoveredFrame p c d s → heapOK h →
    Determines (SourcePlaceResolves p c d s e h t) (SourcePlaceFaults p c d s e h t)
  assignment {c d s e h t rhs op} : CoveredFrame p c d s → heapOK h →
    Determines (SourcePlaceAssignment p c d s (CompoundAssignmentApplies t.type op) e h t rhs) (SourcePlaceAssignmentFaults p c d s e h t op rhs)
  snapshot {c d s e h t} : CoveredFrame p c d s → heapOK h →
    Determines (SourcePlaceSnapshotUpdate p c d s (BitNotAssignmentApplies t.type) e h t) (SourcePlaceBitNotFaults p c d s e h t)
  unary {c d h op ty ids x} : CoveredDispatch p c d → heapOK h → valueOK x →
    Determines (UnaryOperationApplies p c d h op ty ids x) (UnaryOperationFaults p c d h op ids x)
  binary {c d h op ty ids x y} : CoveredDispatch p c d → heapOK h → valueOK x → valueOK y →
    Determines (BinaryOperationApplies p c d h op ty ids x y) (BinaryOperationFaults p c d h op ty ids x y)
  step {c d h edge x} : CoveredDispatch p c d → heapOK h → valueOK x →
    Determines (CoercionStepExecutes p c d h edge x) (CoercionStepFaults p c d h edge x)
  path {c d h edges x} : CoveredDispatch p c d → heapOK h → valueOK x →
    Determines (CoercionPathExecutes p c d h edges x) (CoercionPathFaults p c d h edges x)
  callable {c d inv h fn args} : heapOK h → valueOK fn → valuesOK args →
    Determines (CallableApplies p c d inv h fn args) (CallableFaults p c d inv h fn args)
  body {b : BodyInstance} {d h args} : FrameAdmitted p b.context b.source → heapOK h → valuesOK args →
    Determines (BodyInvokes p b d h args) (BodyFaults p b d h args)
  statement {c d s e h i} : CoveredFrame p c d s → heapOK h →
    DeterminesControl (StatementExecutes p c d s e h i) (NoFault (StatementFaults p c d s e h i))
  statements {c d s e h ids} : CoveredFrame p c d s → heapOK h →
    DeterminesControl (StatementsExecute p c d s e h ids) (NoFaultFrom (StatementsFault p c d s e h ids))
  functionStatements {c d s e h ids} : CoveredFrame p c d s → heapOK h →
    DeterminesControl (FunctionStatementsExecute p c d s e h ids) (NoFaultFrom (FunctionStatementsFault p c d s e h ids))
  item {c d s e h i} : CoveredFrame p c d s → heapOK h →
    DeterminesControl (ForItemExecutes p c d s e h i) (NoFault (ForItemFaults p c d s e h i))
  items {c d s e h is} : CoveredFrame p c d s → heapOK h → is.all itemOK →
    DeterminesControl (ForItemsExecute p c d s e h is) (NoFaultFrom (ForItemsFault p c d s e h is))
  whileLoop {c d s e h cond body} : CoveredFrame p c d s → heapOK h →
    DeterminesControl (WhileExecutes p c d s e h cond body) (NoFault (WhileFaults p c d s e h cond body))
  forLoop {c d s e h cond post body} : CoveredFrame p c d s → heapOK h → post.all itemOK →
    DeterminesControl (ForLoopExecutes p c d s e h cond post body) (NoFault (ForLoopFaults p c d s e h cond post body))
  entry {i : ProgramEntry} {h} : heapOK h → valuesOK i.arguments → Determines (ProgramEvaluates p i h) (ProgramFaults p i h)

theorem exclusionFamily (cat : FaultCatalog p) (laws : ExclusionLaws p) : ExclusionFamily p where
  expression f hp := fun {_ _} run => expression_determines cat laws run f hp
  form f hp ok := fun {_ _} run => form_determines cat laws run f hp ok
  expressions f hp := fun {_ _} run => expressions_determines cat laws run f hp
  projections f hp := fun {_ _} run => projections_determines cat laws run f hp
  place f hp := fun {_ _} run => place_determines cat laws run f hp
  assignment f hp := fun {_ _} run => assignment_determines cat laws run f hp _ rfl
  snapshot f hp := fun {_ _} run => snapshot_determines cat laws run f hp rfl
  unary f hp x := fun {_ _} run => unary_determines cat laws run f hp x
  binary f hp x y := fun {_ _} run => binary_determines cat laws run f hp x y
  step f hp x := fun {_ _} run => step_determines cat laws run f hp x
  path f hp x := fun {_ _} run => path_determines cat laws run f hp x
  callable hp fn args := fun {_ _} run => callable_determines cat laws run hp fn args
  body f hp args := fun {_ _} run => body_determines cat laws run f hp args
  statement f hp := fun {_ _ _} run => statement_determines cat laws run f hp
  statements f hp := fun {_ _ _} run => statements_determines cat laws run f hp
  functionStatements f hp := fun {_ _ _} run => functionStatements_determines cat laws run f hp
  item f hp := fun {_ _ _} run => forItem_determines cat laws run f hp
  items f hp ok := fun {_ _ _} run => forItems_determines cat laws run f hp ok
  whileLoop f hp := fun {_ _ _} run => while_determines cat laws run f hp
  forLoop f hp ok := fun {_ _ _} run => forLoop_determines cat laws run f hp ok
  entry hp args := fun {_ _} run => program_determines cat laws run hp args

/-- No reason and final heap can witness a fault of this successful call. -/
theorem program_excludes_fault (cat : FaultCatalog p) (laws : ExclusionLaws p) (run : ProgramEvaluates p i h v k)
    (hp : heapOK h) (args : valuesOK i.arguments) : NoFault (ProgramFaults p i h) :=
  (program_determines cat laws run hp args).safe

end Solcore.Prove.Determinism
