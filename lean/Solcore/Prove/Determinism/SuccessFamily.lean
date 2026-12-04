import Solcore.Prove.Determinism.Functionality

/-! The public success comparison for the source semantics. -/
namespace Solcore.Prove.Determinism

open Frontend Frontend.SourceInference SourceSemantics SourceSemantics.Dynamic

/-- Two runs agree on the result and final heap. -/
def Unique (r : α → Heap → Prop) : Prop := ∀ {v k}, r v k → Agrees r v k

/-- Two runs also agree on the final context and the environment carried by control. -/
def UniqueFrom (r : SourceSemantics.Context → α → Heap → Prop) : Prop :=
  ∀ {c v k}, r c v k → AgreesFrom r c v k

structure SuccessFamily (p : Program) : Prop where
  expression {c d s e h i} : RunFrame p c d s → heapOK h → Unique (ExpressionEvaluates p c d s e h i)
  form {c d s e h n ids path} : RunFrame p c d s → heapOK h → successFormOK n ids path →
    Unique (ExpressionFormEvaluates p c d s e h n ids path)
  expressions {c d s e h ids} : RunFrame p c d s → heapOK h → Unique (ExpressionsEvaluate p c d s e h ids)
  projections {c d s e h xs} : RunFrame p c d s → heapOK h → Unique (SourceProjectionsEvaluate p c d s e h xs)
  place {c d s e h t} : RunFrame p c d s → heapOK h → Unique (SourcePlaceResolves p c d s e h t)
  assignment {c d s e h t rhs op} : RunFrame p c d s → heapOK h → CombineFunctional op →
    Unique (SourcePlaceAssignment p c d s op e h t rhs)
  snapshot {c d s e h t op} : RunFrame p c d s → heapOK h → LeafModificationFunctional op →
    Unique (SourcePlaceSnapshotUpdate p c d s op e h t)
  unary {c d h op ty ids x} : DispatchFrame p c d → heapOK h → valueOK x →
    Unique (UnaryOperationApplies p c d h op ty ids x)
  binary {c d h op ty ids x y} : DispatchFrame p c d → heapOK h → valueOK x → valueOK y →
    Unique (BinaryOperationApplies p c d h op ty ids x y)
  step {c d h edge x} : DispatchFrame p c d → heapOK h → valueOK x → Unique (CoercionStepExecutes p c d h edge x)
  path {c d h edges x} : DispatchFrame p c d → heapOK h → valueOK x → Unique (CoercionPathExecutes p c d h edges x)
  callable {c d inv h fn args} : heapOK h → valueOK fn → valuesOK args → Unique (CallableApplies p c d inv h fn args)
  body {b : BodyInstance} {d h args} : FrameAdmitted p b.context b.source → heapOK h → valuesOK args →
    Unique (BodyInvokes p b d h args)
  statement {c d s e h i} : RunFrame p c d s → heapOK h → UniqueFrom (StatementExecutes p c d s e h i)
  statements {c d s e h ids} : RunFrame p c d s → heapOK h → UniqueFrom (StatementsExecute p c d s e h ids)
  functionStatements {c d s e h ids} : RunFrame p c d s → heapOK h → UniqueFrom (FunctionStatementsExecute p c d s e h ids)
  item {c d s e h i} : RunFrame p c d s → heapOK h → UniqueFrom (ForItemExecutes p c d s e h i)
  items {c d s e h is} : RunFrame p c d s → heapOK h → is.all itemOK → UniqueFrom (ForItemsExecute p c d s e h is)
  whileLoop {c d s e h cond body} : RunFrame p c d s → heapOK h → UniqueFrom (WhileExecutes p c d s e h cond body)
  forLoop {c d s e h cond post body} : RunFrame p c d s → heapOK h → post.all itemOK →
    UniqueFrom (ForLoopExecutes p c d s e h cond post body)
  entry {i : ProgramEntry} {h} : heapOK h → valuesOK i.arguments → Unique (ProgramEvaluates p i h)

theorem successFamily (cat : ComparisonCatalog p) (laws : SelectionLaws p) : SuccessFamily p where
  expression f hp := fun {_ _} run => expression_functional cat laws run f hp
  form f hp ok := fun {_ _} run => form_functional cat laws run f hp ok
  expressions f hp := fun {_ _} run => expressions_functional cat laws run f hp
  projections f hp := fun {_ _} run => projections_functional cat laws run f hp
  place f hp := fun {_ _} run => place_functional cat laws run f hp
  assignment f hp combine := fun {_ _} run => assignment_functional cat laws run f hp combine
  snapshot f hp modify := fun {_ _} run => snapshot_functional cat laws run f hp modify
  unary f hp x := fun {_ _} run => unary_functional cat laws run f hp x
  binary f hp x y := fun {_ _} run => binary_functional cat laws run f hp x y
  step f hp x := fun {_ _} run => step_functional cat laws run f hp x
  path f hp x := fun {_ _} run => path_functional cat laws run f hp x
  callable hp fn args := fun {_ _} run => callable_functional cat laws run hp fn args
  body f hp args := fun {_ _} run => body_functional cat laws run f hp args
  statement f hp := fun {_ _ _} run => statement_functional cat laws run f hp
  statements f hp := fun {_ _ _} run => statements_functional cat laws run f hp
  functionStatements f hp := fun {_ _ _} run => functionStatements_functional cat laws run f hp
  item f hp := fun {_ _ _} run => forItem_functional cat laws run f hp
  items f hp ok := fun {_ _ _} run => forItems_functional cat laws run f hp ok
  whileLoop f hp := fun {_ _ _} run => while_functional cat laws run f hp
  forLoop f hp ok := fun {_ _ _} run => forLoop_functional cat laws run f hp ok
  entry hp args := fun {_ _} run => program_functional cat laws run hp args

theorem SuccessFamily.valueAssignment (family : SuccessFamily p) (f : RunFrame p c d s) (hp : heapOK h) :
    Unique (SourcePlaceAssignment p c d s (CompoundAssignmentApplies t.type op) e h t rhs) :=
  family.assignment (op := CompoundAssignmentApplies t.type op) f hp CombineFunctional.compound

theorem SuccessFamily.bitNot (family : SuccessFamily p) (f : RunFrame p c d s) (hp : heapOK h) :
    Unique (SourcePlaceSnapshotUpdate p c d s (BitNotAssignmentApplies t.type) e h t) :=
  family.snapshot (op := BitNotAssignmentApplies t.type) f hp bitNotFunctional

end Solcore.Prove.Determinism
