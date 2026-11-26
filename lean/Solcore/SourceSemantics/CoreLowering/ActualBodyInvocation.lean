import Solcore.SourceSemantics.CoreLowering.Internal.Generalized.AcceptedBodies
import Solcore.SourceSemantics.CoreLowering.Internal.Generalized.ReadBundles
import Solcore.SourceSemantics.CoreLowering.Internal.Callable.RuntimeIndirectCalls

/-!
# Actual body invocations

One body invocation of the compiler: a named cache row, a materialized contextual
closure, or the body of a closure an accepted lambda site of a named row formed. The
accepted-body theorems are stated over this index.

Main declarations:
- `ActualBodyInvocation.Index`, the index, with its `compilation`, `source` and `policy`;
- `ActualBodyInvocation.LambdaBody`, the static data of a closure body;
- `ActualBodyInvocation.BodyRelation`, which relates a body to its Source;
- `ActualBodyInvocation.ReachedView` and `ActualBodyInvocation.Frame`, what a reached
  statement sees.
-/

section
/-! The named policy and body lowerer of a named row's compilation, which also
compile the closures its accepted lambda sites form. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4096
namespace Solcore.SourceSemantics.CoreLowering.GeneralizedLocalInitializerCompilation
open Core Frontend SourceInference

/-- The outer named expression uses this exact policy before any local read
has selected a generalized descriptor. -/
def namedPolicy {checked : SourceCoreCompatibleCatalog.Checked}
    {prepared : CallableIndexedNamedGeneration.Prepared checked} {named : SourceCoreGeneralFunctions.Function}
    {diagnostics : SourceCoreDataPlaceFaultSites.Program} {code : Core.Expr}
    (compiled : CallableIndexedNamedGeneration.Compilation prepared named diagnostics code)
    (rootFuel : Nat) : SourceCoreFunctions.Policy :=
  let representation := (CallableIndexedNamedGeneration.representation prepared).atContext named.signature.key []
  { representation.expressions with
    callables := SourceCoreGeneralFunctions.callablePolicy prepared.base.callableContext []
    lowerBinder := SourceCoreGeneralFunctions.contextualBinder representation prepared.base.locals named.signature.key []
    readExpression := fun source id => do
      let viewed ← SourceCoreGeneralFunctions.contextualSource prepared.base.sourceProgram
        (CallableIndexedNamedGeneration.context prepared named).plan prepared.base.locals
        named.signature.key none source id
      representation.expressions.readExpression viewed id
    lowerSpecial? := some (CallableIndexedOwnedContextualLambdaPolicyRecipes.special compiled rootFuel) }

def namedLowerBody {checked : SourceCoreCompatibleCatalog.Checked}
    {prepared : CallableIndexedNamedGeneration.Prepared checked} {named : SourceCoreGeneralFunctions.Function}
    {diagnostics : SourceCoreDataPlaceFaultSites.Program} {code : Core.Expr}
    (compiled : CallableIndexedNamedGeneration.Compilation prepared named diagnostics code) :=
  let representation := (CallableIndexedNamedGeneration.representation prepared).atContext named.signature.key []
  SourceCoreGeneralFunctions.bodyLowererWithRepresentation representation
    named.specialized.function.solvedRequirements compiled.own.assignments diagnostics named.signature.key
    (SourceCoreGeneralFunctions.contextualBinder representation prepared.base.locals named.signature.key [])

theorem namedPolicy_recipe {checked : SourceCoreCompatibleCatalog.Checked}
    {prepared : CallableIndexedNamedGeneration.Prepared checked} {named : SourceCoreGeneralFunctions.Function}
    {diagnostics : SourceCoreDataPlaceFaultSites.Program} {code : Core.Expr}
    (compiled : CallableIndexedNamedGeneration.Compilation prepared named diagnostics code) (rootFuel : Nat) :
    CallableIndexedOwnedContextualLambdaPolicyRecipes.PolicyRecipe compiled rootFuel (namedPolicy compiled rootFuel) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Solcore.SourceSemantics.CoreLowering.GeneralizedLocalInitializerCompilation
end

/-! One body index retains its actual compiler action and invocation origin.
Named cache calls and materialized local calls share the body interface. The
independently substituted Source is related to runtime metadata by `Pair`;
their requirement lists are not identified. -/
set_option autoImplicit false
set_option Elab.async false
namespace Solcore.SourceSemantics.CoreLowering.ActualBodyInvocation
open Core Frontend SourceInference GeneralHeap
open CallableIndexedHistory
open GeneralizedLocalAcceptedMaterialization

/-- Every constructor retains the accepted compiler receipt. The contextual
constructor also keeps the actual stored closure, read and lexical frame; the
lambda constructor keeps the static code of a closure body. -/
abbrev BodyRelation := TypedSource → TypedSource → List StatementId → Prop

abbrev FullView : BodyRelation := fun source view _ => LambdaMetadataViews.MetadataView source view

abbrev ReachedView : BodyRelation := fun source view body =>
  CallableBodyMetadataViews.BodyView source view (body.map NodeId.statement)

/-- The static data of a closure body an accepted lambda site formed: the row's
compilation and plan record, and the closure's code, compiled at the row's named
policy and body lowerer, context, empty substitution and Source. -/
structure LambdaBody (compiled : SourceCoreUnifiedCompilation.Compiled) where
  {named : SourceCoreGeneralFunctions.Function}
  {diagnostics : SourceCoreDataPlaceFaultSites.Program}
  {output : Expr}
  receipt : CallableIndexedNamedGeneration.Compilation compiled.indexed named diagnostics output
  selected : SourceCompilationPlan.exactSpecialization compiled.indexed.base.plan
    named.signature.key = .ok named.specialized
  {function : Dynamic.Closure}
  {scope : SourceCoreLocalCell.Scope}
  {administrative : Core.Context}
  code : CallableIndexedLambdaValues.Code compiled.indexed function scope administrative
  rootFuel : Nat
  policy : code.policy = GeneralizedLocalInitializerCompilation.namedPolicy receipt rootFuel
  lowerBody : code.lowerBody = GeneralizedLocalInitializerCompilation.namedLowerBody receipt
  compilation : code.compilation = CallableIndexedNamedGeneration.context compiled.indexed named
  active : code.active = []
  view : code.view = CallableIndexedNamedGeneration.source named
  source : function.source = CallableIndexedNamedGeneration.source named

inductive Index (compiled : SourceCoreUnifiedCompilation.Compiled)
    (bodyRelation : BodyRelation := FullView) where
  | named {named : SourceCoreGeneralFunctions.Function}
      {diagnostics : SourceCoreDataPlaceFaultSites.Program} {output : Expr}
      (receipt : CallableIndexedNamedGeneration.Compilation compiled.indexed named diagnostics output)
      (selected : SourceCompilationPlan.exactSpecialization compiled.indexed.base.plan
        named.signature.key = .ok named.specialized)
  | contextual {mapping : LocationMap} {world : StoreTyping} {function : Dynamic.Closure}
      (material : Materialization compiled mapping world function
        (fun source view => bodyRelation source view function.body)) (view : View material)
  | lambda (body : LambdaBody compiled)

variable {compiled : SourceCoreUnifiedCompilation.Compiled} {bodyRelation : BodyRelation}

/-- The statement policy the row's body lowerer gives a closure body, with the
closure code's own expression callback. -/
def LambdaBody.statementPolicy (body : LambdaBody compiled) : SourceCoreLoops.Policy :=
  let actual := (CallableIndexedNamedGeneration.representation compiled.indexed).atContext
    body.named.signature.key []
  { actual.loopsWithSourceCells actual.expressions.sourceCells
      body.named.specialized.function.solvedRequirements body.receipt.own.assignments body.diagnostics
      body.named.signature.key
      (FunctionCode.children body.code.policy body.code.lowerBody body.code.fuel body.code.compilation) with
    sourceCells := actual.expressions.sourceCells
    lowerBinder := SourceCoreGeneralFunctions.contextualBinder actual compiled.indexed.base.locals
      body.named.signature.key [] }

theorem LambdaBody.callback (body : LambdaBody compiled) :
    body.code.lowerBody (FunctionCode.children body.code.policy body.code.lowerBody body.code.fuel
      body.code.compilation) = SourceCoreLoops.lowerStatementsWithPolicy body.statementPolicy := by
  rw (occs := .pos [1]) [body.lowerBody]
  rfl

def Index.owner : Index compiled bodyRelation → SourceCompilationPlan.Key
  | @Index.named _ _ callable _ _ _ _ => callable.signature.key
  | .contextual material _ => material.code.compilation.owner
  | .lambda body => body.named.signature.key

def Index.active : Index compiled bodyRelation → TypeSystem.Substitution
  | .named _ _ => []
  | .contextual material _ => material.code.active
  | .lambda _ => []

def Index.source : Index compiled bodyRelation → TypedSource
  | @Index.named _ _ callable _ _ _ _ => CallableIndexedNamedGeneration.source callable
  | @Index.contextual _ _ _ _ function _ _ => function.source
  | .lambda body => body.function.source

/-- The actual native body is compiled against this view. Runtime Source
history remains a distinct index, even when only requirement metadata differs. -/
def Index.compilerSource : Index compiled bodyRelation → TypedSource
  | @Index.named _ _ callable _ _ _ _ => CallableIndexedNamedGeneration.source callable
  | .contextual material _ => material.code.view
  | .lambda body => body.code.view

theorem Index.source_view (index : Index compiled) :
    LambdaMetadataViews.MetadataView index.source index.compilerSource := by
  cases index with
  | named _ _ => exact .refl _
  | contextual material _ => exact material.code.viewOfSource
  | lambda body => exact body.code.viewOfSource

def Index.compilation : Index compiled bodyRelation → SourceCoreFunctions.Context
  | @Index.named _ _ callable _ _ _ _ => CallableIndexedNamedGeneration.context compiled.indexed callable
  | .contextual material _ => material.code.compilation
  | .lambda body => CallableIndexedNamedGeneration.context compiled.indexed body.named

def Index.policy : Index compiled bodyRelation → SourceCoreLoops.Policy
  | @Index.named _ _ callable diagnostics _ receipt _ =>
      AcceptedNamedBodyFlow.namedPolicy compiled.indexed callable diagnostics receipt.parents receipt.own
  | .contextual material _ => GeneralizedLocalAcceptedBodyCompiler.policy material
  | .lambda body => body.statementPolicy

def Index.fuel : Index compiled bodyRelation → Nat
  | .named _ _ => compiled.indexed.fuel
  | .contextual material _ => material.code.fuel
  | .lambda body => body.code.fuel

def Index.scope : Index compiled bodyRelation → SourceCoreLocalCell.Scope
  | @Index.named _ _ callable _ _ _ _ => callable.inputs.reverse.map fun binding => (binding.1.id, binding.2)
  | .contextual material _ => material.code.receipt.loweredParameters.reverse.map
      (fun binding => (binding.1.id, binding.2)) ++ material.inputs.scope
  | .lambda body => body.code.receipt.loweredParameters.reverse.map
      (fun binding => (binding.1.id, binding.2)) ++ body.scope

def Index.statements : Index compiled bodyRelation → List StatementId
  | .named receipt _ => receipt.statements
  | @Index.contextual _ _ _ _ function _ _ => function.body
  | .lambda body => body.function.body

theorem Index.reached_view (index : Index compiled ReachedView) :
    CallableBodyMetadataViews.BodyView index.source index.compilerSource
      (index.statements.map NodeId.statement) := by
  cases index with
  | named _ _ => exact .refl _ _
  | contextual material _ => exact material.code.viewOfSource
  | lambda body => exact CallableBodyMetadataViews.BodyView.of_metadata body.code.viewOfSource _

/-- All code, compiler receipts, stored values and frames are shared when only
the required source-view evidence is weakened. -/
def Index.weaken_view {before after : BodyRelation} (index : Index compiled before)
    (weaken : ∀ source view body, before source view body → after source view body) :
    Index compiled after :=
  match index with
  | .named receipt selected => .named receipt selected
  | .contextual material view => .contextual
      (material.weaken_view (fun source target => weaken source target _))
      (view.weaken_view (fun source target => weaken source target _))
  | .lambda body => .lambda body

def Index.restrict_view (index : Index compiled) : Index compiled ReachedView :=
  index.weaken_view (fun _ _ body related =>
    CallableBodyMetadataViews.BodyView.of_metadata related (body.map NodeId.statement))

def Index.result : Index compiled bodyRelation → Ty
  | @Index.named _ _ callable _ _ _ _ => callable.signature.resultType
  | .contextual material _ => material.code.receipt.resultCore
  | .lambda body => body.code.receipt.resultCore

/-- The type of the packed argument bundle: a named row's parameter type, which
its canonical environment holds just past its scope, as does the canonical
environment of a closure body one of its lambda sites formed, and a
materialized closure's parameter bundle. -/
def Index.parameterType : Index compiled bodyRelation → Ty
  | @Index.named _ _ callable _ _ _ _ => callable.signature.parameterType
  | .contextual material _ => material.code.receipt.parameterCore
  | .lambda body => body.named.signature.parameterType

def Index.reasonAt : Index compiled bodyRelation → ExpressionId → Word
  | @Index.named _ _ callable diagnostics _ _ _ => diagnostics.reasonAt callable.signature.key
  | .contextual material _ => material.code.reasonAt
  | .lambda body => body.code.reasonAt

def Index.fellThrough : Index compiled bodyRelation → Word
  | .named receipt _ => receipt.own.fellThroughReason
  | .contextual material _ => material.code.compilation.internalReason
  | .lambda body => body.code.compilation.internalReason

def Index.escaped : Index compiled bodyRelation → Word
  | .named receipt _ => receipt.own.table.escapedReason
  | .contextual material _ => material.code.compilation.internalReason
  | .lambda body => body.code.compilation.internalReason

def Index.body : Index compiled bodyRelation → Expr
  | .named receipt _ => receipt.body
  | .contextual material _ => material.code.receipt.body
  | .lambda body => body.code.receipt.body

theorem Index.weaken_view_fields {before after : BodyRelation} (index : Index compiled before)
    (weaken : ∀ source view body, before source view body → after source view body) :
    (index.weaken_view weaken).source = index.source ∧
    (index.weaken_view weaken).compilerSource = index.compilerSource ∧
    (index.weaken_view weaken).owner = index.owner ∧
    (index.weaken_view weaken).active = index.active ∧
    (index.weaken_view weaken).policy = index.policy ∧
    (index.weaken_view weaken).statements = index.statements ∧
    (index.weaken_view weaken).body = index.body := by
  cases index <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The complete actual body, with the compiler's original fuel, policy,
parameter scope, diagnostics and statement order. -/
theorem Index.body_receipt (index : Index compiled bodyRelation) :
    Nonempty (AcceptedNamedBodyFlow.Body index.policy index.fuel index.compilerSource index.scope
      index.statements index.result index.reasonAt index.fellThrough index.escaped index.body) := by
  cases index with
  | named receipt _ => exact AcceptedNamedBodyFlow.of_compilation receipt
  | contextual material _ =>
    have receipt := GeneralizedLocalAcceptedBodyCompiler.body_receipt material
    simpa only [Index.policy, Index.fuel, Index.compilerSource, Index.scope, Index.statements,
      Index.result, Index.reasonAt, Index.fellThrough, Index.escaped, Index.body] using receipt
  | lambda body =>
    exact AcceptedNamedBodyFlow.body_of_accepted (CallableIndexedLambdaSemanticInvocation.loops_accepted
      (values := .initial compiled.compatible.checked) body.code body.statementPolicy body.callback)

theorem Index.compilation_owner (index : Index compiled bodyRelation) :
    index.compilation.owner = index.owner := by cases index <;> rfl

private theorem entry_of_id (table : SourceCoreStageCodebook.Table)
    {origin : SourceCoreStageCodebook.Origin} {id : Word}
    (selected : table.idAt? origin = some id) :
    ∃ entry, table.entryAt? id = some entry ∧ entry.origin = origin := by
  unfold SourceCoreStageCodebook.Table.idAt? at selected
  cases found : table.entries.find? (fun entry => decide (entry.origin = origin)) with
  | none => simp [found] at selected
  | some entry =>
    have origin : entry.origin = origin := by simpa using List.find?_some found
    have identifier : entry.id = id := by simpa [found] using selected
    subst id
    exact ⟨entry, CallableAncestryPairedValidation.stage_entry_self table
      (List.mem_of_find?_eq_some found), origin⟩

/-- Descriptor selection makes the native cumulative substitution agree with
the actual candidate compiler. This does not identify semantic substitutions. -/
theorem view_native_active {mapping world function}
    {viewRelation : TypedSource → TypedSource → Prop}
    {material : Materialization compiled mapping world function viewRelation} (view : View material) :
    (view.recipe.read.after material.origin.metadata).nativeActive = material.code.active := by
  obtain ⟨entry, found, origin⟩ := entry_of_id _ material.indexed.descriptor.found
  rw [← material.descriptorId] at found
  have same := Option.some.inj (found.symm.trans view.recipe.read.descriptorSelected)
  have equal := origin.symm.trans ((congrArg SourceCoreStageCodebook.Entry.origin same).trans
    view.recipe.read.viewOrigin)
  have active := (SourceCoreStageCodebook.Origin.lambda.inj equal).2.2
  change view.recipe.read.entry.view.cumulative = material.code.active
  exact active.symm.trans material.active.symm

theorem view_metadata_owner {mapping world function}
    {viewRelation : TypedSource → TypedSource → Prop}
    {material : Materialization compiled mapping world function viewRelation} (view : View material) :
    (view.recipe.read.after material.origin.metadata).metadata.owner = material.code.compilation.owner := by
  change material.origin.metadata.metadata.owner = material.code.compilation.owner
  rw [material.compilation]
  exact material.origin.owner.trans material.owner.symm

/-- The real frame history and independently substituted source at body entry. -/
structure Frame (index : Index compiled bodyRelation) where
  native : NativeFrame
  ghost : GhostFrame
  metadata : MetadataState
  carried : Carries compiled.indexed.ancestry.graph.inputs compiled.indexed.ancestry.graph.table
    native ghost (some metadata)
  paired : CallableAppliedDynamicSourceMaterialization.Pair compiled.indexed.ancestry.graph.inputs
    ghost metadata index.source
  owner : metadata.metadata.owner = index.owner
  active : metadata.nativeActive = index.active

def Frame.weaken_view {before after : BodyRelation} {index : Index compiled before}
    (frame : Frame index)
    (weaken : ∀ source view body, before source view body → after source view body) :
    Frame (index.weaken_view weaken) := by
  cases index <;> exact { frame with }

def Frame.contextual {mapping world function}
    (material : Materialization compiled mapping world function
      (fun source view => bodyRelation source view function.body)) (view : View material) :
    Frame (.contextual material view) where
  native := view.selected
  ghost := .appliedView view.id material.code.descriptor.id view.callerGhost material.origin.ghost
  metadata := view.recipe.read.after material.origin.metadata
  carried := GeneralizedLocalCallPrefix.applied_history material.origin view.carried view.recipe
  paired := view.materialized_pair
  owner := view_metadata_owner view
  active := view_native_active view

theorem Index.frame (index : Index compiled bodyRelation) : Nonempty (Frame index) := by
  cases index with
  | named receipt selected =>
    obtain ⟨id, chosen, carried, _⟩ := receipt.history selected
    exact ⟨⟨_, _, _, carried, .named (CallableIndexedNamedGeneration.seed _ chosen selected),
      rfl, rfl⟩⟩
  | contextual material view => exact ⟨.contextual material view⟩
  | lambda body =>
    obtain ⟨id, chosen, carried, _⟩ := body.receipt.history body.selected
    let history : CallableIndexedLambdaValues.History body.code :=
      ⟨_, _, _, carried, by rw [body.source]; rfl, by rw [body.compilation]; rfl, by rw [body.active]; rfl⟩
    have paired : CallableAppliedDynamicSourceMaterialization.Pair compiled.indexed.ancestry.graph.inputs
        (.lambda body.code.descriptor.id (.named id)) (CallableIndexedNamedGeneration.state body.named)
        (CallableIndexedNamedGeneration.source body.named) :=
      .lambda (.named (CallableIndexedNamedGeneration.seed _ chosen body.selected))
        (CallableIndexedLambdaTemplatePermission.lambda_allowed body.code history)
    rw [← body.source] at paired
    exact ⟨⟨_, _, _, CallableIndexedLambdaTemplatePermission.ordinary_history body.code history carried,
      paired, rfl, rfl⟩⟩

end Solcore.SourceSemantics.CoreLowering.ActualBodyInvocation
