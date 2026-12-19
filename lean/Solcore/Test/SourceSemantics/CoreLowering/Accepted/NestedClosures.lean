import Solcore.Test.SourceSemantics.CoreLowering.Accepted.Factories

/-!
# Closures formed in closure bodies at the accepted-body public root

`curried` binds `adder` to a lambda of one `word` parameter whose body returns a lambda of one `word` parameter that
returns the outer parameter plus its own, binds `add` to `adder(value)` and returns `add(add(value))`. `nested` binds
`outer` to a lambda of one `word` parameter whose body binds `inner` to a lambda that returns its parameter plus the
outer one and returns `inner(item)`, and returns `outer(value)`. `curried` returns 3v and `nested` 2v, modulo 2^256.
In both, a closure is formed inside a closure body: `curried`'s leaves that body and is applied by indirect calls
from the row, and `nested`'s is applied in that body.

Runtime checks place every expression node of both rows among the nested sites of the family that admits every
instantiation the plan records, at the regime of the route with lambdas (`lambdaRegime`), given that admission
and an inventory without materialized instances, or among the lambda sites; each row passes the whole-row checks
without C4, which let a lambda body reach a lambda; and each statement list has a supported shape. With the
complete inventory the rows make a family of lambda rows without C4, and the call root's `_reached` twins apply at
the first public call of each in both directions at the root's own staged scope, through
`reached_of_lambda_family_nested`: the reflection at every native completion, and the output and sufficiency
theorems at every staged trace, among them the one the reflection reconstructs, so no Source execution is lifted.
A report of the checks' decisions shows both rows refused by C4 and passed without it, `armed`, whose match arm
forms a lambda, refused by both, and the earlier fixtures' rows passed by both.

Main declarations: `Tests.SourceCoreAcceptedNestedClosures.LambdaCallRowNested`,
`Tests.SourceCoreAcceptedNestedClosures.family_lambda_row_nested`,
`Tests.SourceCoreAcceptedNestedClosures.CurriedShape.statementTyping`,
`Tests.SourceCoreAcceptedNestedClosures.NestedShape.statementTyping`,
`Tests.SourceCoreAcceptedNestedClosures.accepted_nested`,
`Tests.SourceCoreAcceptedNestedClosures.AcceptedNested.round_trip`, the report
`Tests.SourceCoreAcceptedNestedClosures.NestedReport.run` and the runtime check
`Tests.SourceCoreAcceptedNestedClosures.AcceptedNestedRuntime.run`.
-/

section
/-! The checks of a cache row on the route with lambdas, as `Tests.SourceCoreAcceptedClosures.LambdaCallRow` has
them, with the whole-row checks without C4: every expression node is a node of the nested check at the regime of
that route (`lambdaRegime`), given that the family admits every instantiation the plan records and that no binding
of the local inventory has a materialized instance, or a lambda site; the row passes the whole-row checks without
C4 (`NodeChecksNested`) when it has a lambda site; its statement list has a supported shape; and it has no evidence
assumptions. With a complete inventory the checks give each issued header its accepted body, coverage and lambda
checks without C4, and so a row of the family of lambda rows without C4 at that regime. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
namespace Tests.SourceCoreAcceptedNestedClosures
open Solcore Core Frontend SourceInference SourceSemantics CoreLowering
open Tests.SourceCoreAcceptedFixture
open CallableIndexedOwnedPreparedFiniteNamedInventories (Input Issued Inventory headers)
open CellAwareInvocationAcceptedBodyShape (Shape)
open CellAwareInvocationAcceptedNamedHeaders (index)
open CellAwareInvocationAcceptedIndirectPremises (CoversPlan)
open CellAwareInvocationAcceptedLambdaLeaves (InstancesEmpty lambdaRegime)

variable {workspace : Workspace.RawWorkspace} {options : SourceCoreCompiler.Options}

/-- The checks of one cache row on the route with lambdas without C4: its expression nodes are nodes of the nested
check at the regime of that route that call only instantiations `called` admits, or lambda sites; it passes the
whole-row checks without C4 when it has a lambda site; its statement list has a supported shape with those roots;
and it has no evidence assumptions. -/
structure LambdaCallRowNested (fixture : CompiledFixture workspace options) (called : DeclarationInstantiation → Prop)
    (named : SourceCoreGeneralFunctions.Function) where
  nodes : ∀ id node, (CallableIndexedNamedGeneration.source named).lookupExpression? id = some node →
    CellAwareInvocationAcceptedLambdaChecks.CheckedLambda (regime := lambdaRegime fixture.recipe.compiled)
      fixture.recipe.compiled.indexed named (CallableIndexedNamedGeneration.source named) called id
  lambdas : CellAwareInvocationAcceptedLambdaChecks.NodeChecksNested fixture.recipe.compiled.indexed named
  statements : List StatementId
  roots : (CallableIndexedNamedGeneration.source named).roots = statements.map NodeId.statement
  shape : Shape (CallableIndexedNamedGeneration.source named) named.specialized.function.inferredBodyType
    (fun _ => True) true statements
  assumptions : named.specialized.assumptions = []

/-- The checks of one cache row on the route with lambdas without C4, given that the family admits every
instantiation the plan records and that no binding of the local inventory has a materialized instance. -/
def observeLambdaCallRowNested (fixture : CompiledFixture workspace options)
    (called : DeclarationInstantiation → Prop) [DecidablePred called]
    (covers : CoversPlan fixture.recipe.compiled.indexed.base.plan called)
    (empty : InstancesEmpty fixture.recipe.compiled.indexed.base.locals)
    (named : SourceCoreGeneralFunctions.Function) : IO (LambdaCallRowNested fixture called named) := do
  let source := CallableIndexedNamedGeneration.source named
  let some ⟨nodes⟩ := CellAwareInvocationAcceptedLambdaChecks.lambdaNodes?
      (regime := lambdaRegime fixture.recipe.compiled) fixture.recipe.compiled.indexed named source called
      (some ⟨covers⟩) (some ⟨empty⟩)
    | throw (IO.userError "nested closure row outside the nested and lambda sites")
  let some ⟨lambdas⟩ :=
      CellAwareInvocationAcceptedLambdaChecks.nodeChecksNested? fixture.recipe.compiled.indexed named
    | throw (IO.userError "nested closure row outside the whole-row checks without C4")
  let statements := source.roots.filterMap fun root =>
    match root with
    | .statement id => some id
    | .expression _ => none
  let ⟨roots⟩ ← observed (source.roots = statements.map NodeId.statement) "nested closure statement roots"
  let some ⟨shape⟩ := CellAwareInvocationAcceptedBodyShape.shapeWith? source
      named.specialized.function.inferredBodyType (fun _ => True) (fun _ => some ⟨trivial⟩)
      (source.nodes.length + 1) true statements
    | throw (IO.userError "nested closure statement shape")
  match assumptions : named.specialized.assumptions with
  | [] => return ⟨nodes, lambdas, statements, roots, shape, assumptions⟩
  | _ :: _ => throw (IO.userError "nested closure row assumptions")

inductive LambdaCallRowsNested (fixture : CompiledFixture workspace options)
    (called : DeclarationInstantiation → Prop) : List SourceCoreGeneralFunctions.Function → Type where
  | nil : LambdaCallRowsNested fixture called []
  | cons {named rest} (row : LambdaCallRowNested fixture called named)
      (tail : LambdaCallRowsNested fixture called rest) : LambdaCallRowsNested fixture called (named :: rest)

def observeLambdaCallRowsNested (fixture : CompiledFixture workspace options)
    (called : DeclarationInstantiation → Prop) [DecidablePred called]
    (covers : CoversPlan fixture.recipe.compiled.indexed.base.plan called)
    (empty : InstancesEmpty fixture.recipe.compiled.indexed.base.locals) :
    (functions : List SourceCoreGeneralFunctions.Function) → IO (LambdaCallRowsNested fixture called functions)
  | [] => pure .nil
  | named :: rest =>
    return .cons (← observeLambdaCallRowNested fixture called covers empty named)
      (← observeLambdaCallRowsNested fixture called covers empty rest)

theorem LambdaCallRowsNested.at_slot {fixture : CompiledFixture workspace options}
    {called : DeclarationInstantiation → Prop} {functions : List SourceCoreGeneralFunctions.Function}
    (calls : LambdaCallRowsNested fixture called functions) {index : Nat}
    {named : SourceCoreGeneralFunctions.Function} (selected : functions[index]? = some named) :
    Nonempty (LambdaCallRowNested fixture called named) := by
  induction calls generalizing index with
  | nil => cases selected
  | cons row tail ih =>
    cases index with
    | zero => simp only [List.getElem?_cons_zero] at selected; cases selected; exact ⟨row⟩
    | succ index => exact ih selected

private theorem statementRoots_injective {left right : List StatementId}
    (equal : left.map NodeId.statement = right.map NodeId.statement) : left = right := by
  induction left generalizing right with
  | nil => cases right <;> simp at equal ⊢
  | cons head rest ih =>
    cases right with
    | nil => simp at equal
    | cons other tail =>
      simp only [List.map_cons, List.cons.injEq] at equal
      obtain ⟨same, tails⟩ := equal
      cases same
      simp only [ih tails]

/-- The accepted body, its coverage and its lambda checks without C4 at the header of an issued packet, from the
checks of the packet's cache row on the route with lambdas without C4: its accepted expressions are nested sites or
lambda sites. -/
theorem lambda_call_inputs_nested {fixture : CompiledFixture workspace options}
    {called : DeclarationInstantiation → Prop}
    (calls : LambdaCallRowsNested fixture called fixture.recipe.compiled.indexed.base.functions)
    {input : Input fixture.recipe.compiled} (packet : Issued input) :
    ∃ body : AcceptedNamedBodyFlow.Body
        (index (CallableIndexedOwnedSelectedNamedHeaderReceipts.reissued input.prepared packet.selected)
          packet.aligned).policy
        (index (CallableIndexedOwnedSelectedNamedHeaderReceipts.reissued input.prepared packet.selected)
          packet.aligned).fuel
        (index (CallableIndexedOwnedSelectedNamedHeaderReceipts.reissued input.prepared packet.selected)
          packet.aligned).compilerSource
        (index (CallableIndexedOwnedSelectedNamedHeaderReceipts.reissued input.prepared packet.selected)
          packet.aligned).scope
        (index (CallableIndexedOwnedSelectedNamedHeaderReceipts.reissued input.prepared packet.selected)
          packet.aligned).statements
        (index (CallableIndexedOwnedSelectedNamedHeaderReceipts.reissued input.prepared packet.selected)
          packet.aligned).result
        (index (CallableIndexedOwnedSelectedNamedHeaderReceipts.reissued input.prepared packet.selected)
          packet.aligned).reasonAt
        (index (CallableIndexedOwnedSelectedNamedHeaderReceipts.reissued input.prepared packet.selected)
          packet.aligned).fellThrough
        (index (CallableIndexedOwnedSelectedNamedHeaderReceipts.reissued input.prepared packet.selected)
          packet.aligned).escaped
        (index (CallableIndexedOwnedSelectedNamedHeaderReceipts.reissued input.prepared packet.selected)
          packet.aligned).body,
      CellAwareInvocationAcceptedFlow.Covered
        (index (CallableIndexedOwnedSelectedNamedHeaderReceipts.reissued input.prepared packet.selected)
          packet.aligned).source packet.header.function.resultType
        (CellAwareInvocationAcceptedMatches.Admitted
          (index (CallableIndexedOwnedSelectedNamedHeaderReceipts.reissued input.prepared packet.selected)
            packet.aligned))
        (CellAwareInvocationAcceptedInputs.Generalized (attachment := fun _ _ _ => True)
          (index (CallableIndexedOwnedSelectedNamedHeaderReceipts.reissued input.prepared packet.selected)
            packet.aligned)) body.tree ∧
      CellAwareInvocationAcceptedLambdaChecks.ClosedLambda (regime := lambdaRegime fixture.recipe.compiled)
        (CallableIndexedOwnedSelectedNamedHeaderReceipts.reissued input.prepared packet.selected).compilation
        (CellAwareInvocationAcceptedNamedHeaders.record
          (CallableIndexedOwnedSelectedNamedHeaderReceipts.reissued input.prepared packet.selected) packet.aligned)
        called ∧
      CellAwareInvocationAcceptedLambdaChecks.LambdaChecksNested
        (CallableIndexedOwnedSelectedNamedHeaderReceipts.reissued input.prepared packet.selected).compilation
        (CellAwareInvocationAcceptedNamedHeaders.record
          (CallableIndexedOwnedSelectedNamedHeaderReceipts.reissued input.prepared packet.selected)
          packet.aligned) := by
  obtain ⟨call⟩ := calls.at_slot input.prepared.selected
  let prepared := CallableIndexedOwnedSelectedNamedHeaderReceipts.reissued input.prepared packet.selected
  obtain ⟨body, ready, contexts⟩ := CellAwarePublicAcceptedNamedRoot.refined_body prepared packet.aligned
  have sourceEq : packet.header.function.source = CallableIndexedNamedGeneration.source input.prepared.named := by
    rw [packet.header.agreement.source, packet.aligned.named]
    rfl
  have bodyEq : packet.header.function.body = call.statements := by
    have roots : packet.header.function.source.roots = call.statements.map NodeId.statement := by
      rw [sourceEq]
      exact call.roots
    exact statementRoots_injective (packet.header.agreement.roots.symm.trans roots)
  have indexStatements : (index prepared packet.aligned).statements = call.statements := by
    have same : packet.header.function.body = prepared.compilation.statements := by
      rw [packet.aligned.function]
      rfl
    exact same.symm.trans bodyEq
  have resultEq : packet.header.function.resultType = input.prepared.named.specialized.function.inferredBodyType := by
    rw [packet.header.agreement.result, packet.aligned.named]
    rfl
  have indexShape : Shape (index prepared packet.aligned).compilerSource packet.header.function.resultType
      (fun _ => True) true (index prepared packet.aligned).statements := by
    rw [indexStatements, resultEq]
    exact call.shape
  have covered := CellAwareInvocationAcceptedBodyShape.covered (index prepared packet.aligned) rfl body.tree
    (semantic := (index prepared packet.aligned).source)
    (expected := packet.header.function.resultType)
    (admitted := CellAwareInvocationAcceptedMatches.Admitted (index prepared packet.aligned))
    (generalized := CellAwareInvocationAcceptedInputs.Generalized (attachment := fun _ _ _ => True)
      (index prepared packet.aligned))
    ready contexts indexShape
  exact ⟨body, covered,
    CellAwareInvocationAcceptedLambdaChecks.closedLambda (regime := lambdaRegime fixture.recipe.compiled)
      prepared.compilation (CellAwareInvocationAcceptedNamedHeaders.record prepared packet.aligned) call.nodes,
    CellAwareInvocationAcceptedLambdaChecks.NodeChecksNested.lambdaChecks call.lambdas⟩

/-- Every issued header of a complete inventory whose cache rows all pass the checks on the route with lambdas
without C4 is a row of the family of lambda rows without C4 at the regime of that route. -/
theorem family_lambda_row_nested {fixture : CompiledFixture workspace options} (whole : WholeInventory fixture)
    {called : DeclarationInstantiation → Prop}
    (calls : LambdaCallRowsNested fixture called fixture.recipe.compiled.indexed.base.functions)
    (support : SelectedCompilationNamedSupport.Support fixture.recipe.compiled)
    {entry : SourceCoreCallableIndexedPrograms.Entry fixture.recipe.compiled.indexed.layouts}
    (entryMember : entry ∈ fixture.recipe.compiled.indexed.entries)
    {header : CallableIndexedOwnedFunctionValues.Header fixture.recipe.compiled
      (Program.ofChecked fixture.recipe.compiled.sourceProgram)}
    (member : header ∈ headers whole.rows) :
    Nonempty (CellAwareInvocationAcceptedCallFamily.LambdaRowNested (regime := lambdaRegime fixture.recipe.compiled)
      (headers := headers whole.rows) called header) := by
  obtain ⟨input, packet, retained, same⟩ := whole.rows.mem_headers header member
  subst same
  let prepared := CallableIndexedOwnedSelectedNamedHeaderReceipts.reissued input.prepared packet.selected
  have diagnostic : CallableIndexedOwnedPublicDiagnosticReceipts.Receipt prepared :=
    ⟨packet.selected.diagnostics, packet.selected.found, rfl⟩
  obtain ⟨_source, _signatures, _typing, projection, native⟩ :=
    CellAwareInvocationAcceptedNamedHeaders.static_inputs prepared packet.aligned fixture.ready entryMember
      (support.certified packet.header)
  have issuer := CellAwareNamedDiagnosticIssuer.of_prepared prepared diagnostic packet.aligned
  rw [packet.aligned.reasonAt, packet.aligned.named] at issuer
  obtain ⟨body, covered, _closed, _lambdas⟩ := lambda_call_inputs_nested calls packet
  obtain ⟨call⟩ := calls.at_slot input.prepared.selected
  obtain ⟨_sidecar, _issued, bodySelected⟩ := whole.invocation packet retained
  exact ⟨CellAwareInvocationAcceptedCallFamily.LambdaRowNested.mk (regime := lambdaRegime fixture.recipe.compiled)
    (named := prepared.named)
    (diagnostics := prepared.diagnostics)
    (generation := prepared.compilation)
    (record := CellAwareInvocationAcceptedNamedHeaders.record prepared packet.aligned)
    (sameNamed := packet.aligned.named)
    (sameLayouts := packet.aligned.layouts)
    (sameGlobals := packet.aligned.globals)
    (sameBindings := packet.aligned.bindings)
    (sameBody := packet.aligned.body)
    (sameSolved := packet.aligned.solved)
    (projection := projection)
    (issued := CallableIndexedOwnedIssuedAssignmentRecipes.of_prepared prepared diagnostic)
    (assignments := CallableIndexedOwnedPublicDiagnosticReceipts.assignments_prepared prepared diagnostic)
    (body := body)
    (covered := covered)
    (native := native)
    (issuer := issuer)
    (nodes := call.nodes)
    (lambdas := call.lambdas)
    (ports := CellAwareInvocationAcceptedCallAuthority.ports whole.rows whole.complete prepared.compilation
      (CellAwareInvocationAcceptedNamedHeaders.record prepared packet.aligned))
    (valuePorts := fun _ => CellAwareNamedValuePorts.ports whole.rows whole.complete prepared.compilation)
    (bodySelected := bodySelected)⟩

end Tests.SourceCoreAcceptedNestedClosures
end

section
/-! The program and the declarative typing of its two functions, constructed from checked source observations. A
lambda's body is typed at the lambda's context, the context it is formed in with the lambda's parameter: the inner
lambda of `curried` at the outer lambda's context, whose body returns it, and the inner lambda of `nested` at the
outer lambda's context, where its body declares `inner` from it. `curried`'s `adder(value)` is an indirect call whose
result is a function. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
namespace Tests.SourceCoreAcceptedNestedClosures
open Solcore Frontend SourceInference SourceSemantics
open Tests.SourceCoreAcceptedFixture (observed)
open Tests.SourceCoreOperatorCalls (functionType TypedNode Call)
open Tests.SourceCoreAcceptedClosures (Sum observeSum LocalBinder observeLocalBinder)
open Tests.SourceCoreNamedBranch (Read observeRead)

def workspace : Workspace.RawWorkspace := {
  entry := "main.solc", externalLibraries := [], mainSources := [{
    path := "main.solc", content := String.intercalate "\n" [
      "pragma solcore;",
      "function curried(value: word) returns (word) {",
      "  let adder: function(word) returns (function(word) returns (word)) =",
      "    lam(x: word) -> function(word) returns (word) { return lam(y: word) -> word { return x + y; }; };",
      "  let add: function(word) returns (word) = adder(value);",
      "  return add(add(value));",
      "}",
      "function nested(value: word) returns (word) {",
      "  let outer: function(word) returns (word) = lam(item: word) -> word {",
      "    let inner: function(word) returns (word) = lam(y: word) -> word { return y + item; };",
      "    return inner(item);",
      "  };",
      "  return outer(value);",
      "}" ]}] }

def options : SourceCoreCompiler.Options :=
  {checkingFuel := 1000, compilationFuel := 1000, specializationBudget := 128}

/-- The type of `curried`'s `adder`: a function of one `word` that returns a function of one `word`. -/
def adderType : TypeSystem.Ty := .function .word functionType

/-- An indirect call of one `word` argument whose result is a function of one `word`, without requirements or
coercions; `Tests.SourceCoreOperatorCalls.Call` has the call whose result is a `word`. -/
structure FunctionCall (source : TypedSource) (callee argument : ExpressionId) extends TypedNode source functionType
    where
  metadata : IndirectCallResolution
  form : node.form = .call callee [argument] (.indirect metadata)
  application : metadata = ⟨1, .word, .word, []⟩

theorem FunctionCall.typed {source : TypedSource} {callee argument : ExpressionId}
    (call : FunctionCall source callee argument) {context : SourceSemantics.Context}
    (callable : TypeAdmissible context functionType)
    (calleeTyped : ExpressionHasType source context callee adderType)
    (argumentTyped : ExpressionHasType source context argument .word) :
    ExpressionHasType source context call.node.id functionType := by
  have application : IndirectApplicationValid context call.metadata [.word] .word := by
    rw [call.application]
    exact .intro rfl rfl rfl (.nil _)
  have typed : ExpressionHasType source context call.node.id call.node.type := by
    refine .intro (lookupExpression?_sound call.found)
      (call.form ▸ ExpressionFormHasRawType.indirectCall calleeTyped (.cons argumentTyped (.nil _)) application)
      call.raw callable (call.type.symm ▸ callable) ?_
    rw [call.requirements, call.coercions, call.type, call.application]
    exact .indirectCall (by intro id member; cases member) (.nil _) rfl
  exact Eq.mp (congrArg (fun type => ExpressionHasType source context call.node.id type) call.type) typed

def observeFunctionCall (source : TypedSource) (callee argument : ExpressionId) (node : ExpressionNode) :
    IO (FunctionCall source callee argument) := do
  let typed ← Tests.SourceCoreOperatorCalls.observeNode source node functionType
  let .call _ _ (.indirect metadata) := typed.node.form | throw (IO.userError "function call: indirect call expected")
  let ⟨form⟩ ← observed (typed.node.form = .call callee [argument] (.indirect metadata)) "function call form"
  let ⟨application⟩ ← observed (metadata = ⟨1, .word, .word, []⟩) "function call original metadata"
  return { toTypedNode := typed, metadata, form, application }

/-- A monomorphic local of a row extends the context of the row's input after one more local, from whose
identifier its own differs. -/
theorem local_extends {source : TypedSource} {input other binder : TypedBinder} {type : TypeSystem.Ty}
    (facts : LocalBinder source.owner input binder type) (fresh : binder.id ≠ other.id)
    {signatures : ProgramSignatures} {signature : ProgramFunctionSignature} {function : CheckedFunction}
    {owner : Resolved.DeclarationId} {lexical : SourceSemantics.Context}
    (head : BinderExtends owner (checkedBodyContext signatures signature function) input lexical)
    (admissible : TypeAdmissible (lexical.withLocal other.id other.scheme other.schemeRequirements) type) :
    BinderExtends source.owner (lexical.withLocal other.id other.scheme other.schemeRequirements) binder
      ((lexical.withLocal other.id other.scheme other.schemeRequirements).withLocal binder.id binder.scheme
        binder.schemeRequirements) := by
  apply BinderExtends.intro
  · exact {
      owned := facts.owned
      scheme := facts.scheme.symm ▸ SchemeWellFormed.monoAdmissible admissible
      quantified_fresh := by rw [facts.scheme]; simp [SchemeQuantifiersFresh, TypeSystem.Scheme.mono]
      monomorphic_requirements_empty := fun _ => facts.requirements }
  · cases head
    simp [LocalFresh, Context.withLocal, checkedBodyContext, declarationContext, Context.ofSignatures,
      Context.forDeclaration, Context.withAssumptions, Context.withSolvedRequirements,
      Context.withResidualTypeVariables, fresh, facts.distinct]

/-- `curried`'s body, found by following the statement graph: the declaration of `adder` from a lambda of one
parameter whose body returns a lambda of one parameter that returns the outer parameter plus its own, the
declaration of `add` from `adder(value)`, and the return of `add(add(value))`. -/
structure CurriedParts (source : TypedSource) where
  binder : TypedBinder
  adder : TypedBinder
  add : TypedBinder
  parameter : TypedBinder
  innerParameter : TypedBinder
  lambda : TypedNode source adderType
  bodyReturn : StatementNode
  innerLambda : TypedNode source functionType
  left : Read source parameter .word
  right : Read source innerParameter .word
  sum : Sum source left.node.id right.node.id
  innerReturn : StatementNode
  adderCallee : Read source adder adderType
  argument : Read source binder .word
  applied : FunctionCall source adderCallee.node.id argument.node.id
  innerCallee : Read source add functionType
  innerArgument : Read source binder .word
  inner : Call source innerCallee.node.id innerArgument.node.id
  outerCallee : Read source add functionType
  outer : Call source outerCallee.node.id inner.node.id
  declared : StatementNode
  bound : StatementNode
  returned : StatementNode
  inputs : source.inputs = [binder]
  roots : source.roots = [.statement declared.id, .statement bound.id, .statement returned.id]
  declaredFound : source.lookupStatement? declared.id = some declared
  declaredForm : declared.form = .letDecl adder (some lambda.node.id)
  lambdaForm : lambda.node.form = .lambda [parameter] functionType [bodyReturn.id]
  bodyReturnFound : source.lookupStatement? bodyReturn.id = some bodyReturn
  bodyReturnForm : bodyReturn.form = .returnStmt (some innerLambda.node.id)
  innerLambdaForm : innerLambda.node.form = .lambda [innerParameter] .word [innerReturn.id]
  innerReturnFound : source.lookupStatement? innerReturn.id = some innerReturn
  innerReturnForm : innerReturn.form = .returnStmt (some sum.node.id)
  boundFound : source.lookupStatement? bound.id = some bound
  boundForm : bound.form = .letDecl add (some applied.node.id)
  returnedFound : source.lookupStatement? returned.id = some returned
  returnedForm : returned.form = .returnStmt (some outer.node.id)

def observeCurriedParts (source : TypedSource) : IO (CurriedParts source) := do
  let [binder] := source.inputs | throw (IO.userError "curried input")
  let [.statement declaredId, .statement boundId, .statement returnedId] := source.roots
    | throw (IO.userError "curried roots")
  let some declared := source.lookupStatement? declaredId | throw (IO.userError "curried let adder")
  let some bound := source.lookupStatement? boundId | throw (IO.userError "curried let add")
  let some returned := source.lookupStatement? returnedId | throw (IO.userError "curried return")
  let .letDecl adder (some lambdaId) := declared.form | throw (IO.userError "curried let adder form")
  let .letDecl add (some appliedId) := bound.form | throw (IO.userError "curried let add form")
  let .returnStmt (some outerId) := returned.form | throw (IO.userError "curried return form")
  let some lambdaNode := source.lookupExpression? lambdaId | throw (IO.userError "curried lambda")
  let .lambda [parameter] _ [bodyReturnId] := lambdaNode.form | throw (IO.userError "curried lambda form")
  let some bodyReturn := source.lookupStatement? bodyReturnId | throw (IO.userError "curried lambda return")
  let .returnStmt (some innerLambdaId) := bodyReturn.form | throw (IO.userError "curried lambda return form")
  let some innerLambdaNode := source.lookupExpression? innerLambdaId | throw (IO.userError "curried inner lambda")
  let .lambda [innerParameter] _ [innerReturnId] := innerLambdaNode.form
    | throw (IO.userError "curried inner lambda form")
  let some innerReturn := source.lookupStatement? innerReturnId | throw (IO.userError "curried inner return")
  let .returnStmt (some sumId) := innerReturn.form | throw (IO.userError "curried inner return form")
  let some sumNode := source.lookupExpression? sumId | throw (IO.userError "curried sum")
  let .binary leftId _ rightId := sumNode.form | throw (IO.userError "curried sum form")
  let some leftNode := source.lookupExpression? leftId | throw (IO.userError "curried sum left")
  let some rightNode := source.lookupExpression? rightId | throw (IO.userError "curried sum right")
  let some appliedNode := source.lookupExpression? appliedId | throw (IO.userError "curried application")
  let .call adderCalleeId [argumentId] _ := appliedNode.form | throw (IO.userError "curried application form")
  let some adderCalleeNode := source.lookupExpression? adderCalleeId | throw (IO.userError "curried adder callee")
  let some argumentNode := source.lookupExpression? argumentId | throw (IO.userError "curried adder argument")
  let some outerNode := source.lookupExpression? outerId | throw (IO.userError "curried outer call")
  let .call outerCalleeId [innerId] _ := outerNode.form | throw (IO.userError "curried outer call form")
  let some innerNode := source.lookupExpression? innerId | throw (IO.userError "curried inner call")
  let .call innerCalleeId [innerArgumentId] _ := innerNode.form | throw (IO.userError "curried inner call form")
  let some outerCalleeNode := source.lookupExpression? outerCalleeId | throw (IO.userError "curried outer callee")
  let some innerCalleeNode := source.lookupExpression? innerCalleeId | throw (IO.userError "curried inner callee")
  let some innerArgumentNode := source.lookupExpression? innerArgumentId
    | throw (IO.userError "curried inner argument")
  let lambda ← Tests.SourceCoreOperatorCalls.observeNode source lambdaNode adderType
  let innerLambda ← Tests.SourceCoreOperatorCalls.observeNode source innerLambdaNode functionType
  let left ← observeRead source parameter leftNode .word
  let right ← observeRead source innerParameter rightNode .word
  let sum ← observeSum source left.node.id right.node.id sumNode
  let adderCallee ← observeRead source adder adderCalleeNode adderType
  let argument ← observeRead source binder argumentNode .word
  let applied ← observeFunctionCall source adderCallee.node.id argument.node.id appliedNode
  let innerCallee ← observeRead source add innerCalleeNode functionType
  let innerArgument ← observeRead source binder innerArgumentNode .word
  let inner ← Tests.SourceCoreOperatorCalls.observeCall source innerCallee.node.id innerArgument.node.id innerNode
  let outerCallee ← observeRead source add outerCalleeNode functionType
  let outer ← Tests.SourceCoreOperatorCalls.observeCall source outerCallee.node.id inner.node.id outerNode
  let ⟨inputs⟩ ← observed (source.inputs = [binder]) "curried inputs"
  let ⟨roots⟩ ← observed (source.roots = [.statement declared.id, .statement bound.id, .statement returned.id])
    "curried roots shape"
  let ⟨declaredFound⟩ ← observed (source.lookupStatement? declared.id = some declared) "curried declaredFound"
  let ⟨declaredForm⟩ ← observed (declared.form = .letDecl adder (some lambda.node.id)) "curried declaredForm"
  let ⟨lambdaForm⟩ ← observed (lambda.node.form = .lambda [parameter] functionType [bodyReturn.id])
    "curried lambdaForm"
  let ⟨bodyReturnFound⟩ ← observed (source.lookupStatement? bodyReturn.id = some bodyReturn)
    "curried bodyReturnFound"
  let ⟨bodyReturnForm⟩ ← observed (bodyReturn.form = .returnStmt (some innerLambda.node.id))
    "curried bodyReturnForm"
  let ⟨innerLambdaForm⟩ ← observed (innerLambda.node.form = .lambda [innerParameter] .word [innerReturn.id])
    "curried innerLambdaForm"
  let ⟨innerReturnFound⟩ ← observed (source.lookupStatement? innerReturn.id = some innerReturn)
    "curried innerReturnFound"
  let ⟨innerReturnForm⟩ ← observed (innerReturn.form = .returnStmt (some sum.node.id)) "curried innerReturnForm"
  let ⟨boundFound⟩ ← observed (source.lookupStatement? bound.id = some bound) "curried boundFound"
  let ⟨boundForm⟩ ← observed (bound.form = .letDecl add (some applied.node.id)) "curried boundForm"
  let ⟨returnedFound⟩ ← observed (source.lookupStatement? returned.id = some returned) "curried returnedFound"
  let ⟨returnedForm⟩ ← observed (returned.form = .returnStmt (some outer.node.id)) "curried returnedForm"
  return ⟨binder, adder, add, parameter, innerParameter, lambda, bodyReturn, innerLambda, left, right, sum,
    innerReturn, adderCallee, argument, applied, innerCallee, innerArgument, inner, outerCallee, outer, declared, bound,
    returned, inputs, roots, declaredFound, declaredForm, lambdaForm, bodyReturnFound, bodyReturnForm,
    innerLambdaForm, innerReturnFound, innerReturnForm, boundFound, boundForm, returnedFound, returnedForm⟩

/-- `curried`'s body with its signature and binder facts. -/
structure CurriedShape (function : CheckedFunction) (signature : ProgramFunctionSignature) where
  parts : CurriedParts function.typedBody
  parameters : signature.scheme.parameters = []
  inputTypes : signature.parameterTypes = [.word]
  returns : signature.returnTypes = [.word]
  binderRequirements : parts.binder.schemeRequirements = []
  adder : LocalBinder function.typedBody.owner parts.binder parts.adder adderType
  add : LocalBinder function.typedBody.owner parts.binder parts.add functionType
  parameter : LocalBinder function.typedBody.owner parts.binder parts.parameter .word
  innerParameter : LocalBinder function.typedBody.owner parts.binder parts.innerParameter .word
  addAdder : parts.add.id ≠ parts.adder.id
  innerOuter : parts.innerParameter.id ≠ parts.parameter.id
  declaredType : parts.declared.type = .unit
  bodyReturnType : parts.bodyReturn.type = functionType
  innerReturnType : parts.innerReturn.type = .word
  boundType : parts.bound.type = .unit
  returnedType : parts.returned.type = .word

theorem CurriedShape.statementTyping {function : CheckedFunction} {signature : ProgramFunctionSignature}
    (shape : CurriedShape function signature) (signatures : ProgramSignatures) :
    CheckedBodyStatementsHaveType signatures signature function := by
  intro statements roots
  have same : statements = [shape.parts.declared.id, shape.parts.bound.id, shape.parts.returned.id] :=
    statementRoots_injective (roots.symm.trans shape.parts.roots)
  subst statements
  rw [shape.returns]
  let facts : StatementFacts := {type := .word, hasValue := true, sawReturn := true, control := .returned}
  let formed : StatementFacts := {type := functionType, hasValue := true, sawReturn := true, control := .returned}
  let ordinary : StatementFacts := {type := .unit, hasValue := false, sawReturn := false, control := .ordinary .unit}
  refine ⟨BodyFacts.cons ordinary (BodyFacts.cons ordinary (BodyFacts.singleton facts)), rfl, ?_⟩
  intro lexical extension
  rw [shape.parts.inputs, shape.inputTypes] at extension
  cases extension with
  | cons scheme head tail =>
    cases tail
    have binders : TypeParameterBindersWellFormed lexical := by
      rw [TypeParameterBindersWellFormed, head.context_fields.2.2.1]
      simp [checkedBodyContext, declarationContext, Context.ofSignatures, Context.forDeclaration,
        Context.withAssumptions, Context.withSolvedRequirements, Context.withResidualTypeVariables, shape.parameters]
    have word : TypeAdmissible lexical .word := ⟨binders, .builtin .word⟩
    have adderAdmissible : TypeAdmissible lexical adderType :=
      ⟨binders, .function (.builtin .word) (.function (.builtin .word) (.builtin .word))⟩
    have parameterExtended := shape.parameter.extends head word
    let lambdaContext := lexical.withLocal shape.parts.parameter.id shape.parts.parameter.scheme
      shape.parts.parameter.schemeRequirements
    have lambdaWord : TypeAdmissible lambdaContext .word := ⟨binders, .builtin .word⟩
    have lambdaCallable : TypeAdmissible lambdaContext functionType :=
      ⟨binders, .function (.builtin .word) (.builtin .word)⟩
    have innerExtended := local_extends shape.innerParameter shape.innerOuter head lambdaWord
    let innerContext := lambdaContext.withLocal shape.parts.innerParameter.id shape.parts.innerParameter.scheme
      shape.parts.innerParameter.schemeRequirements
    have innerWord : TypeAdmissible innerContext .word := ⟨binders, .builtin .word⟩
    have leftTyped := shape.parts.left.typed shape.parameter.scheme shape.parameter.requirements innerWord
      (.tail shape.innerOuter parameterExtended.local_self)
      (.tail shape.innerOuter parameterExtended.local_scheme_requirements_self)
    have rightTyped := shape.parts.right.typed shape.innerParameter.scheme shape.innerParameter.requirements
      innerWord innerExtended.local_self innerExtended.local_scheme_requirements_self
    have sumTyped := shape.parts.sum.typed innerWord leftTyped rightTyped
    have innerReturnTyped : StatementHasType function.typedBody ⟨.word, 0⟩ innerContext shape.parts.innerReturn.id
        innerContext facts :=
      .returnValue (lookupStatement?_sound shape.parts.innerReturnFound) shape.parts.innerReturnForm sumTyped
        shape.innerReturnType
    have innerLambdaTyped :
        ExpressionHasType function.typedBody lambdaContext shape.parts.innerLambda.node.id functionType :=
      shape.parts.innerLambda.ordinary lambdaCallable (shape.parts.innerLambdaForm ▸ ExpressionFormHasRawType.lambda
        (by simp) (.cons shape.innerParameter.scheme innerExtended (.nil _)) (.singleton innerReturnTyped)
        ⟨rfl, rfl, .inl ⟨rfl, rfl⟩⟩)
    have bodyReturnTyped : StatementHasType function.typedBody ⟨functionType, 0⟩ lambdaContext
        shape.parts.bodyReturn.id lambdaContext formed :=
      .returnValue (lookupStatement?_sound shape.parts.bodyReturnFound) shape.parts.bodyReturnForm innerLambdaTyped
        shape.bodyReturnType
    have lambdaTyped : ExpressionHasType function.typedBody lexical shape.parts.lambda.node.id adderType :=
      shape.parts.lambda.ordinary adderAdmissible (shape.parts.lambdaForm ▸ ExpressionFormHasRawType.lambda
        (by simp) (.cons shape.parameter.scheme parameterExtended (.nil _)) (.singleton bodyReturnTyped)
        ⟨rfl, rfl, .inl ⟨rfl, rfl⟩⟩)
    have adderExtended := shape.adder.extends head adderAdmissible
    let locals := lexical.withLocal shape.parts.adder.id shape.parts.adder.scheme shape.parts.adder.schemeRequirements
    have declaredTyped : StatementHasType function.typedBody ⟨.word, 0⟩ lexical shape.parts.declared.id locals
        ordinary := by
      apply StatementHasType.letInitialized (lookupStatement?_sound shape.parts.declaredFound)
        shape.parts.declaredForm
      · simpa only [shape.adder.scheme, TypeSystem.Scheme.mono] using lambdaTyped
      · rw [shape.adder.scheme]; rfl
      · rw [shape.adder.scheme]; rfl
      · exact adderExtended
      · exact shape.declaredType
    have localWord : TypeAdmissible locals .word := ⟨binders, .builtin .word⟩
    have localCallable : TypeAdmissible locals functionType := ⟨binders, .function (.builtin .word) (.builtin .word)⟩
    have localAdder : TypeAdmissible locals adderType :=
      ⟨binders, .function (.builtin .word) (.function (.builtin .word) (.builtin .word))⟩
    have adderCalleeTyped := shape.parts.adderCallee.typed shape.adder.scheme shape.adder.requirements localAdder
      adderExtended.local_self adderExtended.local_scheme_requirements_self
    have argumentTyped := shape.parts.argument.typed scheme shape.binderRequirements localWord
      (.tail shape.adder.distinct head.local_self) (.tail shape.adder.distinct head.local_scheme_requirements_self)
    have appliedTyped := shape.parts.applied.typed localCallable adderCalleeTyped argumentTyped
    have addExtended := local_extends shape.add shape.addAdder head localCallable
    let bodyLocals := locals.withLocal shape.parts.add.id shape.parts.add.scheme shape.parts.add.schemeRequirements
    have boundTyped : StatementHasType function.typedBody ⟨.word, 0⟩ locals shape.parts.bound.id bodyLocals
        ordinary := by
      apply StatementHasType.letInitialized (lookupStatement?_sound shape.parts.boundFound) shape.parts.boundForm
      · simpa only [shape.add.scheme, TypeSystem.Scheme.mono] using appliedTyped
      · rw [shape.add.scheme]; rfl
      · rw [shape.add.scheme]; rfl
      · exact addExtended
      · exact shape.boundType
    have bodyWord : TypeAdmissible bodyLocals .word := ⟨binders, .builtin .word⟩
    have bodyCallable : TypeAdmissible bodyLocals functionType := ⟨binders, .function (.builtin .word) (.builtin .word)⟩
    have innerCalleeTyped := shape.parts.innerCallee.typed shape.add.scheme shape.add.requirements bodyCallable
      addExtended.local_self addExtended.local_scheme_requirements_self
    have outerCalleeTyped := shape.parts.outerCallee.typed shape.add.scheme shape.add.requirements bodyCallable
      addExtended.local_self addExtended.local_scheme_requirements_self
    have innerArgumentTyped := shape.parts.innerArgument.typed scheme shape.binderRequirements bodyWord
      (.tail shape.add.distinct (.tail shape.adder.distinct head.local_self))
      (.tail shape.add.distinct (.tail shape.adder.distinct head.local_scheme_requirements_self))
    have innerTyped := shape.parts.inner.typed bodyWord innerCalleeTyped innerArgumentTyped
    have outerTyped := shape.parts.outer.typed bodyWord outerCalleeTyped innerTyped
    exact ⟨_, .cons declaredTyped (.cons boundTyped (.singleton (.returnValue
      (lookupStatement?_sound shape.parts.returnedFound) shape.parts.returnedForm outerTyped shape.returnedType)))⟩

def observeCurried (function : CheckedFunction) (signature : ProgramFunctionSignature) :
    IO (CurriedShape function signature) := do
  let parts ← observeCurriedParts function.typedBody
  let ⟨parameters⟩ ← observed (signature.scheme.parameters = []) "curried parameters"
  let ⟨inputTypes⟩ ← observed (signature.parameterTypes = [.word]) "curried inputTypes"
  let ⟨returns⟩ ← observed (signature.returnTypes = [.word]) "curried returns"
  let ⟨binderRequirements⟩ ← observed (parts.binder.schemeRequirements = []) "curried binderRequirements"
  let ⟨adder⟩ ← observeLocalBinder function.typedBody.owner parts.binder parts.adder adderType "curried adder"
  let ⟨add⟩ ← observeLocalBinder function.typedBody.owner parts.binder parts.add functionType "curried add"
  let ⟨parameter⟩ ← observeLocalBinder function.typedBody.owner parts.binder parts.parameter .word "curried x"
  let ⟨innerParameter⟩ ← observeLocalBinder function.typedBody.owner parts.binder parts.innerParameter .word
    "curried y"
  let ⟨addAdder⟩ ← observed (parts.add.id ≠ parts.adder.id) "curried addAdder"
  let ⟨innerOuter⟩ ← observed (parts.innerParameter.id ≠ parts.parameter.id) "curried innerOuter"
  let ⟨declaredType⟩ ← observed (parts.declared.type = .unit) "curried declaredType"
  let ⟨bodyReturnType⟩ ← observed (parts.bodyReturn.type = functionType) "curried bodyReturnType"
  let ⟨innerReturnType⟩ ← observed (parts.innerReturn.type = .word) "curried innerReturnType"
  let ⟨boundType⟩ ← observed (parts.bound.type = .unit) "curried boundType"
  let ⟨returnedType⟩ ← observed (parts.returned.type = .word) "curried returnedType"
  return ⟨parts, parameters, inputTypes, returns, binderRequirements, adder, add, parameter, innerParameter, addAdder,
    innerOuter, declaredType, bodyReturnType, innerReturnType, boundType, returnedType⟩

/-- `nested`'s body: the declaration of `outer` from a lambda of one parameter whose body declares `inner` from a
lambda of one parameter that returns its parameter plus the outer one and returns `inner(item)`, and the return of
`outer(value)`. -/
structure NestedParts (source : TypedSource) where
  binder : TypedBinder
  callable : TypedBinder
  parameter : TypedBinder
  inner : TypedBinder
  innerParameter : TypedBinder
  lambda : TypedNode source functionType
  bodyDeclared : StatementNode
  innerLambda : TypedNode source functionType
  left : Read source innerParameter .word
  right : Read source parameter .word
  sum : Sum source left.node.id right.node.id
  innerReturn : StatementNode
  bodyCallee : Read source inner functionType
  bodyArgument : Read source parameter .word
  bodyCall : Call source bodyCallee.node.id bodyArgument.node.id
  bodyReturn : StatementNode
  callee : Read source callable functionType
  outerArgument : Read source binder .word
  call : Call source callee.node.id outerArgument.node.id
  declared : StatementNode
  returned : StatementNode
  inputs : source.inputs = [binder]
  roots : source.roots = [.statement declared.id, .statement returned.id]
  declaredFound : source.lookupStatement? declared.id = some declared
  declaredForm : declared.form = .letDecl callable (some lambda.node.id)
  lambdaForm : lambda.node.form = .lambda [parameter] .word [bodyDeclared.id, bodyReturn.id]
  bodyDeclaredFound : source.lookupStatement? bodyDeclared.id = some bodyDeclared
  bodyDeclaredForm : bodyDeclared.form = .letDecl inner (some innerLambda.node.id)
  innerLambdaForm : innerLambda.node.form = .lambda [innerParameter] .word [innerReturn.id]
  innerReturnFound : source.lookupStatement? innerReturn.id = some innerReturn
  innerReturnForm : innerReturn.form = .returnStmt (some sum.node.id)
  bodyReturnFound : source.lookupStatement? bodyReturn.id = some bodyReturn
  bodyReturnForm : bodyReturn.form = .returnStmt (some bodyCall.node.id)
  returnedFound : source.lookupStatement? returned.id = some returned
  returnedForm : returned.form = .returnStmt (some call.node.id)

def observeNestedParts (source : TypedSource) : IO (NestedParts source) := do
  let [binder] := source.inputs | throw (IO.userError "nested input")
  let [.statement declaredId, .statement returnedId] := source.roots | throw (IO.userError "nested roots")
  let some declared := source.lookupStatement? declaredId | throw (IO.userError "nested let")
  let some returned := source.lookupStatement? returnedId | throw (IO.userError "nested return")
  let .letDecl callable (some lambdaId) := declared.form | throw (IO.userError "nested let form")
  let .returnStmt (some callId) := returned.form | throw (IO.userError "nested return form")
  let some lambdaNode := source.lookupExpression? lambdaId | throw (IO.userError "nested lambda")
  let .lambda [parameter] _ [bodyDeclaredId, bodyReturnId] := lambdaNode.form
    | throw (IO.userError "nested lambda form")
  let some bodyDeclared := source.lookupStatement? bodyDeclaredId | throw (IO.userError "nested lambda let")
  let some bodyReturn := source.lookupStatement? bodyReturnId | throw (IO.userError "nested lambda return")
  let .letDecl inner (some innerLambdaId) := bodyDeclared.form | throw (IO.userError "nested lambda let form")
  let .returnStmt (some bodyCallId) := bodyReturn.form | throw (IO.userError "nested lambda return form")
  let some innerLambdaNode := source.lookupExpression? innerLambdaId | throw (IO.userError "nested inner lambda")
  let .lambda [innerParameter] _ [innerReturnId] := innerLambdaNode.form
    | throw (IO.userError "nested inner lambda form")
  let some innerReturn := source.lookupStatement? innerReturnId | throw (IO.userError "nested inner return")
  let .returnStmt (some sumId) := innerReturn.form | throw (IO.userError "nested inner return form")
  let some sumNode := source.lookupExpression? sumId | throw (IO.userError "nested sum")
  let .binary leftId _ rightId := sumNode.form | throw (IO.userError "nested sum form")
  let some leftNode := source.lookupExpression? leftId | throw (IO.userError "nested sum left")
  let some rightNode := source.lookupExpression? rightId | throw (IO.userError "nested sum right")
  let some bodyCallNode := source.lookupExpression? bodyCallId | throw (IO.userError "nested body call")
  let .call bodyCalleeId [bodyArgumentId] _ := bodyCallNode.form | throw (IO.userError "nested body call form")
  let some bodyCalleeNode := source.lookupExpression? bodyCalleeId | throw (IO.userError "nested body callee")
  let some bodyArgumentNode := source.lookupExpression? bodyArgumentId | throw (IO.userError "nested body argument")
  let some callNode := source.lookupExpression? callId | throw (IO.userError "nested call")
  let .call calleeId [outerArgumentId] _ := callNode.form | throw (IO.userError "nested call form")
  let some calleeNode := source.lookupExpression? calleeId | throw (IO.userError "nested callee")
  let some outerArgumentNode := source.lookupExpression? outerArgumentId | throw (IO.userError "nested argument")
  let lambda ← Tests.SourceCoreOperatorCalls.observeNode source lambdaNode functionType
  let innerLambda ← Tests.SourceCoreOperatorCalls.observeNode source innerLambdaNode functionType
  let left ← observeRead source innerParameter leftNode .word
  let right ← observeRead source parameter rightNode .word
  let sum ← observeSum source left.node.id right.node.id sumNode
  let bodyCallee ← observeRead source inner bodyCalleeNode functionType
  let bodyArgument ← observeRead source parameter bodyArgumentNode .word
  let bodyCall ← Tests.SourceCoreOperatorCalls.observeCall source bodyCallee.node.id bodyArgument.node.id
    bodyCallNode
  let callee ← observeRead source callable calleeNode functionType
  let outerArgument ← observeRead source binder outerArgumentNode .word
  let call ← Tests.SourceCoreOperatorCalls.observeCall source callee.node.id outerArgument.node.id callNode
  let ⟨inputs⟩ ← observed (source.inputs = [binder]) "nested inputs"
  let ⟨roots⟩ ← observed (source.roots = [.statement declared.id, .statement returned.id]) "nested roots shape"
  let ⟨declaredFound⟩ ← observed (source.lookupStatement? declared.id = some declared) "nested declaredFound"
  let ⟨declaredForm⟩ ← observed (declared.form = .letDecl callable (some lambda.node.id)) "nested declaredForm"
  let ⟨lambdaForm⟩ ← observed (lambda.node.form = .lambda [parameter] .word [bodyDeclared.id, bodyReturn.id])
    "nested lambdaForm"
  let ⟨bodyDeclaredFound⟩ ← observed (source.lookupStatement? bodyDeclared.id = some bodyDeclared)
    "nested bodyDeclaredFound"
  let ⟨bodyDeclaredForm⟩ ← observed (bodyDeclared.form = .letDecl inner (some innerLambda.node.id))
    "nested bodyDeclaredForm"
  let ⟨innerLambdaForm⟩ ← observed (innerLambda.node.form = .lambda [innerParameter] .word [innerReturn.id])
    "nested innerLambdaForm"
  let ⟨innerReturnFound⟩ ← observed (source.lookupStatement? innerReturn.id = some innerReturn)
    "nested innerReturnFound"
  let ⟨innerReturnForm⟩ ← observed (innerReturn.form = .returnStmt (some sum.node.id)) "nested innerReturnForm"
  let ⟨bodyReturnFound⟩ ← observed (source.lookupStatement? bodyReturn.id = some bodyReturn) "nested bodyReturnFound"
  let ⟨bodyReturnForm⟩ ← observed (bodyReturn.form = .returnStmt (some bodyCall.node.id)) "nested bodyReturnForm"
  let ⟨returnedFound⟩ ← observed (source.lookupStatement? returned.id = some returned) "nested returnedFound"
  let ⟨returnedForm⟩ ← observed (returned.form = .returnStmt (some call.node.id)) "nested returnedForm"
  return ⟨binder, callable, parameter, inner, innerParameter, lambda, bodyDeclared, innerLambda, left, right, sum,
    innerReturn, bodyCallee, bodyArgument, bodyCall, bodyReturn, callee, outerArgument, call, declared, returned,
    inputs, roots, declaredFound, declaredForm, lambdaForm, bodyDeclaredFound, bodyDeclaredForm, innerLambdaForm,
    innerReturnFound, innerReturnForm, bodyReturnFound, bodyReturnForm, returnedFound, returnedForm⟩

/-- `nested`'s body with its signature and binder facts. -/
structure NestedShape (function : CheckedFunction) (signature : ProgramFunctionSignature) where
  parts : NestedParts function.typedBody
  parameters : signature.scheme.parameters = []
  inputTypes : signature.parameterTypes = [.word]
  returns : signature.returnTypes = [.word]
  binderRequirements : parts.binder.schemeRequirements = []
  callable : LocalBinder function.typedBody.owner parts.binder parts.callable functionType
  parameter : LocalBinder function.typedBody.owner parts.binder parts.parameter .word
  inner : LocalBinder function.typedBody.owner parts.binder parts.inner functionType
  innerParameter : LocalBinder function.typedBody.owner parts.binder parts.innerParameter .word
  innerOuter : parts.inner.id ≠ parts.parameter.id
  innerParameterOuter : parts.innerParameter.id ≠ parts.parameter.id
  declaredType : parts.declared.type = .unit
  bodyDeclaredType : parts.bodyDeclared.type = .unit
  innerReturnType : parts.innerReturn.type = .word
  bodyReturnType : parts.bodyReturn.type = .word
  returnedType : parts.returned.type = .word

theorem NestedShape.statementTyping {function : CheckedFunction} {signature : ProgramFunctionSignature}
    (shape : NestedShape function signature) (signatures : ProgramSignatures) :
    CheckedBodyStatementsHaveType signatures signature function := by
  intro statements roots
  have same : statements = [shape.parts.declared.id, shape.parts.returned.id] :=
    statementRoots_injective (roots.symm.trans shape.parts.roots)
  subst statements
  rw [shape.returns]
  let facts : StatementFacts := {type := .word, hasValue := true, sawReturn := true, control := .returned}
  let ordinary : StatementFacts := {type := .unit, hasValue := false, sawReturn := false, control := .ordinary .unit}
  refine ⟨BodyFacts.cons ordinary (BodyFacts.singleton facts), rfl, ?_⟩
  intro lexical extension
  rw [shape.parts.inputs, shape.inputTypes] at extension
  cases extension with
  | cons scheme head tail =>
    cases tail
    have binders : TypeParameterBindersWellFormed lexical := by
      rw [TypeParameterBindersWellFormed, head.context_fields.2.2.1]
      simp [checkedBodyContext, declarationContext, Context.ofSignatures, Context.forDeclaration,
        Context.withAssumptions, Context.withSolvedRequirements, Context.withResidualTypeVariables, shape.parameters]
    have word : TypeAdmissible lexical .word := ⟨binders, .builtin .word⟩
    have callableType : TypeAdmissible lexical functionType := ⟨binders, .function (.builtin .word) (.builtin .word)⟩
    have parameterExtended := shape.parameter.extends head word
    let lambdaContext := lexical.withLocal shape.parts.parameter.id shape.parts.parameter.scheme
      shape.parts.parameter.schemeRequirements
    have lambdaWord : TypeAdmissible lambdaContext .word := ⟨binders, .builtin .word⟩
    have lambdaCallable : TypeAdmissible lambdaContext functionType :=
      ⟨binders, .function (.builtin .word) (.builtin .word)⟩
    have innerParameterExtended := local_extends shape.innerParameter shape.innerParameterOuter head lambdaWord
    let innerContext := lambdaContext.withLocal shape.parts.innerParameter.id shape.parts.innerParameter.scheme
      shape.parts.innerParameter.schemeRequirements
    have innerWord : TypeAdmissible innerContext .word := ⟨binders, .builtin .word⟩
    have leftTyped := shape.parts.left.typed shape.innerParameter.scheme shape.innerParameter.requirements innerWord
      innerParameterExtended.local_self innerParameterExtended.local_scheme_requirements_self
    have rightTyped := shape.parts.right.typed shape.parameter.scheme shape.parameter.requirements innerWord
      (.tail shape.innerParameterOuter parameterExtended.local_self)
      (.tail shape.innerParameterOuter parameterExtended.local_scheme_requirements_self)
    have sumTyped := shape.parts.sum.typed innerWord leftTyped rightTyped
    have innerReturnTyped : StatementHasType function.typedBody ⟨.word, 0⟩ innerContext shape.parts.innerReturn.id
        innerContext facts :=
      .returnValue (lookupStatement?_sound shape.parts.innerReturnFound) shape.parts.innerReturnForm sumTyped
        shape.innerReturnType
    have innerLambdaTyped :
        ExpressionHasType function.typedBody lambdaContext shape.parts.innerLambda.node.id functionType :=
      shape.parts.innerLambda.ordinary lambdaCallable (shape.parts.innerLambdaForm ▸ ExpressionFormHasRawType.lambda
        (by simp) (.cons shape.innerParameter.scheme innerParameterExtended (.nil _)) (.singleton innerReturnTyped)
        ⟨rfl, rfl, .inl ⟨rfl, rfl⟩⟩)
    have innerExtended := local_extends shape.inner shape.innerOuter head lambdaCallable
    let bodyLocals := lambdaContext.withLocal shape.parts.inner.id shape.parts.inner.scheme
      shape.parts.inner.schemeRequirements
    have bodyDeclaredTyped : StatementHasType function.typedBody ⟨.word, 0⟩ lambdaContext shape.parts.bodyDeclared.id
        bodyLocals ordinary := by
      apply StatementHasType.letInitialized (lookupStatement?_sound shape.parts.bodyDeclaredFound)
        shape.parts.bodyDeclaredForm
      · simpa only [shape.inner.scheme, TypeSystem.Scheme.mono] using innerLambdaTyped
      · rw [shape.inner.scheme]; rfl
      · rw [shape.inner.scheme]; rfl
      · exact innerExtended
      · exact shape.bodyDeclaredType
    have bodyWord : TypeAdmissible bodyLocals .word := ⟨binders, .builtin .word⟩
    have bodyCallable : TypeAdmissible bodyLocals functionType := ⟨binders, .function (.builtin .word) (.builtin .word)⟩
    have bodyCalleeTyped := shape.parts.bodyCallee.typed shape.inner.scheme shape.inner.requirements bodyCallable
      innerExtended.local_self innerExtended.local_scheme_requirements_self
    have bodyArgumentTyped := shape.parts.bodyArgument.typed shape.parameter.scheme shape.parameter.requirements
      bodyWord (.tail shape.innerOuter parameterExtended.local_self)
      (.tail shape.innerOuter parameterExtended.local_scheme_requirements_self)
    have bodyCallTyped := shape.parts.bodyCall.typed bodyWord bodyCalleeTyped bodyArgumentTyped
    have bodyReturnTyped : StatementHasType function.typedBody ⟨.word, 0⟩ bodyLocals shape.parts.bodyReturn.id
        bodyLocals facts :=
      .returnValue (lookupStatement?_sound shape.parts.bodyReturnFound) shape.parts.bodyReturnForm bodyCallTyped
        shape.bodyReturnType
    have lambdaTyped : ExpressionHasType function.typedBody lexical shape.parts.lambda.node.id functionType :=
      shape.parts.lambda.ordinary callableType (shape.parts.lambdaForm ▸ ExpressionFormHasRawType.lambda
        (by simp) (.cons shape.parameter.scheme parameterExtended (.nil _))
        (.cons bodyDeclaredTyped (.singleton bodyReturnTyped)) ⟨rfl, rfl, .inl ⟨rfl, rfl⟩⟩)
    have callableExtended := shape.callable.extends head callableType
    let locals := lexical.withLocal shape.parts.callable.id shape.parts.callable.scheme
      shape.parts.callable.schemeRequirements
    have declaredTyped : StatementHasType function.typedBody ⟨.word, 0⟩ lexical shape.parts.declared.id locals
        ordinary := by
      apply StatementHasType.letInitialized (lookupStatement?_sound shape.parts.declaredFound)
        shape.parts.declaredForm
      · simpa only [shape.callable.scheme, TypeSystem.Scheme.mono] using lambdaTyped
      · rw [shape.callable.scheme]; rfl
      · rw [shape.callable.scheme]; rfl
      · exact callableExtended
      · exact shape.declaredType
    have localWord : TypeAdmissible locals .word := ⟨binders, .builtin .word⟩
    have localCallable : TypeAdmissible locals functionType := ⟨binders, .function (.builtin .word) (.builtin .word)⟩
    have calleeTyped := shape.parts.callee.typed shape.callable.scheme shape.callable.requirements localCallable
      callableExtended.local_self callableExtended.local_scheme_requirements_self
    have outerArgumentTyped := shape.parts.outerArgument.typed scheme shape.binderRequirements localWord
      (.tail shape.callable.distinct head.local_self)
      (.tail shape.callable.distinct head.local_scheme_requirements_self)
    have callTyped := shape.parts.call.typed localWord calleeTyped outerArgumentTyped
    exact ⟨_, .cons declaredTyped (.singleton (.returnValue (lookupStatement?_sound shape.parts.returnedFound)
      shape.parts.returnedForm callTyped shape.returnedType))⟩

def observeNested (function : CheckedFunction) (signature : ProgramFunctionSignature) :
    IO (NestedShape function signature) := do
  let parts ← observeNestedParts function.typedBody
  let ⟨parameters⟩ ← observed (signature.scheme.parameters = []) "nested parameters"
  let ⟨inputTypes⟩ ← observed (signature.parameterTypes = [.word]) "nested inputTypes"
  let ⟨returns⟩ ← observed (signature.returnTypes = [.word]) "nested returns"
  let ⟨binderRequirements⟩ ← observed (parts.binder.schemeRequirements = []) "nested binderRequirements"
  let ⟨callable⟩ ← observeLocalBinder function.typedBody.owner parts.binder parts.callable functionType
    "nested outer"
  let ⟨parameter⟩ ← observeLocalBinder function.typedBody.owner parts.binder parts.parameter .word "nested item"
  let ⟨inner⟩ ← observeLocalBinder function.typedBody.owner parts.binder parts.inner functionType "nested inner"
  let ⟨innerParameter⟩ ← observeLocalBinder function.typedBody.owner parts.binder parts.innerParameter .word
    "nested y"
  let ⟨innerOuter⟩ ← observed (parts.inner.id ≠ parts.parameter.id) "nested innerOuter"
  let ⟨innerParameterOuter⟩ ← observed (parts.innerParameter.id ≠ parts.parameter.id) "nested innerParameterOuter"
  let ⟨declaredType⟩ ← observed (parts.declared.type = .unit) "nested declaredType"
  let ⟨bodyDeclaredType⟩ ← observed (parts.bodyDeclared.type = .unit) "nested bodyDeclaredType"
  let ⟨innerReturnType⟩ ← observed (parts.innerReturn.type = .word) "nested innerReturnType"
  let ⟨bodyReturnType⟩ ← observed (parts.bodyReturn.type = .word) "nested bodyReturnType"
  let ⟨returnedType⟩ ← observed (parts.returned.type = .word) "nested returnedType"
  return ⟨parts, parameters, inputTypes, returns, binderRequirements, callable, parameter, inner, innerParameter,
    innerOuter, innerParameterOuter, declaredType, bodyDeclaredType, innerReturnType, bodyReturnType, returnedType⟩

/-- Two members of a list of signatures whose ids are distinct are equal when their ids are. -/
private theorem signature_of_id {signatures : List ProgramFunctionSignature}
    (distinct : (signatures.map (·.id)).Nodup) {first second : ProgramFunctionSignature}
    (firstMember : first ∈ signatures) (secondMember : second ∈ signatures) (same : first.id = second.id) :
    first = second := by
  induction signatures with
  | nil => cases firstMember
  | cons head rest ih =>
    obtain ⟨fresh, restDistinct⟩ := List.nodup_cons.mp distinct
    cases firstMember with
    | head =>
      cases secondMember with
      | head => rfl
      | tail _ secondRest => exact absurd (List.mem_map.mpr ⟨second, secondRest, same.symm⟩) fresh
    | tail _ firstRest =>
      cases secondMember with
      | head => exact absurd (List.mem_map.mpr ⟨first, firstRest, same⟩) fresh
      | tail _ secondRest => exact ih restDistinct firstRest secondRest

/-- The declarative typing of the complete checked program. -/
def observeWellFormed {program : CheckedProgram}
    (checked : checkProgram workspace options.checkingFuel = .ok program) :
    IO (PLift (ProgramWellFormed (Program.ofChecked program))) := do
  match functions : program.functions, signatures : program.signatures.functions with
  | [curriedFunction, nestedFunction], [curriedSignature, nestedSignature] =>
    let curriedShape ← observeCurried curriedFunction curriedSignature
    let nestedShape ← observeNested nestedFunction nestedSignature
    let ⟨methods⟩ ← observed (program.methods = []) "nested closures methods"
    let ⟨curriedDeclaration⟩ ← observed (curriedFunction.declaration = curriedSignature.id)
      "nested closures curriedDeclaration"
    let ⟨nestedDeclaration⟩ ← observed (nestedFunction.declaration = nestedSignature.id)
      "nested closures nestedDeclaration"
    let ⟨distinct⟩ ← observed ((program.signatures.functions.map (·.id)).Nodup) "nested closures distinct signatures"
    let deep : CheckedProgramBodiesHaveStatementTyping program options.checkingFuel := {
      functions := by
        intro actual member candidate candidateMember accepted
        have declared := checkFunctionBody_success_declaration accepted
        have selects : ∀ {signature}, signature ∈ program.signatures.functions →
            actual.declaration = signature.id → candidate = signature := fun signatureMember same =>
          signature_of_id distinct candidateMember signatureMember (declared.symm.trans same)
        simp only [functions, List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl
        · obtain rfl := selects (by simp [signatures]) curriedDeclaration
          exact curriedShape.statementTyping program.signatures
        · obtain rfl := selects (by simp [signatures]) nestedDeclaration
          exact nestedShape.statementTyping program.signatures
      methods := by intro method member; simp only [methods, List.not_mem_nil] at member
      builtinMethods := builtinMethodStatementTyping_vacuous (.inl methods) }
    return ⟨programWellFormed_ofCheckProgram_statements checked deep⟩
  | _, _ => throw (IO.userError "nested closures declaration count")

end Tests.SourceCoreAcceptedNestedClosures
end

section
/-! The decisions of the lambda checks with C4 and without it, which prove nothing; they report. For `curried` and
`nested`, for Closures' `bumped`, `twice` and `armed`, MatchedClosures' `matched` and Factories' `make`, `made` and
`within`, the report prints the row's lambda count, C2′, C4, the decisions `wholeArms?`, `wholeNested?`,
`nodeChecksArms?` and `nodeChecksNested?`, the sweep `lambdaNodes?` at the regime of the route with lambdas, given
the plan's admission and the inventory's empty instances, and the statement shape. Factories' report gives the row's
name, lambda count, C4 (the check at every lambda node of the row) and the decisions with C4. The runtime check
expects `curried` and `nested` refused by C4, `wholeArms?` and `nodeChecksArms?` and passed by `wholeNested?`,
`nodeChecksNested?`, the sweep and the shape, `armed` refused by the decisions with C4 and without it, and the other
rows passed by both. -/
set_option autoImplicit false
namespace Tests.SourceCoreAcceptedNestedClosures.NestedReport
open Solcore Frontend SourceInference SourceSemantics CoreLowering
open Tests.SourceCoreAcceptedFixture (CompiledFixture compileFixture)
open Tests.SourceCoreAcceptedFactories.FactoryReport (FactoryDecisions decisionsOf decision)
open CellAwareInvocationAcceptedLambdaChecks (armsFree wholeNested? nodeChecksNested? lambdaNodes?)
open CellAwareInvocationAcceptedLambdaLeaves (InstancesEmpty lambdaRegime)

/-- A row's checks and decisions as Factories' report has them, with C2′, the decisions without C4, the sweep at
the regime of the route with lambdas and the statement shape. -/
structure NestedDecisions extends FactoryDecisions where
  armsFree : Bool
  wholeNested : Bool
  nodeChecksNested : Bool
  nodes : Bool
  shape : Bool

def nestedDecisionsOf (compiled : SourceCoreUnifiedCompilation.Compiled)
    (named : SourceCoreGeneralFunctions.Function) : NestedDecisions :=
  let source := CallableIndexedNamedGeneration.source named
  let regime? : Option (PLift (lambdaRegime compiled).holds) :=
    if empty : InstancesEmpty compiled.indexed.base.locals then some ⟨empty⟩ else none
  let statements := source.roots.filterMap fun
    | .statement id => some id
    | .expression _ => none
  { toFactoryDecisions := decisionsOf compiled named
    armsFree := armsFree source
    wholeNested := (wholeNested? source).isSome
    nodeChecksNested := (nodeChecksNested? compiled.indexed named).isSome
    nodes := (lambdaNodes? (regime := lambdaRegime compiled) compiled.indexed named source
      (Tests.SourceCoreAcceptedIndirect.Planned compiled.indexed.base.plan)
      (some ⟨Tests.SourceCoreAcceptedIndirect.Planned.covers compiled.indexed.base.plan⟩) regime?).isSome
    shape := (CellAwareInvocationAcceptedBodyShape.shapeWith? source named.specialized.function.inferredBodyType
      (fun _ => True) (fun _ => some ⟨trivial⟩) (source.nodes.length + 1) true statements).isSome }

def NestedDecisions.line (row : NestedDecisions) : String :=
  " | ".intercalate [row.name, toString row.lambdas, toString row.armsFree, toString row.bodiesFree,
    decision row.wholeArms, decision row.wholeNested, decision row.nodeChecksArms, decision row.nodeChecksNested,
    decision row.nodes, decision row.shape]

/-- The decisions at every row of a compiled program, by name, as Factories' report orders them. -/
def rowsOf {workspace : Workspace.RawWorkspace} {options : SourceCoreCompiler.Options}
    (fixture : CompiledFixture workspace options) : List NestedDecisions :=
  (fixture.recipe.compiled.indexed.base.functions.map (nestedDecisionsOf fixture.recipe.compiled)).mergeSort
    fun first second => decide (first.name ≤ second.name)

/-- The decisions at `curried` and `nested`, and at the earlier fixtures' rows. -/
def run : IO Unit := do
  let nested := rowsOf (← compileFixture workspace options)
  let closures := rowsOf (← compileFixture Tests.SourceCoreAcceptedClosures.workspace
    Tests.SourceCoreAcceptedClosures.options)
  let matched := rowsOf (← compileFixture Tests.SourceCoreAcceptedMatchedClosures.workspace
    Tests.SourceCoreAcceptedMatchedClosures.options)
  let factories := rowsOf (← compileFixture Tests.SourceCoreAcceptedFactories.workspace
    Tests.SourceCoreAcceptedFactories.options)
  let armed := rowsOf (← compileFixture Tests.SourceCoreAcceptedClosures.LambdaReport.armedWorkspace
    Tests.SourceCoreAcceptedClosures.options)
  IO.println "ACCEPTED_NESTED_CLOSURE_COUNTS: row | lambdas | C2′ | C4 | wholeArms? | wholeNested? | \
    nodeChecksArms? | nodeChecksNested? | lambdaNodes? | shape"
  for row in nested ++ closures ++ matched ++ factories ++ armed do
    IO.println s!"ACCEPTED_NESTED_CLOSURE_COUNTS: {row.line}"
  unless nested.map (·.name) == ["curried", "nested"] && nested.all (fun row => !row.bodiesFree &&
      !row.wholeArms && !row.nodeChecksArms && row.wholeNested && row.nodeChecksNested && row.nodes && row.shape) do
    throw (IO.userError "nested closure rows not refused by C4 and passed by the checks without it")
  unless armed.length == 1 && armed.all (fun row => !row.wholeArms && !row.nodeChecksArms && !row.wholeNested &&
      !row.nodeChecksNested) do
    throw (IO.userError "nested closure report: the match-arm lambda passed")
  let others := closures ++ matched ++ factories
  unless others.length == 6 && others.all (fun row => row.wholeArms && row.nodeChecksArms && row.wholeNested &&
      row.nodeChecksNested) do
    throw (IO.userError "nested closure report: the earlier fixtures' rows refused")

end Tests.SourceCoreAcceptedNestedClosures.NestedReport
end

section
/-! The accepted-body public theorems at the call root on the route with lambdas without C4, for the family of the
planned instantiations. Runtime checks place every expression node of both rows among the nested sites at the
regime of that route, given that the family admits every planned instantiation and that no binding of the local
inventory has a materialized instance, or among the lambda sites; each row passes the whole-row checks without C4;
and each statement list has a supported shape. The complete inventory turns them into the rows of a family of
lambda rows without C4, whose lambda bodies form closures, and `reached_of_lambda_family_nested` gives the body's
meaning at its reached expressions, so the call root's `_reached` twins apply at the first public call of each row
in both directions at the root's own staged scope: the reflection at every native completion, and the output and
sufficiency theorems at every staged trace, among them the trace the reflection reconstructs. No Source execution
is lifted. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
namespace Tests.SourceCoreAcceptedNestedClosures
open Solcore Core Frontend SourceInference SourceSemantics CoreLowering
open Tests.SourceCoreAcceptedFixture
open CallableIndexedOwnedPreparedFiniteNamedInventories (headers)
open CallableIndexedOwnedPreparedBootstrapRootState (keys owner)
open CellAwareInvocationAcceptedIndirectPremises (CoversPlan)
open CellAwareInvocationAcceptedLambdaLeaves (InstancesEmpty lambdaRegime)
open Tests.SourceCoreAcceptedClosures (observeWordInput)

variable {fixture : CompiledFixture workspace options} {whole : WholeInventory fixture} {row : Row fixture}

/-- A row whose only parameter is a `word` has the header parameter types `[.word]`. -/
theorem word_types (selected : SelectedInventory whole row) {binder : TypedBinder}
    (inputs : row.original.function.typedBody.inputs = [binder]) (scheme : binder.scheme = .mono .word) :
    selected.packet.header.types = [.word] := by
  have sourceInputs : selected.packet.header.function.source.inputs = [binder] := by
    rw [selected.source_eq]
    exact inputs
  have parameters : selected.packet.header.function.parameters = [binder] :=
    selected.packet.header.parameters.trans (selected.packet.header.inputs.symm.trans sourceInputs)
  have types := Dynamic.MonoBindersExtend.bodyTypes_eq selected.packet.header.extended
  simpa only [parameters, List.map_cons, List.map_nil, scheme, TypeSystem.Scheme.mono] using types.symm

/-- The first public call of a row with the conclusions of the call root's `_reached` twins at the root's own
staged scope: its output theorem at every staged trace that returns a value, its checkpoint sufficiency theorem
at every staged trace, and its checkpoint reflection theorem, whose staged trace the first two take. -/
structure AcceptedNested (selected : SelectedInventory whole row) (word : Word)
    (started : Started fixture row.original.key [.word word]) where
  start : SelectedCompilationPublicSessionInitial.Started whole.rows fixture.ready selected.packet.header started.call
  sidecar : SourceCoreStageContracts.Sidecar
  output : ∀ (size : Nat) (environment : Dynamic.Environment) (bound : Dynamic.Heap)
      (finalContext : SourceSemantics.Context) (source : Dynamic.Value) (after : Dynamic.Heap),
    Dynamic.BindersAllocate [] ⟨[], default⟩ selected.packet.header.function.parameters [.word word] environment bound →
    Staging.Recursive.Size.Statements (Program.ofChecked fixture.recipe.compiled.sourceProgram)
      (SelectedCompilationPhysicalProgramSupport.stages fixture.recipe.compiled) size
      (RecursiveStageRegistry.scope sidecar [] selected.packet.header.function) selected.packet.header.context
      environment bound selected.packet.header.function.body finalContext (.returned source) after →
    ∃ requiredExecution requiredOutput, ∀ executionFuel outputFuel
        (outcome : SourceCoreExecution.Outcome started.artifact),
      requiredExecution ≤ executionFuel → requiredOutput ≤ outputFuel →
      started.call.checkpoint.ResumeAt executionFuel outputFuel outcome →
      ∃ (returned : SourceCoreExecution.Completion started.artifact)
        (actual : SourceCoreIndexedSession.Completion start.artifact)
        (generation : SourceCorePublicValues.ExportGeneration) (value : Value) (finalStore : Store),
        outcome = .succeeded returned ∧
        start.checkpoint.SucceededResultAt executionFuel outputFuel generation value finalStore actual ∧
        returned.IndexedAt actual
  native : ∀ (size : Nat) (environment : Dynamic.Environment) (bound : Dynamic.Heap)
      (finalContext : SourceSemantics.Context) (outcome : Staging.Recursive.BodyOutcome) (after : Dynamic.Heap),
    Dynamic.BindersAllocate [] ⟨[], default⟩ selected.packet.header.function.parameters [.word word] environment bound →
    Staging.Recursive.Size.Statements (Program.ofChecked fixture.recipe.compiled.sourceProgram)
      (SelectedCompilationPhysicalProgramSupport.stages fixture.recipe.compiled) size
      (RecursiveStageRegistry.scope sidecar [] selected.packet.header.function) selected.packet.header.context
      environment bound selected.packet.header.function.body finalContext outcome after →
    ∃ (value : Value) (finalStore : Store) (required : Nat),
      ∀ fuel, required ≤ fuel → start.checkpoint.NativeDone fuel value finalStore
  reflects : ∀ fuel (value : Value) (finalStore : Store), start.checkpoint.NativeDone fuel value finalStore →
    ∃ (size : Nat) (environment : Dynamic.Environment) (bound : Dynamic.Heap)
      (finalContext : SourceSemantics.Context) (outcome : Staging.Recursive.BodyOutcome) (after : Dynamic.Heap),
      Dynamic.BindersAllocate [] ⟨[], default⟩ selected.packet.header.function.parameters [.word word] environment bound ∧
      Staging.Recursive.Size.Statements (Program.ofChecked fixture.recipe.compiled.sourceProgram)
        (SelectedCompilationPhysicalProgramSupport.stages fixture.recipe.compiled) size
        (RecursiveStageRegistry.scope sidecar [] selected.packet.header.function) selected.packet.header.context
        environment bound selected.packet.header.function.body finalContext outcome after ∧
      Staging.Recursive.BodyResult selected.packet.header.function.resultType outcome
        (CallableIndexedOwnedAdmittedStagedLexicalFlow.result outcome)

/-- A native completion at the first public call restarts it: the reflection's staged trace drives the
checkpoint sufficiency theorem, so the native run completes again at every fuel from some bound on. -/
theorem AcceptedNested.round_trip {selected : SelectedInventory whole row} {word : Word}
    {started : Started fixture row.original.key [.word word]} (accepted : AcceptedNested selected word started)
    {fuel : Nat} {value : Value} {finalStore : Store}
    (completed : accepted.start.checkpoint.NativeDone fuel value finalStore) :
    ∃ (again : Value) (againStore : Store) (required : Nat),
      ∀ fuel, required ≤ fuel → accepted.start.checkpoint.NativeDone fuel again againStore := by
  obtain ⟨size, environment, bound, finalContext, outcome, after, allocated, staged, _result⟩ :=
    accepted.reflects fuel value finalStore completed
  exact accepted.native size environment bound finalContext outcome after allocated staged

/-- Every premise is an original checked or static observation, a runtime check of the program's rows on the
route with lambdas without C4, the plan's admission of the planned instantiations, the inventory's empty
instances, or an actual public start. The body's meaning at its reached expressions comes from the family of the
checked lambda rows without C4 at the regime of that route, `lambdaRegime`, passed by name, through
`reached_of_lambda_family_nested`. -/
theorem accepted_nested (selected : SelectedInventory whole row) {called : DeclarationInstantiation → Prop}
    (calls : LambdaCallRowsNested fixture called fixture.recipe.compiled.indexed.base.functions)
    (covers : CoversPlan fixture.recipe.compiled.indexed.base.plan called)
    (empty : InstancesEmpty fixture.recipe.compiled.indexed.base.locals) (word : Word)
    (wellFormed : ProgramWellFormed (Program.ofChecked fixture.recipe.compiled.sourceProgram))
    (started : Started fixture row.original.key [.word word])
    (callableProfile : fixture.recipe.compiled.compatible.checked.catalog.callableContracts = true)
    {binder : TypedBinder} (inputs : row.original.function.typedBody.inputs = [binder])
    (scheme : binder.scheme = .mono .word) :
    Nonempty (AcceptedNested selected word started) := by
  have types := word_types selected inputs scheme
  have support := whole.support
  obtain ⟨start⟩ := CellAwarePublicInitialSelectedStart.from_selected_call
    (rows := whole.rows) (prepared := fixture.ready) (header := selected.packet.header) (call := started.call)
    fixture.accepted fixture.selected started.opened started.bootstrap started.fresh
    started.authority (.single started.ready) (fun _ member key => selected.root_selection member key)
  have inputTypes : RecursiveNamedPublicDataArgumentReceipts.PublicDataTypes
      selected.packet.header.function.context [.word word] selected.packet.header.types := by
    rw [types]
    exact .cons ⟨.word word, by simp [SourceCoreIndexedSession.DataInput.publicValue], .word word⟩ .nil
  have inputMeanings : RecursiveNamedPublicDataInputs.Meanings [.word word] [.word word] :=
    .cons ⟨.word word, by simp [SourceCoreIndexedSession.DataInput.publicValue], .word word⟩ .nil
  obtain ⟨origin, _contextAt, _issued, _extension⟩ := CellAwarePublicInitialStart.receiver start
  obtain ⟨initial⟩ := CellAwarePublicInitialStart.of_started whole.distinct callableProfile
    origin.result.context.registry (CallableIndexedOwnedPublicDecodedCallFaults.faults origin.result.diagnostics)
    support.bodyTyping start inputTypes inputMeanings
  let prepared :=
    CallableIndexedOwnedSelectedNamedHeaderReceipts.reissued selected.input.prepared selected.packet.selected
  have diagnostic : CallableIndexedOwnedPublicDiagnosticReceipts.Receipt prepared :=
    ⟨selected.packet.selected.diagnostics, selected.packet.selected.found, rfl⟩
  obtain ⟨sidecar, _sidecarIssued, bodySelected⟩ := whole.invocation selected.packet selected.retained
  obtain ⟨body, covered, closed, lambdas⟩ := lambda_call_inputs_nested calls selected.packet
  obtain ⟨_sourceCompiled, artifact, checked⟩ := CellAwarePublicAcceptedNamedRoot.compilation_receipts
    fixture.checked fixture.accepted fixture.selected
  obtain ⟨_entry, entryMember, _shape, _first⟩ := start.selected.2
  let rows : ∀ header, header ∈ headers whole.rows → called header.instantiation →
      CellAwareInvocationAcceptedCallFamily.LambdaRowNested (regime := lambdaRegime fixture.recipe.compiled)
        (headers := headers whole.rows) called header :=
    fun _header member _ => Classical.choice (family_lambda_row_nested whole calls support entryMember member)
  have expressions := CellAwarePublicAcceptedCallRoot.reached_of_lambda_family_nested
    (keys := keys fixture.recipe.compiled) (bodyRegistry := origin.result.context.registry)
    (semanticFaults := CallableIndexedOwnedPublicDecodedCallFaults.faults origin.result.diagnostics)
    (regime := lambdaRegime fixture.recipe.compiled) callableProfile initial.issued prepared selected.packet.aligned
    fixture.ready diagnostic support start.selected artifact checked closed lambdas
    (CellAwareInvocationAcceptedCallAuthority.ports whole.rows whole.complete prepared.compilation
      (CellAwareInvocationAcceptedNamedHeaders.record prepared selected.packet.aligned))
    (fun _ => CellAwareNamedValuePorts.ports whole.rows whole.complete prepared.compilation) wellFormed rows
    (fun caller _ _ _ _ generation => CellAwareInvocationAcceptedCallAuthority.ports whole.rows whole.complete
      generation (CallableIndexedActualNamedSourceReceipts.header_record fixture.recipe.compiled caller))
    (fun _ _ _ _ _ generation _ => CellAwareNamedValuePorts.ports whole.rows whole.complete generation)
    covers empty
  refine ⟨⟨start, sidecar, ?_, ?_, ?_⟩⟩
  · intro size environment bound finalContext source after allocated trace
    obtain ⟨_capture, _value, _finalStore, _finalMap, _finalWorld, requiredExecution, requiredOutput, _result,
        output⟩ :=
      CellAwarePublicAcceptedCallForward.first_value_selected_reached callableProfile initial.issued prepared
        selected.packet.aligned fixture.ready diagnostic support start.selected (owner fixture.recipe.compiled)
        initial.caller.base.val initial.globalReference initial.keyPhysical initial.caller.physical initial.stable
        initial.heapTyped initial.argumentsTyped bodySelected artifact checked body covered initial.represented
        initial.heaps rfl start.started start.atCheckpoint
        (congrArg SourceCoreCompatibleValues.Context.registry initial.contextAt) initial.exportsReady allocated trace
        (expressions size)
    refine ⟨requiredExecution, requiredOutput, ?_⟩
    intro executionFuel outputFuel outcome enoughExecution enoughOutput resumed
    obtain ⟨returned, actual, generation, _reached, same, succeeded, indexed, _⟩ :=
      output executionFuel outputFuel outcome enoughExecution enoughOutput resumed
    exact ⟨returned, actual, generation, _, _, same, succeeded, indexed⟩
  · intro size environment bound finalContext outcome after allocated trace
    obtain ⟨_capture, value, finalStore, _finalMap, _finalWorld, required, run, _result⟩ :=
      CellAwarePublicAcceptedCallRoot.checkpoint_has_sufficient_fuel_selected_reached callableProfile initial.issued
        prepared selected.packet.aligned fixture.ready diagnostic support start.selected (owner fixture.recipe.compiled)
        initial.caller.base.val initial.globalReference initial.keyPhysical initial.caller.physical initial.stable
        initial.heapTyped initial.argumentsTyped bodySelected artifact checked body covered initial.represented
        initial.heaps rfl start.started allocated trace (expressions size)
    exact ⟨value, finalStore, required, run⟩
  · intro fuel completedValue completedStore completed
    obtain ⟨_capture, size, environment, bound, finalContext, outcome, after, _finalMap, _finalWorld,
        allocated, staged, result, _named⟩ :=
      CellAwarePublicAcceptedCallRoot.checkpoint_reflects_selected_reached callableProfile initial.issued prepared
        selected.packet.aligned fixture.ready diagnostic support start.selected (owner fixture.recipe.compiled)
        initial.caller.base.val initial.globalReference initial.keyPhysical initial.caller.physical initial.stable
        initial.heapTyped initial.argumentsTyped bodySelected artifact checked body covered initial.represented
        initial.heaps rfl start.started completed expressions
    exact ⟨size, environment, bound, finalContext, outcome, after, allocated, staged, result⟩

/-- The receipts that the runtime checks observe: the compiled program, its cache, the inventory's empty
instances, the rows' checks on the route with lambdas without C4 for the family of the planned instantiations, the
program typing and the callable profile. -/
structure Observed where
  fixture : CompiledFixture workspace options
  cache : ObservedCache fixture fixture.recipe.compiled.indexed.base.functions
  empty : InstancesEmpty fixture.recipe.compiled.indexed.base.locals
  calls : LambdaCallRowsNested fixture
    (Tests.SourceCoreAcceptedIndirect.Planned fixture.recipe.compiled.indexed.base.plan)
    fixture.recipe.compiled.indexed.base.functions
  wellFormed : ProgramWellFormed (Program.ofChecked fixture.recipe.compiled.sourceProgram)
  callableProfile : fixture.recipe.compiled.compatible.checked.catalog.callableContracts = true

def observe : IO Observed := do
  let fixture ← compileFixture workspace options
  let cache ← observeCache fixture fixture.recipe.compiled.indexed.base.functions
  let ⟨empty⟩ ← observed (InstancesEmpty fixture.recipe.compiled.indexed.base.locals) "nested empty instances"
  let calls ← observeLambdaCallRowsNested fixture
    (Tests.SourceCoreAcceptedIndirect.Planned fixture.recipe.compiled.indexed.base.plan)
    (Tests.SourceCoreAcceptedIndirect.Planned.covers fixture.recipe.compiled.indexed.base.plan) empty
    fixture.recipe.compiled.indexed.base.functions
  let ⟨wellFormed⟩ ← observeWellFormed fixture.checked
  let ⟨callableProfile⟩ ← observed (fixture.recipe.compiled.compatible.checked.catalog.callableContracts = true)
    "nested actual callable profile"
  return ⟨fixture, cache, empty, calls, wellFormed, callableProfile⟩

namespace AcceptedNestedRuntime
open Tests.SourceCoreAcceptedClosures.AcceptedClosureRuntime (words expect)

/-- At a row of the program, the first public call at each word. Each call starts a fresh actual session; the
plan is kernel-checked against whatever the observed compile, check, row and start receipts are, and the resume
runs the real compiled code, whose word is `expected` of the argument. -/
def runRow (observed : Observed) (name : String) (expected : Word → Word) : IO Unit := do
  let row ← observeRow observed.fixture name
  let input ← observeWordInput row.original.function.typedBody
  for word in words do
    let started ← observeStarted observed.fixture row.original.key [.word word]
    have _plan : ∃ (whole : WholeInventory observed.fixture) (selected : SelectedInventory whole row),
        Nonempty (AcceptedNested selected word started) := by
      obtain ⟨whole⟩ := observed.fixture.inventory observed.cache observed.wellFormed
      obtain ⟨selected⟩ := whole.select row
      exact ⟨whole, selected, accepted_nested selected observed.calls
        (Tests.SourceCoreAcceptedIndirect.Planned.covers _) observed.empty word observed.wellFormed started
        observed.callableProfile input.inputs input.scheme⟩
    let result ← started.call.checkpoint.resumeWithReceipt runOptions.executionFuel runOptions.outputValidationFuel
    expect result.val (expected word) name

/-- The checks' decisions at the rows, then `curried`, which applies twice the closure its closure returns, and
`nested`, whose closure's body forms a closure and applies it once. -/
def run : IO Unit := do
  NestedReport.run
  let observed ← observe
  runRow observed "curried" fun word => (word.add word).add word
  runRow observed "nested" fun word => word.add word
  IO.println "ACCEPTED_NESTED_CLOSURE_PASS: curried (3v) and nested (2v) through closures formed in closure bodies \
    at 0, 7 and 2^256-1, by reached_of_lambda_family_nested; both fail C4 and pass the nested checks, armed fails \
    both"

end AcceptedNestedRuntime

end Tests.SourceCoreAcceptedNestedClosures
end
