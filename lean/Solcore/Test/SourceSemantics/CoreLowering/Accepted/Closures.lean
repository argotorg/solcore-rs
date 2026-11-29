import Solcore.Test.SourceSemantics.CoreLowering.Accepted.Indirect
import Solcore.SourceSemantics.CoreLowering.AcceptedLambdaCalls

/-!
# Indirect calls of closures at the accepted-body public root

`bumped` binds a lambda of one `word` parameter to a local `f` of type `function(word) returns (word)`; the
lambda adds its parameter to the captured input and returns it, and the row returns `f(seed)`. `twice` binds a
lambda that returns its parameter plus the captured input to a local `add`, and returns `add(add(value))`.
`bumped` returns 2v and `twice` 3v, modulo 2^256.

Runtime checks place every expression node of both rows among the nested sites of the family that admits every
instantiation the plan records, at the regime of the route with lambdas (`lambdaRegime`), given that admission
and an inventory without materialized instances, or among the lambda sites; each row's lambda site passes the
whole-row checks; and each statement list has a supported shape. With the complete inventory the rows make a
family of lambda rows, and the call root's `_reached` twins apply at the first public call of each in both
directions at the root's own staged scope: the reflection at every native completion, and the output and
sufficiency theorems at every staged trace, among them the one the reflection reconstructs, so no Source
execution is lifted.

Main declarations: `Tests.SourceCoreAcceptedClosures.LambdaCallRow`,
`Tests.SourceCoreAcceptedClosures.family_lambda_row`,
`Tests.SourceCoreAcceptedClosures.accepted_closure`,
`Tests.SourceCoreAcceptedClosures.AcceptedClosure.round_trip` and the runtime checks
`Tests.SourceCoreAcceptedClosures.AcceptedClosureRuntime.run` and
`Tests.SourceCoreAcceptedClosures.LambdaReport.run`, the per-site report of the lambda check on both rows and on
a row with a lambda in a match arm, which the check refuses.
-/

section
/-! The checks of a cache row on the route with lambdas: every expression node is a node of the nested check at
the regime of that route (`lambdaRegime`), given that the family admits every instantiation the plan records and
that no binding of the local inventory has a materialized instance, or a lambda site; the row passes the
whole-row checks when it has a lambda site; its statement list has a supported shape; and it has no evidence
assumptions. With a complete inventory the checks give each issued header its accepted body, coverage and lambda
checks, and so a row of the family of lambda rows at that regime. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
namespace Tests.SourceCoreAcceptedClosures
open Solcore Core Frontend SourceInference SourceSemantics CoreLowering
open Tests.SourceCoreAcceptedFixture
open CallableIndexedOwnedPreparedFiniteNamedInventories (Input Issued Inventory headers)
open CellAwareInvocationAcceptedBodyShape (Shape)
open CellAwareInvocationAcceptedNamedHeaders (index)
open CellAwareInvocationAcceptedIndirectPremises (CoversPlan)
open CellAwareInvocationAcceptedLambdaLeaves (InstancesEmpty lambdaRegime)

variable {workspace : Workspace.RawWorkspace} {options : SourceCoreCompiler.Options}

/-- The checks of one cache row on the route with lambdas: its expression nodes are nodes of the nested check
at the regime of that route that call only instantiations `called` admits, or lambda sites; it passes the
whole-row checks when it has a lambda site; its statement list has a supported shape with those roots; and it
has no evidence assumptions. -/
structure LambdaCallRow (fixture : CompiledFixture workspace options) (called : DeclarationInstantiation → Prop)
    (named : SourceCoreGeneralFunctions.Function) where
  nodes : ∀ id node, (CallableIndexedNamedGeneration.source named).lookupExpression? id = some node →
    CellAwareInvocationAcceptedLambdaChecks.CheckedLambda (regime := lambdaRegime fixture.recipe.compiled)
      fixture.recipe.compiled.indexed named (CallableIndexedNamedGeneration.source named) called id
  lambdas : CellAwareInvocationAcceptedLambdaChecks.NodeChecks fixture.recipe.compiled.indexed named
  statements : List StatementId
  roots : (CallableIndexedNamedGeneration.source named).roots = statements.map NodeId.statement
  shape : Shape (CallableIndexedNamedGeneration.source named) named.specialized.function.inferredBodyType
    (fun _ => True) true statements
  assumptions : named.specialized.assumptions = []

/-- The checks of one cache row on the route with lambdas, given that the family admits every instantiation the
plan records and that no binding of the local inventory has a materialized instance. -/
def observeLambdaCallRow (fixture : CompiledFixture workspace options) (called : DeclarationInstantiation → Prop)
    [DecidablePred called] (covers : CoversPlan fixture.recipe.compiled.indexed.base.plan called)
    (empty : InstancesEmpty fixture.recipe.compiled.indexed.base.locals)
    (named : SourceCoreGeneralFunctions.Function) : IO (LambdaCallRow fixture called named) := do
  let source := CallableIndexedNamedGeneration.source named
  let some ⟨nodes⟩ := CellAwareInvocationAcceptedLambdaChecks.lambdaNodes?
      (regime := lambdaRegime fixture.recipe.compiled) fixture.recipe.compiled.indexed named source called
      (some ⟨covers⟩) (some ⟨empty⟩)
    | throw (IO.userError "accepted closure row outside the nested and lambda sites")
  let some ⟨lambdas⟩ := CellAwareInvocationAcceptedLambdaChecks.nodeChecks? fixture.recipe.compiled.indexed named
    | throw (IO.userError "accepted closure row outside the whole-row checks")
  let statements := source.roots.filterMap fun root =>
    match root with
    | .statement id => some id
    | .expression _ => none
  let ⟨roots⟩ ← observed (source.roots = statements.map NodeId.statement) "accepted closure statement roots"
  let some ⟨shape⟩ := CellAwareInvocationAcceptedBodyShape.shapeWith? source
      named.specialized.function.inferredBodyType (fun _ => True) (fun _ => some ⟨trivial⟩)
      (source.nodes.length + 1) true statements
    | throw (IO.userError "accepted closure statement shape")
  match assumptions : named.specialized.assumptions with
  | [] => return ⟨nodes, lambdas, statements, roots, shape, assumptions⟩
  | _ :: _ => throw (IO.userError "accepted closure row assumptions")

inductive LambdaCallRows (fixture : CompiledFixture workspace options) (called : DeclarationInstantiation → Prop) :
    List SourceCoreGeneralFunctions.Function → Type where
  | nil : LambdaCallRows fixture called []
  | cons {named rest} (row : LambdaCallRow fixture called named) (tail : LambdaCallRows fixture called rest) :
      LambdaCallRows fixture called (named :: rest)

def observeLambdaCallRows (fixture : CompiledFixture workspace options) (called : DeclarationInstantiation → Prop)
    [DecidablePred called] (covers : CoversPlan fixture.recipe.compiled.indexed.base.plan called)
    (empty : InstancesEmpty fixture.recipe.compiled.indexed.base.locals) :
    (functions : List SourceCoreGeneralFunctions.Function) → IO (LambdaCallRows fixture called functions)
  | [] => pure .nil
  | named :: rest =>
    return .cons (← observeLambdaCallRow fixture called covers empty named)
      (← observeLambdaCallRows fixture called covers empty rest)

theorem LambdaCallRows.at_slot {fixture : CompiledFixture workspace options} {called : DeclarationInstantiation → Prop}
    {functions : List SourceCoreGeneralFunctions.Function}
    (calls : LambdaCallRows fixture called functions) {index : Nat} {named : SourceCoreGeneralFunctions.Function}
    (selected : functions[index]? = some named) : Nonempty (LambdaCallRow fixture called named) := by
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

/-- The accepted body, its coverage and its lambda checks at the header of an issued packet, from the checks of
the packet's cache row on the route with lambdas: its accepted expressions are nested sites or lambda sites. -/
theorem lambda_call_inputs {fixture : CompiledFixture workspace options} {called : DeclarationInstantiation → Prop}
    (calls : LambdaCallRows fixture called fixture.recipe.compiled.indexed.base.functions)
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
      CellAwareInvocationAcceptedLambdaChecks.LambdaChecks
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
    CellAwareInvocationAcceptedLambdaChecks.NodeChecks.lambdaChecks call.lambdas⟩

/-- Every issued header of a complete inventory whose cache rows all pass the checks on the route with lambdas
is a row of the family of lambda rows at the regime of that route. -/
theorem family_lambda_row {fixture : CompiledFixture workspace options} (whole : WholeInventory fixture)
    {called : DeclarationInstantiation → Prop}
    (calls : LambdaCallRows fixture called fixture.recipe.compiled.indexed.base.functions)
    (support : SelectedCompilationNamedSupport.Support fixture.recipe.compiled)
    {entry : SourceCoreCallableIndexedPrograms.Entry fixture.recipe.compiled.indexed.layouts}
    (entryMember : entry ∈ fixture.recipe.compiled.indexed.entries)
    {header : CallableIndexedOwnedFunctionValues.Header fixture.recipe.compiled
      (Program.ofChecked fixture.recipe.compiled.sourceProgram)}
    (member : header ∈ headers whole.rows) :
    Nonempty (CellAwareInvocationAcceptedCallFamily.LambdaRow (regime := lambdaRegime fixture.recipe.compiled)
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
  obtain ⟨body, covered, _closed, _lambdas⟩ := lambda_call_inputs calls packet
  obtain ⟨call⟩ := calls.at_slot input.prepared.selected
  obtain ⟨_sidecar, _issued, bodySelected⟩ := whole.invocation packet retained
  exact ⟨CellAwareInvocationAcceptedCallFamily.LambdaRow.mk (regime := lambdaRegime fixture.recipe.compiled)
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

end Tests.SourceCoreAcceptedClosures
end

section
/-! The program and the declarative typing of its two functions, constructed from checked source
observations. A lambda's body is typed at the lambda's context: the row's context with the lambda's parameter,
where the captured input is a writable local. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
namespace Tests.SourceCoreAcceptedClosures
open Solcore Frontend SourceInference SourceSemantics
open Tests.SourceCoreAcceptedFixture (observed)
open Tests.SourceCoreOperatorCalls (functionType TypedNode Call)

def workspace : Workspace.RawWorkspace := {
  entry := "main.solc", externalLibraries := [], mainSources := [{
    path := "main.solc", content := String.intercalate "\n" [
      "pragma solcore;",
      "function bumped(seed: word) returns (word) {",
      "  let f: function(word) returns (word) = lam(item: word) -> word { seed += item; return seed; };",
      "  return f(seed);",
      "}",
      "function twice(value: word) returns (word) {",
      "  let add: function(word) returns (word) = lam(item: word) -> word { return item + value; };",
      "  return add(add(value));",
      "}" ]}] }

def options : SourceCoreCompiler.Options :=
  {checkingFuel := 1000, compilationFuel := 1000, specializationBudget := 128}

/-- A word sum of two expressions, without requirements or coercions. -/
structure Sum (source : TypedSource) (left right : ExpressionId) where
  node : ExpressionNode
  found : source.lookupExpression? node.id = some node
  form : node.form = .binary left .add right
  raw : node.rawType = .word
  type : node.type = .word
  requirements : node.requirements = []
  coercions : node.coercions = []

theorem Sum.typed {source : TypedSource} {left right : ExpressionId} (sum : Sum source left right)
    {context : SourceSemantics.Context} (word : TypeAdmissible context .word)
    (leftTyped : ExpressionHasType source context left .word)
    (rightTyped : ExpressionHasType source context right .word) :
    ExpressionHasType source context sum.node.id .word := by
  have typed : ExpressionHasType source context sum.node.id sum.node.type := by
    refine .intro (lookupExpression?_sound sum.found)
      (sum.form ▸ ExpressionFormHasRawType.binary leftTyped rightTyped (.wordArithmetic .add))
      sum.raw word (sum.type.symm ▸ word) ?_
    rw [sum.requirements, sum.coercions, sum.type]
    exact .ordinary (by intro id member; cases member) (.nil _) rfl
  exact Eq.mp (congrArg (fun type => ExpressionHasType source context sum.node.id type) sum.type) typed

def observeSum (source : TypedSource) (left right : ExpressionId) (node : ExpressionNode) :
    IO (Sum source left right) := do
  let ⟨found⟩ ← observed (source.lookupExpression? node.id = some node) "sum lookup"
  let ⟨form⟩ ← observed (node.form = .binary left .add right) "sum form"
  let ⟨raw⟩ ← observed (node.rawType = .word) "sum raw type"
  let ⟨type⟩ ← observed (node.type = .word) "sum type"
  let ⟨requirements⟩ ← observed (node.requirements = []) "sum requirements"
  let ⟨coercions⟩ ← observed (node.coercions = []) "sum coercions"
  return { node, found, form, raw, type, requirements, coercions }

/-- The binder facts of a monomorphic local of a row: its scheme, no requirements, its owner, and a fresh
identifier against the row's input. -/
structure LocalBinder (owner : Resolved.DeclarationId) (input binder : TypedBinder) (type : TypeSystem.Ty) where
  scheme : binder.scheme = .mono type
  requirements : binder.schemeRequirements = []
  owned : binder.id.owner = owner
  distinct : binder.id ≠ input.id

def observeLocalBinder (owner : Resolved.DeclarationId) (input binder : TypedBinder) (type : TypeSystem.Ty)
    (label : String) : IO (PLift (LocalBinder owner input binder type)) := do
  let ⟨scheme⟩ ← observed (binder.scheme = .mono type) s!"{label} scheme"
  let ⟨requirements⟩ ← observed (binder.schemeRequirements = []) s!"{label} requirements"
  let ⟨owned⟩ ← observed (binder.id.owner = owner) s!"{label} owner"
  let ⟨distinct⟩ ← observed (binder.id ≠ input.id) s!"{label} distinct"
  return ⟨⟨scheme, requirements, owned, distinct⟩⟩

/-- A monomorphic local of a row extends the context of the row's input. -/
theorem LocalBinder.extends {source : TypedSource} {input binder : TypedBinder} {type : TypeSystem.Ty}
    (facts : LocalBinder source.owner input binder type) {signatures : ProgramSignatures}
    {signature : ProgramFunctionSignature} {function : CheckedFunction} {owner : Resolved.DeclarationId}
    {lexical : SourceSemantics.Context}
    (head : BinderExtends owner (checkedBodyContext signatures signature function) input lexical)
    (admissible : TypeAdmissible lexical type) :
    BinderExtends source.owner lexical binder
      (lexical.withLocal binder.id binder.scheme binder.schemeRequirements) := by
  apply BinderExtends.intro
  · exact {
      owned := facts.owned
      scheme := facts.scheme.symm ▸ SchemeWellFormed.monoAdmissible admissible
      quantified_fresh := by rw [facts.scheme]; simp [SchemeQuantifiersFresh, TypeSystem.Scheme.mono]
      monomorphic_requirements_empty := fun _ => facts.requirements }
  · cases head
    simp [LocalFresh, Context.withLocal, checkedBodyContext, declarationContext, Context.ofSignatures,
      Context.forDeclaration, Context.withAssumptions, Context.withSolvedRequirements,
      Context.withResidualTypeVariables, facts.distinct]

/-- `bumped`'s body, found by following the statement graph: the declaration of `f` from a lambda of one
parameter whose body adds the parameter to the captured input and returns it, and the return of `f(seed)`. -/
structure BumpedParts (source : TypedSource) where
  binder : TypedBinder
  callable : TypedBinder
  parameter : TypedBinder
  lambda : TypedNode source functionType
  assigned : StatementNode
  assignment : AssignmentResolution
  valueRead : Tests.SourceCoreNamedBranch.Read source parameter .word
  bodyReturn : StatementNode
  capturedRead : Tests.SourceCoreNamedBranch.Read source binder .word
  calleeRead : Tests.SourceCoreNamedBranch.Read source callable functionType
  argumentRead : Tests.SourceCoreNamedBranch.Read source binder .word
  call : Call source calleeRead.node.id argumentRead.node.id
  declared : StatementNode
  returned : StatementNode
  inputs : source.inputs = [binder]
  roots : source.roots = [.statement declared.id, .statement returned.id]
  declaredFound : source.lookupStatement? declared.id = some declared
  declaredForm : declared.form = .letDecl callable (some lambda.node.id)
  lambdaForm : lambda.node.form = .lambda [parameter] .word [assigned.id, bodyReturn.id]
  assignedFound : source.lookupStatement? assigned.id = some assigned
  assignedForm : assigned.form = .assignValue assignment .add valueRead.node.id
  targetRoot : assignment.target.root = binder.id
  targetProjections : assignment.target.projections = []
  targetType : assignment.target.type = .word
  assignmentRequirements : assignment.requirements = []
  bodyReturnFound : source.lookupStatement? bodyReturn.id = some bodyReturn
  bodyReturnForm : bodyReturn.form = .returnStmt (some capturedRead.node.id)
  returnedFound : source.lookupStatement? returned.id = some returned
  returnedForm : returned.form = .returnStmt (some call.node.id)

def observeBumpedParts (source : TypedSource) : IO (BumpedParts source) := do
  let [binder] := source.inputs | throw (IO.userError "bumped input")
  let [.statement declaredId, .statement returnedId] := source.roots | throw (IO.userError "bumped roots")
  let some declared := source.lookupStatement? declaredId | throw (IO.userError "bumped let")
  let some returned := source.lookupStatement? returnedId | throw (IO.userError "bumped return")
  let .letDecl callable (some lambdaId) := declared.form | throw (IO.userError "bumped let form")
  let .returnStmt (some callId) := returned.form | throw (IO.userError "bumped return form")
  let some lambdaNode := source.lookupExpression? lambdaId | throw (IO.userError "bumped lambda")
  let .lambda [parameter] _ [assignedId, bodyReturnId] := lambdaNode.form
    | throw (IO.userError "bumped lambda form")
  let some assigned := source.lookupStatement? assignedId | throw (IO.userError "bumped assignment")
  let some bodyReturn := source.lookupStatement? bodyReturnId | throw (IO.userError "bumped lambda return")
  let .assignValue assignment _ valueId := assigned.form | throw (IO.userError "bumped assignment form")
  let .returnStmt (some capturedId) := bodyReturn.form | throw (IO.userError "bumped lambda return form")
  let some valueNode := source.lookupExpression? valueId | throw (IO.userError "bumped assigned value")
  let some capturedNode := source.lookupExpression? capturedId | throw (IO.userError "bumped captured read")
  let some callNode := source.lookupExpression? callId | throw (IO.userError "bumped call")
  let .call calleeId [argumentId] _ := callNode.form | throw (IO.userError "bumped call form")
  let some calleeNode := source.lookupExpression? calleeId | throw (IO.userError "bumped callee")
  let some argumentNode := source.lookupExpression? argumentId | throw (IO.userError "bumped argument")
  let lambda ← Tests.SourceCoreOperatorCalls.observeNode source lambdaNode functionType
  let valueRead ← Tests.SourceCoreNamedBranch.observeRead source parameter valueNode .word
  let capturedRead ← Tests.SourceCoreNamedBranch.observeRead source binder capturedNode .word
  let calleeRead ← Tests.SourceCoreNamedBranch.observeRead source callable calleeNode functionType
  let argumentRead ← Tests.SourceCoreNamedBranch.observeRead source binder argumentNode .word
  let call ← Tests.SourceCoreOperatorCalls.observeCall source calleeRead.node.id argumentRead.node.id callNode
  let ⟨inputs⟩ ← observed (source.inputs = [binder]) "bumped inputs"
  let ⟨roots⟩ ← observed (source.roots = [.statement declared.id, .statement returned.id]) "bumped roots shape"
  let ⟨declaredFound⟩ ← observed (source.lookupStatement? declared.id = some declared) "bumped declaredFound"
  let ⟨declaredForm⟩ ← observed (declared.form = .letDecl callable (some lambda.node.id)) "bumped declaredForm"
  let ⟨lambdaForm⟩ ← observed (lambda.node.form = .lambda [parameter] .word [assigned.id, bodyReturn.id])
    "bumped lambdaForm"
  let ⟨assignedFound⟩ ← observed (source.lookupStatement? assigned.id = some assigned) "bumped assignedFound"
  let ⟨assignedForm⟩ ← observed (assigned.form = .assignValue assignment .add valueRead.node.id)
    "bumped assignedForm"
  let ⟨targetRoot⟩ ← observed (assignment.target.root = binder.id) "bumped targetRoot"
  let ⟨targetProjections⟩ ← observed (assignment.target.projections = []) "bumped targetProjections"
  let ⟨targetType⟩ ← observed (assignment.target.type = .word) "bumped targetType"
  let ⟨assignmentRequirements⟩ ← observed (assignment.requirements = []) "bumped assignmentRequirements"
  let ⟨bodyReturnFound⟩ ← observed (source.lookupStatement? bodyReturn.id = some bodyReturn) "bumped bodyReturnFound"
  let ⟨bodyReturnForm⟩ ← observed (bodyReturn.form = .returnStmt (some capturedRead.node.id)) "bumped bodyReturnForm"
  let ⟨returnedFound⟩ ← observed (source.lookupStatement? returned.id = some returned) "bumped returnedFound"
  let ⟨returnedForm⟩ ← observed (returned.form = .returnStmt (some call.node.id)) "bumped returnedForm"
  return ⟨binder, callable, parameter, lambda, assigned, assignment, valueRead, bodyReturn, capturedRead, calleeRead,
    argumentRead, call, declared, returned, inputs, roots, declaredFound, declaredForm, lambdaForm, assignedFound,
    assignedForm, targetRoot, targetProjections, targetType, assignmentRequirements, bodyReturnFound, bodyReturnForm,
    returnedFound, returnedForm⟩

/-- `bumped`'s body with its signature and binder facts. -/
structure BumpedShape (function : CheckedFunction) (signature : ProgramFunctionSignature) where
  parts : BumpedParts function.typedBody
  parameters : signature.scheme.parameters = []
  inputTypes : signature.parameterTypes = [.word]
  returns : signature.returnTypes = [.word]
  binderRequirements : parts.binder.schemeRequirements = []
  callable : LocalBinder function.typedBody.owner parts.binder parts.callable functionType
  parameter : LocalBinder function.typedBody.owner parts.binder parts.parameter .word
  declaredType : parts.declared.type = .unit
  returnedType : parts.returned.type = .word
  assignedType : parts.assigned.type = .unit
  bodyReturnType : parts.bodyReturn.type = .word

theorem BumpedShape.statementTyping {function : CheckedFunction} {signature : ProgramFunctionSignature}
    (shape : BumpedShape function signature) (signatures : ProgramSignatures) :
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
    have capturedLookup : lambdaContext.LocalLookup shape.parts.binder.id shape.parts.binder.scheme :=
      .tail shape.parameter.distinct head.local_self
    have capturedRequirements :
        lambdaContext.LocalSchemeRequirementsLookup shape.parts.binder.id shape.parts.binder.schemeRequirements :=
      .tail shape.parameter.distinct head.local_scheme_requirements_self
    have valueTyped := shape.parts.valueRead.typed shape.parameter.scheme shape.parameter.requirements lambdaWord
      parameterExtended.local_self parameterExtended.local_scheme_requirements_self
    have capturedTyped := shape.parts.capturedRead.typed scheme shape.binderRequirements lambdaWord capturedLookup
      capturedRequirements
    have writable : WritableLocal lambdaContext shape.parts.assignment.target.root .word := by
      rw [shape.parts.targetRoot]
      exact .intro capturedLookup (scheme.symm ▸ SchemeWellFormed.monoAdmissible lambdaWord) (by rw [scheme]; rfl)
        (by rw [scheme]; rfl)
    have placeTyped : SourcePlaceHasType function.typedBody lambdaContext shape.parts.assignment.target .word :=
      .intro writable (by rw [shape.parts.targetProjections]; exact .nil _) shape.parts.targetType
    have assignedTyped : StatementHasType function.typedBody ⟨.word, 0⟩ lambdaContext shape.parts.assigned.id
        lambdaContext ordinary :=
      .assignValue (lookupStatement?_sound shape.parts.assignedFound) shape.parts.assignedForm
        (.wordCompound .add placeTyped valueTyped shape.parts.assignmentRequirements) shape.assignedType
    have bodyReturnTyped : StatementHasType function.typedBody ⟨.word, 0⟩ lambdaContext shape.parts.bodyReturn.id
        lambdaContext facts :=
      .returnValue (lookupStatement?_sound shape.parts.bodyReturnFound) shape.parts.bodyReturnForm capturedTyped
        shape.bodyReturnType
    have lambdaTyped : ExpressionHasType function.typedBody lexical shape.parts.lambda.node.id functionType :=
      shape.parts.lambda.ordinary callableType (shape.parts.lambdaForm ▸ ExpressionFormHasRawType.lambda
        (by simp) (.cons shape.parameter.scheme parameterExtended (.nil _))
        (.cons assignedTyped (.singleton bodyReturnTyped)) ⟨rfl, rfl, .inl ⟨rfl, rfl⟩⟩)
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
    have calleeTyped := shape.parts.calleeRead.typed shape.callable.scheme shape.callable.requirements localCallable
      callableExtended.local_self callableExtended.local_scheme_requirements_self
    have argumentTyped := shape.parts.argumentRead.typed scheme shape.binderRequirements localWord
      (.tail shape.callable.distinct head.local_self)
      (.tail shape.callable.distinct head.local_scheme_requirements_self)
    have callTyped := shape.parts.call.typed localWord calleeTyped argumentTyped
    exact ⟨_, .cons declaredTyped (.singleton (.returnValue (lookupStatement?_sound shape.parts.returnedFound)
      shape.parts.returnedForm callTyped shape.returnedType))⟩

def observeBumped (function : CheckedFunction) (signature : ProgramFunctionSignature) :
    IO (BumpedShape function signature) := do
  let parts ← observeBumpedParts function.typedBody
  let ⟨parameters⟩ ← observed (signature.scheme.parameters = []) "bumped parameters"
  let ⟨inputTypes⟩ ← observed (signature.parameterTypes = [.word]) "bumped inputTypes"
  let ⟨returns⟩ ← observed (signature.returnTypes = [.word]) "bumped returns"
  let ⟨binderRequirements⟩ ← observed (parts.binder.schemeRequirements = []) "bumped binderRequirements"
  let ⟨callable⟩ ← observeLocalBinder function.typedBody.owner parts.binder parts.callable functionType "bumped f"
  let ⟨parameter⟩ ← observeLocalBinder function.typedBody.owner parts.binder parts.parameter .word "bumped item"
  let ⟨declaredType⟩ ← observed (parts.declared.type = .unit) "bumped declaredType"
  let ⟨returnedType⟩ ← observed (parts.returned.type = .word) "bumped returnedType"
  let ⟨assignedType⟩ ← observed (parts.assigned.type = .unit) "bumped assignedType"
  let ⟨bodyReturnType⟩ ← observed (parts.bodyReturn.type = .word) "bumped bodyReturnType"
  return ⟨parts, parameters, inputTypes, returns, binderRequirements, callable, parameter, declaredType,
    returnedType, assignedType, bodyReturnType⟩

/-- `twice`'s body, found by following the statement graph: the declaration of `add` from a lambda of one
parameter that returns the parameter plus the captured input, and the return of `add(add(value))`. -/
structure TwiceParts (source : TypedSource) where
  binder : TypedBinder
  callable : TypedBinder
  parameter : TypedBinder
  lambda : TypedNode source functionType
  bodyReturn : StatementNode
  left : Tests.SourceCoreNamedBranch.Read source parameter .word
  right : Tests.SourceCoreNamedBranch.Read source binder .word
  sum : Sum source left.node.id right.node.id
  outerCallee : Tests.SourceCoreNamedBranch.Read source callable functionType
  innerCallee : Tests.SourceCoreNamedBranch.Read source callable functionType
  argument : Tests.SourceCoreNamedBranch.Read source binder .word
  inner : Call source innerCallee.node.id argument.node.id
  outer : Call source outerCallee.node.id inner.node.id
  declared : StatementNode
  returned : StatementNode
  inputs : source.inputs = [binder]
  roots : source.roots = [.statement declared.id, .statement returned.id]
  declaredFound : source.lookupStatement? declared.id = some declared
  declaredForm : declared.form = .letDecl callable (some lambda.node.id)
  lambdaForm : lambda.node.form = .lambda [parameter] .word [bodyReturn.id]
  bodyReturnFound : source.lookupStatement? bodyReturn.id = some bodyReturn
  bodyReturnForm : bodyReturn.form = .returnStmt (some sum.node.id)
  returnedFound : source.lookupStatement? returned.id = some returned
  returnedForm : returned.form = .returnStmt (some outer.node.id)

def observeTwiceParts (source : TypedSource) : IO (TwiceParts source) := do
  let [binder] := source.inputs | throw (IO.userError "twice input")
  let [.statement declaredId, .statement returnedId] := source.roots | throw (IO.userError "twice roots")
  let some declared := source.lookupStatement? declaredId | throw (IO.userError "twice let")
  let some returned := source.lookupStatement? returnedId | throw (IO.userError "twice return")
  let .letDecl callable (some lambdaId) := declared.form | throw (IO.userError "twice let form")
  let .returnStmt (some outerId) := returned.form | throw (IO.userError "twice return form")
  let some lambdaNode := source.lookupExpression? lambdaId | throw (IO.userError "twice lambda")
  let .lambda [parameter] _ [bodyReturnId] := lambdaNode.form | throw (IO.userError "twice lambda form")
  let some bodyReturn := source.lookupStatement? bodyReturnId | throw (IO.userError "twice lambda return")
  let .returnStmt (some sumId) := bodyReturn.form | throw (IO.userError "twice lambda return form")
  let some sumNode := source.lookupExpression? sumId | throw (IO.userError "twice sum")
  let .binary leftId _ rightId := sumNode.form | throw (IO.userError "twice sum form")
  let some leftNode := source.lookupExpression? leftId | throw (IO.userError "twice sum left")
  let some rightNode := source.lookupExpression? rightId | throw (IO.userError "twice sum right")
  let some outerNode := source.lookupExpression? outerId | throw (IO.userError "twice outer call")
  let .call outerCalleeId [innerId] _ := outerNode.form | throw (IO.userError "twice outer call form")
  let some innerNode := source.lookupExpression? innerId | throw (IO.userError "twice inner call")
  let .call innerCalleeId [argumentId] _ := innerNode.form | throw (IO.userError "twice inner call form")
  let some outerCalleeNode := source.lookupExpression? outerCalleeId | throw (IO.userError "twice outer callee")
  let some innerCalleeNode := source.lookupExpression? innerCalleeId | throw (IO.userError "twice inner callee")
  let some argumentNode := source.lookupExpression? argumentId | throw (IO.userError "twice argument")
  let lambda ← Tests.SourceCoreOperatorCalls.observeNode source lambdaNode functionType
  let left ← Tests.SourceCoreNamedBranch.observeRead source parameter leftNode .word
  let right ← Tests.SourceCoreNamedBranch.observeRead source binder rightNode .word
  let sum ← observeSum source left.node.id right.node.id sumNode
  let outerCallee ← Tests.SourceCoreNamedBranch.observeRead source callable outerCalleeNode functionType
  let innerCallee ← Tests.SourceCoreNamedBranch.observeRead source callable innerCalleeNode functionType
  let argument ← Tests.SourceCoreNamedBranch.observeRead source binder argumentNode .word
  let inner ← Tests.SourceCoreOperatorCalls.observeCall source innerCallee.node.id argument.node.id innerNode
  let outer ← Tests.SourceCoreOperatorCalls.observeCall source outerCallee.node.id inner.node.id outerNode
  let ⟨inputs⟩ ← observed (source.inputs = [binder]) "twice inputs"
  let ⟨roots⟩ ← observed (source.roots = [.statement declared.id, .statement returned.id]) "twice roots shape"
  let ⟨declaredFound⟩ ← observed (source.lookupStatement? declared.id = some declared) "twice declaredFound"
  let ⟨declaredForm⟩ ← observed (declared.form = .letDecl callable (some lambda.node.id)) "twice declaredForm"
  let ⟨lambdaForm⟩ ← observed (lambda.node.form = .lambda [parameter] .word [bodyReturn.id]) "twice lambdaForm"
  let ⟨bodyReturnFound⟩ ← observed (source.lookupStatement? bodyReturn.id = some bodyReturn) "twice bodyReturnFound"
  let ⟨bodyReturnForm⟩ ← observed (bodyReturn.form = .returnStmt (some sum.node.id)) "twice bodyReturnForm"
  let ⟨returnedFound⟩ ← observed (source.lookupStatement? returned.id = some returned) "twice returnedFound"
  let ⟨returnedForm⟩ ← observed (returned.form = .returnStmt (some outer.node.id)) "twice returnedForm"
  return ⟨binder, callable, parameter, lambda, bodyReturn, left, right, sum, outerCallee, innerCallee, argument,
    inner, outer, declared, returned, inputs, roots, declaredFound, declaredForm, lambdaForm, bodyReturnFound,
    bodyReturnForm, returnedFound, returnedForm⟩

/-- `twice`'s body with its signature and binder facts. -/
structure TwiceShape (function : CheckedFunction) (signature : ProgramFunctionSignature) where
  parts : TwiceParts function.typedBody
  parameters : signature.scheme.parameters = []
  inputTypes : signature.parameterTypes = [.word]
  returns : signature.returnTypes = [.word]
  binderRequirements : parts.binder.schemeRequirements = []
  callable : LocalBinder function.typedBody.owner parts.binder parts.callable functionType
  parameter : LocalBinder function.typedBody.owner parts.binder parts.parameter .word
  declaredType : parts.declared.type = .unit
  returnedType : parts.returned.type = .word
  bodyReturnType : parts.bodyReturn.type = .word

theorem TwiceShape.statementTyping {function : CheckedFunction} {signature : ProgramFunctionSignature}
    (shape : TwiceShape function signature) (signatures : ProgramSignatures) :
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
    have leftTyped := shape.parts.left.typed shape.parameter.scheme shape.parameter.requirements lambdaWord
      parameterExtended.local_self parameterExtended.local_scheme_requirements_self
    have rightTyped := shape.parts.right.typed scheme shape.binderRequirements lambdaWord
      (.tail shape.parameter.distinct head.local_self)
      (.tail shape.parameter.distinct head.local_scheme_requirements_self)
    have sumTyped := shape.parts.sum.typed lambdaWord leftTyped rightTyped
    have bodyReturnTyped : StatementHasType function.typedBody ⟨.word, 0⟩ lambdaContext shape.parts.bodyReturn.id
        lambdaContext facts :=
      .returnValue (lookupStatement?_sound shape.parts.bodyReturnFound) shape.parts.bodyReturnForm sumTyped
        shape.bodyReturnType
    have lambdaTyped : ExpressionHasType function.typedBody lexical shape.parts.lambda.node.id functionType :=
      shape.parts.lambda.ordinary callableType (shape.parts.lambdaForm ▸ ExpressionFormHasRawType.lambda
        (by simp) (.cons shape.parameter.scheme parameterExtended (.nil _)) (.singleton bodyReturnTyped)
        ⟨rfl, rfl, .inl ⟨rfl, rfl⟩⟩)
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
    have outerCalleeTyped := shape.parts.outerCallee.typed shape.callable.scheme shape.callable.requirements
      localCallable callableExtended.local_self callableExtended.local_scheme_requirements_self
    have innerCalleeTyped := shape.parts.innerCallee.typed shape.callable.scheme shape.callable.requirements
      localCallable callableExtended.local_self callableExtended.local_scheme_requirements_self
    have argumentTyped := shape.parts.argument.typed scheme shape.binderRequirements localWord
      (.tail shape.callable.distinct head.local_self)
      (.tail shape.callable.distinct head.local_scheme_requirements_self)
    have innerTyped := shape.parts.inner.typed localWord innerCalleeTyped argumentTyped
    have outerTyped := shape.parts.outer.typed localWord outerCalleeTyped innerTyped
    exact ⟨_, .cons declaredTyped (.singleton (.returnValue (lookupStatement?_sound shape.parts.returnedFound)
      shape.parts.returnedForm outerTyped shape.returnedType))⟩

def observeTwice (function : CheckedFunction) (signature : ProgramFunctionSignature) :
    IO (TwiceShape function signature) := do
  let parts ← observeTwiceParts function.typedBody
  let ⟨parameters⟩ ← observed (signature.scheme.parameters = []) "twice parameters"
  let ⟨inputTypes⟩ ← observed (signature.parameterTypes = [.word]) "twice inputTypes"
  let ⟨returns⟩ ← observed (signature.returnTypes = [.word]) "twice returns"
  let ⟨binderRequirements⟩ ← observed (parts.binder.schemeRequirements = []) "twice binderRequirements"
  let ⟨callable⟩ ← observeLocalBinder function.typedBody.owner parts.binder parts.callable functionType "twice add"
  let ⟨parameter⟩ ← observeLocalBinder function.typedBody.owner parts.binder parts.parameter .word "twice item"
  let ⟨declaredType⟩ ← observed (parts.declared.type = .unit) "twice declaredType"
  let ⟨returnedType⟩ ← observed (parts.returned.type = .word) "twice returnedType"
  let ⟨bodyReturnType⟩ ← observed (parts.bodyReturn.type = .word) "twice bodyReturnType"
  return ⟨parts, parameters, inputTypes, returns, binderRequirements, callable, parameter, declaredType,
    returnedType, bodyReturnType⟩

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
  | [bumpedFunction, twiceFunction], [bumpedSignature, twiceSignature] =>
    let bumpedShape ← observeBumped bumpedFunction bumpedSignature
    let twiceShape ← observeTwice twiceFunction twiceSignature
    let ⟨methods⟩ ← observed (program.methods = []) "closures methods"
    let ⟨bumpedDeclaration⟩ ← observed (bumpedFunction.declaration = bumpedSignature.id) "closures bumpedDeclaration"
    let ⟨twiceDeclaration⟩ ← observed (twiceFunction.declaration = twiceSignature.id) "closures twiceDeclaration"
    let ⟨distinct⟩ ← observed ((program.signatures.functions.map (·.id)).Nodup) "closures distinct signatures"
    let deep : CheckedProgramBodiesHaveStatementTyping program options.checkingFuel := {
      functions := by
        intro actual member candidate candidateMember accepted
        have declared := checkFunctionBody_success_declaration accepted
        have selects : ∀ {signature}, signature ∈ program.signatures.functions →
            actual.declaration = signature.id → candidate = signature := fun signatureMember same =>
          signature_of_id distinct candidateMember signatureMember (declared.symm.trans same)
        simp only [functions, List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl
        · obtain rfl := selects (by simp [signatures]) bumpedDeclaration
          exact bumpedShape.statementTyping program.signatures
        · obtain rfl := selects (by simp [signatures]) twiceDeclaration
          exact twiceShape.statementTyping program.signatures
      methods := by intro method member; simp only [methods, List.not_mem_nil] at member
      builtinMethods := builtinMethodStatementTyping_vacuous (.inl methods) }
    return ⟨programWellFormed_ofCheckProgram_statements checked deep⟩
  | _, _ => throw (IO.userError "closures declaration count")

end Tests.SourceCoreAcceptedClosures
end

section
/-! The accepted-body public theorems at the call root on the route with lambdas, for the family of the planned
instantiations. Runtime checks place every expression node of both rows among the nested sites at the regime of
that route, given that the family admits every planned instantiation and that no binding of the local inventory
has a materialized instance, or among the lambda sites; each row with a lambda site passes the whole-row checks;
and each statement list has a supported shape. The complete inventory turns them into the rows of a family of
lambda rows, and `reached_of_lambda_family` gives the body's meaning at its reached expressions, so the call
root's `_reached` twins apply at the first public call of each row in both directions at the root's own staged
scope: the reflection at every native completion, and the output and sufficiency theorems at every staged trace,
among them the trace the reflection reconstructs. No Source execution is lifted. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
namespace Tests.SourceCoreAcceptedClosures
open Solcore Core Frontend SourceInference SourceSemantics CoreLowering
open Tests.SourceCoreAcceptedFixture
open CallableIndexedOwnedPreparedFiniteNamedInventories (headers)
open CallableIndexedOwnedPreparedBootstrapRootState (keys owner)
open CellAwareInvocationAcceptedIndirectPremises (CoversPlan)
open CellAwareInvocationAcceptedLambdaLeaves (InstancesEmpty lambdaRegime)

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
structure AcceptedClosure (selected : SelectedInventory whole row) (word : Word)
    (started : Started fixture row.original.key [.word word]) where
  start : SelectedCompilationPublicSessionInitial.Started whole.rows fixture.ready selected.packet.header started.call
  sidecar : SourceCoreStageContracts.Sidecar
  output : ∀ (size : Nat) (environment : Dynamic.Environment) (bound : Dynamic.Heap)
      (finalContext : SourceSemantics.Context) (source : Dynamic.Value) (after : Dynamic.Heap),
    Dynamic.BindersAllocate [] ⟨[]⟩ selected.packet.header.function.parameters [.word word] environment bound →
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
    Dynamic.BindersAllocate [] ⟨[]⟩ selected.packet.header.function.parameters [.word word] environment bound →
    Staging.Recursive.Size.Statements (Program.ofChecked fixture.recipe.compiled.sourceProgram)
      (SelectedCompilationPhysicalProgramSupport.stages fixture.recipe.compiled) size
      (RecursiveStageRegistry.scope sidecar [] selected.packet.header.function) selected.packet.header.context
      environment bound selected.packet.header.function.body finalContext outcome after →
    ∃ (value : Value) (finalStore : Store) (required : Nat),
      ∀ fuel, required ≤ fuel → start.checkpoint.NativeDone fuel value finalStore
  reflects : ∀ fuel (value : Value) (finalStore : Store), start.checkpoint.NativeDone fuel value finalStore →
    ∃ (size : Nat) (environment : Dynamic.Environment) (bound : Dynamic.Heap)
      (finalContext : SourceSemantics.Context) (outcome : Staging.Recursive.BodyOutcome) (after : Dynamic.Heap),
      Dynamic.BindersAllocate [] ⟨[]⟩ selected.packet.header.function.parameters [.word word] environment bound ∧
      Staging.Recursive.Size.Statements (Program.ofChecked fixture.recipe.compiled.sourceProgram)
        (SelectedCompilationPhysicalProgramSupport.stages fixture.recipe.compiled) size
        (RecursiveStageRegistry.scope sidecar [] selected.packet.header.function) selected.packet.header.context
        environment bound selected.packet.header.function.body finalContext outcome after ∧
      Staging.Recursive.BodyResult selected.packet.header.function.resultType outcome
        (CallableIndexedOwnedAdmittedStagedLexicalFlow.result outcome)

/-- A native completion at the first public call restarts it: the reflection's staged trace drives the
checkpoint sufficiency theorem, so the native run completes again at every fuel from some bound on. -/
theorem AcceptedClosure.round_trip {selected : SelectedInventory whole row} {word : Word}
    {started : Started fixture row.original.key [.word word]} (accepted : AcceptedClosure selected word started)
    {fuel : Nat} {value : Value} {finalStore : Store}
    (completed : accepted.start.checkpoint.NativeDone fuel value finalStore) :
    ∃ (again : Value) (againStore : Store) (required : Nat),
      ∀ fuel, required ≤ fuel → accepted.start.checkpoint.NativeDone fuel again againStore := by
  obtain ⟨size, environment, bound, finalContext, outcome, after, allocated, staged, _result⟩ :=
    accepted.reflects fuel value finalStore completed
  exact accepted.native size environment bound finalContext outcome after allocated staged

/-- Every premise is an original checked or static observation, a runtime check of the program's rows on the
route with lambdas, the plan's admission of the planned instantiations, the inventory's empty instances, or an
actual public start. The body's meaning at its reached expressions comes from the family of the checked lambda
rows at the regime of that route, `lambdaRegime`, passed by name. -/
theorem accepted_closure (selected : SelectedInventory whole row) {called : DeclarationInstantiation → Prop}
    (calls : LambdaCallRows fixture called fixture.recipe.compiled.indexed.base.functions)
    (covers : CoversPlan fixture.recipe.compiled.indexed.base.plan called)
    (empty : InstancesEmpty fixture.recipe.compiled.indexed.base.locals) (word : Word)
    (wellFormed : ProgramWellFormed (Program.ofChecked fixture.recipe.compiled.sourceProgram))
    (started : Started fixture row.original.key [.word word])
    (callableProfile : fixture.recipe.compiled.compatible.checked.catalog.callableContracts = true)
    {binder : TypedBinder} (inputs : row.original.function.typedBody.inputs = [binder])
    (scheme : binder.scheme = .mono .word) :
    Nonempty (AcceptedClosure selected word started) := by
  have types := word_types selected inputs scheme
  have support := SelectedCompilationNamedSupport.Support.of_program wellFormed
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
  obtain ⟨body, covered, closed, lambdas⟩ := lambda_call_inputs calls selected.packet
  obtain ⟨_sourceCompiled, artifact, checked⟩ := CellAwarePublicAcceptedNamedRoot.compilation_receipts
    fixture.checked fixture.accepted fixture.selected
  obtain ⟨_entry, entryMember, _shape, _first⟩ := start.selected.2
  let rows : ∀ header, header ∈ headers whole.rows → called header.instantiation →
      CellAwareInvocationAcceptedCallFamily.LambdaRow (regime := lambdaRegime fixture.recipe.compiled)
        (headers := headers whole.rows) called header :=
    fun _header member _ => Classical.choice (family_lambda_row whole calls support entryMember member)
  have expressions := CellAwarePublicAcceptedCallRoot.reached_of_lambda_family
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

/-- A row's only parameter, a `word`. -/
structure WordInput (source : TypedSource) where
  binder : TypedBinder
  inputs : source.inputs = [binder]
  scheme : binder.scheme = .mono .word

def observeWordInput (source : TypedSource) : IO (WordInput source) := do
  let [binder] := source.inputs | throw (IO.userError "accepted closure row input")
  let ⟨inputs⟩ ← observed (source.inputs = [binder]) "accepted closure row inputs"
  let ⟨scheme⟩ ← observed (binder.scheme = .mono .word) "accepted closure row word parameter"
  return ⟨binder, inputs, scheme⟩

/-- The receipts that the runtime checks observe: the compiled program, its cache, the inventory's empty
instances, the rows' checks on the route with lambdas for the family of the planned instantiations, the program
typing and the callable profile. -/
structure Observed where
  fixture : CompiledFixture workspace options
  cache : ObservedCache fixture fixture.recipe.compiled.indexed.base.functions
  empty : InstancesEmpty fixture.recipe.compiled.indexed.base.locals
  calls : LambdaCallRows fixture (Tests.SourceCoreAcceptedIndirect.Planned fixture.recipe.compiled.indexed.base.plan)
    fixture.recipe.compiled.indexed.base.functions
  wellFormed : ProgramWellFormed (Program.ofChecked fixture.recipe.compiled.sourceProgram)
  callableProfile : fixture.recipe.compiled.compatible.checked.catalog.callableContracts = true

def observe : IO Observed := do
  let fixture ← compileFixture workspace options
  let cache ← observeCache fixture fixture.recipe.compiled.indexed.base.functions
  let ⟨empty⟩ ← observed (InstancesEmpty fixture.recipe.compiled.indexed.base.locals) "closures empty instances"
  let calls ← observeLambdaCallRows fixture
    (Tests.SourceCoreAcceptedIndirect.Planned fixture.recipe.compiled.indexed.base.plan)
    (Tests.SourceCoreAcceptedIndirect.Planned.covers fixture.recipe.compiled.indexed.base.plan) empty
    fixture.recipe.compiled.indexed.base.functions
  let ⟨wellFormed⟩ ← observeWellFormed fixture.checked
  let ⟨callableProfile⟩ ← observed (fixture.recipe.compiled.compatible.checked.catalog.callableContracts = true)
    "closures actual callable profile"
  return ⟨fixture, cache, empty, calls, wellFormed, callableProfile⟩

namespace AcceptedClosureRuntime

/-- The words at which the rows are called: zero, a small word and the largest word. -/
def words : List Word := [Word.zero, Word.ofNatModulo 7, Word.maximum]

/-- The actual resumption returned the word `expected`. -/
def expect {artifact : SourceCoreExecution.Artifact} (outcome : SourceCoreExecution.Outcome artifact)
    (expected : Word) (row : String) : IO Unit :=
  match outcome with
  | .succeeded returned =>
    unless returned.value == .word expected do throw (IO.userError s!"accepted closure output of {row} changed")
  | _ => throw (IO.userError s!"accepted closure call of {row} did not succeed")

/-- At a row of the program, the first public call at each word. Each call starts a fresh actual session; the
plan is kernel-checked against whatever the observed compile, check, row and start receipts are, and the resume
runs the real compiled code, whose word is `expected` of the argument. -/
def runRow (observed : Observed) (name : String) (expected : Word → Word) : IO Unit := do
  let row ← observeRow observed.fixture name
  let input ← observeWordInput row.original.function.typedBody
  for word in words do
    let started ← observeStarted observed.fixture row.original.key [.word word]
    have _plan : ∃ (whole : WholeInventory observed.fixture) (selected : SelectedInventory whole row),
        Nonempty (AcceptedClosure selected word started) := by
      obtain ⟨whole⟩ := observed.fixture.inventory observed.cache observed.wellFormed
      obtain ⟨selected⟩ := whole.select row
      exact ⟨whole, selected, accepted_closure selected observed.calls
        (Tests.SourceCoreAcceptedIndirect.Planned.covers _) observed.empty word observed.wellFormed started
        observed.callableProfile input.inputs input.scheme⟩
    let result ← started.call.checkpoint.resumeWithReceipt runOptions.executionFuel runOptions.outputValidationFuel
    expect result.val (expected word) name

/-- The rows `bumped`, which returns twice its argument through its closure over the argument, and `twice`,
which returns three times its argument through two applications of its closure. -/
def run : IO Unit := do
  let observed ← observe
  runRow observed "bumped" fun word => word.add word
  runRow observed "twice" fun word => (word.add word).add word
  IO.println "ACCEPTED_CLOSURE_PUBLIC_PASS: bumped (2v) and twice (3v) through local closures at 0, 7 and 2^256-1"

end AcceptedClosureRuntime

end Tests.SourceCoreAcceptedClosures
end

section
/-! The per-site report of the lambda check, which proves nothing; it counts. For every lambda node of a compiled
row it records which of the lambda check's conditions pass at it, with the scope its statement reaches. The scope
comes from a walk of the row's statements that follows the compiler's scope: the inputs, then each `let` and `for`
binder, a match arm's pattern binders and hidden scrutinee, and a lambda body's parameters. The runtime check
reports the fixture's two rows, which pass, and `armed`, a row with a lambda in a match arm, which C2 refuses: its
whole-row checks and its node-level decision are `none`, and its lambda's scope holds the hidden scrutinee, which
no closure copies. -/
set_option autoImplicit false
namespace Tests.SourceCoreAcceptedClosures.LambdaReport
open Solcore Frontend SourceInference SourceSemantics CoreLowering
open Tests.SourceCoreAcceptedFixture (CompiledFixture compileFixture)
open CallableIndexedNamedGeneration (Prepared)
open CellAwareInvocationAcceptedLambdaSites (lambdaSite?)
open CellAwareInvocationAcceptedBodyShape (shapeWith?)
open CellAwareInvocationAcceptedLambdaChecks (lambdaParts? guardedSlots bodyFree CopiedBinders MatchFree)

/-- What the checks find at one lambda node of a row: whether it is a lambda site, whether it stands outside
the guarded slots (C3), whether its body reaches no lambda (C4) and has the closure-body shape (C5), whether the
row copies its binders (C1) and has no `match` (C2), and the scope its statement reaches, whether every
identifier of it is a copied binder, and whether they are distinct. -/
structure LambdaVerdict where
  id : ExpressionId
  site : Bool
  slot : Bool
  bodyFree : Bool
  shaped : Bool
  copiedRow : Bool
  matchFree : Bool
  reached : Bool
  scope : List Resolved.LocalId
  copiedScope : Bool
  scopeNodup : Bool

mutual
/-- The lambdas below an expression, each with the scope it is formed in. -/
def expressionScopes (source : TypedSource) :
    Nat → List Resolved.LocalId → ExpressionId → List (ExpressionId × List Resolved.LocalId)
  | 0, _, _ => []
  | fuel + 1, scope, id =>
    match source.lookupExpression? id with
    | none => []
    | some node =>
      match lambdaParts? node.form with
      | some (parameters, _, body) =>
        (id, scope) :: statementScopes source fuel (parameters.reverse.map (·.id) ++ scope) body
      | none => childScopes source fuel scope node.form.references

/-- The lambdas below the expression edges of a node list. -/
def childScopes (source : TypedSource) :
    Nat → List Resolved.LocalId → List NodeId → List (ExpressionId × List Resolved.LocalId)
  | 0, _, _ => []
  | _ + 1, _, [] => []
  | fuel + 1, scope, .expression id :: rest =>
    expressionScopes source fuel scope id ++ childScopes source fuel scope rest
  | fuel + 1, scope, .statement _ :: rest => childScopes source fuel scope rest

/-- The lambdas of a statement list, each with the scope it is formed in. -/
def statementScopes (source : TypedSource) :
    Nat → List Resolved.LocalId → List StatementId → List (ExpressionId × List Resolved.LocalId)
  | 0, _, _ => []
  | _ + 1, _, [] => []
  | fuel + 1, scope, id :: rest =>
    match source.lookupStatement? id with
    | none => statementScopes source fuel scope rest
    | some node =>
      match node.form with
      | .letDecl binder initializer =>
        childScopes source fuel scope (initializer.toList.map NodeId.expression) ++
          statementScopes source fuel (binder.id :: scope) rest
      | .block body => statementScopes source fuel scope body ++ statementScopes source fuel scope rest
      | .ifThen condition thenBody elseBody =>
        childScopes source fuel scope [.expression condition] ++ statementScopes source fuel scope thenBody ++
          statementScopes source fuel scope (elseBody.getD []) ++ statementScopes source fuel scope rest
      | .whileLoop condition body =>
        childScopes source fuel scope [.expression condition] ++ statementScopes source fuel scope body ++
          statementScopes source fuel scope rest
      | .forLoop initializer condition post body =>
        let loopScope := (initializer.filterMap fun
          | .letDecl binder _ => some binder.id
          | _ => none).reverse ++ scope
        childScopes source fuel scope (initializer.flatMap ForItemForm.references) ++
          childScopes source fuel loopScope (.expression condition :: post.flatMap ForItemForm.references) ++
          statementScopes source fuel loopScope body ++ statementScopes source fuel scope rest
      | .matchWith resolution =>
        childScopes source fuel scope [.expression resolution.scrutinee] ++
          resolution.cases.flatMap (fun arm => statementScopes source fuel
            (resolution.hiddenScrutinee :: arm.pattern.binderIds ++ scope) arm.body) ++
          statementScopes source fuel (resolution.hiddenScrutinee :: scope) (resolution.defaultBody.getD []) ++
          statementScopes source fuel scope rest
      | form => childScopes source fuel scope form.references ++ statementScopes source fuel scope rest
end

/-- The per-site report of a row. -/
def lambdaVerdicts {checked : SourceCoreCompatibleCatalog.Checked} (prepared : Prepared checked)
    (named : SourceCoreGeneralFunctions.Function) : List LambdaVerdict :=
  let source := CallableIndexedNamedGeneration.source named
  let fuel := source.nodes.length + 1
  let statements := source.roots.filterMap fun
    | .statement id => some id
    | .expression _ => none
  let scopes := statementScopes source fuel (source.inputs.reverse.map (·.id)) statements
  let guarded := source.nodes.flatMap fun
    | .statement statement => guardedSlots statement.form
    | .expression _ => []
  source.nodes.filterMap fun
    | .expression node =>
      match lambdaParts? node.form with
      | some (_, result, body) =>
        let found := scopes.find? (fun entry => entry.1 == node.id)
        let scope := (found.map Prod.snd).getD []
        some {
          id := node.id
          site := (lambdaSite? prepared named source node.id).isSome
          slot := !guarded.contains node.id
          bodyFree := bodyFree source body
          shaped := (shapeWith? source result (fun _ => True) (fun _ => some ⟨trivial⟩) fuel true body).isSome
          copiedRow := decide (CopiedBinders source)
          matchFree := decide (MatchFree source)
          reached := found.isSome
          scope := scope
          copiedScope := scope.all fun entry => (CaptureBinders.copiedBinder? source entry).isSome
          scopeNodup := decide scope.Nodup }
      | none => none
    | .statement _ => none

/-- A row's per-site report with its whole-row checks and node-level decision. -/
structure RowReport where
  name : String
  whole : Bool
  nodeChecks : Bool
  verdicts : List LambdaVerdict

def rowReport (compiled : SourceCoreUnifiedCompilation.Compiled) (named : SourceCoreGeneralFunctions.Function) :
    RowReport :=
  let name := (compiled.sourceProgram.signatures.functions.find? fun signature =>
    decide (named.specialized.function.typedBody.owner = signature.id)).map (·.name)
  { name := name.getD "?"
    whole := (CellAwareInvocationAcceptedLambdaChecks.whole? (CallableIndexedNamedGeneration.source named)).isSome
    nodeChecks := (CellAwareInvocationAcceptedLambdaChecks.nodeChecks? compiled.indexed named).isSome
    verdicts := lambdaVerdicts compiled.indexed named }

/-- The counts of one row: its lambda nodes and, among them, the sites and the nodes each check passes at. -/
def RowReport.counts (report : RowReport) : List Nat :=
  let count := fun (passes : LambdaVerdict → Bool) => (report.verdicts.filter passes).length
  [report.verdicts.length, count (·.site), count (·.slot), count (·.copiedRow), count (·.matchFree),
    count (·.bodyFree), count (·.shaped), count (·.reached), count (·.copiedScope), count (·.scopeNodup)]

def decision (passes : Bool) : String := if passes then "some" else "none"

def RowReport.line (report : RowReport) : String :=
  " | ".intercalate (report.name :: (report.counts.map toString ++ [decision report.whole,
    decision report.nodeChecks]))

/-- `armed`, a row with a lambda in a match arm. -/
def armedWorkspace : Workspace.RawWorkspace := {
  entry := "main.solc", externalLibraries := [], mainSources := [{
    path := "main.solc", content := String.intercalate "\n" [
      "pragma solcore;",
      "function armed(s: bool) returns (word) {",
      "  match (s) { case true { let g = lam(y: word) -> word { return y; }; return g(1); } case false { return 0; } }",
      "}" ]}] }

/-- The per-site verdicts and the counts table of the fixture's rows and of `armed`. The fixture's rows pass the
whole-row checks and the node-level decision; `armed` passes neither. -/
def run : IO Unit := do
  let fixture ← compileFixture workspace options
  let refused ← compileFixture armedWorkspace options
  let passing := (fixture.recipe.compiled.indexed.base.functions.map (rowReport fixture.recipe.compiled)).mergeSort
    fun first second => decide (first.name ≤ second.name)
  let armed := refused.recipe.compiled.indexed.base.functions.map (rowReport refused.recipe.compiled)
  for report in passing ++ armed do
    for verdict in report.verdicts do
      IO.println s!"ACCEPTED_CLOSURE_SITE: {report.name}, lambda {verdict.id.occurrence.index}: site {verdict.site}, \
        slot {verdict.slot}, C1 {verdict.copiedRow}, C2 {verdict.matchFree}, C4 {verdict.bodyFree}, \
        C5 {verdict.shaped}, reached {verdict.reached}, scope {verdict.scope.map (·.binderIndex)}, \
        copied scope {verdict.copiedScope}, distinct scope {verdict.scopeNodup}"
  IO.println "ACCEPTED_CLOSURE_COUNTS: row | lambdas | sites | C3 slot | C1 | C2 | C4 | C5 | reached | copied scope | \
    distinct scope | whole? | nodeChecks?"
  for report in passing ++ armed do
    IO.println s!"ACCEPTED_CLOSURE_COUNTS: {report.line}"
  let totals := (passing ++ armed).foldl (fun sums report => List.zipWith (· + ·) sums report.counts)
    (List.replicate 10 0)
  let decided := fun (passes : RowReport → Bool) => toString ((passing ++ armed).filter passes).length
  IO.println s!"ACCEPTED_CLOSURE_COUNTS: {" | ".intercalate ("total" :: (totals.map toString ++
    [decided (·.whole), decided (·.nodeChecks)]))}"
  unless passing.length == 2 && passing.all (fun report => report.whole && report.nodeChecks) do
    throw (IO.userError "accepted closure rows refused by the lambda check")
  unless armed.length == 1 && armed.all (fun report => !report.whole && !report.nodeChecks) do
    throw (IO.userError "accepted closure match-arm lambda passed the lambda check")
  IO.println "ACCEPTED_CLOSURE_SITES_PASS: bumped and twice pass the lambda check; armed's match-arm lambda is refused"

end Tests.SourceCoreAcceptedClosures.LambdaReport
end
