import Solcore.Test.SourceSemantics.CoreLowering.Accepted.Closures

/-!
# A closure applied in a match arm at the accepted-body public root

`matched` binds a lambda of one `word` parameter that returns the parameter plus the captured input to a local
`add`, matches its input with one catch-all binder arm `copy` that returns `add(copy)`, and returns its input after
the match; it returns 2v modulo 2^256. Its Source holds a match, so the whole-row checks refuse it (C2), while the
whole-row checks with C2′ in place of C2 pass: no lambda is reached from the arm's body.

Runtime checks place every expression node of the row among the nested sites of the family that admits every
instantiation the plan records, at the regime of the route with lambdas (`lambdaRegime`), given that admission
and an inventory without materialized instances, or among the lambda sites; the row passes the whole-row checks
with C2′; and its statement list has a supported shape. With the complete inventory the row makes a family of
lambda rows under C2′, and the call root's `_reached` twins apply at its first public call in both directions at
the root's own staged scope, through `reached_of_lambda_family_arms`: the reflection at every native completion,
and the output and sufficiency theorems at every staged trace, among them the one the reflection reconstructs, so
no Source execution is lifted. A report of the checks' decisions shows `matched` refused by C2 and passed by C2′,
`armed`, whose match arm forms a lambda, refused by both, and Closures' `bumped` and `twice` passed by both.

Main declarations: `Tests.SourceCoreAcceptedMatchedClosures.LambdaCallRowArms`,
`Tests.SourceCoreAcceptedMatchedClosures.family_lambda_row_arms`,
`Tests.SourceCoreAcceptedMatchedClosures.accepted_matched`,
`Tests.SourceCoreAcceptedMatchedClosures.AcceptedMatched.round_trip`, the report
`Tests.SourceCoreAcceptedMatchedClosures.ArmsReport.run` and the runtime check
`Tests.SourceCoreAcceptedMatchedClosures.AcceptedMatchedRuntime.run`.
-/

section
/-! The checks of a cache row on the route with lambdas, as `Tests.SourceCoreAcceptedClosures.LambdaCallRow` has
them, with C2′ in place of C2: every expression node is a node of the nested check at the regime of that route
(`lambdaRegime`), given that the family admits every instantiation the plan records and that no binding of the
local inventory has a materialized instance, or a lambda site; the row passes the whole-row checks with C2′
(`NodeChecksArms`) when it has a lambda site; its statement list has a supported shape; and it has no evidence
assumptions. With a complete inventory the checks give each issued header its accepted body, coverage and lambda
checks under C2′, and so a row of the family of lambda rows under C2′ at that regime. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
namespace Tests.SourceCoreAcceptedMatchedClosures
open Solcore Core Frontend SourceInference SourceSemantics CoreLowering
open Tests.SourceCoreAcceptedFixture
open CallableIndexedOwnedPreparedFiniteNamedInventories (Input Issued Inventory headers)
open CellAwareInvocationAcceptedBodyShape (Shape)
open CellAwareInvocationAcceptedNamedHeaders (index)
open CellAwareInvocationAcceptedIndirectPremises (CoversPlan)
open CellAwareInvocationAcceptedLambdaLeaves (InstancesEmpty lambdaRegime)

variable {workspace : Workspace.RawWorkspace} {options : SourceCoreCompiler.Options}

/-- The checks of one cache row on the route with lambdas under C2′: its expression nodes are nodes of the nested
check at the regime of that route that call only instantiations `called` admits, or lambda sites; it passes the
whole-row checks with C2′ when it has a lambda site; its statement list has a supported shape with those roots;
and it has no evidence assumptions. -/
structure LambdaCallRowArms (fixture : CompiledFixture workspace options) (called : DeclarationInstantiation → Prop)
    (named : SourceCoreGeneralFunctions.Function) where
  nodes : ∀ id node, (CallableIndexedNamedGeneration.source named).lookupExpression? id = some node →
    CellAwareInvocationAcceptedLambdaChecks.CheckedLambda (regime := lambdaRegime fixture.recipe.compiled)
      fixture.recipe.compiled.indexed named (CallableIndexedNamedGeneration.source named) called id
  lambdas : CellAwareInvocationAcceptedLambdaChecks.NodeChecksArms fixture.recipe.compiled.indexed named
  statements : List StatementId
  roots : (CallableIndexedNamedGeneration.source named).roots = statements.map NodeId.statement
  shape : Shape (CallableIndexedNamedGeneration.source named) named.specialized.function.inferredBodyType
    (fun _ => True) true statements
  assumptions : named.specialized.assumptions = []

/-- The checks of one cache row on the route with lambdas under C2′, given that the family admits every
instantiation the plan records and that no binding of the local inventory has a materialized instance. -/
def observeLambdaCallRowArms (fixture : CompiledFixture workspace options) (called : DeclarationInstantiation → Prop)
    [DecidablePred called] (covers : CoversPlan fixture.recipe.compiled.indexed.base.plan called)
    (empty : InstancesEmpty fixture.recipe.compiled.indexed.base.locals)
    (named : SourceCoreGeneralFunctions.Function) : IO (LambdaCallRowArms fixture called named) := do
  let source := CallableIndexedNamedGeneration.source named
  let some ⟨nodes⟩ := CellAwareInvocationAcceptedLambdaChecks.lambdaNodes?
      (regime := lambdaRegime fixture.recipe.compiled) fixture.recipe.compiled.indexed named source called
      (some ⟨covers⟩) (some ⟨empty⟩)
    | throw (IO.userError "matched closure row outside the nested and lambda sites")
  let some ⟨lambdas⟩ := CellAwareInvocationAcceptedLambdaChecks.nodeChecksArms? fixture.recipe.compiled.indexed named
    | throw (IO.userError "matched closure row outside the whole-row checks with C2′")
  let statements := source.roots.filterMap fun root =>
    match root with
    | .statement id => some id
    | .expression _ => none
  let ⟨roots⟩ ← observed (source.roots = statements.map NodeId.statement) "matched closure statement roots"
  let some ⟨shape⟩ := CellAwareInvocationAcceptedBodyShape.shapeWith? source
      named.specialized.function.inferredBodyType (fun _ => True) (fun _ => some ⟨trivial⟩)
      (source.nodes.length + 1) true statements
    | throw (IO.userError "matched closure statement shape")
  match assumptions : named.specialized.assumptions with
  | [] => return ⟨nodes, lambdas, statements, roots, shape, assumptions⟩
  | _ :: _ => throw (IO.userError "matched closure row assumptions")

inductive LambdaCallRowsArms (fixture : CompiledFixture workspace options)
    (called : DeclarationInstantiation → Prop) : List SourceCoreGeneralFunctions.Function → Type where
  | nil : LambdaCallRowsArms fixture called []
  | cons {named rest} (row : LambdaCallRowArms fixture called named) (tail : LambdaCallRowsArms fixture called rest) :
      LambdaCallRowsArms fixture called (named :: rest)

def observeLambdaCallRowsArms (fixture : CompiledFixture workspace options) (called : DeclarationInstantiation → Prop)
    [DecidablePred called] (covers : CoversPlan fixture.recipe.compiled.indexed.base.plan called)
    (empty : InstancesEmpty fixture.recipe.compiled.indexed.base.locals) :
    (functions : List SourceCoreGeneralFunctions.Function) → IO (LambdaCallRowsArms fixture called functions)
  | [] => pure .nil
  | named :: rest =>
    return .cons (← observeLambdaCallRowArms fixture called covers empty named)
      (← observeLambdaCallRowsArms fixture called covers empty rest)

theorem LambdaCallRowsArms.at_slot {fixture : CompiledFixture workspace options}
    {called : DeclarationInstantiation → Prop} {functions : List SourceCoreGeneralFunctions.Function}
    (calls : LambdaCallRowsArms fixture called functions) {index : Nat} {named : SourceCoreGeneralFunctions.Function}
    (selected : functions[index]? = some named) : Nonempty (LambdaCallRowArms fixture called named) := by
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

/-- The accepted body, its coverage and its lambda checks under C2′ at the header of an issued packet, from the
checks of the packet's cache row on the route with lambdas under C2′: its accepted expressions are nested sites or
lambda sites. -/
theorem lambda_call_inputs_arms {fixture : CompiledFixture workspace options}
    {called : DeclarationInstantiation → Prop}
    (calls : LambdaCallRowsArms fixture called fixture.recipe.compiled.indexed.base.functions)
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
      CellAwareInvocationAcceptedLambdaChecks.LambdaChecksArms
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
    CellAwareInvocationAcceptedLambdaChecks.NodeChecksArms.lambdaChecks call.lambdas⟩

/-- Every issued header of a complete inventory whose cache rows all pass the checks on the route with lambdas
under C2′ is a row of the family of lambda rows under C2′ at the regime of that route. -/
theorem family_lambda_row_arms {fixture : CompiledFixture workspace options} (whole : WholeInventory fixture)
    {called : DeclarationInstantiation → Prop}
    (calls : LambdaCallRowsArms fixture called fixture.recipe.compiled.indexed.base.functions)
    (support : SelectedCompilationNamedSupport.Support fixture.recipe.compiled)
    {entry : SourceCoreCallableIndexedPrograms.Entry fixture.recipe.compiled.indexed.layouts}
    (entryMember : entry ∈ fixture.recipe.compiled.indexed.entries)
    {header : CallableIndexedOwnedFunctionValues.Header fixture.recipe.compiled
      (Program.ofChecked fixture.recipe.compiled.sourceProgram)}
    (member : header ∈ headers whole.rows) :
    Nonempty (CellAwareInvocationAcceptedCallFamily.LambdaRowArms (regime := lambdaRegime fixture.recipe.compiled)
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
  obtain ⟨body, covered, _closed, _lambdas⟩ := lambda_call_inputs_arms calls packet
  obtain ⟨call⟩ := calls.at_slot input.prepared.selected
  obtain ⟨_sidecar, _issued, bodySelected⟩ := whole.invocation packet retained
  exact ⟨CellAwareInvocationAcceptedCallFamily.LambdaRowArms.mk (regime := lambdaRegime fixture.recipe.compiled)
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

end Tests.SourceCoreAcceptedMatchedClosures
end

section
/-! The program and the declarative typing of `matched`, constructed from checked source observations. The
lambda's body is typed at the lambda's context, the row's context with the lambda's parameter; the match arm's
body at the arm's context, the context after the `let` with the pattern binder. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
namespace Tests.SourceCoreAcceptedMatchedClosures
open Solcore Frontend SourceInference SourceSemantics
open Tests.SourceCoreAcceptedFixture (observed)
open Tests.SourceCoreOperatorCalls (functionType TypedNode Call)
open Tests.SourceCoreAcceptedClosures (Sum observeSum LocalBinder observeLocalBinder)
open Tests.SourceCoreNamedBranch (Read observeRead)

def workspace : Workspace.RawWorkspace := {
  entry := "main.solc", externalLibraries := [], mainSources := [{
    path := "main.solc", content := String.intercalate "\n" [
      "pragma solcore;",
      "function matched(value: word) returns (word) {",
      "  let add: function(word) returns (word) = lam(item: word) -> word { return item + value; };",
      "  match (value) { case copy { return add(copy); } }",
      "  return value;",
      "}" ]}] }

def options : SourceCoreCompiler.Options :=
  {checkingFuel := 1000, compilationFuel := 1000, specializationBudget := 128}

/-- `matched`'s body, found by following the statement graph: the declaration of `add` from a lambda of one
parameter that returns the parameter plus the captured input, a match of the input with one catch-all binder arm
that returns `add(copy)`, and the return of the input. -/
structure MatchedParts (source : TypedSource) where
  binder : TypedBinder
  callable : TypedBinder
  parameter : TypedBinder
  lambda : TypedNode source functionType
  bodyReturn : StatementNode
  left : Read source parameter .word
  right : Read source binder .word
  sum : Sum source left.node.id right.node.id
  declared : StatementNode
  matchNode : StatementNode
  matching : MatchResolution
  arm : TypedMatchCase
  copy : TypedBinder
  patternSpan : Syntax.SourceSpan
  scrutineeRead : Read source binder .word
  armReturn : StatementNode
  callee : Read source callable functionType
  argument : Read source copy .word
  call : Call source callee.node.id argument.node.id
  returned : StatementNode
  finalRead : Read source binder .word
  inputs : source.inputs = [binder]
  roots : source.roots = [.statement declared.id, .statement matchNode.id, .statement returned.id]
  declaredFound : source.lookupStatement? declared.id = some declared
  declaredForm : declared.form = .letDecl callable (some lambda.node.id)
  lambdaForm : lambda.node.form = .lambda [parameter] .word [bodyReturn.id]
  bodyReturnFound : source.lookupStatement? bodyReturn.id = some bodyReturn
  bodyReturnForm : bodyReturn.form = .returnStmt (some sum.node.id)
  matchFound : source.lookupStatement? matchNode.id = some matchNode
  matchForm : matchNode.form = .matchWith matching
  scrutinee : matching.scrutinee = scrutineeRead.node.id
  arms : matching.cases = [arm]
  noDefault : matching.defaultBody = none
  matchRequirements : matching.requirements = []
  armBody : arm.body = [armReturn.id]
  patternSource : arm.pattern.source = .binder patternSpan copy.name
  patternResolution : arm.pattern.resolution = .binder copy
  patternType : arm.pattern.type = .word
  patternRequirements : arm.pattern.requirements = []
  armReturnFound : source.lookupStatement? armReturn.id = some armReturn
  armReturnForm : armReturn.form = .returnStmt (some call.node.id)
  returnedFound : source.lookupStatement? returned.id = some returned
  returnedForm : returned.form = .returnStmt (some finalRead.node.id)

def observeMatchedParts (source : TypedSource) : IO (MatchedParts source) := do
  let [binder] := source.inputs | throw (IO.userError "matched input")
  let [.statement declaredId, .statement matchId, .statement returnedId] := source.roots
    | throw (IO.userError "matched roots")
  let some declared := source.lookupStatement? declaredId | throw (IO.userError "matched let")
  let some matchNode := source.lookupStatement? matchId | throw (IO.userError "matched match")
  let some returned := source.lookupStatement? returnedId | throw (IO.userError "matched return")
  let .letDecl callable (some lambdaId) := declared.form | throw (IO.userError "matched let form")
  let .matchWith matching := matchNode.form | throw (IO.userError "matched match form")
  let .returnStmt (some finalId) := returned.form | throw (IO.userError "matched return form")
  let some lambdaNode := source.lookupExpression? lambdaId | throw (IO.userError "matched lambda")
  let .lambda [parameter] _ [bodyReturnId] := lambdaNode.form | throw (IO.userError "matched lambda form")
  let some bodyReturn := source.lookupStatement? bodyReturnId | throw (IO.userError "matched lambda return")
  let .returnStmt (some sumId) := bodyReturn.form | throw (IO.userError "matched lambda return form")
  let some sumNode := source.lookupExpression? sumId | throw (IO.userError "matched sum")
  let .binary leftId _ rightId := sumNode.form | throw (IO.userError "matched sum form")
  let some leftNode := source.lookupExpression? leftId | throw (IO.userError "matched sum left")
  let some rightNode := source.lookupExpression? rightId | throw (IO.userError "matched sum right")
  let [arm] := matching.cases | throw (IO.userError "matched single arm")
  let .binder copy := arm.pattern.resolution | throw (IO.userError "matched binder pattern")
  let .binder patternSpan _ := arm.pattern.source | throw (IO.userError "matched original binder pattern")
  let [armReturnId] := arm.body | throw (IO.userError "matched arm body")
  let some armReturn := source.lookupStatement? armReturnId | throw (IO.userError "matched arm return")
  let .returnStmt (some callId) := armReturn.form | throw (IO.userError "matched arm return form")
  let some callNode := source.lookupExpression? callId | throw (IO.userError "matched call")
  let .call calleeId [argumentId] _ := callNode.form | throw (IO.userError "matched call form")
  let some calleeNode := source.lookupExpression? calleeId | throw (IO.userError "matched callee")
  let some argumentNode := source.lookupExpression? argumentId | throw (IO.userError "matched argument")
  let some scrutineeNode := source.lookupExpression? matching.scrutinee | throw (IO.userError "matched scrutinee")
  let some finalNode := source.lookupExpression? finalId | throw (IO.userError "matched final read")
  let lambda ← Tests.SourceCoreOperatorCalls.observeNode source lambdaNode functionType
  let left ← observeRead source parameter leftNode .word
  let right ← observeRead source binder rightNode .word
  let sum ← observeSum source left.node.id right.node.id sumNode
  let scrutineeRead ← observeRead source binder scrutineeNode .word
  let callee ← observeRead source callable calleeNode functionType
  let argument ← observeRead source copy argumentNode .word
  let call ← Tests.SourceCoreOperatorCalls.observeCall source callee.node.id argument.node.id callNode
  let finalRead ← observeRead source binder finalNode .word
  let ⟨inputs⟩ ← observed (source.inputs = [binder]) "matched inputs"
  let ⟨roots⟩ ← observed (source.roots = [.statement declared.id, .statement matchNode.id, .statement returned.id])
    "matched roots shape"
  let ⟨declaredFound⟩ ← observed (source.lookupStatement? declared.id = some declared) "matched declaredFound"
  let ⟨declaredForm⟩ ← observed (declared.form = .letDecl callable (some lambda.node.id)) "matched declaredForm"
  let ⟨lambdaForm⟩ ← observed (lambda.node.form = .lambda [parameter] .word [bodyReturn.id]) "matched lambdaForm"
  let ⟨bodyReturnFound⟩ ← observed (source.lookupStatement? bodyReturn.id = some bodyReturn)
    "matched bodyReturnFound"
  let ⟨bodyReturnForm⟩ ← observed (bodyReturn.form = .returnStmt (some sum.node.id)) "matched bodyReturnForm"
  let ⟨matchFound⟩ ← observed (source.lookupStatement? matchNode.id = some matchNode) "matched matchFound"
  let ⟨matchForm⟩ ← observed (matchNode.form = .matchWith matching) "matched matchForm"
  let ⟨scrutinee⟩ ← observed (matching.scrutinee = scrutineeRead.node.id) "matched scrutinee"
  let ⟨arms⟩ ← observed (matching.cases = [arm]) "matched arms"
  let ⟨noDefault⟩ ← observed (matching.defaultBody = none) "matched noDefault"
  let ⟨matchRequirements⟩ ← observed (matching.requirements = []) "matched matchRequirements"
  let ⟨armBody⟩ ← observed (arm.body = [armReturn.id]) "matched armBody"
  let ⟨patternSource⟩ ← observed (arm.pattern.source = .binder patternSpan copy.name) "matched patternSource"
  let ⟨patternResolution⟩ ← observed (arm.pattern.resolution = .binder copy) "matched patternResolution"
  let ⟨patternType⟩ ← observed (arm.pattern.type = .word) "matched patternType"
  let ⟨patternRequirements⟩ ← observed (arm.pattern.requirements = []) "matched patternRequirements"
  let ⟨armReturnFound⟩ ← observed (source.lookupStatement? armReturn.id = some armReturn) "matched armReturnFound"
  let ⟨armReturnForm⟩ ← observed (armReturn.form = .returnStmt (some call.node.id)) "matched armReturnForm"
  let ⟨returnedFound⟩ ← observed (source.lookupStatement? returned.id = some returned) "matched returnedFound"
  let ⟨returnedForm⟩ ← observed (returned.form = .returnStmt (some finalRead.node.id)) "matched returnedForm"
  return ⟨binder, callable, parameter, lambda, bodyReturn, left, right, sum, declared, matchNode, matching, arm, copy,
    patternSpan, scrutineeRead, armReturn, callee, argument, call, returned, finalRead, inputs, roots, declaredFound,
    declaredForm, lambdaForm, bodyReturnFound, bodyReturnForm, matchFound, matchForm, scrutinee, arms, noDefault,
    matchRequirements, armBody, patternSource, patternResolution, patternType, patternRequirements, armReturnFound,
    armReturnForm, returnedFound, returnedForm⟩

/-- `matched`'s body with its signature and binder facts. -/
structure MatchedShape (function : CheckedFunction) (signature : ProgramFunctionSignature) where
  parts : MatchedParts function.typedBody
  owner : function.typedBody.owner = signature.id
  parameters : signature.scheme.parameters = []
  inputTypes : signature.parameterTypes = [.word]
  returns : signature.returnTypes = [.word]
  binderRequirements : parts.binder.schemeRequirements = []
  callable : LocalBinder function.typedBody.owner parts.binder parts.callable functionType
  parameter : LocalBinder function.typedBody.owner parts.binder parts.parameter .word
  copy : LocalBinder function.typedBody.owner parts.binder parts.copy .word
  copyOrdinary : parts.copy.comptime = false
  copyCallable : parts.copy.id ≠ parts.callable.id
  declaredType : parts.declared.type = .unit
  bodyReturnType : parts.bodyReturn.type = .word
  matchType : parts.matchNode.type = .word
  armReturnType : parts.armReturn.type = .word
  returnedType : parts.returned.type = .word

theorem MatchedShape.statementTyping {function : CheckedFunction} {signature : ProgramFunctionSignature}
    (shape : MatchedShape function signature) (signatures : ProgramSignatures) :
    CheckedBodyStatementsHaveType signatures signature function := by
  intro statements roots
  have same : statements = [shape.parts.declared.id, shape.parts.matchNode.id, shape.parts.returned.id] :=
    statementRoots_injective (roots.symm.trans shape.parts.roots)
  subst statements
  rw [shape.returns]
  let facts : StatementFacts := {type := .word, hasValue := true, sawReturn := true, control := .returned}
  let ordinary : StatementFacts := {type := .unit, hasValue := false, sawReturn := false, control := .ordinary .unit}
  let matchFacts : StatementFacts :=
    {type := .word, hasValue := true, sawReturn := true, control := ControlSummary.returned.eraseValue}
  refine ⟨BodyFacts.cons ordinary (BodyFacts.cons matchFacts (BodyFacts.singleton facts)), rfl, ?_⟩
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
    have inputLookup : locals.LocalLookup shape.parts.binder.id shape.parts.binder.scheme :=
      .tail shape.callable.distinct head.local_self
    have inputRequirements :
        locals.LocalSchemeRequirementsLookup shape.parts.binder.id shape.parts.binder.schemeRequirements :=
      .tail shape.callable.distinct head.local_scheme_requirements_self
    have scrutineeTyped := shape.parts.scrutineeRead.typed scheme shape.binderRequirements localWord inputLookup
      inputRequirements
    let armContext := locals.withLocal shape.parts.copy.id shape.parts.copy.scheme shape.parts.copy.schemeRequirements
    have copyExtended : BinderExtends function.typedBody.owner locals shape.parts.copy armContext := by
      apply BinderExtends.intro
      · exact {
          owned := shape.copy.owned
          scheme := shape.copy.scheme.symm ▸ SchemeWellFormed.monoAdmissible localWord
          quantified_fresh := by rw [shape.copy.scheme]; simp [SchemeQuantifiersFresh, TypeSystem.Scheme.mono]
          monomorphic_requirements_empty := fun _ => shape.copy.requirements }
      · cases head
        simp [locals, LocalFresh, Context.withLocal, checkedBodyContext, declarationContext, Context.ofSignatures,
          Context.forDeclaration, Context.withAssumptions, Context.withSolvedRequirements,
          Context.withResidualTypeVariables, shape.copyCallable, shape.copy.distinct]
    have armWord : TypeAdmissible armContext .word := ⟨binders, .builtin .word⟩
    have armCallable : TypeAdmissible armContext functionType := ⟨binders, .function (.builtin .word) (.builtin .word)⟩
    have calleeTyped := shape.parts.callee.typed shape.callable.scheme shape.callable.requirements armCallable
      (.tail shape.copyCallable callableExtended.local_self)
      (.tail shape.copyCallable callableExtended.local_scheme_requirements_self)
    have argumentTyped := shape.parts.argument.typed shape.copy.scheme shape.copy.requirements armWord
      copyExtended.local_self copyExtended.local_scheme_requirements_self
    have callTyped := shape.parts.call.typed armWord calleeTyped argumentTyped
    have armReturnTyped : StatementHasType function.typedBody ⟨.word, 0⟩ armContext shape.parts.armReturn.id
        armContext facts :=
      .returnValue (lookupStatement?_sound shape.parts.armReturnFound) shape.parts.armReturnForm callTyped
        shape.armReturnType
    have patternSource : MatchPatternSourceRepresents locals shape.parts.arm.pattern.source
        shape.parts.arm.pattern.resolution 0 := by
      rw [shape.parts.patternSource, shape.parts.patternResolution]
      exact .binder rfl
    have patternBinder : PatternBinderValid locals .word shape.parts.copy := {
      scheme_eq := shape.copy.scheme
      runtime := shape.copyOrdinary
      wellFormed := by
        intro declaration current
        have same : declaration = function.typedBody.owner := by
          rw [callableExtended.context_fields.2.1, head.context_fields.2.1] at current
          have owner : signature.id = declaration := Option.some.inj current
          exact owner.symm.trans shape.owner.symm
        rw [same]
        cases copyExtended with
        | intro wellFormed _ => exact wellFormed }
    have patternTyped : TypedMatchPatternHasType locals shape.parts.arm.pattern .word [shape.parts.copy] 0 := {
      type_eq := shape.parts.patternType
      source_represents := patternSource
      resolution_type := by
        rw [shape.parts.patternResolution, shape.parts.patternRequirements]
        exact .binder patternBinder
      binders_distinct := ⟨by simp, by simp⟩ }
    have armTyped : MatchCaseHasType function.typedBody ⟨.word, 0⟩ locals .word shape.parts.arm
        (BodyFacts.singleton facts) :=
      .intro patternTyped (.cons copyExtended (.nil _))
        (shape.parts.armBody.symm ▸ StatementsHaveType.singleton armReturnTyped)
    have matchTyped : StatementHasType function.typedBody ⟨.word, 0⟩ locals shape.parts.matchNode.id locals
        matchFacts := by
      apply StatementHasType.matchWithoutDefault
        (caseFacts := [BodyFacts.singleton facts]) (summary := .returned)
        (lookupStatement?_sound shape.parts.matchFound) shape.parts.matchForm shape.parts.noDefault
      · rw [shape.parts.scrutinee]; exact scrutineeTyped
      · rw [shape.parts.arms]; exact .cons armTyped (.nil _ _ _)
      · rw [shape.parts.matchRequirements, shape.parts.arms]; simp [shape.parts.patternRequirements]
      · rw [shape.parts.arms]
        apply MatchExhaustive.catchall (matchCase := shape.parts.arm) (.head _)
        refine ⟨0, patternSource, ?_⟩
        rw [shape.parts.patternResolution]
        exact .binder
      · rfl
      · exact shape.matchType
    have returnedTyped : StatementHasType function.typedBody ⟨.word, 0⟩ locals shape.parts.returned.id locals facts :=
      .returnValue (lookupStatement?_sound shape.parts.returnedFound) shape.parts.returnedForm
        (shape.parts.finalRead.typed scheme shape.binderRequirements localWord inputLookup inputRequirements)
        shape.returnedType
    exact ⟨_, .cons declaredTyped (.cons matchTyped (.singleton returnedTyped))⟩

def observeMatched (function : CheckedFunction) (signature : ProgramFunctionSignature) :
    IO (MatchedShape function signature) := do
  let parts ← observeMatchedParts function.typedBody
  let ⟨owner⟩ ← observed (function.typedBody.owner = signature.id) "matched owner"
  let ⟨parameters⟩ ← observed (signature.scheme.parameters = []) "matched parameters"
  let ⟨inputTypes⟩ ← observed (signature.parameterTypes = [.word]) "matched inputTypes"
  let ⟨returns⟩ ← observed (signature.returnTypes = [.word]) "matched returns"
  let ⟨binderRequirements⟩ ← observed (parts.binder.schemeRequirements = []) "matched binderRequirements"
  let ⟨callable⟩ ← observeLocalBinder function.typedBody.owner parts.binder parts.callable functionType "matched add"
  let ⟨parameter⟩ ← observeLocalBinder function.typedBody.owner parts.binder parts.parameter .word "matched item"
  let ⟨copy⟩ ← observeLocalBinder function.typedBody.owner parts.binder parts.copy .word "matched copy"
  let ⟨copyOrdinary⟩ ← observed (parts.copy.comptime = false) "matched copyOrdinary"
  let ⟨copyCallable⟩ ← observed (parts.copy.id ≠ parts.callable.id) "matched copyCallable"
  let ⟨declaredType⟩ ← observed (parts.declared.type = .unit) "matched declaredType"
  let ⟨bodyReturnType⟩ ← observed (parts.bodyReturn.type = .word) "matched bodyReturnType"
  let ⟨matchType⟩ ← observed (parts.matchNode.type = .word) "matched matchType"
  let ⟨armReturnType⟩ ← observed (parts.armReturn.type = .word) "matched armReturnType"
  let ⟨returnedType⟩ ← observed (parts.returned.type = .word) "matched returnedType"
  return ⟨parts, owner, parameters, inputTypes, returns, binderRequirements, callable, parameter, copy, copyOrdinary,
    copyCallable, declaredType, bodyReturnType, matchType, armReturnType, returnedType⟩

/-- The declarative typing of the complete checked program. -/
def observeWellFormed {program : CheckedProgram}
    (checked : checkProgram workspace options.checkingFuel = .ok program) :
    IO (PLift (ProgramWellFormed (Program.ofChecked program))) := do
  match functions : program.functions, signatures : program.signatures.functions with
  | [matchedFunction], [matchedSignature] =>
    let matchedShape ← observeMatched matchedFunction matchedSignature
    let ⟨methods⟩ ← observed (program.methods = []) "matched closure methods"
    let deep : CheckedProgramBodiesHaveStatementTyping program options.checkingFuel := {
      functions := by
        intro actual member candidate candidateMember _
        simp only [functions, List.mem_singleton] at member
        simp only [signatures, List.mem_singleton] at candidateMember
        subst member candidateMember
        exact matchedShape.statementTyping program.signatures
      methods := by intro method member; simp only [methods, List.not_mem_nil] at member
      builtinMethods := builtinMethodStatementTyping_vacuous (.inl methods) }
    return ⟨programWellFormed_ofCheckProgram_statements checked deep⟩
  | _, _ => throw (IO.userError "matched closure declaration count")

end Tests.SourceCoreAcceptedMatchedClosures
end

section
/-! The decisions of the whole-row checks with C2 and with C2′, which prove nothing; they report. For `matched`,
`armed` (Closures' row with a lambda in a match arm) and Closures' `bumped` and `twice`, the report prints C2 and
C2′ and the four decisions `whole?`, `wholeArms?`, `nodeChecks?` and `nodeChecksArms?`, after Closures' per-row
report of the lambda nodes. The runtime check expects `matched` refused by C2 and passed by C2′, `armed` refused by
both, and `bumped` and `twice` passed by both. -/
set_option autoImplicit false
namespace Tests.SourceCoreAcceptedMatchedClosures.ArmsReport
open Solcore Frontend SourceInference SourceSemantics CoreLowering
open Tests.SourceCoreAcceptedFixture (compileFixture)
open CellAwareInvocationAcceptedLambdaChecks (MatchFree armsFree whole? wholeArms? nodeChecks? nodeChecksArms?)

/-- A row's decisions under C2 and under C2′. -/
structure ArmsDecisions where
  name : String
  lambdas : Nat
  matchFree : Bool
  armsFree : Bool
  whole : Bool
  wholeArms : Bool
  nodeChecks : Bool
  nodeChecksArms : Bool

def armsDecisions (compiled : SourceCoreUnifiedCompilation.Compiled) (named : SourceCoreGeneralFunctions.Function) :
    ArmsDecisions :=
  let source := CallableIndexedNamedGeneration.source named
  let report := Tests.SourceCoreAcceptedClosures.LambdaReport.rowReport compiled named
  { name := report.name
    lambdas := report.verdicts.length
    matchFree := decide (MatchFree source)
    armsFree := armsFree source
    whole := (whole? source).isSome
    wholeArms := (wholeArms? source).isSome
    nodeChecks := (nodeChecks? compiled.indexed named).isSome
    nodeChecksArms := (nodeChecksArms? compiled.indexed named).isSome }

def decision (passes : Bool) : String := if passes then "some" else "none"

def ArmsDecisions.line (row : ArmsDecisions) : String :=
  " | ".intercalate [row.name, toString row.lambdas, toString row.matchFree, toString row.armsFree,
    decision row.whole, decision row.wholeArms, decision row.nodeChecks, decision row.nodeChecksArms]

/-- The decisions at every row of a compiled program. -/
def rowsOf {workspace : Workspace.RawWorkspace} {options : SourceCoreCompiler.Options}
    (fixture : Tests.SourceCoreAcceptedFixture.CompiledFixture workspace options) : List ArmsDecisions :=
  fixture.recipe.compiled.indexed.base.functions.map (armsDecisions fixture.recipe.compiled)

/-- The decisions at `matched`, `armed`, `bumped` and `twice`. -/
def run : IO Unit := do
  let matched := rowsOf (← compileFixture workspace options)
  let armed := rowsOf (← compileFixture Tests.SourceCoreAcceptedClosures.LambdaReport.armedWorkspace options)
  let closures := (rowsOf (← compileFixture Tests.SourceCoreAcceptedClosures.workspace
    Tests.SourceCoreAcceptedClosures.options)).mergeSort fun first second => decide (first.name ≤ second.name)
  IO.println "ACCEPTED_MATCHED_CLOSURE_COUNTS: row | lambdas | C2 | C2′ | whole? | wholeArms? | nodeChecks? | \
    nodeChecksArms?"
  for row in matched ++ armed ++ closures do
    IO.println s!"ACCEPTED_MATCHED_CLOSURE_COUNTS: {row.line}"
  unless matched.length == 1 && matched.all (fun row => !row.matchFree && row.armsFree && !row.whole &&
      row.wholeArms && !row.nodeChecks && row.nodeChecksArms) do
    throw (IO.userError "matched closure row not refused by C2 and passed by C2′")
  unless armed.length == 1 && armed.all (fun row => !row.armsFree && !row.wholeArms && !row.nodeChecksArms) do
    throw (IO.userError "matched closure report: the match-arm lambda passed C2′")
  unless closures.length == 2 && closures.all (fun row => row.matchFree && row.armsFree && row.whole &&
      row.wholeArms && row.nodeChecks && row.nodeChecksArms) do
    throw (IO.userError "matched closure report: Closures' rows refused")

end Tests.SourceCoreAcceptedMatchedClosures.ArmsReport
end

section
/-! The accepted-body public theorems at the call root on the route with lambdas under C2′, for the family of the
planned instantiations. Runtime checks place every expression node of `matched` among the nested sites at the
regime of that route, given that the family admits every planned instantiation and that no binding of the local
inventory has a materialized instance, or among the lambda sites; the row passes the whole-row checks with C2′;
and its statement list has a supported shape. The complete inventory turns them into the rows of a family of
lambda rows under C2′, and `reached_of_lambda_family_arms` gives the body's meaning at its reached expressions, so
the call root's `_reached` twins apply at the first public call of the row in both directions at the root's own
staged scope: the reflection at every native completion, and the output and sufficiency theorems at every staged
trace, among them the trace the reflection reconstructs. No Source execution is lifted. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
namespace Tests.SourceCoreAcceptedMatchedClosures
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
structure AcceptedMatched (selected : SelectedInventory whole row) (word : Word)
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
theorem AcceptedMatched.round_trip {selected : SelectedInventory whole row} {word : Word}
    {started : Started fixture row.original.key [.word word]} (accepted : AcceptedMatched selected word started)
    {fuel : Nat} {value : Value} {finalStore : Store}
    (completed : accepted.start.checkpoint.NativeDone fuel value finalStore) :
    ∃ (again : Value) (againStore : Store) (required : Nat),
      ∀ fuel, required ≤ fuel → accepted.start.checkpoint.NativeDone fuel again againStore := by
  obtain ⟨size, environment, bound, finalContext, outcome, after, allocated, staged, _result⟩ :=
    accepted.reflects fuel value finalStore completed
  exact accepted.native size environment bound finalContext outcome after allocated staged

/-- Every premise is an original checked or static observation, a runtime check of the program's rows on the
route with lambdas under C2′, the plan's admission of the planned instantiations, the inventory's empty
instances, or an actual public start. The body's meaning at its reached expressions comes from the family of the
checked lambda rows under C2′ at the regime of that route, `lambdaRegime`, passed by name, through
`reached_of_lambda_family_arms`. -/
theorem accepted_matched (selected : SelectedInventory whole row) {called : DeclarationInstantiation → Prop}
    (calls : LambdaCallRowsArms fixture called fixture.recipe.compiled.indexed.base.functions)
    (covers : CoversPlan fixture.recipe.compiled.indexed.base.plan called)
    (empty : InstancesEmpty fixture.recipe.compiled.indexed.base.locals) (word : Word)
    (wellFormed : ProgramWellFormed (Program.ofChecked fixture.recipe.compiled.sourceProgram))
    (started : Started fixture row.original.key [.word word])
    (callableProfile : fixture.recipe.compiled.compatible.checked.catalog.callableContracts = true)
    {binder : TypedBinder} (inputs : row.original.function.typedBody.inputs = [binder])
    (scheme : binder.scheme = .mono .word) :
    Nonempty (AcceptedMatched selected word started) := by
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
  obtain ⟨body, covered, closed, lambdas⟩ := lambda_call_inputs_arms calls selected.packet
  obtain ⟨_sourceCompiled, artifact, checked⟩ := CellAwarePublicAcceptedNamedRoot.compilation_receipts
    fixture.checked fixture.accepted fixture.selected
  obtain ⟨_entry, entryMember, _shape, _first⟩ := start.selected.2
  let rows : ∀ header, header ∈ headers whole.rows → called header.instantiation →
      CellAwareInvocationAcceptedCallFamily.LambdaRowArms (regime := lambdaRegime fixture.recipe.compiled)
        (headers := headers whole.rows) called header :=
    fun _header member _ => Classical.choice (family_lambda_row_arms whole calls support entryMember member)
  have expressions := CellAwarePublicAcceptedCallRoot.reached_of_lambda_family_arms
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
instances, the rows' checks on the route with lambdas under C2′ for the family of the planned instantiations, the
program typing and the callable profile. -/
structure Observed where
  fixture : CompiledFixture workspace options
  cache : ObservedCache fixture fixture.recipe.compiled.indexed.base.functions
  empty : InstancesEmpty fixture.recipe.compiled.indexed.base.locals
  calls : LambdaCallRowsArms fixture
    (Tests.SourceCoreAcceptedIndirect.Planned fixture.recipe.compiled.indexed.base.plan)
    fixture.recipe.compiled.indexed.base.functions
  wellFormed : ProgramWellFormed (Program.ofChecked fixture.recipe.compiled.sourceProgram)
  callableProfile : fixture.recipe.compiled.compatible.checked.catalog.callableContracts = true

def observe : IO Observed := do
  let fixture ← compileFixture workspace options
  let cache ← observeCache fixture fixture.recipe.compiled.indexed.base.functions
  let ⟨empty⟩ ← observed (InstancesEmpty fixture.recipe.compiled.indexed.base.locals) "matched empty instances"
  let calls ← observeLambdaCallRowsArms fixture
    (Tests.SourceCoreAcceptedIndirect.Planned fixture.recipe.compiled.indexed.base.plan)
    (Tests.SourceCoreAcceptedIndirect.Planned.covers fixture.recipe.compiled.indexed.base.plan) empty
    fixture.recipe.compiled.indexed.base.functions
  let ⟨wellFormed⟩ ← observeWellFormed fixture.checked
  let ⟨callableProfile⟩ ← observed (fixture.recipe.compiled.compatible.checked.catalog.callableContracts = true)
    "matched actual callable profile"
  return ⟨fixture, cache, empty, calls, wellFormed, callableProfile⟩

namespace AcceptedMatchedRuntime
open Tests.SourceCoreAcceptedClosures.AcceptedClosureRuntime (words expect)

/-- At `matched`, the first public call at each word. Each call starts a fresh actual session; the plan is
kernel-checked against whatever the observed compile, check, row and start receipts are, and the resume runs the
real compiled code, whose word is twice the argument. -/
def runMatched (observed : Observed) : IO Unit := do
  let row ← observeRow observed.fixture "matched"
  let input ← observeWordInput row.original.function.typedBody
  for word in words do
    let started ← observeStarted observed.fixture row.original.key [.word word]
    have _plan : ∃ (whole : WholeInventory observed.fixture) (selected : SelectedInventory whole row),
        Nonempty (AcceptedMatched selected word started) := by
      obtain ⟨whole⟩ := observed.fixture.inventory observed.cache observed.wellFormed
      obtain ⟨selected⟩ := whole.select row
      exact ⟨whole, selected, accepted_matched selected observed.calls
        (Tests.SourceCoreAcceptedIndirect.Planned.covers _) observed.empty word observed.wellFormed started
        observed.callableProfile input.inputs input.scheme⟩
    let result ← started.call.checkpoint.resumeWithReceipt runOptions.executionFuel runOptions.outputValidationFuel
    expect result.val (word.add word) "matched"

/-- The decisions of the checks at `matched`, `armed`, `bumped` and `twice`, then `matched`, which returns twice
its argument through its closure, applied in its match arm. -/
def run : IO Unit := do
  ArmsReport.run
  let observed ← observe
  runMatched observed
  IO.println "ACCEPTED_MATCHED_CLOSURE_PASS: matched (2v) through a closure applied in a match arm at 0, 7 and \
    2^256-1, by reached_of_lambda_family_arms; matched fails C2 and passes C2′, armed fails both"

end AcceptedMatchedRuntime

end Tests.SourceCoreAcceptedMatchedClosures
end
