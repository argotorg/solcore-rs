import Solcore.Test.SourceSemantics.CoreLowering.Accepted.MatchedClosures

/-!
# Closure factories at the accepted-body public root

`make` returns a lambda of one `word` parameter that returns the parameter plus the factory's input. `made` binds
`add` to `make(value)` and returns `add(add(value))`; `within` binds a lambda whose body binds `add` to `make(item)`
and returns `add(item)`, and returns that lambda applied to its input. `made` returns 3v and `within` 2v, modulo
2^256. The closure `make` forms leaves `make`'s frame and is applied by indirect calls, from `made`'s body and from
the body of `within`'s closure.

Runtime checks place every expression node of the three rows among the nested sites of the family that admits
every instantiation the plan records, at the regime of the route with lambdas (`lambdaRegime`), given that admission
and an inventory without materialized instances, or among the lambda sites; each row with a lambda site passes the
whole-row checks; and each statement list has a supported shape. With the complete inventory the rows make a family
of lambda rows, and the call root's `_reached` twins apply at the first public call of `made` and of `within` in
both directions at the root's own staged scope, through `reached_of_lambda_family`: the reflection at every native
completion, and the output and sufficiency theorems at every staged trace, among them the one the reflection
reconstructs, so no Source execution is lifted. A report of the lambda checks shows the three rows passing every
check and decision, beside the earlier fixtures' rows.

Main declarations: `Tests.SourceCoreAcceptedFactories.MakeShape.statementTyping`,
`Tests.SourceCoreAcceptedFactories.MadeShape.statementTyping`,
`Tests.SourceCoreAcceptedFactories.WithinShape.statementTyping`,
`Tests.SourceCoreAcceptedFactories.accepted_factory`,
`Tests.SourceCoreAcceptedFactories.AcceptedFactory.round_trip`, the report
`Tests.SourceCoreAcceptedFactories.FactoryReport.run` and the runtime check
`Tests.SourceCoreAcceptedFactories.AcceptedFactoryRuntime.run`.
-/

section
/-! The program and the declarative typing of its three functions, constructed from checked source
observations. `make`'s lambda is typed at the lambda's context, the factory's context with the lambda's parameter;
`within`'s lambda body declares `add` from a direct call of `make` at that context. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
namespace Tests.SourceCoreAcceptedFactories
open Solcore Frontend SourceInference SourceSemantics
open Tests.SourceCoreAcceptedFixture (observed)
open Tests.SourceCoreOperatorCalls (functionType TypedNode Call)
open Tests.SourceCoreAcceptedClosures (Sum observeSum LocalBinder observeLocalBinder)
open Tests.SourceCoreNamedBranch (Read observeRead)
open Tests.SourceCoreDirectCalls (DirectCall observeDirect)

def workspace : Workspace.RawWorkspace := {
  entry := "main.solc", externalLibraries := [], mainSources := [{
    path := "main.solc", content := String.intercalate "\n" [
      "pragma solcore;",
      "function make(base: word) returns (function(word) returns (word)) { return lam(item: word) -> word { \
        return item + base; }; }",
      "function made(value: word) returns (word) { let add: function(word) returns (word) = make(value); \
        return add(add(value)); }",
      "function within(value: word) returns (word) {",
      "  let outer: function(word) returns (word) = lam(item: word) -> word { let add: function(word) returns (word) \
        = make(item); return add(item); };",
      "  return outer(value);",
      "}" ]}] }

def options : SourceCoreCompiler.Options :=
  {checkingFuel := 1000, compilationFuel := 1000, specializationBudget := 128}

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

/-- `make`'s body, found by following the statement graph: the return of a lambda of one parameter that returns the
parameter plus the factory's input. -/
structure MakeParts (source : TypedSource) where
  binder : TypedBinder
  parameter : TypedBinder
  lambda : TypedNode source functionType
  bodyReturn : StatementNode
  left : Read source parameter .word
  right : Read source binder .word
  sum : Sum source left.node.id right.node.id
  returned : StatementNode
  inputs : source.inputs = [binder]
  roots : source.roots = [.statement returned.id]
  lambdaForm : lambda.node.form = .lambda [parameter] .word [bodyReturn.id]
  bodyReturnFound : source.lookupStatement? bodyReturn.id = some bodyReturn
  bodyReturnForm : bodyReturn.form = .returnStmt (some sum.node.id)
  returnedFound : source.lookupStatement? returned.id = some returned
  returnedForm : returned.form = .returnStmt (some lambda.node.id)

def observeMakeParts (source : TypedSource) : IO (MakeParts source) := do
  let [binder] := source.inputs | throw (IO.userError "make input")
  let [.statement returnedId] := source.roots | throw (IO.userError "make roots")
  let some returned := source.lookupStatement? returnedId | throw (IO.userError "make return")
  let .returnStmt (some lambdaId) := returned.form | throw (IO.userError "make return form")
  let some lambdaNode := source.lookupExpression? lambdaId | throw (IO.userError "make lambda")
  let .lambda [parameter] _ [bodyReturnId] := lambdaNode.form | throw (IO.userError "make lambda form")
  let some bodyReturn := source.lookupStatement? bodyReturnId | throw (IO.userError "make lambda return")
  let .returnStmt (some sumId) := bodyReturn.form | throw (IO.userError "make lambda return form")
  let some sumNode := source.lookupExpression? sumId | throw (IO.userError "make sum")
  let .binary leftId _ rightId := sumNode.form | throw (IO.userError "make sum form")
  let some leftNode := source.lookupExpression? leftId | throw (IO.userError "make sum left")
  let some rightNode := source.lookupExpression? rightId | throw (IO.userError "make sum right")
  let lambda ← Tests.SourceCoreOperatorCalls.observeNode source lambdaNode functionType
  let left ← observeRead source parameter leftNode .word
  let right ← observeRead source binder rightNode .word
  let sum ← observeSum source left.node.id right.node.id sumNode
  let ⟨inputs⟩ ← observed (source.inputs = [binder]) "make inputs"
  let ⟨roots⟩ ← observed (source.roots = [.statement returned.id]) "make roots shape"
  let ⟨lambdaForm⟩ ← observed (lambda.node.form = .lambda [parameter] .word [bodyReturn.id]) "make lambdaForm"
  let ⟨bodyReturnFound⟩ ← observed (source.lookupStatement? bodyReturn.id = some bodyReturn) "make bodyReturnFound"
  let ⟨bodyReturnForm⟩ ← observed (bodyReturn.form = .returnStmt (some sum.node.id)) "make bodyReturnForm"
  let ⟨returnedFound⟩ ← observed (source.lookupStatement? returned.id = some returned) "make returnedFound"
  let ⟨returnedForm⟩ ← observed (returned.form = .returnStmt (some lambda.node.id)) "make returnedForm"
  return ⟨binder, parameter, lambda, bodyReturn, left, right, sum, returned, inputs, roots, lambdaForm,
    bodyReturnFound, bodyReturnForm, returnedFound, returnedForm⟩

/-- `make`'s body with its signature and binder facts. -/
structure MakeShape (function : CheckedFunction) (signature : ProgramFunctionSignature) where
  parts : MakeParts function.typedBody
  parameters : signature.scheme.parameters = []
  inputTypes : signature.parameterTypes = [.word]
  returns : signature.returnTypes = [functionType]
  binderRequirements : parts.binder.schemeRequirements = []
  parameter : LocalBinder function.typedBody.owner parts.binder parts.parameter .word
  bodyReturnType : parts.bodyReturn.type = .word
  returnedType : parts.returned.type = functionType

theorem MakeShape.statementTyping {function : CheckedFunction} {signature : ProgramFunctionSignature}
    (shape : MakeShape function signature) (signatures : ProgramSignatures) :
    CheckedBodyStatementsHaveType signatures signature function := by
  intro statements roots
  have same : statements = [shape.parts.returned.id] := statementRoots_injective (roots.symm.trans shape.parts.roots)
  subst statements
  rw [shape.returns]
  let facts : StatementFacts := {type := .word, hasValue := true, sawReturn := true, control := .returned}
  let returned : StatementFacts := {type := functionType, hasValue := true, sawReturn := true, control := .returned}
  refine ⟨BodyFacts.singleton returned, rfl, ?_⟩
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
    exact ⟨_, .singleton (.returnValue (lookupStatement?_sound shape.parts.returnedFound) shape.parts.returnedForm
      lambdaTyped shape.returnedType)⟩

def observeMake (function : CheckedFunction) (signature : ProgramFunctionSignature) :
    IO (MakeShape function signature) := do
  let parts ← observeMakeParts function.typedBody
  let ⟨parameters⟩ ← observed (signature.scheme.parameters = []) "make parameters"
  let ⟨inputTypes⟩ ← observed (signature.parameterTypes = [.word]) "make inputTypes"
  let ⟨returns⟩ ← observed (signature.returnTypes = [functionType]) "make returns"
  let ⟨binderRequirements⟩ ← observed (parts.binder.schemeRequirements = []) "make binderRequirements"
  let ⟨parameter⟩ ← observeLocalBinder function.typedBody.owner parts.binder parts.parameter .word "make item"
  let ⟨bodyReturnType⟩ ← observed (parts.bodyReturn.type = .word) "make bodyReturnType"
  let ⟨returnedType⟩ ← observed (parts.returned.type = functionType) "make returnedType"
  return ⟨parts, parameters, inputTypes, returns, binderRequirements, parameter, bodyReturnType, returnedType⟩

/-- `made`'s body: the declaration of `add` from a direct call of `make` at the input, and the return of
`add(add(value))`. -/
structure MadeParts (source : TypedSource) (maker : ProgramFunctionSignature) where
  binder : TypedBinder
  callable : TypedBinder
  argument : Read source binder .word
  made : DirectCall source maker argument.node.id functionType
  innerArgument : Read source binder .word
  innerCallee : Read source callable functionType
  inner : Call source innerCallee.node.id innerArgument.node.id
  outerCallee : Read source callable functionType
  outer : Call source outerCallee.node.id inner.node.id
  declared : StatementNode
  returned : StatementNode
  inputs : source.inputs = [binder]
  roots : source.roots = [.statement declared.id, .statement returned.id]
  declaredFound : source.lookupStatement? declared.id = some declared
  declaredForm : declared.form = .letDecl callable (some made.value.node.id)
  returnedFound : source.lookupStatement? returned.id = some returned
  returnedForm : returned.form = .returnStmt (some outer.node.id)

def observeMadeParts (source : TypedSource) (maker : ProgramFunctionSignature) : IO (MadeParts source maker) := do
  let [binder] := source.inputs | throw (IO.userError "made input")
  let [.statement declaredId, .statement returnedId] := source.roots | throw (IO.userError "made roots")
  let some declared := source.lookupStatement? declaredId | throw (IO.userError "made let")
  let some returned := source.lookupStatement? returnedId | throw (IO.userError "made return")
  let .letDecl callable (some madeId) := declared.form | throw (IO.userError "made let form")
  let .returnStmt (some outerId) := returned.form | throw (IO.userError "made return form")
  let some madeNode := source.lookupExpression? madeId | throw (IO.userError "made factory call")
  let .call makerId [argumentId] _ := madeNode.form | throw (IO.userError "made factory call form")
  let some makerNode := source.lookupExpression? makerId | throw (IO.userError "made factory callee")
  let some argumentNode := source.lookupExpression? argumentId | throw (IO.userError "made factory argument")
  let some outerNode := source.lookupExpression? outerId | throw (IO.userError "made outer call")
  let .call outerCalleeId [innerId] _ := outerNode.form | throw (IO.userError "made outer call form")
  let some innerNode := source.lookupExpression? innerId | throw (IO.userError "made inner call")
  let .call innerCalleeId [innerArgumentId] _ := innerNode.form | throw (IO.userError "made inner call form")
  let some outerCalleeNode := source.lookupExpression? outerCalleeId | throw (IO.userError "made outer callee")
  let some innerCalleeNode := source.lookupExpression? innerCalleeId | throw (IO.userError "made inner callee")
  let some innerArgumentNode := source.lookupExpression? innerArgumentId | throw (IO.userError "made inner argument")
  let argument ← observeRead source binder argumentNode .word
  let made ← observeDirect source maker argument.node.id makerNode madeNode functionType
  let innerArgument ← observeRead source binder innerArgumentNode .word
  let innerCallee ← observeRead source callable innerCalleeNode functionType
  let inner ← Tests.SourceCoreOperatorCalls.observeCall source innerCallee.node.id innerArgument.node.id innerNode
  let outerCallee ← observeRead source callable outerCalleeNode functionType
  let outer ← Tests.SourceCoreOperatorCalls.observeCall source outerCallee.node.id inner.node.id outerNode
  let ⟨inputs⟩ ← observed (source.inputs = [binder]) "made inputs"
  let ⟨roots⟩ ← observed (source.roots = [.statement declared.id, .statement returned.id]) "made roots shape"
  let ⟨declaredFound⟩ ← observed (source.lookupStatement? declared.id = some declared) "made declaredFound"
  let ⟨declaredForm⟩ ← observed (declared.form = .letDecl callable (some made.value.node.id)) "made declaredForm"
  let ⟨returnedFound⟩ ← observed (source.lookupStatement? returned.id = some returned) "made returnedFound"
  let ⟨returnedForm⟩ ← observed (returned.form = .returnStmt (some outer.node.id)) "made returnedForm"
  return ⟨binder, callable, argument, made, innerArgument, innerCallee, inner, outerCallee, outer, declared,
    returned, inputs, roots, declaredFound, declaredForm, returnedFound, returnedForm⟩

/-- `made`'s body with its signature and binder facts. -/
structure MadeShape (function : CheckedFunction) (signature maker : ProgramFunctionSignature) where
  parts : MadeParts function.typedBody maker
  parameters : signature.scheme.parameters = []
  inputTypes : signature.parameterTypes = [.word]
  returns : signature.returnTypes = [.word]
  binderRequirements : parts.binder.schemeRequirements = []
  callable : LocalBinder function.typedBody.owner parts.binder parts.callable functionType
  declaredType : parts.declared.type = .unit
  returnedType : parts.returned.type = .word

theorem MadeShape.statementTyping {function : CheckedFunction} {signature maker : ProgramFunctionSignature}
    (shape : MadeShape function signature maker) (signatures : ProgramSignatures)
    (makerMember : maker ∈ signatures.functions) :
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
    have fields : lexical.signatures = signatures := by
      rw [head.context_fields.1]
      rfl
    have word : TypeAdmissible lexical .word := ⟨binders, .builtin .word⟩
    have callableType : TypeAdmissible lexical functionType := ⟨binders, .function (.builtin .word) (.builtin .word)⟩
    have argumentTyped := shape.parts.argument.typed scheme shape.binderRequirements word head.local_self
      head.local_scheme_requirements_self
    have madeTyped := shape.parts.made.typed (fields ▸ makerMember) callableType argumentTyped
    have callableExtended := shape.callable.extends head callableType
    let locals := lexical.withLocal shape.parts.callable.id shape.parts.callable.scheme
      shape.parts.callable.schemeRequirements
    have declaredTyped : StatementHasType function.typedBody ⟨.word, 0⟩ lexical shape.parts.declared.id locals
        ordinary := by
      apply StatementHasType.letInitialized (lookupStatement?_sound shape.parts.declaredFound)
        shape.parts.declaredForm
      · simpa only [shape.callable.scheme, TypeSystem.Scheme.mono] using madeTyped
      · rw [shape.callable.scheme]; rfl
      · rw [shape.callable.scheme]; rfl
      · exact callableExtended
      · exact shape.declaredType
    have localWord : TypeAdmissible locals .word := ⟨binders, .builtin .word⟩
    have localCallable : TypeAdmissible locals functionType := ⟨binders, .function (.builtin .word) (.builtin .word)⟩
    have innerArgumentTyped := shape.parts.innerArgument.typed scheme shape.binderRequirements localWord
      (.tail shape.callable.distinct head.local_self)
      (.tail shape.callable.distinct head.local_scheme_requirements_self)
    have innerCalleeTyped := shape.parts.innerCallee.typed shape.callable.scheme shape.callable.requirements
      localCallable callableExtended.local_self callableExtended.local_scheme_requirements_self
    have outerCalleeTyped := shape.parts.outerCallee.typed shape.callable.scheme shape.callable.requirements
      localCallable callableExtended.local_self callableExtended.local_scheme_requirements_self
    have innerTyped := shape.parts.inner.typed localWord innerCalleeTyped innerArgumentTyped
    have outerTyped := shape.parts.outer.typed localWord outerCalleeTyped innerTyped
    exact ⟨_, .cons declaredTyped (.singleton (.returnValue (lookupStatement?_sound shape.parts.returnedFound)
      shape.parts.returnedForm outerTyped shape.returnedType))⟩

def observeMade (function : CheckedFunction) (signature maker : ProgramFunctionSignature) :
    IO (MadeShape function signature maker) := do
  let parts ← observeMadeParts function.typedBody maker
  let ⟨parameters⟩ ← observed (signature.scheme.parameters = []) "made parameters"
  let ⟨inputTypes⟩ ← observed (signature.parameterTypes = [.word]) "made inputTypes"
  let ⟨returns⟩ ← observed (signature.returnTypes = [.word]) "made returns"
  let ⟨binderRequirements⟩ ← observed (parts.binder.schemeRequirements = []) "made binderRequirements"
  let ⟨callable⟩ ← observeLocalBinder function.typedBody.owner parts.binder parts.callable functionType "made add"
  let ⟨declaredType⟩ ← observed (parts.declared.type = .unit) "made declaredType"
  let ⟨returnedType⟩ ← observed (parts.returned.type = .word) "made returnedType"
  return ⟨parts, parameters, inputTypes, returns, binderRequirements, callable, declaredType, returnedType⟩

/-- `within`'s body: the declaration of `outer` from a lambda of one parameter whose body declares `add` from a
direct call of `make` at the parameter and returns `add(item)`, and the return of `outer(value)`. -/
structure WithinParts (source : TypedSource) (maker : ProgramFunctionSignature) where
  binder : TypedBinder
  callable : TypedBinder
  parameter : TypedBinder
  inner : TypedBinder
  lambda : TypedNode source functionType
  argument : Read source parameter .word
  made : DirectCall source maker argument.node.id functionType
  bodyDeclared : StatementNode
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
  bodyDeclaredForm : bodyDeclared.form = .letDecl inner (some made.value.node.id)
  bodyReturnFound : source.lookupStatement? bodyReturn.id = some bodyReturn
  bodyReturnForm : bodyReturn.form = .returnStmt (some bodyCall.node.id)
  returnedFound : source.lookupStatement? returned.id = some returned
  returnedForm : returned.form = .returnStmt (some call.node.id)

def observeWithinParts (source : TypedSource) (maker : ProgramFunctionSignature) :
    IO (WithinParts source maker) := do
  let [binder] := source.inputs | throw (IO.userError "within input")
  let [.statement declaredId, .statement returnedId] := source.roots | throw (IO.userError "within roots")
  let some declared := source.lookupStatement? declaredId | throw (IO.userError "within let")
  let some returned := source.lookupStatement? returnedId | throw (IO.userError "within return")
  let .letDecl callable (some lambdaId) := declared.form | throw (IO.userError "within let form")
  let .returnStmt (some callId) := returned.form | throw (IO.userError "within return form")
  let some lambdaNode := source.lookupExpression? lambdaId | throw (IO.userError "within lambda")
  let .lambda [parameter] _ [bodyDeclaredId, bodyReturnId] := lambdaNode.form
    | throw (IO.userError "within lambda form")
  let some bodyDeclared := source.lookupStatement? bodyDeclaredId | throw (IO.userError "within lambda let")
  let some bodyReturn := source.lookupStatement? bodyReturnId | throw (IO.userError "within lambda return")
  let .letDecl inner (some madeId) := bodyDeclared.form | throw (IO.userError "within lambda let form")
  let .returnStmt (some bodyCallId) := bodyReturn.form | throw (IO.userError "within lambda return form")
  let some madeNode := source.lookupExpression? madeId | throw (IO.userError "within factory call")
  let .call makerId [argumentId] _ := madeNode.form | throw (IO.userError "within factory call form")
  let some makerNode := source.lookupExpression? makerId | throw (IO.userError "within factory callee")
  let some argumentNode := source.lookupExpression? argumentId | throw (IO.userError "within factory argument")
  let some bodyCallNode := source.lookupExpression? bodyCallId | throw (IO.userError "within body call")
  let .call bodyCalleeId [bodyArgumentId] _ := bodyCallNode.form | throw (IO.userError "within body call form")
  let some bodyCalleeNode := source.lookupExpression? bodyCalleeId | throw (IO.userError "within body callee")
  let some bodyArgumentNode := source.lookupExpression? bodyArgumentId | throw (IO.userError "within body argument")
  let some callNode := source.lookupExpression? callId | throw (IO.userError "within call")
  let .call calleeId [outerArgumentId] _ := callNode.form | throw (IO.userError "within call form")
  let some calleeNode := source.lookupExpression? calleeId | throw (IO.userError "within callee")
  let some outerArgumentNode := source.lookupExpression? outerArgumentId | throw (IO.userError "within argument")
  let lambda ← Tests.SourceCoreOperatorCalls.observeNode source lambdaNode functionType
  let argument ← observeRead source parameter argumentNode .word
  let made ← observeDirect source maker argument.node.id makerNode madeNode functionType
  let bodyCallee ← observeRead source inner bodyCalleeNode functionType
  let bodyArgument ← observeRead source parameter bodyArgumentNode .word
  let bodyCall ← Tests.SourceCoreOperatorCalls.observeCall source bodyCallee.node.id bodyArgument.node.id
    bodyCallNode
  let callee ← observeRead source callable calleeNode functionType
  let outerArgument ← observeRead source binder outerArgumentNode .word
  let call ← Tests.SourceCoreOperatorCalls.observeCall source callee.node.id outerArgument.node.id callNode
  let ⟨inputs⟩ ← observed (source.inputs = [binder]) "within inputs"
  let ⟨roots⟩ ← observed (source.roots = [.statement declared.id, .statement returned.id]) "within roots shape"
  let ⟨declaredFound⟩ ← observed (source.lookupStatement? declared.id = some declared) "within declaredFound"
  let ⟨declaredForm⟩ ← observed (declared.form = .letDecl callable (some lambda.node.id)) "within declaredForm"
  let ⟨lambdaForm⟩ ← observed (lambda.node.form = .lambda [parameter] .word [bodyDeclared.id, bodyReturn.id])
    "within lambdaForm"
  let ⟨bodyDeclaredFound⟩ ← observed (source.lookupStatement? bodyDeclared.id = some bodyDeclared)
    "within bodyDeclaredFound"
  let ⟨bodyDeclaredForm⟩ ← observed (bodyDeclared.form = .letDecl inner (some made.value.node.id))
    "within bodyDeclaredForm"
  let ⟨bodyReturnFound⟩ ← observed (source.lookupStatement? bodyReturn.id = some bodyReturn) "within bodyReturnFound"
  let ⟨bodyReturnForm⟩ ← observed (bodyReturn.form = .returnStmt (some bodyCall.node.id)) "within bodyReturnForm"
  let ⟨returnedFound⟩ ← observed (source.lookupStatement? returned.id = some returned) "within returnedFound"
  let ⟨returnedForm⟩ ← observed (returned.form = .returnStmt (some call.node.id)) "within returnedForm"
  return ⟨binder, callable, parameter, inner, lambda, argument, made, bodyDeclared, bodyCallee, bodyArgument,
    bodyCall, bodyReturn, callee, outerArgument, call, declared, returned, inputs, roots, declaredFound, declaredForm,
    lambdaForm, bodyDeclaredFound, bodyDeclaredForm, bodyReturnFound, bodyReturnForm, returnedFound, returnedForm⟩

/-- `within`'s body with its signature and binder facts. -/
structure WithinShape (function : CheckedFunction) (signature maker : ProgramFunctionSignature) where
  parts : WithinParts function.typedBody maker
  parameters : signature.scheme.parameters = []
  inputTypes : signature.parameterTypes = [.word]
  returns : signature.returnTypes = [.word]
  binderRequirements : parts.binder.schemeRequirements = []
  callable : LocalBinder function.typedBody.owner parts.binder parts.callable functionType
  parameter : LocalBinder function.typedBody.owner parts.binder parts.parameter .word
  inner : LocalBinder function.typedBody.owner parts.binder parts.inner functionType
  innerParameter : parts.inner.id ≠ parts.parameter.id
  declaredType : parts.declared.type = .unit
  bodyDeclaredType : parts.bodyDeclared.type = .unit
  bodyReturnType : parts.bodyReturn.type = .word
  returnedType : parts.returned.type = .word

theorem WithinShape.statementTyping {function : CheckedFunction} {signature maker : ProgramFunctionSignature}
    (shape : WithinShape function signature maker) (signatures : ProgramSignatures)
    (makerMember : maker ∈ signatures.functions) :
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
    have fields : lambdaContext.signatures = signatures := by
      rw [parameterExtended.context_fields.1, head.context_fields.1]
      rfl
    have argumentTyped := shape.parts.argument.typed shape.parameter.scheme shape.parameter.requirements lambdaWord
      parameterExtended.local_self parameterExtended.local_scheme_requirements_self
    have madeTyped := shape.parts.made.typed (fields ▸ makerMember) lambdaCallable argumentTyped
    let bodyLocals := lambdaContext.withLocal shape.parts.inner.id shape.parts.inner.scheme
      shape.parts.inner.schemeRequirements
    have innerExtended : BinderExtends function.typedBody.owner lambdaContext shape.parts.inner bodyLocals := by
      apply BinderExtends.intro
      · exact {
          owned := shape.inner.owned
          scheme := shape.inner.scheme.symm ▸ SchemeWellFormed.monoAdmissible lambdaCallable
          quantified_fresh := by rw [shape.inner.scheme]; simp [SchemeQuantifiersFresh, TypeSystem.Scheme.mono]
          monomorphic_requirements_empty := fun _ => shape.inner.requirements }
      · cases head
        simp [lambdaContext, LocalFresh, Context.withLocal, checkedBodyContext, declarationContext,
          Context.ofSignatures, Context.forDeclaration, Context.withAssumptions, Context.withSolvedRequirements,
          Context.withResidualTypeVariables, shape.innerParameter, shape.inner.distinct]
    let ordinaryBody : StatementFacts :=
      {type := .unit, hasValue := false, sawReturn := false, control := .ordinary .unit}
    have bodyDeclaredTyped : StatementHasType function.typedBody ⟨.word, 0⟩ lambdaContext shape.parts.bodyDeclared.id
        bodyLocals ordinaryBody := by
      apply StatementHasType.letInitialized (lookupStatement?_sound shape.parts.bodyDeclaredFound)
        shape.parts.bodyDeclaredForm
      · simpa only [shape.inner.scheme, TypeSystem.Scheme.mono] using madeTyped
      · rw [shape.inner.scheme]; rfl
      · rw [shape.inner.scheme]; rfl
      · exact innerExtended
      · exact shape.bodyDeclaredType
    have bodyWord : TypeAdmissible bodyLocals .word := ⟨binders, .builtin .word⟩
    have bodyCallable : TypeAdmissible bodyLocals functionType := ⟨binders, .function (.builtin .word) (.builtin .word)⟩
    have bodyCalleeTyped := shape.parts.bodyCallee.typed shape.inner.scheme shape.inner.requirements bodyCallable
      innerExtended.local_self innerExtended.local_scheme_requirements_self
    have bodyArgumentTyped := shape.parts.bodyArgument.typed shape.parameter.scheme shape.parameter.requirements
      bodyWord (.tail shape.innerParameter parameterExtended.local_self)
      (.tail shape.innerParameter parameterExtended.local_scheme_requirements_self)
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

def observeWithin (function : CheckedFunction) (signature maker : ProgramFunctionSignature) :
    IO (WithinShape function signature maker) := do
  let parts ← observeWithinParts function.typedBody maker
  let ⟨parameters⟩ ← observed (signature.scheme.parameters = []) "within parameters"
  let ⟨inputTypes⟩ ← observed (signature.parameterTypes = [.word]) "within inputTypes"
  let ⟨returns⟩ ← observed (signature.returnTypes = [.word]) "within returns"
  let ⟨binderRequirements⟩ ← observed (parts.binder.schemeRequirements = []) "within binderRequirements"
  let ⟨callable⟩ ← observeLocalBinder function.typedBody.owner parts.binder parts.callable functionType
    "within outer"
  let ⟨parameter⟩ ← observeLocalBinder function.typedBody.owner parts.binder parts.parameter .word "within item"
  let ⟨inner⟩ ← observeLocalBinder function.typedBody.owner parts.binder parts.inner functionType "within add"
  let ⟨innerParameter⟩ ← observed (parts.inner.id ≠ parts.parameter.id) "within innerParameter"
  let ⟨declaredType⟩ ← observed (parts.declared.type = .unit) "within declaredType"
  let ⟨bodyDeclaredType⟩ ← observed (parts.bodyDeclared.type = .unit) "within bodyDeclaredType"
  let ⟨bodyReturnType⟩ ← observed (parts.bodyReturn.type = .word) "within bodyReturnType"
  let ⟨returnedType⟩ ← observed (parts.returned.type = .word) "within returnedType"
  return ⟨parts, parameters, inputTypes, returns, binderRequirements, callable, parameter, inner, innerParameter,
    declaredType, bodyDeclaredType, bodyReturnType, returnedType⟩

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
  | [makeFunction, madeFunction, withinFunction], [makeSignature, madeSignature, withinSignature] =>
    let makeShape ← observeMake makeFunction makeSignature
    let madeShape ← observeMade madeFunction madeSignature makeSignature
    let withinShape ← observeWithin withinFunction withinSignature makeSignature
    let ⟨methods⟩ ← observed (program.methods = []) "factories methods"
    let ⟨makeDeclaration⟩ ← observed (makeFunction.declaration = makeSignature.id) "factories makeDeclaration"
    let ⟨madeDeclaration⟩ ← observed (madeFunction.declaration = madeSignature.id) "factories madeDeclaration"
    let ⟨withinDeclaration⟩ ← observed (withinFunction.declaration = withinSignature.id)
      "factories withinDeclaration"
    let ⟨distinct⟩ ← observed ((program.signatures.functions.map (·.id)).Nodup) "factories distinct signatures"
    have makerMember : makeSignature ∈ program.signatures.functions := by simp [signatures]
    let deep : CheckedProgramBodiesHaveStatementTyping program options.checkingFuel := {
      functions := by
        intro actual member candidate candidateMember accepted
        have declared := checkFunctionBody_success_declaration accepted
        have selects : ∀ {signature}, signature ∈ program.signatures.functions →
            actual.declaration = signature.id → candidate = signature := fun signatureMember same =>
          signature_of_id distinct candidateMember signatureMember (declared.symm.trans same)
        simp only [functions, List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl | rfl
        · obtain rfl := selects (by simp [signatures]) makeDeclaration
          exact makeShape.statementTyping program.signatures
        · obtain rfl := selects (by simp [signatures]) madeDeclaration
          exact madeShape.statementTyping program.signatures makerMember
        · obtain rfl := selects (by simp [signatures]) withinDeclaration
          exact withinShape.statementTyping program.signatures makerMember
      methods := by intro method member; simp only [methods, List.not_mem_nil] at member
      builtinMethods := builtinMethodStatementTyping_vacuous (.inl methods) }
    return ⟨programWellFormed_ofCheckProgram_statements checked deep⟩
  | _, _ => throw (IO.userError "factories declaration count")

end Tests.SourceCoreAcceptedFactories
end

section
/-! The decisions of the lambda checks, which prove nothing; they report. For `make`, `made` and `within`, and for
the rows of the earlier fixtures (Closures' `bumped`, `twice` and `armed`, MatchedClosures' `matched`), the report
prints the row's lambda count, C1 to C5, and the decisions `whole?`, `nodeChecks?`, `wholeArms?` and
`nodeChecksArms?`. C4 and C5 are the checks at every lambda node of the row, as `LambdaReport` reports them. The
runtime check expects `make`, `made` and `within` to pass every check and both decisions. -/
set_option autoImplicit false
namespace Tests.SourceCoreAcceptedFactories.FactoryReport
open Solcore Frontend SourceInference SourceSemantics CoreLowering
open Tests.SourceCoreAcceptedFixture (CompiledFixture compileFixture)
open CellAwareInvocationAcceptedLambdaChecks (CopiedBinders MatchFree LambdaSlots wholeArms? nodeChecksArms?)

/-- A row's checks and decisions. -/
structure FactoryDecisions where
  name : String
  lambdas : Nat
  copied : Bool
  matchFree : Bool
  slots : Bool
  bodiesFree : Bool
  bodiesShaped : Bool
  whole : Bool
  nodeChecks : Bool
  wholeArms : Bool
  nodeChecksArms : Bool

def decisionsOf (compiled : SourceCoreUnifiedCompilation.Compiled) (named : SourceCoreGeneralFunctions.Function) :
    FactoryDecisions :=
  let source := CallableIndexedNamedGeneration.source named
  let report := Tests.SourceCoreAcceptedClosures.LambdaReport.rowReport compiled named
  { name := report.name
    lambdas := report.verdicts.length
    copied := decide (CopiedBinders source)
    matchFree := decide (MatchFree source)
    slots := decide (LambdaSlots source)
    bodiesFree := report.verdicts.all (·.bodyFree)
    bodiesShaped := report.verdicts.all (·.shaped)
    whole := report.whole
    nodeChecks := report.nodeChecks
    wholeArms := (wholeArms? source).isSome
    nodeChecksArms := (nodeChecksArms? compiled.indexed named).isSome }

/-- Every check and decision passes. -/
def FactoryDecisions.passes (row : FactoryDecisions) : Bool :=
  row.copied && row.matchFree && row.slots && row.bodiesFree && row.bodiesShaped && row.whole && row.nodeChecks &&
    row.wholeArms && row.nodeChecksArms

def decision (passes : Bool) : String := if passes then "some" else "none"

def FactoryDecisions.line (row : FactoryDecisions) : String :=
  " | ".intercalate [row.name, toString row.lambdas, toString row.copied, toString row.matchFree, toString row.slots,
    toString row.bodiesFree, toString row.bodiesShaped, decision row.whole, decision row.nodeChecks,
    decision row.wholeArms, decision row.nodeChecksArms]

/-- The decisions at every row of a compiled program, by name. -/
def rowsOf {workspace : Workspace.RawWorkspace} {options : SourceCoreCompiler.Options}
    (fixture : CompiledFixture workspace options) : List FactoryDecisions :=
  (fixture.recipe.compiled.indexed.base.functions.map (decisionsOf fixture.recipe.compiled)).mergeSort
    fun first second => decide (first.name ≤ second.name)

/-- The decisions at `make`, `made` and `within`, and at the earlier fixtures' rows. -/
def run : IO Unit := do
  let factories := rowsOf (← compileFixture workspace options)
  let closures := rowsOf (← compileFixture Tests.SourceCoreAcceptedClosures.workspace
    Tests.SourceCoreAcceptedClosures.options)
  let matched := rowsOf (← compileFixture Tests.SourceCoreAcceptedMatchedClosures.workspace
    Tests.SourceCoreAcceptedMatchedClosures.options)
  let armed := rowsOf (← compileFixture Tests.SourceCoreAcceptedClosures.LambdaReport.armedWorkspace
    Tests.SourceCoreAcceptedClosures.options)
  IO.println "ACCEPTED_FACTORY_CLOSURE_COUNTS: row | lambdas | C1 | C2 | C3 | C4 | C5 | whole? | nodeChecks? | \
    wholeArms? | nodeChecksArms?"
  for row in factories ++ closures ++ matched ++ armed do
    IO.println s!"ACCEPTED_FACTORY_CLOSURE_COUNTS: {row.line}"
  unless factories.map (·.name) == ["made", "make", "within"] && factories.all (·.passes) do
    throw (IO.userError "accepted factory rows refused by the lambda checks")

end Tests.SourceCoreAcceptedFactories.FactoryReport
end

section
/-! The accepted-body public theorems at the call root on the route with lambdas, for the family of the planned
instantiations. Runtime checks place every expression node of the three rows among the nested sites at the regime
of that route, given that the family admits every planned instantiation and that no binding of the local
inventory has a materialized instance, or among the lambda sites; each row with a lambda site passes the whole-row
checks; and each statement list has a supported shape. The complete inventory turns them into the rows of a family
of lambda rows, `make` among them, whose lambda site forms the closure that `made` and `within` apply, and
`reached_of_lambda_family` gives the body's meaning at its reached expressions, so the call root's `_reached` twins
apply at the first public call of `made` and of `within` in both directions at the root's own staged scope: the
reflection at every native completion, and the output and sufficiency theorems at every staged trace, among them
the trace the reflection reconstructs. No Source execution is lifted. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
namespace Tests.SourceCoreAcceptedFactories
open Solcore Core Frontend SourceInference SourceSemantics CoreLowering
open Tests.SourceCoreAcceptedFixture
open CallableIndexedOwnedPreparedFiniteNamedInventories (headers)
open CallableIndexedOwnedPreparedBootstrapRootState (keys owner)
open CellAwareInvocationAcceptedIndirectPremises (CoversPlan)
open CellAwareInvocationAcceptedLambdaLeaves (InstancesEmpty lambdaRegime)
open Tests.SourceCoreAcceptedClosures (LambdaCallRows observeLambdaCallRows lambda_call_inputs family_lambda_row
  observeWordInput)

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
structure AcceptedFactory (selected : SelectedInventory whole row) (word : Word)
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
theorem AcceptedFactory.round_trip {selected : SelectedInventory whole row} {word : Word}
    {started : Started fixture row.original.key [.word word]} (accepted : AcceptedFactory selected word started)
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
rows at the regime of that route, `lambdaRegime`, passed by name, `make` among them. -/
theorem accepted_factory (selected : SelectedInventory whole row) {called : DeclarationInstantiation → Prop}
    (calls : LambdaCallRows fixture called fixture.recipe.compiled.indexed.base.functions)
    (covers : CoversPlan fixture.recipe.compiled.indexed.base.plan called)
    (empty : InstancesEmpty fixture.recipe.compiled.indexed.base.locals) (word : Word)
    (wellFormed : ProgramWellFormed (Program.ofChecked fixture.recipe.compiled.sourceProgram))
    (started : Started fixture row.original.key [.word word])
    (callableProfile : fixture.recipe.compiled.compatible.checked.catalog.callableContracts = true)
    {binder : TypedBinder} (inputs : row.original.function.typedBody.inputs = [binder])
    (scheme : binder.scheme = .mono .word) :
    Nonempty (AcceptedFactory selected word started) := by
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
  let ⟨empty⟩ ← observed (InstancesEmpty fixture.recipe.compiled.indexed.base.locals) "factories empty instances"
  let calls ← observeLambdaCallRows fixture
    (Tests.SourceCoreAcceptedIndirect.Planned fixture.recipe.compiled.indexed.base.plan)
    (Tests.SourceCoreAcceptedIndirect.Planned.covers fixture.recipe.compiled.indexed.base.plan) empty
    fixture.recipe.compiled.indexed.base.functions
  let ⟨wellFormed⟩ ← observeWellFormed fixture.checked
  let ⟨callableProfile⟩ ← observed (fixture.recipe.compiled.compatible.checked.catalog.callableContracts = true)
    "factories actual callable profile"
  return ⟨fixture, cache, empty, calls, wellFormed, callableProfile⟩

namespace AcceptedFactoryRuntime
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
        Nonempty (AcceptedFactory selected word started) := by
      obtain ⟨whole⟩ := observed.fixture.inventory observed.cache observed.wellFormed
      obtain ⟨selected⟩ := whole.select row
      exact ⟨whole, selected, accepted_factory selected observed.calls
        (Tests.SourceCoreAcceptedIndirect.Planned.covers _) observed.empty word observed.wellFormed started
        observed.callableProfile input.inputs input.scheme⟩
    let result ← started.call.checkpoint.resumeWithReceipt runOptions.executionFuel runOptions.outputValidationFuel
    expect result.val (expected word) name

/-- The checks' decisions at the rows, then `made`, which applies the closure `make` returns twice, and `within`,
whose closure's body makes one and applies it once. -/
def run : IO Unit := do
  FactoryReport.run
  let observed ← observe
  runRow observed "made" fun word => (word.add word).add word
  runRow observed "within" fun word => word.add word
  IO.println "ACCEPTED_FACTORY_CLOSURE_PASS: made (3v) and within (2v) through a closure that make returns, at 0, 7 \
    and 2^256-1, by reached_of_lambda_family"

end AcceptedFactoryRuntime

end Tests.SourceCoreAcceptedFactories
end
