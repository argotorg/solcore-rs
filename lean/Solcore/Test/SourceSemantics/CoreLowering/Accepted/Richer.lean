import Solcore.Test.SourceSemantics.CoreLowering.Accepted.Factories

/-!
# A body with declarations, assignments, a conditional, operators and a pair at the accepted-body public root

`mixed` declares `x` as its `word` parameter plus itself and `y` as its square, and then, when `x < y`, assigns
`y - x` to `y`, and else `x - y` to `x`; it declares `p` as the pair `(x, y)` and returns it. Its body has `let`
declarations, plain assignments, an if/else, arithmetic and a comparison on `word`, and a pair built and used.

Runtime checks place every expression node of the row among the nested sites of the family that admits every
instantiation the plan records, at the regime of the route with lambdas (`lambdaRegime`), given that admission
and an inventory without materialized instances; the row has no lambda site, so its whole-row checks are vacuous;
and its statement list has a supported shape. With the complete inventory the row makes a family of one, and the
call root's `_reached` twins apply at its first public call in both directions at the root's own staged scope,
through `reached_of_lambda_family`: the reflection at every native completion, and the output and sufficiency
theorems at every staged trace, among them the one the reflection reconstructs, so no Source execution is lifted.
The words take both branches of the conditional, `x` equal to, greater than and less than `y`.

Main declarations: `Tests.SourceCoreAcceptedRicher.MixedShape.statementTyping`,
`Tests.SourceCoreAcceptedRicher.accepted_richer`, `Tests.SourceCoreAcceptedRicher.AcceptedRicher.round_trip` and
the runtime check `Tests.SourceCoreAcceptedRicher.AcceptedRicherRuntime.run`.
-/

section
/-! The program and the declarative typing of `mixed`, constructed from checked source observations. The body's
statements thread the context: the parameter, then `x`, then `y`; the conditional's branches assign at that context
and keep it; then `p`. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
namespace Tests.SourceCoreAcceptedRicher
open Solcore Frontend SourceInference SourceSemantics
open Tests.SourceCoreAcceptedFixture (observed)
open Tests.SourceCoreAcceptedClosures (LocalBinder observeLocalBinder)
open Tests.SourceCoreNamedBranch (Read observeRead)

def workspace : Workspace.RawWorkspace := {
  entry := "main.solc", externalLibraries := [], mainSources := [{
    path := "main.solc", content := String.intercalate "\n" [
      "pragma solcore;",
      "function mixed(value: word) returns ((word, word)) {",
      "  let x: word = value + value;",
      "  let y: word = value * value;",
      "  if (x < y) { y = y - x; } else { x = x - y; }",
      "  let p: (word, word) = (x, y);",
      "  return p;",
      "}" ]}] }

def options : SourceCoreCompiler.Options :=
  {checkingFuel := 1000, compilationFuel := 1000, specializationBudget := 128}

/-- The type of a pair of words. -/
abbrev pairType : TypeSystem.Ty := TypeSystem.Ty.productMany [.word, .word]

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

/-- A binary operation on two expressions at a result type, without requirements or coercions. -/
structure Operation (source : TypedSource) (left : ExpressionId) (operator : Syntax.BinaryOp) (right : ExpressionId)
    (result : TypeSystem.Ty) where
  node : ExpressionNode
  found : source.lookupExpression? node.id = some node
  form : node.form = .binary left operator right
  raw : node.rawType = result
  type : node.type = result
  requirements : node.requirements = []
  coercions : node.coercions = []

theorem Operation.typed {source : TypedSource} {left right : ExpressionId} {operator : Syntax.BinaryOp}
    {result : TypeSystem.Ty} (operation : Operation source left operator right result)
    {context : SourceSemantics.Context} (admissible : TypeAdmissible context result)
    (leftTyped : ExpressionHasType source context left .word)
    (rightTyped : ExpressionHasType source context right .word)
    (operatorTyped : BinaryOperatorHasType context operator .word .word result []) :
    ExpressionHasType source context operation.node.id result := by
  have typed : ExpressionHasType source context operation.node.id operation.node.type := by
    refine .intro (lookupExpression?_sound operation.found)
      (operation.form ▸ ExpressionFormHasRawType.binary leftTyped rightTyped operatorTyped)
      operation.raw admissible (operation.type.symm ▸ admissible) ?_
    rw [operation.requirements, operation.coercions, operation.type]
    exact .ordinary (by intro id member; cases member) (.nil _) rfl
  exact Eq.mp (congrArg (fun type => ExpressionHasType source context operation.node.id type) operation.type) typed

def observeOperation (source : TypedSource) (left : ExpressionId) (operator : Syntax.BinaryOp) (right : ExpressionId)
    (result : TypeSystem.Ty) (node : ExpressionNode) : IO (Operation source left operator right result) := do
  let ⟨found⟩ ← observed (source.lookupExpression? node.id = some node) "operation lookup"
  let ⟨form⟩ ← observed (node.form = .binary left operator right) "operation form"
  let ⟨raw⟩ ← observed (node.rawType = result) "operation raw type"
  let ⟨type⟩ ← observed (node.type = result) "operation type"
  let ⟨requirements⟩ ← observed (node.requirements = []) "operation requirements"
  let ⟨coercions⟩ ← observed (node.coercions = []) "operation coercions"
  return { node, found, form, raw, type, requirements, coercions }

/-- A pair of two expressions, without requirements or coercions. -/
structure Pair (source : TypedSource) (left right : ExpressionId) where
  node : ExpressionNode
  found : source.lookupExpression? node.id = some node
  form : node.form = .tuple [left, right]
  raw : node.rawType = pairType
  type : node.type = pairType
  requirements : node.requirements = []
  coercions : node.coercions = []

theorem Pair.typed {source : TypedSource} {left right : ExpressionId} (pair : Pair source left right)
    {context : SourceSemantics.Context} (admissible : TypeAdmissible context pairType)
    (leftTyped : ExpressionHasType source context left .word)
    (rightTyped : ExpressionHasType source context right .word) :
    ExpressionHasType source context pair.node.id pairType := by
  have typed : ExpressionHasType source context pair.node.id pair.node.type := by
    refine .intro (lookupExpression?_sound pair.found)
      (pair.form ▸ ExpressionFormHasRawType.tuple (.cons leftTyped (.cons rightTyped (.nil _))))
      pair.raw admissible (pair.type.symm ▸ admissible) ?_
    rw [pair.requirements, pair.coercions, pair.type]
    exact .ordinary (by intro id member; cases member) (.nil _) rfl
  exact Eq.mp (congrArg (fun type => ExpressionHasType source context pair.node.id type) pair.type) typed

def observePair (source : TypedSource) (left right : ExpressionId) (node : ExpressionNode) :
    IO (Pair source left right) := do
  let ⟨found⟩ ← observed (source.lookupExpression? node.id = some node) "pair lookup"
  let ⟨form⟩ ← observed (node.form = .tuple [left, right]) "pair form"
  let ⟨raw⟩ ← observed (node.rawType = pairType) "pair raw type"
  let ⟨type⟩ ← observed (node.type = pairType) "pair type"
  let ⟨requirements⟩ ← observed (node.requirements = []) "pair requirements"
  let ⟨coercions⟩ ← observed (node.coercions = []) "pair coercions"
  return { node, found, form, raw, type, requirements, coercions }

/-- The read of a local at an expression of the body. -/
def observeReadAt (source : TypedSource) (binder : TypedBinder) (id : ExpressionId) (type : TypeSystem.Ty)
    (label : String) : IO (Read source binder type) := do
  let some node := source.lookupExpression? id | throw (IO.userError s!"mixed read {label}")
  observeRead source binder node type

/-- A bare assignment `target = value` to a `word` local. -/
structure Assignment (source : TypedSource) (target : TypedBinder) (value : ExpressionId) where
  node : StatementNode
  resolution : AssignmentResolution
  found : source.lookupStatement? node.id = some node
  form : node.form = .assignValue resolution .equal value
  root : resolution.target.root = target.id
  projections : resolution.target.projections = []
  targetType : resolution.target.type = .word
  requirements : resolution.requirements = []
  type : node.type = .unit

def observeAssignment (source : TypedSource) (target : TypedBinder) (value : ExpressionId) (node : StatementNode) :
    IO (Assignment source target value) := do
  let .assignValue resolution _ _ := node.form | throw (IO.userError "assignment form")
  let ⟨found⟩ ← observed (source.lookupStatement? node.id = some node) "assignment lookup"
  let ⟨form⟩ ← observed (node.form = .assignValue resolution .equal value) "assignment bare form"
  let ⟨root⟩ ← observed (resolution.target.root = target.id) "assignment root"
  let ⟨projections⟩ ← observed (resolution.target.projections = []) "assignment projections"
  let ⟨targetType⟩ ← observed (resolution.target.type = .word) "assignment target type"
  let ⟨requirements⟩ ← observed (resolution.requirements = []) "assignment requirements"
  let ⟨type⟩ ← observed (node.type = .unit) "assignment type"
  return { node, resolution, found, form, root, projections, targetType, requirements, type }

/-- A bare assignment is typed at a context where its target is a `word` local. -/
theorem Assignment.typed {source : TypedSource} {target : TypedBinder} {value : ExpressionId}
    (assignment : Assignment source target value) {control : ControlContext} {context : SourceSemantics.Context}
    (scheme : target.scheme = .mono .word) (word : TypeAdmissible context .word)
    (lookup : context.LocalLookup target.id target.scheme)
    (valueTyped : ExpressionHasType source context value .word) :
    StatementHasType source control context assignment.node.id context
      {type := .unit, hasValue := false, sawReturn := false, control := .ordinary .unit} := by
  have writable : WritableLocal context assignment.resolution.target.root .word := by
    rw [assignment.root]
    exact .intro lookup (scheme.symm ▸ SchemeWellFormed.monoAdmissible word) (by rw [scheme]; rfl)
      (by rw [scheme]; rfl)
  have assigned : SourceAssignmentHasType source context assignment.resolution .equal value :=
    .equal (.intro writable (by rw [assignment.projections]; exact .nil _) assignment.targetType) valueTyped
      assignment.requirements
  exact .assignValue (lookupStatement?_sound assignment.found) assignment.form assigned assignment.type

/-- `mixed`'s body, found by following the statement graph: `x` and `y` from operations on the parameter, the
conditional on `x < y` whose branches assign `y - x` to `y` and `x - y` to `x`, `p` from the pair of `x` and `y`,
and the return of `p`. -/
structure MixedParts (source : TypedSource) where
  binder : TypedBinder
  first : TypedBinder
  second : TypedBinder
  pair : TypedBinder
  doubledLeft : Read source binder .word
  doubledRight : Read source binder .word
  doubled : Operation source doubledLeft.node.id .add doubledRight.node.id .word
  squaredLeft : Read source binder .word
  squaredRight : Read source binder .word
  squared : Operation source squaredLeft.node.id .multiply squaredRight.node.id .word
  testLeft : Read source first .word
  testRight : Read source second .word
  test : Operation source testLeft.node.id .less testRight.node.id .bool
  thenLeft : Read source second .word
  thenRight : Read source first .word
  thenValue : Operation source thenLeft.node.id .subtract thenRight.node.id .word
  thenAssigned : Assignment source second thenValue.node.id
  elseLeft : Read source first .word
  elseRight : Read source second .word
  elseValue : Operation source elseLeft.node.id .subtract elseRight.node.id .word
  elseAssigned : Assignment source first elseValue.node.id
  pairLeft : Read source first .word
  pairRight : Read source second .word
  built : Pair source pairLeft.node.id pairRight.node.id
  result : Read source pair pairType
  firstDeclared : StatementNode
  secondDeclared : StatementNode
  conditional : StatementNode
  pairDeclared : StatementNode
  returned : StatementNode
  inputs : source.inputs = [binder]
  roots : source.roots = [.statement firstDeclared.id, .statement secondDeclared.id, .statement conditional.id,
    .statement pairDeclared.id, .statement returned.id]
  firstDeclaredFound : source.lookupStatement? firstDeclared.id = some firstDeclared
  firstDeclaredForm : firstDeclared.form = .letDecl first (some doubled.node.id)
  secondDeclaredFound : source.lookupStatement? secondDeclared.id = some secondDeclared
  secondDeclaredForm : secondDeclared.form = .letDecl second (some squared.node.id)
  conditionalFound : source.lookupStatement? conditional.id = some conditional
  conditionalForm : conditional.form = .ifThen test.node.id [thenAssigned.node.id] (some [elseAssigned.node.id])
  pairDeclaredFound : source.lookupStatement? pairDeclared.id = some pairDeclared
  pairDeclaredForm : pairDeclared.form = .letDecl pair (some built.node.id)
  returnedFound : source.lookupStatement? returned.id = some returned
  returnedForm : returned.form = .returnStmt (some result.node.id)

def observeMixedParts (source : TypedSource) : IO (MixedParts source) := do
  let [binder] := source.inputs | throw (IO.userError "mixed input")
  let [.statement firstId, .statement secondId, .statement conditionalId, .statement pairId,
      .statement returnedId] := source.roots | throw (IO.userError "mixed roots")
  let some firstDeclared := source.lookupStatement? firstId | throw (IO.userError "mixed let x")
  let some secondDeclared := source.lookupStatement? secondId | throw (IO.userError "mixed let y")
  let some conditional := source.lookupStatement? conditionalId | throw (IO.userError "mixed if")
  let some pairDeclared := source.lookupStatement? pairId | throw (IO.userError "mixed let p")
  let some returned := source.lookupStatement? returnedId | throw (IO.userError "mixed return")
  let .letDecl first (some doubledId) := firstDeclared.form | throw (IO.userError "mixed let x form")
  let .letDecl second (some squaredId) := secondDeclared.form | throw (IO.userError "mixed let y form")
  let .ifThen testId [thenId] (some [elseId]) := conditional.form | throw (IO.userError "mixed if form")
  let .letDecl pair (some builtId) := pairDeclared.form | throw (IO.userError "mixed let p form")
  let .returnStmt (some resultId) := returned.form | throw (IO.userError "mixed return form")
  let some doubledNode := source.lookupExpression? doubledId | throw (IO.userError "mixed doubled")
  let .binary doubledLeftId _ doubledRightId := doubledNode.form | throw (IO.userError "mixed doubled form")
  let some squaredNode := source.lookupExpression? squaredId | throw (IO.userError "mixed squared")
  let .binary squaredLeftId _ squaredRightId := squaredNode.form | throw (IO.userError "mixed squared form")
  let some testNode := source.lookupExpression? testId | throw (IO.userError "mixed test")
  let .binary testLeftId _ testRightId := testNode.form | throw (IO.userError "mixed test form")
  let some thenNode := source.lookupStatement? thenId | throw (IO.userError "mixed then")
  let .assignValue _ _ thenValueId := thenNode.form | throw (IO.userError "mixed then form")
  let some elseNode := source.lookupStatement? elseId | throw (IO.userError "mixed else")
  let .assignValue _ _ elseValueId := elseNode.form | throw (IO.userError "mixed else form")
  let some thenValueNode := source.lookupExpression? thenValueId | throw (IO.userError "mixed then value")
  let .binary thenLeftId _ thenRightId := thenValueNode.form | throw (IO.userError "mixed then value form")
  let some elseValueNode := source.lookupExpression? elseValueId | throw (IO.userError "mixed else value")
  let .binary elseLeftId _ elseRightId := elseValueNode.form | throw (IO.userError "mixed else value form")
  let some builtNode := source.lookupExpression? builtId | throw (IO.userError "mixed pair")
  let .tuple [pairLeftId, pairRightId] := builtNode.form | throw (IO.userError "mixed pair form")
  let some resultNode := source.lookupExpression? resultId | throw (IO.userError "mixed result")
  let doubledLeft ← observeReadAt source binder doubledLeftId .word "doubled left"
  let doubledRight ← observeReadAt source binder doubledRightId .word "doubled right"
  let doubled ← observeOperation source doubledLeft.node.id .add doubledRight.node.id .word doubledNode
  let squaredLeft ← observeReadAt source binder squaredLeftId .word "squared left"
  let squaredRight ← observeReadAt source binder squaredRightId .word "squared right"
  let squared ← observeOperation source squaredLeft.node.id .multiply squaredRight.node.id .word squaredNode
  let testLeft ← observeReadAt source first testLeftId .word "test left"
  let testRight ← observeReadAt source second testRightId .word "test right"
  let test ← observeOperation source testLeft.node.id .less testRight.node.id .bool testNode
  let thenLeft ← observeReadAt source second thenLeftId .word "then left"
  let thenRight ← observeReadAt source first thenRightId .word "then right"
  let thenValue ← observeOperation source thenLeft.node.id .subtract thenRight.node.id .word thenValueNode
  let thenAssigned ← observeAssignment source second thenValue.node.id thenNode
  let elseLeft ← observeReadAt source first elseLeftId .word "else left"
  let elseRight ← observeReadAt source second elseRightId .word "else right"
  let elseValue ← observeOperation source elseLeft.node.id .subtract elseRight.node.id .word elseValueNode
  let elseAssigned ← observeAssignment source first elseValue.node.id elseNode
  let pairLeft ← observeReadAt source first pairLeftId .word "pair left"
  let pairRight ← observeReadAt source second pairRightId .word "pair right"
  let built ← observePair source pairLeft.node.id pairRight.node.id builtNode
  let result ← observeRead source pair resultNode pairType
  let ⟨inputs⟩ ← observed (source.inputs = [binder]) "mixed inputs"
  let ⟨roots⟩ ← observed (source.roots = [.statement firstDeclared.id, .statement secondDeclared.id,
    .statement conditional.id, .statement pairDeclared.id, .statement returned.id]) "mixed roots shape"
  let ⟨firstDeclaredFound⟩ ← observed (source.lookupStatement? firstDeclared.id = some firstDeclared)
    "mixed firstDeclaredFound"
  let ⟨firstDeclaredForm⟩ ← observed (firstDeclared.form = .letDecl first (some doubled.node.id))
    "mixed firstDeclaredForm"
  let ⟨secondDeclaredFound⟩ ← observed (source.lookupStatement? secondDeclared.id = some secondDeclared)
    "mixed secondDeclaredFound"
  let ⟨secondDeclaredForm⟩ ← observed (secondDeclared.form = .letDecl second (some squared.node.id))
    "mixed secondDeclaredForm"
  let ⟨conditionalFound⟩ ← observed (source.lookupStatement? conditional.id = some conditional)
    "mixed conditionalFound"
  let ⟨conditionalForm⟩ ← observed (conditional.form = .ifThen test.node.id [thenAssigned.node.id]
    (some [elseAssigned.node.id])) "mixed conditionalForm"
  let ⟨pairDeclaredFound⟩ ← observed (source.lookupStatement? pairDeclared.id = some pairDeclared)
    "mixed pairDeclaredFound"
  let ⟨pairDeclaredForm⟩ ← observed (pairDeclared.form = .letDecl pair (some built.node.id)) "mixed pairDeclaredForm"
  let ⟨returnedFound⟩ ← observed (source.lookupStatement? returned.id = some returned) "mixed returnedFound"
  let ⟨returnedForm⟩ ← observed (returned.form = .returnStmt (some result.node.id)) "mixed returnedForm"
  return ⟨binder, first, second, pair, doubledLeft, doubledRight, doubled, squaredLeft, squaredRight, squared, testLeft,
    testRight, test, thenLeft, thenRight, thenValue, thenAssigned, elseLeft, elseRight, elseValue, elseAssigned,
    pairLeft, pairRight, built, result, firstDeclared, secondDeclared, conditional, pairDeclared, returned, inputs,
    roots, firstDeclaredFound, firstDeclaredForm, secondDeclaredFound, secondDeclaredForm, conditionalFound,
    conditionalForm, pairDeclaredFound, pairDeclaredForm, returnedFound, returnedForm⟩

/-- `mixed`'s body with its signature and binder facts. -/
structure MixedShape (function : CheckedFunction) (signature : ProgramFunctionSignature) where
  parts : MixedParts function.typedBody
  parameters : signature.scheme.parameters = []
  inputTypes : signature.parameterTypes = [.word]
  returns : signature.returnTypes = [pairType]
  binderRequirements : parts.binder.schemeRequirements = []
  first : LocalBinder function.typedBody.owner parts.binder parts.first .word
  second : LocalBinder function.typedBody.owner parts.binder parts.second .word
  pair : LocalBinder function.typedBody.owner parts.binder parts.pair pairType
  secondFirst : parts.second.id ≠ parts.first.id
  pairFirst : parts.pair.id ≠ parts.first.id
  pairSecond : parts.pair.id ≠ parts.second.id
  firstDeclaredType : parts.firstDeclared.type = .unit
  secondDeclaredType : parts.secondDeclared.type = .unit
  conditionalType : parts.conditional.type = .unit
  pairDeclaredType : parts.pairDeclared.type = .unit
  returnedType : parts.returned.type = pairType

theorem MixedShape.statementTyping {function : CheckedFunction} {signature : ProgramFunctionSignature}
    (shape : MixedShape function signature) (signatures : ProgramSignatures) :
    CheckedBodyStatementsHaveType signatures signature function := by
  intro statements roots
  have same : statements = [shape.parts.firstDeclared.id, shape.parts.secondDeclared.id, shape.parts.conditional.id,
      shape.parts.pairDeclared.id, shape.parts.returned.id] :=
    statementRoots_injective (roots.symm.trans shape.parts.roots)
  subst statements
  rw [shape.returns]
  let facts : StatementFacts := {type := pairType, hasValue := true, sawReturn := true, control := .returned}
  let ordinary : StatementFacts := {type := .unit, hasValue := false, sawReturn := false, control := .ordinary .unit}
  let branched : StatementFacts :=
    {type := .unit, hasValue := false, sawReturn := false,
     control := (ControlSummary.ordinary .unit).branches (.ordinary .unit)}
  refine ⟨BodyFacts.cons ordinary (BodyFacts.cons ordinary (BodyFacts.cons branched
    (BodyFacts.cons ordinary (BodyFacts.singleton facts)))), rfl, ?_⟩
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
    -- `let x: word = value + value;`
    have doubledTyped := shape.parts.doubled.typed word
      (shape.parts.doubledLeft.typed scheme shape.binderRequirements word head.local_self
        head.local_scheme_requirements_self)
      (shape.parts.doubledRight.typed scheme shape.binderRequirements word head.local_self
        head.local_scheme_requirements_self) (.wordArithmetic .add)
    have firstExtended := shape.first.extends head word
    let firstLocals := lexical.withLocal shape.parts.first.id shape.parts.first.scheme
      shape.parts.first.schemeRequirements
    have firstDeclaredTyped : StatementHasType function.typedBody ⟨pairType, 0⟩ lexical shape.parts.firstDeclared.id
        firstLocals ordinary := by
      apply StatementHasType.letInitialized (lookupStatement?_sound shape.parts.firstDeclaredFound)
        shape.parts.firstDeclaredForm
      · simpa only [shape.first.scheme, TypeSystem.Scheme.mono] using doubledTyped
      · rw [shape.first.scheme]; rfl
      · rw [shape.first.scheme]; rfl
      · exact firstExtended
      · exact shape.firstDeclaredType
    -- `let y: word = value * value;`
    have firstWord : TypeAdmissible firstLocals .word := ⟨binders, .builtin .word⟩
    have squaredTyped := shape.parts.squared.typed firstWord
      (shape.parts.squaredLeft.typed scheme shape.binderRequirements firstWord
        (.tail shape.first.distinct head.local_self) (.tail shape.first.distinct head.local_scheme_requirements_self))
      (shape.parts.squaredRight.typed scheme shape.binderRequirements firstWord
        (.tail shape.first.distinct head.local_self) (.tail shape.first.distinct head.local_scheme_requirements_self))
      (.wordArithmetic .multiply)
    let secondLocals := firstLocals.withLocal shape.parts.second.id shape.parts.second.scheme
      shape.parts.second.schemeRequirements
    have secondExtended : BinderExtends function.typedBody.owner firstLocals shape.parts.second secondLocals := by
      apply BinderExtends.intro
      · exact {
          owned := shape.second.owned
          scheme := shape.second.scheme.symm ▸ SchemeWellFormed.monoAdmissible firstWord
          quantified_fresh := by rw [shape.second.scheme]; simp [SchemeQuantifiersFresh, TypeSystem.Scheme.mono]
          monomorphic_requirements_empty := fun _ => shape.second.requirements }
      · cases head
        simp [firstLocals, LocalFresh, Context.withLocal, checkedBodyContext, declarationContext,
          Context.ofSignatures, Context.forDeclaration, Context.withAssumptions, Context.withSolvedRequirements,
          Context.withResidualTypeVariables, shape.secondFirst, shape.second.distinct]
    have secondDeclaredTyped : StatementHasType function.typedBody ⟨pairType, 0⟩ firstLocals
        shape.parts.secondDeclared.id secondLocals ordinary := by
      apply StatementHasType.letInitialized (lookupStatement?_sound shape.parts.secondDeclaredFound)
        shape.parts.secondDeclaredForm
      · simpa only [shape.second.scheme, TypeSystem.Scheme.mono] using squaredTyped
      · rw [shape.second.scheme]; rfl
      · rw [shape.second.scheme]; rfl
      · exact secondExtended
      · exact shape.secondDeclaredType
    -- `if (x < y) { y = y - x; } else { x = x - y; }`
    have secondWord : TypeAdmissible secondLocals .word := ⟨binders, .builtin .word⟩
    have secondBool : TypeAdmissible secondLocals .bool := ⟨binders, .builtin .bool⟩
    have firstLookup : secondLocals.LocalLookup shape.parts.first.id shape.parts.first.scheme :=
      .tail shape.secondFirst firstExtended.local_self
    have firstRequirements :
        secondLocals.LocalSchemeRequirementsLookup shape.parts.first.id shape.parts.first.schemeRequirements :=
      .tail shape.secondFirst firstExtended.local_scheme_requirements_self
    have readFirst := fun (read : Read function.typedBody shape.parts.first .word) =>
      read.typed shape.first.scheme shape.first.requirements secondWord firstLookup firstRequirements
    have readSecond := fun (read : Read function.typedBody shape.parts.second .word) =>
      read.typed shape.second.scheme shape.second.requirements secondWord secondExtended.local_self
        secondExtended.local_scheme_requirements_self
    have testTyped := shape.parts.test.typed secondBool (readFirst shape.parts.testLeft)
      (readSecond shape.parts.testRight) (.wordComparison .less)
    have thenTyped : StatementHasType function.typedBody ⟨pairType, 0⟩ secondLocals shape.parts.thenAssigned.node.id
        secondLocals ordinary :=
      shape.parts.thenAssigned.typed shape.second.scheme secondWord secondExtended.local_self
        (shape.parts.thenValue.typed secondWord (readSecond shape.parts.thenLeft) (readFirst shape.parts.thenRight)
          (.wordArithmetic .subtract))
    have elseTyped : StatementHasType function.typedBody ⟨pairType, 0⟩ secondLocals shape.parts.elseAssigned.node.id
        secondLocals ordinary :=
      shape.parts.elseAssigned.typed shape.first.scheme secondWord firstLookup
        (shape.parts.elseValue.typed secondWord (readFirst shape.parts.elseLeft) (readSecond shape.parts.elseRight)
          (.wordArithmetic .subtract))
    have conditionalTyped : StatementHasType function.typedBody ⟨pairType, 0⟩ secondLocals
        shape.parts.conditional.id secondLocals branched := by
      apply StatementHasType.ifWithElse (lookupStatement?_sound shape.parts.conditionalFound)
        shape.parts.conditionalForm testTyped (.singleton thenTyped) (.singleton elseTyped)
      exact shape.conditionalType
    -- `let p: (word, word) = (x, y);`
    have secondPair : TypeAdmissible secondLocals pairType := ⟨binders, .product (.builtin .word) (.builtin .word)⟩
    have builtTyped := shape.parts.built.typed secondPair (readFirst shape.parts.pairLeft)
      (readSecond shape.parts.pairRight)
    let pairLocals := secondLocals.withLocal shape.parts.pair.id shape.parts.pair.scheme
      shape.parts.pair.schemeRequirements
    have pairExtended : BinderExtends function.typedBody.owner secondLocals shape.parts.pair pairLocals := by
      apply BinderExtends.intro
      · exact {
          owned := shape.pair.owned
          scheme := shape.pair.scheme.symm ▸ SchemeWellFormed.monoAdmissible secondPair
          quantified_fresh := by rw [shape.pair.scheme]; simp [SchemeQuantifiersFresh, TypeSystem.Scheme.mono]
          monomorphic_requirements_empty := fun _ => shape.pair.requirements }
      · cases head
        simp [secondLocals, firstLocals, LocalFresh, Context.withLocal, checkedBodyContext, declarationContext,
          Context.ofSignatures, Context.forDeclaration, Context.withAssumptions, Context.withSolvedRequirements,
          Context.withResidualTypeVariables, shape.pairFirst, shape.pairSecond, shape.pair.distinct]
    have pairDeclaredTyped : StatementHasType function.typedBody ⟨pairType, 0⟩ secondLocals
        shape.parts.pairDeclared.id pairLocals ordinary := by
      apply StatementHasType.letInitialized (lookupStatement?_sound shape.parts.pairDeclaredFound)
        shape.parts.pairDeclaredForm
      · simpa only [shape.pair.scheme, TypeSystem.Scheme.mono] using builtTyped
      · rw [shape.pair.scheme]; rfl
      · rw [shape.pair.scheme]; rfl
      · exact pairExtended
      · exact shape.pairDeclaredType
    -- `return p;`
    have pairAdmissible : TypeAdmissible pairLocals pairType := ⟨binders, .product (.builtin .word) (.builtin .word)⟩
    have resultTyped := shape.parts.result.typed shape.pair.scheme shape.pair.requirements pairAdmissible
      pairExtended.local_self pairExtended.local_scheme_requirements_self
    exact ⟨_, .cons firstDeclaredTyped (.cons secondDeclaredTyped (.cons conditionalTyped (.cons pairDeclaredTyped
      (.singleton (.returnValue (lookupStatement?_sound shape.parts.returnedFound) shape.parts.returnedForm
        resultTyped shape.returnedType)))))⟩

def observeMixed (function : CheckedFunction) (signature : ProgramFunctionSignature) :
    IO (MixedShape function signature) := do
  let parts ← observeMixedParts function.typedBody
  let ⟨parameters⟩ ← observed (signature.scheme.parameters = []) "mixed parameters"
  let ⟨inputTypes⟩ ← observed (signature.parameterTypes = [.word]) "mixed inputTypes"
  let ⟨returns⟩ ← observed (signature.returnTypes = [pairType]) "mixed returns"
  let ⟨binderRequirements⟩ ← observed (parts.binder.schemeRequirements = []) "mixed binderRequirements"
  let ⟨first⟩ ← observeLocalBinder function.typedBody.owner parts.binder parts.first .word "mixed x"
  let ⟨second⟩ ← observeLocalBinder function.typedBody.owner parts.binder parts.second .word "mixed y"
  let ⟨pair⟩ ← observeLocalBinder function.typedBody.owner parts.binder parts.pair pairType "mixed p"
  let ⟨secondFirst⟩ ← observed (parts.second.id ≠ parts.first.id) "mixed secondFirst"
  let ⟨pairFirst⟩ ← observed (parts.pair.id ≠ parts.first.id) "mixed pairFirst"
  let ⟨pairSecond⟩ ← observed (parts.pair.id ≠ parts.second.id) "mixed pairSecond"
  let ⟨firstDeclaredType⟩ ← observed (parts.firstDeclared.type = .unit) "mixed firstDeclaredType"
  let ⟨secondDeclaredType⟩ ← observed (parts.secondDeclared.type = .unit) "mixed secondDeclaredType"
  let ⟨conditionalType⟩ ← observed (parts.conditional.type = .unit) "mixed conditionalType"
  let ⟨pairDeclaredType⟩ ← observed (parts.pairDeclared.type = .unit) "mixed pairDeclaredType"
  let ⟨returnedType⟩ ← observed (parts.returned.type = pairType) "mixed returnedType"
  return ⟨parts, parameters, inputTypes, returns, binderRequirements, first, second, pair, secondFirst, pairFirst,
    pairSecond, firstDeclaredType, secondDeclaredType, conditionalType, pairDeclaredType, returnedType⟩

/-- The declarative typing of the complete checked program. -/
def observeWellFormed {program : CheckedProgram}
    (checked : checkProgram workspace options.checkingFuel = .ok program) :
    IO (PLift (ProgramWellFormed (Program.ofChecked program))) := do
  match functions : program.functions, signatures : program.signatures.functions with
  | [mixedFunction], [mixedSignature] =>
    let mixedShape ← observeMixed mixedFunction mixedSignature
    let ⟨methods⟩ ← observed (program.methods = []) "richer methods"
    let deep : CheckedProgramBodiesHaveStatementTyping program options.checkingFuel := {
      functions := by
        intro actual member candidate candidateMember _
        simp only [functions, List.mem_singleton] at member
        simp only [signatures, List.mem_singleton] at candidateMember
        subst member candidateMember
        exact mixedShape.statementTyping program.signatures
      methods := by intro method member; simp only [methods, List.not_mem_nil] at member
      builtinMethods := builtinMethodStatementTyping_vacuous (.inl methods) }
    return ⟨programWellFormed_ofCheckProgram_statements checked deep⟩
  | _, _ => throw (IO.userError "richer declaration count")

end Tests.SourceCoreAcceptedRicher
end

section
/-! The accepted-body public theorems at the call root, for the family of the planned instantiations. Runtime
checks place every expression node of `mixed` among the nested sites at the regime of the route with lambdas,
given that the family admits every planned instantiation and that no binding of the local inventory has a
materialized instance; the row has no lambda site, so its whole-row checks are vacuous; and its statement list has
a supported shape. The complete inventory turns it into the one row of a family of lambda rows, and
`reached_of_lambda_family` gives the body's meaning at its reached expressions, so the call root's `_reached`
twins apply at the first public call of `mixed` in both directions at the root's own staged scope: the reflection
at every native completion, and the output and sufficiency theorems at every staged trace, among them the trace
the reflection reconstructs. No Source execution is lifted. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
namespace Tests.SourceCoreAcceptedRicher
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
structure AcceptedRicher (selected : SelectedInventory whole row) (word : Word)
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
theorem AcceptedRicher.round_trip {selected : SelectedInventory whole row} {word : Word}
    {started : Started fixture row.original.key [.word word]} (accepted : AcceptedRicher selected word started)
    {fuel : Nat} {value : Value} {finalStore : Store}
    (completed : accepted.start.checkpoint.NativeDone fuel value finalStore) :
    ∃ (again : Value) (againStore : Store) (required : Nat),
      ∀ fuel, required ≤ fuel → accepted.start.checkpoint.NativeDone fuel again againStore := by
  obtain ⟨size, environment, bound, finalContext, outcome, after, allocated, staged, _result⟩ :=
    accepted.reflects fuel value finalStore completed
  exact accepted.native size environment bound finalContext outcome after allocated staged

/-- Every premise is an original checked or static observation, a runtime check of the program's row, the plan's
admission of the planned instantiations, the inventory's empty instances, or an actual public start. The body's
meaning at its reached expressions comes from the family of the checked rows at the regime of the route with
lambdas, `lambdaRegime`, passed by name. -/
theorem accepted_richer (selected : SelectedInventory whole row) {called : DeclarationInstantiation → Prop}
    (calls : LambdaCallRows fixture called fixture.recipe.compiled.indexed.base.functions)
    (covers : CoversPlan fixture.recipe.compiled.indexed.base.plan called)
    (empty : InstancesEmpty fixture.recipe.compiled.indexed.base.locals) (word : Word)
    (wellFormed : ProgramWellFormed (Program.ofChecked fixture.recipe.compiled.sourceProgram))
    (started : Started fixture row.original.key [.word word])
    (callableProfile : fixture.recipe.compiled.compatible.checked.catalog.callableContracts = true)
    {binder : TypedBinder} (inputs : row.original.function.typedBody.inputs = [binder])
    (scheme : binder.scheme = .mono .word) :
    Nonempty (AcceptedRicher selected word started) := by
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
instances, the row's checks for the family of the planned instantiations, the program typing and the callable
profile. -/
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
  let ⟨empty⟩ ← observed (InstancesEmpty fixture.recipe.compiled.indexed.base.locals) "richer empty instances"
  let calls ← observeLambdaCallRows fixture
    (Tests.SourceCoreAcceptedIndirect.Planned fixture.recipe.compiled.indexed.base.plan)
    (Tests.SourceCoreAcceptedIndirect.Planned.covers fixture.recipe.compiled.indexed.base.plan) empty
    fixture.recipe.compiled.indexed.base.functions
  let ⟨wellFormed⟩ ← observeWellFormed fixture.checked
  let ⟨callableProfile⟩ ← observed (fixture.recipe.compiled.compatible.checked.catalog.callableContracts = true)
    "richer actual callable profile"
  return ⟨fixture, cache, empty, calls, wellFormed, callableProfile⟩

namespace AcceptedRicherRuntime

/-- The words at which `mixed` is called: at 0 and 2, `x` equals `y`; at 1 and 2^256 - 1, `x` exceeds `y`; at 7,
`x` is less than `y`. -/
def words : List Word := [Word.zero, Word.ofNatModulo 1, Word.ofNatModulo 2, Word.ofNatModulo 7, Word.maximum]

/-- `mixed`'s pair at a word: `x = v + v` and `y = v * v`, then `y - x` in place of `y` when `x < y`, else `x - y`
in place of `x`, modulo 2^256. -/
def expected (word : Word) : Word × Word :=
  let x := word.add word
  let y := word.mul word
  if x.val < y.val then (x, y.sub x) else (x.sub y, y)

/-- At `mixed`, the first public call at each word. Each call starts a fresh actual session; the plan is
kernel-checked against whatever the observed compile, check, row and start receipts are, and the resume runs the
real compiled code, whose pair is `expected` of the argument. -/
def run : IO Unit := do
  let observed ← observe
  let row ← observeRow observed.fixture "mixed"
  let input ← observeWordInput row.original.function.typedBody
  for word in words do
    let started ← observeStarted observed.fixture row.original.key [.word word]
    have _plan : ∃ (whole : WholeInventory observed.fixture) (selected : SelectedInventory whole row),
        Nonempty (AcceptedRicher selected word started) := by
      obtain ⟨whole⟩ := observed.fixture.inventory observed.cache observed.wellFormed
      obtain ⟨selected⟩ := whole.select row
      exact ⟨whole, selected, accepted_richer selected observed.calls
        (Tests.SourceCoreAcceptedIndirect.Planned.covers _) observed.empty word observed.wellFormed started
        observed.callableProfile input.inputs input.scheme⟩
    let result ← started.call.checkpoint.resumeWithReceipt runOptions.executionFuel runOptions.outputValidationFuel
    match result.val with
    | .succeeded returned =>
      let (x, y) := expected word
      unless returned.value == .product (.word x) (.word y) do
        throw (IO.userError "accepted richer output changed")
    | _ => throw (IO.userError "accepted richer call did not succeed")
  IO.println "ACCEPTED_RICHER_PUBLIC_PASS: mixed (declarations, assignments, a conditional, operators and a pair) at \
    0, 1, 2, 7 and 2^256-1, both branches, by reached_of_lambda_family"

end AcceptedRicherRuntime

end Tests.SourceCoreAcceptedRicher
end
