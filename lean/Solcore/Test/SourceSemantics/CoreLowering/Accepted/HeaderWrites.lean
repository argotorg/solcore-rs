import Solcore.Test.SourceSemantics.CoreLowering.Accepted.Richer

/-!
# Writes to one element in both headers of a `for` loop at the accepted-body public root

`swept` declares `a` as the one-element array `[value]` of its `word` parameter and `zero` as `value - value`, and
runs `for (let go: bool = true, let again: bool = true, a[zero] = value, a[zero] ~=; go; a[zero] += value,
go = again, again = false) { }`, and returns `a[zero]`. Its headers write the element `a[zero]` by `=` and `~=`
before the loop and by `+=` after each iteration, and the plain writes `go = again` and `again = false` make the
loop run twice at every input, so it returns `~v + v + v`, that is `v - 1` modulo 2^256.

Runtime checks place every expression node of the row among the nested sites of the family that admits every
instantiation the plan records, at the regime of the route with lambdas (`lambdaRegime`), given that admission
and an inventory without materialized instances; the row passes the whole-row checks (`whole?`) and the
node-level decision (`nodeChecks?`); and its statement list has a supported shape, whose `for` headers are of
`ItemsShape` with their writes to one element. With the complete inventory the row makes a family of one, and the
call root's `_reached` twins apply at its first public call in both directions at the root's own staged scope,
through `reached_of_lambda_family`, whose reached expressions include the header writes' index and right side:
the reflection at every native completion, and the output and sufficiency theorems at every staged trace, among
them the one the reflection reconstructs, so no Source execution is lifted. The words are 0, 1, 2, 7 and
2^256 - 1.

Main declarations: `Tests.SourceCoreAcceptedHeaderWrites.SweptShape.statementTyping`,
`Tests.SourceCoreAcceptedHeaderWrites.accepted_swept`, `Tests.SourceCoreAcceptedHeaderWrites.AcceptedSwept.round_trip`
and the runtime check `Tests.SourceCoreAcceptedHeaderWrites.AcceptedSweptRuntime.run`.
-/

section
/-! The program and the declarative typing of `swept`, constructed from checked source observations. The body's
statements thread the context: the parameter, then `a`, then `zero`; the loop's initializer declares `go` and
`again` and writes `a`'s element at that context, its condition, empty body and update are typed there, and the
loop keeps the context of `zero`; then the return. -/
set_option autoImplicit false
set_option Elab.async false
namespace Tests.SourceCoreAcceptedHeaderWrites
open Solcore Frontend SourceInference SourceSemantics
open Tests.SourceCoreAcceptedFixture (observed)
open Tests.SourceCoreAcceptedClosures (LocalBinder observeLocalBinder)
open Tests.SourceCoreAcceptedRicher (Operation observeOperation)
open Tests.SourceCoreNamedBranch (Read observeRead)
open Tests.SourceCoreOperatorCalls (TypedNode observeNode)

def workspace : Workspace.RawWorkspace := {
  entry := "main.solc", externalLibraries := [], mainSources := [{
    path := "main.solc", content := String.intercalate "\n" [
      "pragma solcore;",
      "function swept(value: word) returns (word) {",
      "  let a: word[] = [value];",
      "  let zero: word = value - value;",
      "  for (let go: bool = true, let again: bool = true, a[zero] = value, a[zero] ~=; go;",
      "      a[zero] += value, go = again, again = false) { }",
      "  return a[zero];",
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

/-- A builtin Boolean literal, without requirements or coercions. -/
structure BoolLiteral (source : TypedSource) (value : Bool) where
  node : ExpressionNode
  name : String
  found : source.lookupExpression? node.id = some node
  form : node.form = .reference name (.builtinBoolean value)
  type : node.type = .bool
  requirements : node.requirements = []
  coercions : node.coercions = []

theorem BoolLiteral.typed {source : TypedSource} {value : Bool} (literal : BoolLiteral source value)
    {context : SourceSemantics.Context} (boolean : TypeAdmissible context .bool) :
    ExpressionHasType source context literal.node.id .bool := by
  have typed : ExpressionHasType source context literal.node.id literal.node.type := by
    apply ExpressionHasType.ofOrdinary (rawType := .bool) (owned := []) (lookupExpression?_sound literal.found)
    · rw [literal.form]
      exact .reference (.builtinBoolean value)
    · exact boolean
    · rw [literal.type]
      exact boolean
    · intro id member
      cases member
    · rw [literal.coercions, literal.type]
      exact .nil _
    · rw [literal.requirements, literal.coercions]
      rfl
  rw [literal.type] at typed
  exact typed

def observeBoolLiteral (source : TypedSource) (value : Bool) (node : ExpressionNode) (label : String) :
    IO (BoolLiteral source value) := do
  let .reference name _ := node.form | throw (IO.userError s!"swept {label} form")
  let ⟨found⟩ ← observed (source.lookupExpression? node.id = some node) s!"swept {label} lookup"
  let ⟨form⟩ ← observed (node.form = .reference name (.builtinBoolean value)) s!"swept {label} literal"
  let ⟨type⟩ ← observed (node.type = .bool) s!"swept {label} type"
  let ⟨requirements⟩ ← observed (node.requirements = []) s!"swept {label} requirements"
  let ⟨coercions⟩ ← observed (node.coercions = []) s!"swept {label} coercions"
  return { node, name, found, form, type, requirements, coercions }

/-- The read of a local at an expression of the body. -/
def observeReadAt (source : TypedSource) (binder : TypedBinder) (id : ExpressionId) (type : TypeSystem.Ty)
    (label : String) : IO (Read source binder type) := do
  let some node := source.lookupExpression? id | throw (IO.userError s!"swept read {label}")
  observeRead source binder node type

/-- `swept`'s body, found by following the statement graph: `a` from the array literal of the parameter, `zero`
from the parameter minus itself, the loop whose initializer declares `go` and `again` as `true` and writes
`a[zero] = value` and `a[zero] ~=`, whose condition reads `go`, whose body is empty and whose update writes
`a[zero] += value`, `go = again` and `again = false`, and the return of `a[zero]`. -/
structure SweptParts (source : TypedSource) where
  binder : TypedBinder
  array : TypedBinder
  zero : TypedBinder
  go : TypedBinder
  again : TypedBinder
  arrayDeclared : StatementNode
  zeroDeclared : StatementNode
  loop : StatementNode
  returned : StatementNode
  assignedResolution : AssignmentResolution
  flipResolution : AssignmentResolution
  addedResolution : AssignmentResolution
  steppedResolution : AssignmentResolution
  stoppedResolution : AssignmentResolution
  inputs : source.inputs = [binder]
  roots : source.roots = [.statement arrayDeclared.id, .statement zeroDeclared.id, .statement loop.id,
    .statement returned.id]
  arrayDeclaredFound : source.lookupStatement? arrayDeclared.id = some arrayDeclared
  zeroDeclaredFound : source.lookupStatement? zeroDeclared.id = some zeroDeclared
  loopFound : source.lookupStatement? loop.id = some loop
  returnedFound : source.lookupStatement? returned.id = some returned
  element : Read source binder .word
  literal : TypedNode source (TypeSystem.Ty.array .word)
  literalForm : literal.node.form = .arrayLiteral .word [element.node.id]
  arrayDeclaredForm : arrayDeclared.form = .letDecl array (some literal.node.id)
  differenceLeft : Read source binder .word
  differenceRight : Read source binder .word
  difference : Operation source differenceLeft.node.id .subtract differenceRight.node.id .word
  zeroDeclaredForm : zeroDeclared.form = .letDecl zero (some difference.node.id)
  start : BoolLiteral source true
  restart : BoolLiteral source true
  assignedKey : Read source zero .word
  assignedValue : Read source binder .word
  flipKey : Read source zero .word
  test : Read source go .bool
  addedKey : Read source zero .word
  addedValue : Read source binder .word
  stepped : Read source again .bool
  stop : BoolLiteral source false
  loopForm : loop.form = .forLoop
    [.letDecl go (some start.node.id), .letDecl again (some restart.node.id),
      .assignValue assignedResolution .equal assignedValue.node.id, .assignBitNot flipResolution]
    test.node.id
    [.assignValue addedResolution .add addedValue.node.id, .assignValue steppedResolution .equal stepped.node.id,
      .assignValue stoppedResolution .equal stop.node.id] []
  assignedRoot : assignedResolution.target.root = array.id
  assignedProjections : assignedResolution.target.projections = [.element assignedKey.node.id]
  assignedTargetType : assignedResolution.target.type = .word
  flipRoot : flipResolution.target.root = array.id
  flipProjections : flipResolution.target.projections = [.element flipKey.node.id]
  flipTargetType : flipResolution.target.type = .word
  addedRoot : addedResolution.target.root = array.id
  addedProjections : addedResolution.target.projections = [.element addedKey.node.id]
  addedTargetType : addedResolution.target.type = .word
  steppedRoot : steppedResolution.target.root = go.id
  steppedProjections : steppedResolution.target.projections = []
  steppedTargetType : steppedResolution.target.type = .bool
  stoppedRoot : stoppedResolution.target.root = again.id
  stoppedProjections : stoppedResolution.target.projections = []
  stoppedTargetType : stoppedResolution.target.type = .bool
  readArray : Read source array (TypeSystem.Ty.array .word)
  readIndex : Read source zero .word
  read : TypedNode source .word
  readForm : read.node.form = .arrayIndex readArray.node.id readIndex.node.id
  returnedForm : returned.form = .returnStmt (some read.node.id)

def observeSweptParts (source : TypedSource) : IO (SweptParts source) := do
  let [binder] := source.inputs | throw (IO.userError "swept input")
  let [.statement arrayId, .statement zeroId, .statement loopId, .statement returnedId] := source.roots
    | throw (IO.userError "swept roots")
  let some arrayDeclared := source.lookupStatement? arrayId | throw (IO.userError "swept let a")
  let some zeroDeclared := source.lookupStatement? zeroId | throw (IO.userError "swept let zero")
  let some loop := source.lookupStatement? loopId | throw (IO.userError "swept loop")
  let some returned := source.lookupStatement? returnedId | throw (IO.userError "swept return")
  let .letDecl array (some literalId) := arrayDeclared.form | throw (IO.userError "swept let a form")
  let .letDecl zero (some differenceId) := zeroDeclared.form | throw (IO.userError "swept let zero form")
  let .forLoop [.letDecl go (some startId), .letDecl again (some restartId),
      .assignValue assignedResolution .equal assignedValueId, .assignBitNot flipResolution] testId
      [.assignValue addedResolution .add addedValueId, .assignValue steppedResolution .equal steppedId,
        .assignValue stoppedResolution .equal stopId] [] := loop.form
    | throw (IO.userError "swept loop form")
  let .returnStmt (some readId) := returned.form | throw (IO.userError "swept return form")
  let [.element assignedKeyId] := assignedResolution.target.projections
    | throw (IO.userError "swept assignment projections")
  let [.element flipKeyId] := flipResolution.target.projections | throw (IO.userError "swept flip projections")
  let [.element addedKeyId] := addedResolution.target.projections
    | throw (IO.userError "swept compound assignment projections")
  let some literalNode := source.lookupExpression? literalId | throw (IO.userError "swept literal")
  let .arrayLiteral _ [elementId] := literalNode.form | throw (IO.userError "swept literal form")
  let some differenceNode := source.lookupExpression? differenceId | throw (IO.userError "swept difference")
  let .binary differenceLeftId _ differenceRightId := differenceNode.form
    | throw (IO.userError "swept difference form")
  let some startNode := source.lookupExpression? startId | throw (IO.userError "swept start")
  let some restartNode := source.lookupExpression? restartId | throw (IO.userError "swept restart")
  let some stopNode := source.lookupExpression? stopId | throw (IO.userError "swept stop")
  let some readNode := source.lookupExpression? readId | throw (IO.userError "swept read")
  let .arrayIndex readArrayId readIndexId := readNode.form | throw (IO.userError "swept read form")
  let element ← observeReadAt source binder elementId .word "element"
  let literal ← observeNode source literalNode (TypeSystem.Ty.array .word)
  let ⟨literalForm⟩ ← observed (literal.node.form = .arrayLiteral .word [element.node.id]) "swept literalForm"
  let differenceLeft ← observeReadAt source binder differenceLeftId .word "difference left"
  let differenceRight ← observeReadAt source binder differenceRightId .word "difference right"
  let difference ← observeOperation source differenceLeft.node.id .subtract differenceRight.node.id .word
    differenceNode
  let start ← observeBoolLiteral source true startNode "start"
  let restart ← observeBoolLiteral source true restartNode "restart"
  let assignedKey ← observeReadAt source zero assignedKeyId .word "assignment key"
  let assignedValue ← observeReadAt source binder assignedValueId .word "assignment value"
  let flipKey ← observeReadAt source zero flipKeyId .word "flip key"
  let test ← observeReadAt source go testId .bool "test"
  let addedKey ← observeReadAt source zero addedKeyId .word "compound key"
  let addedValue ← observeReadAt source binder addedValueId .word "compound value"
  let stepped ← observeReadAt source again steppedId .bool "stepped"
  let stop ← observeBoolLiteral source false stopNode "stop"
  let readArray ← observeReadAt source array readArrayId (TypeSystem.Ty.array .word) "read array"
  let readIndex ← observeReadAt source zero readIndexId .word "read index"
  let read ← observeNode source readNode .word
  let ⟨readForm⟩ ← observed (read.node.form = .arrayIndex readArray.node.id readIndex.node.id) "swept readForm"
  let ⟨inputs⟩ ← observed (source.inputs = [binder]) "swept inputs"
  let ⟨roots⟩ ← observed (source.roots = [.statement arrayDeclared.id, .statement zeroDeclared.id,
    .statement loop.id, .statement returned.id]) "swept roots shape"
  let ⟨arrayDeclaredFound⟩ ← observed (source.lookupStatement? arrayDeclared.id = some arrayDeclared)
    "swept arrayDeclaredFound"
  let ⟨zeroDeclaredFound⟩ ← observed (source.lookupStatement? zeroDeclared.id = some zeroDeclared)
    "swept zeroDeclaredFound"
  let ⟨loopFound⟩ ← observed (source.lookupStatement? loop.id = some loop) "swept loopFound"
  let ⟨returnedFound⟩ ← observed (source.lookupStatement? returned.id = some returned) "swept returnedFound"
  let ⟨arrayDeclaredForm⟩ ← observed (arrayDeclared.form = .letDecl array (some literal.node.id))
    "swept arrayDeclaredForm"
  let ⟨zeroDeclaredForm⟩ ← observed (zeroDeclared.form = .letDecl zero (some difference.node.id))
    "swept zeroDeclaredForm"
  let ⟨loopForm⟩ ← observed (loop.form = .forLoop
    [.letDecl go (some start.node.id), .letDecl again (some restart.node.id),
      .assignValue assignedResolution .equal assignedValue.node.id, .assignBitNot flipResolution]
    test.node.id
    [.assignValue addedResolution .add addedValue.node.id, .assignValue steppedResolution .equal stepped.node.id,
      .assignValue stoppedResolution .equal stop.node.id] []) "swept loopForm"
  let ⟨assignedRoot⟩ ← observed (assignedResolution.target.root = array.id) "swept assignedRoot"
  let ⟨assignedProjections⟩ ← observed (assignedResolution.target.projections = [.element assignedKey.node.id])
    "swept assignedProjections"
  let ⟨assignedTargetType⟩ ← observed (assignedResolution.target.type = .word) "swept assignedTargetType"
  let ⟨flipRoot⟩ ← observed (flipResolution.target.root = array.id) "swept flipRoot"
  let ⟨flipProjections⟩ ← observed (flipResolution.target.projections = [.element flipKey.node.id])
    "swept flipProjections"
  let ⟨flipTargetType⟩ ← observed (flipResolution.target.type = .word) "swept flipTargetType"
  let ⟨addedRoot⟩ ← observed (addedResolution.target.root = array.id) "swept addedRoot"
  let ⟨addedProjections⟩ ← observed (addedResolution.target.projections = [.element addedKey.node.id])
    "swept addedProjections"
  let ⟨addedTargetType⟩ ← observed (addedResolution.target.type = .word) "swept addedTargetType"
  let ⟨steppedRoot⟩ ← observed (steppedResolution.target.root = go.id) "swept steppedRoot"
  let ⟨steppedProjections⟩ ← observed (steppedResolution.target.projections = []) "swept steppedProjections"
  let ⟨steppedTargetType⟩ ← observed (steppedResolution.target.type = .bool) "swept steppedTargetType"
  let ⟨stoppedRoot⟩ ← observed (stoppedResolution.target.root = again.id) "swept stoppedRoot"
  let ⟨stoppedProjections⟩ ← observed (stoppedResolution.target.projections = []) "swept stoppedProjections"
  let ⟨stoppedTargetType⟩ ← observed (stoppedResolution.target.type = .bool) "swept stoppedTargetType"
  let ⟨returnedForm⟩ ← observed (returned.form = .returnStmt (some read.node.id)) "swept returnedForm"
  return ⟨binder, array, zero, go, again, arrayDeclared, zeroDeclared, loop, returned, assignedResolution,
    flipResolution, addedResolution, steppedResolution, stoppedResolution, inputs, roots, arrayDeclaredFound,
    zeroDeclaredFound, loopFound, returnedFound, element, literal, literalForm, arrayDeclaredForm, differenceLeft,
    differenceRight, difference, zeroDeclaredForm, start, restart, assignedKey, assignedValue, flipKey, test,
    addedKey, addedValue, stepped, stop, loopForm, assignedRoot, assignedProjections, assignedTargetType, flipRoot,
    flipProjections, flipTargetType, addedRoot, addedProjections, addedTargetType, steppedRoot, steppedProjections,
    steppedTargetType, stoppedRoot, stoppedProjections, stoppedTargetType, readArray, readIndex, read, readForm,
    returnedForm⟩

/-- `swept`'s body with its signature and binder facts: its locals are monomorphic, owned by the row and distinct
from each other. -/
structure SweptShape (function : CheckedFunction) (signature : ProgramFunctionSignature) where
  parts : SweptParts function.typedBody
  parameters : signature.scheme.parameters = []
  inputTypes : signature.parameterTypes = [.word]
  returns : signature.returnTypes = [.word]
  binderRequirements : parts.binder.schemeRequirements = []
  array : LocalBinder function.typedBody.owner parts.binder parts.array (TypeSystem.Ty.array .word)
  zero : LocalBinder function.typedBody.owner parts.binder parts.zero .word
  go : LocalBinder function.typedBody.owner parts.binder parts.go .bool
  again : LocalBinder function.typedBody.owner parts.binder parts.again .bool
  zeroArray : parts.zero.id ≠ parts.array.id
  goArray : parts.go.id ≠ parts.array.id
  goZero : parts.go.id ≠ parts.zero.id
  againArray : parts.again.id ≠ parts.array.id
  againZero : parts.again.id ≠ parts.zero.id
  againGo : parts.again.id ≠ parts.go.id
  arrayDeclaredType : parts.arrayDeclared.type = .unit
  zeroDeclaredType : parts.zeroDeclared.type = .unit
  loopType : parts.loop.type = .unit
  returnedType : parts.returned.type = .word
  assignedRequirements : parts.assignedResolution.requirements = []
  flipRequirements : parts.flipResolution.requirements = []
  addedRequirements : parts.addedResolution.requirements = []
  steppedRequirements : parts.steppedResolution.requirements = []
  stoppedRequirements : parts.stoppedResolution.requirements = []

theorem SweptShape.statementTyping {function : CheckedFunction} {signature : ProgramFunctionSignature}
    (shape : SweptShape function signature) (signatures : ProgramSignatures) :
    CheckedBodyStatementsHaveType signatures signature function := by
  intro statements roots
  have same : statements = [shape.parts.arrayDeclared.id, shape.parts.zeroDeclared.id, shape.parts.loop.id,
      shape.parts.returned.id] :=
    statementRoots_injective (roots.symm.trans shape.parts.roots)
  subst statements
  rw [shape.returns]
  let facts : StatementFacts := {type := .word, hasValue := true, sawReturn := true, control := .returned}
  let ordinary : StatementFacts := {type := .unit, hasValue := false, sawReturn := false, control := .ordinary .unit}
  refine ⟨BodyFacts.cons ordinary (BodyFacts.cons ordinary (BodyFacts.cons ordinary (BodyFacts.singleton facts))),
    rfl, ?_⟩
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
    have array : TypeAdmissible lexical (TypeSystem.Ty.array .word) := ⟨binders, .array (.builtin .word)⟩
    -- `let a: word[] = [value];`
    have literalTyped := shape.parts.literal.ordinary array (by
      rw [shape.parts.literalForm]
      exact .arrayLiteral word (.cons (shape.parts.element.typed scheme shape.binderRequirements word
        head.local_self head.local_scheme_requirements_self) (.nil _)))
    let arrayLocals := lexical.withLocal shape.parts.array.id shape.parts.array.scheme
      shape.parts.array.schemeRequirements
    have arrayExtended : BinderExtends function.typedBody.owner lexical shape.parts.array arrayLocals :=
      shape.array.extends head array
    have arrayDeclaredTyped : StatementHasType function.typedBody ⟨.word, 0⟩ lexical shape.parts.arrayDeclared.id
        arrayLocals ordinary := by
      apply StatementHasType.letInitialized (lookupStatement?_sound shape.parts.arrayDeclaredFound)
        shape.parts.arrayDeclaredForm
      · simpa only [shape.array.scheme, TypeSystem.Scheme.mono] using literalTyped
      · rw [shape.array.scheme]; rfl
      · rw [shape.array.scheme]; rfl
      · exact arrayExtended
      · exact shape.arrayDeclaredType
    -- `let zero: word = value - value;`
    have arrayWord : TypeAdmissible arrayLocals .word := ⟨binders, .builtin .word⟩
    have valueAtArray : arrayLocals.LocalLookup shape.parts.binder.id shape.parts.binder.scheme :=
      .tail shape.array.distinct head.local_self
    have valueRequirementsAtArray :
        arrayLocals.LocalSchemeRequirementsLookup shape.parts.binder.id shape.parts.binder.schemeRequirements :=
      .tail shape.array.distinct head.local_scheme_requirements_self
    have differenceTyped := shape.parts.difference.typed arrayWord
      (shape.parts.differenceLeft.typed scheme shape.binderRequirements arrayWord valueAtArray
        valueRequirementsAtArray)
      (shape.parts.differenceRight.typed scheme shape.binderRequirements arrayWord valueAtArray
        valueRequirementsAtArray)
      (.wordArithmetic .subtract)
    let zeroLocals := arrayLocals.withLocal shape.parts.zero.id shape.parts.zero.scheme
      shape.parts.zero.schemeRequirements
    have zeroExtended : BinderExtends function.typedBody.owner arrayLocals shape.parts.zero zeroLocals := by
      apply BinderExtends.intro
      · exact {
          owned := shape.zero.owned
          scheme := shape.zero.scheme.symm ▸ SchemeWellFormed.monoAdmissible arrayWord
          quantified_fresh := by rw [shape.zero.scheme]; simp [SchemeQuantifiersFresh, TypeSystem.Scheme.mono]
          monomorphic_requirements_empty := fun _ => shape.zero.requirements }
      · cases head
        simp [arrayLocals, LocalFresh, Context.withLocal, checkedBodyContext, declarationContext,
          Context.ofSignatures, Context.forDeclaration, Context.withAssumptions, Context.withSolvedRequirements,
          Context.withResidualTypeVariables, shape.zeroArray, shape.zero.distinct]
    have zeroDeclaredTyped : StatementHasType function.typedBody ⟨.word, 0⟩ arrayLocals shape.parts.zeroDeclared.id
        zeroLocals ordinary := by
      apply StatementHasType.letInitialized (lookupStatement?_sound shape.parts.zeroDeclaredFound)
        shape.parts.zeroDeclaredForm
      · simpa only [shape.zero.scheme, TypeSystem.Scheme.mono] using differenceTyped
      · rw [shape.zero.scheme]; rfl
      · rw [shape.zero.scheme]; rfl
      · exact zeroExtended
      · exact shape.zeroDeclaredType
    -- The loop's initializer declares `go` and `again`.
    have zeroBool : TypeAdmissible zeroLocals .bool := ⟨binders, .builtin .bool⟩
    let goLocals := zeroLocals.withLocal shape.parts.go.id shape.parts.go.scheme shape.parts.go.schemeRequirements
    have goExtended : BinderExtends function.typedBody.owner zeroLocals shape.parts.go goLocals := by
      apply BinderExtends.intro
      · exact {
          owned := shape.go.owned
          scheme := shape.go.scheme.symm ▸ SchemeWellFormed.monoAdmissible zeroBool
          quantified_fresh := by rw [shape.go.scheme]; simp [SchemeQuantifiersFresh, TypeSystem.Scheme.mono]
          monomorphic_requirements_empty := fun _ => shape.go.requirements }
      · cases head
        simp [zeroLocals, arrayLocals, LocalFresh, Context.withLocal, checkedBodyContext, declarationContext,
          Context.ofSignatures, Context.forDeclaration, Context.withAssumptions, Context.withSolvedRequirements,
          Context.withResidualTypeVariables, shape.goZero, shape.goArray, shape.go.distinct]
    have goBool : TypeAdmissible goLocals .bool := ⟨binders, .builtin .bool⟩
    let loopLocals := goLocals.withLocal shape.parts.again.id shape.parts.again.scheme
      shape.parts.again.schemeRequirements
    have againExtended : BinderExtends function.typedBody.owner goLocals shape.parts.again loopLocals := by
      apply BinderExtends.intro
      · exact {
          owned := shape.again.owned
          scheme := shape.again.scheme.symm ▸ SchemeWellFormed.monoAdmissible goBool
          quantified_fresh := by rw [shape.again.scheme]; simp [SchemeQuantifiersFresh, TypeSystem.Scheme.mono]
          monomorphic_requirements_empty := fun _ => shape.again.requirements }
      · cases head
        simp [goLocals, zeroLocals, arrayLocals, LocalFresh, Context.withLocal, checkedBodyContext,
          declarationContext, Context.ofSignatures, Context.forDeclaration, Context.withAssumptions,
          Context.withSolvedRequirements, Context.withResidualTypeVariables, shape.againGo, shape.againZero,
          shape.againArray, shape.again.distinct]
    -- The loop's context: lookups of the parameter and of the four locals.
    have loopWord : TypeAdmissible loopLocals .word := ⟨binders, .builtin .word⟩
    have loopBool : TypeAdmissible loopLocals .bool := ⟨binders, .builtin .bool⟩
    have loopArray : TypeAdmissible loopLocals (TypeSystem.Ty.array .word) := ⟨binders, .array (.builtin .word)⟩
    have valueAtLoop : loopLocals.LocalLookup shape.parts.binder.id shape.parts.binder.scheme :=
      .tail shape.again.distinct (.tail shape.go.distinct (.tail shape.zero.distinct valueAtArray))
    have valueRequirementsAtLoop :
        loopLocals.LocalSchemeRequirementsLookup shape.parts.binder.id shape.parts.binder.schemeRequirements :=
      .tail shape.again.distinct (.tail shape.go.distinct (.tail shape.zero.distinct valueRequirementsAtArray))
    have arrayAtLoop : loopLocals.LocalLookup shape.parts.array.id shape.parts.array.scheme :=
      .tail shape.againArray (.tail shape.goArray (.tail shape.zeroArray arrayExtended.local_self))
    have zeroAtLoop : loopLocals.LocalLookup shape.parts.zero.id shape.parts.zero.scheme :=
      .tail shape.againZero (.tail shape.goZero zeroExtended.local_self)
    have zeroRequirementsAtLoop :
        loopLocals.LocalSchemeRequirementsLookup shape.parts.zero.id shape.parts.zero.schemeRequirements :=
      .tail shape.againZero (.tail shape.goZero zeroExtended.local_scheme_requirements_self)
    have goAtLoop : loopLocals.LocalLookup shape.parts.go.id shape.parts.go.scheme :=
      .tail shape.againGo goExtended.local_self
    have goRequirementsAtLoop :
        loopLocals.LocalSchemeRequirementsLookup shape.parts.go.id shape.parts.go.schemeRequirements :=
      .tail shape.againGo goExtended.local_scheme_requirements_self
    have readValue := fun (read : Read function.typedBody shape.parts.binder .word) =>
      read.typed scheme shape.binderRequirements loopWord valueAtLoop valueRequirementsAtLoop
    have readZero := fun (read : Read function.typedBody shape.parts.zero .word) =>
      read.typed shape.zero.scheme shape.zero.requirements loopWord zeroAtLoop zeroRequirementsAtLoop
    -- `a[zero]` is a `word` place at the loop's context.
    have writable : WritableLocal loopLocals shape.parts.array.id (TypeSystem.Ty.array .word) :=
      .intro arrayAtLoop (shape.array.scheme.symm ▸ SchemeWellFormed.monoAdmissible loopArray)
        (by rw [shape.array.scheme]; rfl) (by rw [shape.array.scheme]; rfl)
    have place : ∀ {resolution : AssignmentResolution} {key : ExpressionId},
        resolution.target.root = shape.parts.array.id → resolution.target.projections = [.element key] →
        resolution.target.type = .word → ExpressionHasType function.typedBody loopLocals key .word →
        SourcePlaceHasType function.typedBody loopLocals resolution.target .word := by
      intro resolution key root projections type keyTyped
      refine .intro (rootType := TypeSystem.Ty.array .word) (by rw [root]; exact writable) ?_ type
      rw [projections]
      exact .element keyTyped (.nil _)
    -- `let go: bool = true, let again: bool = true, a[zero] = value, a[zero] ~=`
    have initialTyped : ForItemsHaveType function.typedBody ⟨.word, 0⟩ zeroLocals
        [.letDecl shape.parts.go (some shape.parts.start.node.id),
          .letDecl shape.parts.again (some shape.parts.restart.node.id),
          .assignValue shape.parts.assignedResolution .equal shape.parts.assignedValue.node.id,
          .assignBitNot shape.parts.flipResolution] loopLocals :=
      .cons (.letInitialized (by simpa only [shape.go.scheme, TypeSystem.Scheme.mono] using
          shape.parts.start.typed zeroBool) (by rw [shape.go.scheme]; rfl) (by rw [shape.go.scheme]; rfl)
          goExtended)
        (.cons (.letInitialized (by simpa only [shape.again.scheme, TypeSystem.Scheme.mono] using
            shape.parts.restart.typed goBool) (by rw [shape.again.scheme]; rfl) (by rw [shape.again.scheme]; rfl)
            againExtended)
          (.cons (.assignValue (.equal (place shape.parts.assignedRoot shape.parts.assignedProjections
              shape.parts.assignedTargetType (readZero shape.parts.assignedKey)) (readValue shape.parts.assignedValue)
              shape.assignedRequirements))
            (.cons (.assignBitNot (.intro (place shape.parts.flipRoot shape.parts.flipProjections
                shape.parts.flipTargetType (readZero shape.parts.flipKey)) .word shape.flipRequirements))
              (.nil _ _))))
    -- `go`
    have testTyped := shape.parts.test.typed shape.go.scheme shape.go.requirements loopBool goAtLoop
      goRequirementsAtLoop
    -- `a[zero] += value, go = again, again = false`
    have goWritable : WritableLocal loopLocals shape.parts.steppedResolution.target.root .bool := by
      rw [shape.parts.steppedRoot]
      exact .intro goAtLoop (shape.go.scheme.symm ▸ SchemeWellFormed.monoAdmissible loopBool)
        (by rw [shape.go.scheme]; rfl) (by rw [shape.go.scheme]; rfl)
    have againWritable : WritableLocal loopLocals shape.parts.stoppedResolution.target.root .bool := by
      rw [shape.parts.stoppedRoot]
      exact .intro againExtended.local_self (shape.again.scheme.symm ▸ SchemeWellFormed.monoAdmissible loopBool)
        (by rw [shape.again.scheme]; rfl) (by rw [shape.again.scheme]; rfl)
    have steppedTyped := shape.parts.stepped.typed shape.again.scheme shape.again.requirements loopBool
      againExtended.local_self againExtended.local_scheme_requirements_self
    have postTyped : ForItemsHaveType function.typedBody (ControlContext.enterLoop ⟨.word, 0⟩) loopLocals
        [.assignValue shape.parts.addedResolution .add shape.parts.addedValue.node.id,
          .assignValue shape.parts.steppedResolution .equal shape.parts.stepped.node.id,
          .assignValue shape.parts.stoppedResolution .equal shape.parts.stop.node.id] loopLocals :=
      .cons (.assignValue (.wordCompound .add (place shape.parts.addedRoot shape.parts.addedProjections
          shape.parts.addedTargetType (readZero shape.parts.addedKey)) (readValue shape.parts.addedValue)
          shape.addedRequirements))
        (.cons (.assignValue (.equal (.intro goWritable (by rw [shape.parts.steppedProjections]; exact .nil _)
            shape.parts.steppedTargetType) steppedTyped shape.steppedRequirements))
          (.cons (.assignValue (.equal (.intro againWritable (by rw [shape.parts.stoppedProjections]; exact .nil _)
              shape.parts.stoppedTargetType) (shape.parts.stop.typed loopBool) shape.stoppedRequirements))
            (.nil _ _)))
    have loopTyped : StatementHasType function.typedBody ⟨.word, 0⟩ zeroLocals shape.parts.loop.id zeroLocals
        ordinary :=
      .forLoop (lookupStatement?_sound shape.parts.loopFound) shape.parts.loopForm initialTyped testTyped
        (.nil _ _) postTyped shape.loopType
    -- `return a[zero];`
    have zeroWord : TypeAdmissible zeroLocals .word := ⟨binders, .builtin .word⟩
    have zeroArrayType : TypeAdmissible zeroLocals (TypeSystem.Ty.array .word) := ⟨binders, .array (.builtin .word)⟩
    have readArrayTyped := shape.parts.readArray.typed shape.array.scheme shape.array.requirements zeroArrayType
      (.tail shape.zeroArray arrayExtended.local_self)
      (.tail shape.zeroArray arrayExtended.local_scheme_requirements_self)
    have readIndexTyped := shape.parts.readIndex.typed shape.zero.scheme shape.zero.requirements zeroWord
      zeroExtended.local_self zeroExtended.local_scheme_requirements_self
    have readTyped := shape.parts.read.ordinary zeroWord (by
      rw [shape.parts.readForm]
      exact .arrayIndex readArrayTyped (.array .word) readIndexTyped .word)
    exact ⟨_, .cons arrayDeclaredTyped (.cons zeroDeclaredTyped (.cons loopTyped (.singleton
      (.returnValue (lookupStatement?_sound shape.parts.returnedFound) shape.parts.returnedForm readTyped
        shape.returnedType))))⟩

def observeSwept (function : CheckedFunction) (signature : ProgramFunctionSignature) :
    IO (SweptShape function signature) := do
  let parts ← observeSweptParts function.typedBody
  let owner := function.typedBody.owner
  let ⟨parameters⟩ ← observed (signature.scheme.parameters = []) "swept parameters"
  let ⟨inputTypes⟩ ← observed (signature.parameterTypes = [.word]) "swept inputTypes"
  let ⟨returns⟩ ← observed (signature.returnTypes = [.word]) "swept returns"
  let ⟨binderRequirements⟩ ← observed (parts.binder.schemeRequirements = []) "swept binderRequirements"
  let ⟨array⟩ ← observeLocalBinder owner parts.binder parts.array (TypeSystem.Ty.array .word) "swept a"
  let ⟨zero⟩ ← observeLocalBinder owner parts.binder parts.zero .word "swept zero"
  let ⟨go⟩ ← observeLocalBinder owner parts.binder parts.go .bool "swept go"
  let ⟨again⟩ ← observeLocalBinder owner parts.binder parts.again .bool "swept again"
  let ⟨zeroArray⟩ ← observed (parts.zero.id ≠ parts.array.id) "swept zeroArray"
  let ⟨goArray⟩ ← observed (parts.go.id ≠ parts.array.id) "swept goArray"
  let ⟨goZero⟩ ← observed (parts.go.id ≠ parts.zero.id) "swept goZero"
  let ⟨againArray⟩ ← observed (parts.again.id ≠ parts.array.id) "swept againArray"
  let ⟨againZero⟩ ← observed (parts.again.id ≠ parts.zero.id) "swept againZero"
  let ⟨againGo⟩ ← observed (parts.again.id ≠ parts.go.id) "swept againGo"
  let ⟨arrayDeclaredType⟩ ← observed (parts.arrayDeclared.type = .unit) "swept arrayDeclaredType"
  let ⟨zeroDeclaredType⟩ ← observed (parts.zeroDeclared.type = .unit) "swept zeroDeclaredType"
  let ⟨loopType⟩ ← observed (parts.loop.type = .unit) "swept loopType"
  let ⟨returnedType⟩ ← observed (parts.returned.type = .word) "swept returnedType"
  let ⟨assignedRequirements⟩ ← observed (parts.assignedResolution.requirements = []) "swept assignedRequirements"
  let ⟨flipRequirements⟩ ← observed (parts.flipResolution.requirements = []) "swept flipRequirements"
  let ⟨addedRequirements⟩ ← observed (parts.addedResolution.requirements = []) "swept addedRequirements"
  let ⟨steppedRequirements⟩ ← observed (parts.steppedResolution.requirements = []) "swept steppedRequirements"
  let ⟨stoppedRequirements⟩ ← observed (parts.stoppedResolution.requirements = []) "swept stoppedRequirements"
  return ⟨parts, parameters, inputTypes, returns, binderRequirements, array, zero, go, again, zeroArray, goArray,
    goZero, againArray, againZero, againGo, arrayDeclaredType, zeroDeclaredType, loopType, returnedType,
    assignedRequirements, flipRequirements, addedRequirements, steppedRequirements, stoppedRequirements⟩

/-- The declarative typing of the complete checked program. -/
def observeWellFormed {program : CheckedProgram}
    (checked : checkProgram workspace options.checkingFuel = .ok program) :
    IO (PLift (ProgramWellFormed (Program.ofChecked program))) := do
  match functions : program.functions, signatures : program.signatures.functions with
  | [sweptFunction], [sweptSignature] =>
    let sweptShape ← observeSwept sweptFunction sweptSignature
    let ⟨methods⟩ ← observed (program.methods = []) "swept methods"
    let deep : CheckedProgramBodiesHaveStatementTyping program options.checkingFuel := {
      functions := by
        intro actual member candidate candidateMember _
        simp only [functions, List.mem_singleton] at member
        simp only [signatures, List.mem_singleton] at candidateMember
        subst member candidateMember
        exact sweptShape.statementTyping program.signatures
      methods := by intro method member; simp only [methods, List.not_mem_nil] at member
      builtinMethods := builtinMethodStatementTyping_vacuous (.inl methods) }
    return ⟨programWellFormed_ofCheckProgram_statements checked deep⟩
  | _, _ => throw (IO.userError "swept declaration count")

end Tests.SourceCoreAcceptedHeaderWrites
end

section
/-! The accepted-body public theorems at the call root, for the family of the planned instantiations. Runtime
checks place every expression node of `swept` among the nested sites at the regime of the route with lambdas,
given that the family admits every planned instantiation and that no binding of the local inventory has a
materialized instance; the row passes the whole-row checks and the node-level decision; and its statement list
has a supported shape, whose `for` headers write to one element of `a`. The complete inventory turns it into the
one row of a family of lambda rows, and `reached_of_lambda_family` gives the body's meaning at its reached
expressions, the headers' element writes' index and right side among them, so the call root's `_reached` twins
apply at the first public call of `swept` in both directions at the root's own staged scope: the reflection at
every native completion, and the output and sufficiency theorems at every staged trace, among them the trace the
reflection reconstructs. No Source execution is lifted. -/
set_option autoImplicit false
set_option Elab.async false
namespace Tests.SourceCoreAcceptedHeaderWrites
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
structure AcceptedSwept (selected : SelectedInventory whole row) (word : Word)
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
theorem AcceptedSwept.round_trip {selected : SelectedInventory whole row} {word : Word}
    {started : Started fixture row.original.key [.word word]} (accepted : AcceptedSwept selected word started)
    {fuel : Nat} {value : Value} {finalStore : Store}
    (completed : accepted.start.checkpoint.NativeDone fuel value finalStore) :
    ∃ (again : Value) (againStore : Store) (required : Nat),
      ∀ fuel, required ≤ fuel → accepted.start.checkpoint.NativeDone fuel again againStore := by
  obtain ⟨size, environment, bound, finalContext, outcome, after, allocated, staged, _result⟩ :=
    accepted.reflects fuel value finalStore completed
  exact accepted.native size environment bound finalContext outcome after allocated staged

/-- Every premise is an original checked or static observation, a runtime check of the program's row, the plan's
admission of the planned instantiations, the inventory's empty instances, or an actual public start. The body's
meaning at its reached expressions, the header writes' index and right side included, comes from the family of
the checked rows at the regime of the route with lambdas, `lambdaRegime`, passed by name. -/
theorem accepted_swept (selected : SelectedInventory whole row) {called : DeclarationInstantiation → Prop}
    (calls : LambdaCallRows fixture called fixture.recipe.compiled.indexed.base.functions)
    (covers : CoversPlan fixture.recipe.compiled.indexed.base.plan called)
    (empty : InstancesEmpty fixture.recipe.compiled.indexed.base.locals) (word : Word)
    (wellFormed : ProgramWellFormed (Program.ofChecked fixture.recipe.compiled.sourceProgram))
    (started : Started fixture row.original.key [.word word])
    (callableProfile : fixture.recipe.compiled.compatible.checked.catalog.callableContracts = true)
    {binder : TypedBinder} (inputs : row.original.function.typedBody.inputs = [binder])
    (scheme : binder.scheme = .mono .word) :
    Nonempty (AcceptedSwept selected word started) := by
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

/-- The whole-row checks C1 to C5 of every row of a list. -/
def observeWhole : (functions : List SourceCoreGeneralFunctions.Function) →
    IO (PLift (∀ named ∈ functions,
      CellAwareInvocationAcceptedLambdaChecks.Whole (CallableIndexedNamedGeneration.source named)))
  | [] => pure ⟨fun _ member => by cases member⟩
  | named :: rest => do
    let some ⟨head⟩ := CellAwareInvocationAcceptedLambdaChecks.whole? (CallableIndexedNamedGeneration.source named)
      | throw (IO.userError "swept row outside the whole-row checks")
    let ⟨tail⟩ ← observeWhole rest
    return ⟨fun other member => by
      rcases List.mem_cons.mp member with same | member
      · subst same
        exact head
      · exact tail other member⟩

/-- The receipts that the runtime checks observe: the compiled program, its cache, the inventory's empty
instances, the row's checks for the family of the planned instantiations, its whole-row checks, the program
typing and the callable profile. -/
structure Observed where
  fixture : CompiledFixture workspace options
  cache : ObservedCache fixture fixture.recipe.compiled.indexed.base.functions
  empty : InstancesEmpty fixture.recipe.compiled.indexed.base.locals
  calls : LambdaCallRows fixture (Tests.SourceCoreAcceptedIndirect.Planned fixture.recipe.compiled.indexed.base.plan)
    fixture.recipe.compiled.indexed.base.functions
  whole : ∀ named ∈ fixture.recipe.compiled.indexed.base.functions,
    CellAwareInvocationAcceptedLambdaChecks.Whole (CallableIndexedNamedGeneration.source named)
  wellFormed : ProgramWellFormed (Program.ofChecked fixture.recipe.compiled.sourceProgram)
  callableProfile : fixture.recipe.compiled.compatible.checked.catalog.callableContracts = true

def observe : IO Observed := do
  let fixture ← compileFixture workspace options
  let cache ← observeCache fixture fixture.recipe.compiled.indexed.base.functions
  let ⟨empty⟩ ← observed (InstancesEmpty fixture.recipe.compiled.indexed.base.locals) "swept empty instances"
  let calls ← observeLambdaCallRows fixture
    (Tests.SourceCoreAcceptedIndirect.Planned fixture.recipe.compiled.indexed.base.plan)
    (Tests.SourceCoreAcceptedIndirect.Planned.covers fixture.recipe.compiled.indexed.base.plan) empty
    fixture.recipe.compiled.indexed.base.functions
  let ⟨whole⟩ ← observeWhole fixture.recipe.compiled.indexed.base.functions
  let ⟨wellFormed⟩ ← observeWellFormed fixture.checked
  let ⟨callableProfile⟩ ← observed (fixture.recipe.compiled.compatible.checked.catalog.callableContracts = true)
    "swept actual callable profile"
  return ⟨fixture, cache, empty, calls, whole, wellFormed, callableProfile⟩

namespace AcceptedSweptRuntime

/-- The words at which `swept` is called. -/
def words : List Word := [Word.zero, Word.ofNatModulo 1, Word.ofNatModulo 2, Word.ofNatModulo 7, Word.maximum]

/-- `swept`'s word at an argument: `a[zero]` is the argument, then its complement, then that plus the argument
after each of the two iterations, modulo 2^256. -/
def expected (word : Word) : Word :=
  (word.bitNot.add word).add word

/-- At `swept`, the first public call at each word. Each call starts a fresh actual session; the plan is
kernel-checked against whatever the observed compile, check, row and start receipts are, and the resume runs the
real compiled code, whose word is `expected` of the argument. -/
def run : IO Unit := do
  let observed ← observe
  let row ← observeRow observed.fixture "swept"
  let input ← observeWordInput row.original.function.typedBody
  for word in words do
    let started ← observeStarted observed.fixture row.original.key [.word word]
    have _plan : ∃ (whole : WholeInventory observed.fixture) (selected : SelectedInventory whole row),
        Nonempty (AcceptedSwept selected word started) := by
      obtain ⟨whole⟩ := observed.fixture.inventory observed.cache observed.wellFormed
      obtain ⟨selected⟩ := whole.select row
      exact ⟨whole, selected, accepted_swept selected observed.calls
        (Tests.SourceCoreAcceptedIndirect.Planned.covers _) observed.empty word observed.wellFormed started
        observed.callableProfile input.inputs input.scheme⟩
    let result ← started.call.checkpoint.resumeWithReceipt runOptions.executionFuel runOptions.outputValidationFuel
    match result.val with
    | .succeeded returned =>
      unless returned.value == .word (expected word) do
        throw (IO.userError "accepted header writes output changed")
    | _ => throw (IO.userError "accepted header writes call did not succeed")
  IO.println "ACCEPTED_HEADER_WRITES_PUBLIC_PASS: swept (a[zero] = value, a[zero] ~= and a[zero] += value in the \
    headers of a for loop that runs twice) at 0, 1, 2, 7 and 2^256-1, by reached_of_lambda_family"

end AcceptedSweptRuntime

end Tests.SourceCoreAcceptedHeaderWrites
end
