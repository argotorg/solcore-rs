import Solcore.Test.SourceSemantics.CoreLowering.Accepted.HeaderWrites

/-!
# Bodies whose last statement branches and returns, at the accepted-body public root

Six rows take a `word` and return a `word`. Each statement list ends after a block, a conditional or a
match whose branches all return, with no return or final value of its own, as `Covered` and `Shape` admit in a
function of a non-Unit result: `chosen` ends in
`if (value < value * value) { return value; } else { return value + value; }`; `defaulted` ends in a match of the
same condition whose arm `true` returns `value` and whose default returns `value + value`; `copied` ends in a match
of its input with one catch-all binder arm `copy` that returns `copy + copy`, and no default; `blocked` runs a block
that returns `value + value`, and after it a block that returns `value`, which no run reaches. `blockedSquare` runs
`blocked`'s first block and `chosenSquare` `chosen`'s conditional, each followed by `value = value * value;`,
which no run reaches and which could fall through.

Runtime checks place every expression node of each row among the nested sites of the family that admits every
instantiation the plan records, at the regime of the route with lambdas (`lambdaRegime`), given that admission
and an inventory without materialized instances; no row has a lambda site, so the node-level decision is vacuous,
and the rows pass the whole-row checks with C2′ (two of them hold a match, which C2 refuses); and each statement
list has a supported shape, which recognizes the suffix after its statement whose branches return as a branch
body: the empty list, or the assignment of the last two rows. With the complete inventory
the rows make a family of lambda rows, and the call root's `_reached` twins apply at each row's first public call
in both directions at the root's own staged scope, through `reached_of_lambda_family`: the reflection at every
native completion, and the output and sufficiency theorems at every staged trace, among them the one the
reflection reconstructs, so no Source execution is lifted. The words are 0, 1, 2, 7 and 2^256 - 1:
`value < value * value` holds at 2 and 7 only.

Main declarations: `Tests.SourceCoreAcceptedFallthrough.ChosenShape.statementTyping` and its siblings for the
other rows, `Tests.SourceCoreAcceptedFallthrough.accepted_row`,
`Tests.SourceCoreAcceptedFallthrough.AcceptedRow.round_trip` and the runtime check
`Tests.SourceCoreAcceptedFallthrough.AcceptedFallthroughRuntime.run`.
-/

section
/-! The program and the declarative typing of its rows, constructed from checked source observations. Each row's
statements are typed at the context of its parameter; a match arm's pattern binds nothing but `copy`. -/
set_option autoImplicit false
set_option Elab.async false
namespace Tests.SourceCoreAcceptedFallthrough
open Solcore Frontend SourceInference SourceSemantics
open Tests.SourceCoreAcceptedFixture (observed)
open Tests.SourceCoreAcceptedClosures (LocalBinder observeLocalBinder)
open Tests.SourceCoreAcceptedRicher (Assignment Operation observeAssignment observeOperation)
open Tests.SourceCoreNamedBranch (Read observeRead)

def workspace : Workspace.RawWorkspace := {
  entry := "main.solc", externalLibraries := [], mainSources := [{
    path := "main.solc", content := String.intercalate "\n" [
      "pragma solcore;",
      "function chosen(value: word) returns (word) {",
      "  if (value < value * value) { return value; } else { return value + value; }",
      "}",
      "function defaulted(value: word) returns (word) {",
      "  match (value < value * value) { case true { return value; } default { return value + value; } }",
      "}",
      "function copied(value: word) returns (word) {",
      "  match (value) { case copy { return copy + copy; } }",
      "}",
      "function blocked(value: word) returns (word) {",
      "  { return value + value; }",
      "  { return value; }",
      "}",
      "function blockedSquare(value: word) returns (word) {",
      "  { return value + value; }",
      "  value = value * value;",
      "}",
      "function chosenSquare(value: word) returns (word) {",
      "  if (value < value * value) { return value; } else { return value + value; }",
      "  value = value * value;",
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

/-- The read of a local at an expression of a row. -/
def observeReadAt (source : TypedSource) (binder : TypedBinder) (id : ExpressionId) (type : TypeSystem.Ty)
    (label : String) : IO (Read source binder type) := do
  let some node := source.lookupExpression? id | throw (IO.userError s!"fallthrough read {label}")
  observeRead source binder node type

/-- The facts of a return in a `word` function. -/
abbrev returned : StatementFacts := {type := .word, hasValue := true, sawReturn := true, control := .returned}

/-- A `return` of an expression, as the only statement of a branch or a block. -/
structure Return (source : TypedSource) (value : ExpressionId) where
  node : StatementNode
  found : source.lookupStatement? node.id = some node
  form : node.form = .returnStmt (some value)
  type : node.type = .word

def observeReturn (source : TypedSource) (value : ExpressionId) (id : StatementId) (label : String) :
    IO (Return source value) := do
  let some node := source.lookupStatement? id | throw (IO.userError s!"fallthrough {label} return")
  let ⟨found⟩ ← observed (source.lookupStatement? node.id = some node) s!"fallthrough {label} return lookup"
  let ⟨form⟩ ← observed (node.form = .returnStmt (some value)) s!"fallthrough {label} return form"
  let ⟨type⟩ ← observed (node.type = .word) s!"fallthrough {label} return type"
  return ⟨node, found, form, type⟩

theorem Return.typed {source : TypedSource} {value : ExpressionId} (ret : Return source value)
    {context : SourceSemantics.Context} (valueTyped : ExpressionHasType source context value .word) :
    StatementsHaveType source ⟨.word, 0⟩ context [ret.node.id] context (BodyFacts.singleton returned) :=
  .singleton (.returnValue (lookupStatement?_sound ret.found) ret.form valueTyped ret.type)

/-- `value < value * value`, `value` and `value + value` at a row's input. -/
structure Branches (source : TypedSource) (binder : TypedBinder) where
  testLeft : Read source binder .word
  squareLeft : Read source binder .word
  squareRight : Read source binder .word
  square : Operation source squareLeft.node.id .multiply squareRight.node.id .word
  test : Operation source testLeft.node.id .less square.node.id .bool
  kept : Read source binder .word
  sumLeft : Read source binder .word
  sumRight : Read source binder .word
  sum : Operation source sumLeft.node.id .add sumRight.node.id .word

def observeBranches (source : TypedSource) (binder : TypedBinder) (testId keptId sumId : ExpressionId)
    (label : String) : IO (Branches source binder) := do
  let some testNode := source.lookupExpression? testId | throw (IO.userError s!"fallthrough {label} test")
  let .binary testLeftId _ squareId := testNode.form | throw (IO.userError s!"fallthrough {label} test form")
  let some squareNode := source.lookupExpression? squareId | throw (IO.userError s!"fallthrough {label} square")
  let .binary squareLeftId _ squareRightId := squareNode.form
    | throw (IO.userError s!"fallthrough {label} square form")
  let some sumNode := source.lookupExpression? sumId | throw (IO.userError s!"fallthrough {label} sum")
  let .binary sumLeftId _ sumRightId := sumNode.form | throw (IO.userError s!"fallthrough {label} sum form")
  let testLeft ← observeReadAt source binder testLeftId .word s!"{label} test left"
  let squareLeft ← observeReadAt source binder squareLeftId .word s!"{label} square left"
  let squareRight ← observeReadAt source binder squareRightId .word s!"{label} square right"
  let square ← observeOperation source squareLeft.node.id .multiply squareRight.node.id .word squareNode
  let test ← observeOperation source testLeft.node.id .less square.node.id .bool testNode
  let kept ← observeReadAt source binder keptId .word s!"{label} kept"
  let sumLeft ← observeReadAt source binder sumLeftId .word s!"{label} sum left"
  let sumRight ← observeReadAt source binder sumRightId .word s!"{label} sum right"
  let sum ← observeOperation source sumLeft.node.id .add sumRight.node.id .word sumNode
  return ⟨testLeft, squareLeft, squareRight, square, test, kept, sumLeft, sumRight, sum⟩

/-- The three expressions are typed where the input is a `word` local. -/
theorem Branches.typed {source : TypedSource} {binder : TypedBinder} (parts : Branches source binder)
    {context : SourceSemantics.Context} (scheme : binder.scheme = .mono .word)
    (requirements : binder.schemeRequirements = []) (binders : TypeParameterBindersWellFormed context)
    (lookup : context.LocalLookup binder.id binder.scheme)
    (localRequirements : context.LocalSchemeRequirementsLookup binder.id binder.schemeRequirements) :
    ExpressionHasType source context parts.test.node.id .bool ∧
      ExpressionHasType source context parts.kept.node.id .word ∧
      ExpressionHasType source context parts.sum.node.id .word := by
  have word : TypeAdmissible context .word := ⟨binders, .builtin .word⟩
  have bool : TypeAdmissible context .bool := ⟨binders, .builtin .bool⟩
  have read := fun (read : Read source binder .word) => read.typed scheme requirements word lookup localRequirements
  exact ⟨parts.test.typed bool (read parts.testLeft)
      (parts.square.typed word (read parts.squareLeft) (read parts.squareRight) (.wordArithmetic .multiply))
      (.wordComparison .less),
    read parts.kept, parts.sum.typed word (read parts.sumLeft) (read parts.sumRight) (.wordArithmetic .add)⟩

/-- A row's signature: one `word` parameter, a `word` result and no type parameter. -/
structure WordSignature (function : CheckedFunction) (signature : ProgramFunctionSignature) (binder : TypedBinder) :
    Prop where
  inputs : function.typedBody.inputs = [binder]
  parameters : signature.scheme.parameters = []
  inputTypes : signature.parameterTypes = [.word]
  returns : signature.returnTypes = [.word]
  requirements : binder.schemeRequirements = []

def observeWordSignature (function : CheckedFunction) (signature : ProgramFunctionSignature) (binder : TypedBinder)
    (label : String) : IO (PLift (WordSignature function signature binder)) := do
  let ⟨inputs⟩ ← observed (function.typedBody.inputs = [binder]) s!"{label} inputs"
  let ⟨parameters⟩ ← observed (signature.scheme.parameters = []) s!"{label} parameters"
  let ⟨inputTypes⟩ ← observed (signature.parameterTypes = [.word]) s!"{label} inputTypes"
  let ⟨returns⟩ ← observed (signature.returnTypes = [.word]) s!"{label} returns"
  let ⟨requirements⟩ ← observed (binder.schemeRequirements = []) s!"{label} binderRequirements"
  return ⟨⟨inputs, parameters, inputTypes, returns, requirements⟩⟩

/-- The context of a row's body: its parameter is a `word` local there. -/
theorem WordSignature.context {function : CheckedFunction} {signature : ProgramFunctionSignature}
    {binder : TypedBinder} (facts : WordSignature function signature binder) {signatures : ProgramSignatures}
    {lexical : SourceSemantics.Context}
    (extension : MonoBindersExtend signature.id (checkedBodyContext signatures signature function)
      function.typedBody.inputs signature.parameterTypes lexical) :
    binder.scheme = .mono .word ∧ TypeParameterBindersWellFormed lexical ∧
      lexical.LocalLookup binder.id binder.scheme ∧
      lexical.LocalSchemeRequirementsLookup binder.id binder.schemeRequirements ∧
      BinderExtends signature.id (checkedBodyContext signatures signature function) binder lexical := by
  rw [facts.inputs, facts.inputTypes] at extension
  cases extension with
  | cons scheme head tail =>
    cases tail
    refine ⟨scheme, ?_, head.local_self, head.local_scheme_requirements_self, head⟩
    rw [TypeParameterBindersWellFormed, head.context_fields.2.2.1]
    simp [checkedBodyContext, declarationContext, Context.ofSignatures, Context.forDeclaration,
      Context.withAssumptions, Context.withSolvedRequirements, Context.withResidualTypeVariables, facts.parameters]

/-- `chosen`'s body: the conditional on `value < value * value` whose branches return `value` and
`value + value`. -/
structure ChosenParts (source : TypedSource) where
  binder : TypedBinder
  conditional : StatementNode
  branches : Branches source binder
  thenReturn : Return source branches.kept.node.id
  elseReturn : Return source branches.sum.node.id
  roots : source.roots = [.statement conditional.id]
  found : source.lookupStatement? conditional.id = some conditional
  form : conditional.form = .ifThen branches.test.node.id [thenReturn.node.id] (some [elseReturn.node.id])
  type : conditional.type = .word

def observeChosenParts (source : TypedSource) : IO (ChosenParts source) := do
  let [binder] := source.inputs | throw (IO.userError "chosen input")
  let [.statement conditionalId] := source.roots | throw (IO.userError "chosen roots")
  let some conditional := source.lookupStatement? conditionalId | throw (IO.userError "chosen if")
  let .ifThen testId [thenId] (some [elseId]) := conditional.form | throw (IO.userError "chosen if form")
  let some thenNode := source.lookupStatement? thenId | throw (IO.userError "chosen then")
  let .returnStmt (some keptId) := thenNode.form | throw (IO.userError "chosen then form")
  let some elseNode := source.lookupStatement? elseId | throw (IO.userError "chosen else")
  let .returnStmt (some sumId) := elseNode.form | throw (IO.userError "chosen else form")
  let branches ← observeBranches source binder testId keptId sumId "chosen"
  let thenReturn ← observeReturn source branches.kept.node.id thenId "chosen then"
  let elseReturn ← observeReturn source branches.sum.node.id elseId "chosen else"
  let ⟨roots⟩ ← observed (source.roots = [.statement conditional.id]) "chosen roots shape"
  let ⟨found⟩ ← observed (source.lookupStatement? conditional.id = some conditional) "chosen found"
  let ⟨form⟩ ← observed (conditional.form = .ifThen branches.test.node.id [thenReturn.node.id]
    (some [elseReturn.node.id])) "chosen form"
  let ⟨type⟩ ← observed (conditional.type = .word) "chosen type"
  return ⟨binder, conditional, branches, thenReturn, elseReturn, roots, found, form, type⟩

structure ChosenShape (function : CheckedFunction) (signature : ProgramFunctionSignature) where
  parts : ChosenParts function.typedBody
  facts : WordSignature function signature parts.binder

theorem ChosenShape.statementTyping {function : CheckedFunction} {signature : ProgramFunctionSignature}
    (shape : ChosenShape function signature) (signatures : ProgramSignatures) :
    CheckedBodyStatementsHaveType signatures signature function := by
  intro statements roots
  have same : statements = [shape.parts.conditional.id] :=
    statementRoots_injective (roots.symm.trans shape.parts.roots)
  subst statements
  rw [shape.facts.returns]
  let ifFacts : StatementFacts := {
    type := .word, hasValue := true, sawReturn := true
    control := ControlSummary.returned.branches .returned }
  refine ⟨BodyFacts.singleton ifFacts, rfl, ?_⟩
  intro lexical extension
  obtain ⟨scheme, binders, lookup, localRequirements, _⟩ := shape.facts.context extension
  obtain ⟨testTyped, keptTyped, sumTyped⟩ :=
    shape.parts.branches.typed scheme shape.facts.requirements binders lookup localRequirements
  exact ⟨_, .singleton (.ifWithElse (lookupStatement?_sound shape.parts.found) shape.parts.form testTyped
    (shape.parts.thenReturn.typed keptTyped) (shape.parts.elseReturn.typed sumTyped) shape.parts.type)⟩

def observeChosen (function : CheckedFunction) (signature : ProgramFunctionSignature) :
    IO (ChosenShape function signature) := do
  let parts ← observeChosenParts function.typedBody
  let ⟨facts⟩ ← observeWordSignature function signature parts.binder "chosen"
  return ⟨parts, facts⟩

/-- `defaulted`'s body: the match of `value < value * value` whose arm `true` returns `value` and whose default
returns `value + value`. -/
structure DefaultedParts (source : TypedSource) where
  binder : TypedBinder
  matchNode : StatementNode
  resolution : MatchResolution
  arm : TypedMatchCase
  patternSpan : Syntax.SourceSpan
  branches : Branches source binder
  armReturn : Return source branches.kept.node.id
  defaultReturn : Return source branches.sum.node.id
  roots : source.roots = [.statement matchNode.id]
  found : source.lookupStatement? matchNode.id = some matchNode
  form : matchNode.form = .matchWith resolution
  scrutinee : resolution.scrutinee = branches.test.node.id
  arms : resolution.cases = [arm]
  present : resolution.defaultBody = some [defaultReturn.node.id]
  requirements : resolution.requirements = []
  armBody : arm.body = [armReturn.node.id]
  patternSource : arm.pattern.source = .binder patternSpan "true"
  patternResolution : arm.pattern.resolution = .boolLiteral true
  patternType : arm.pattern.type = .bool
  patternRequirements : arm.pattern.requirements = []
  type : matchNode.type = .word

def observeDefaultedParts (source : TypedSource) : IO (DefaultedParts source) := do
  let [binder] := source.inputs | throw (IO.userError "defaulted input")
  let [.statement matchId] := source.roots | throw (IO.userError "defaulted roots")
  let some matchNode := source.lookupStatement? matchId | throw (IO.userError "defaulted match")
  let .matchWith resolution := matchNode.form | throw (IO.userError "defaulted match form")
  let [arm] := resolution.cases | throw (IO.userError "defaulted single arm")
  let .binder patternSpan _ := arm.pattern.source | throw (IO.userError "defaulted pattern spelling")
  let [armId] := arm.body | throw (IO.userError "defaulted arm body")
  let some [defaultId] := resolution.defaultBody | throw (IO.userError "defaulted default body")
  let some armNode := source.lookupStatement? armId | throw (IO.userError "defaulted arm return")
  let .returnStmt (some keptId) := armNode.form | throw (IO.userError "defaulted arm return form")
  let some defaultNode := source.lookupStatement? defaultId | throw (IO.userError "defaulted default return")
  let .returnStmt (some sumId) := defaultNode.form | throw (IO.userError "defaulted default return form")
  let branches ← observeBranches source binder resolution.scrutinee keptId sumId "defaulted"
  let armReturn ← observeReturn source branches.kept.node.id armId "defaulted arm"
  let defaultReturn ← observeReturn source branches.sum.node.id defaultId "defaulted default"
  let ⟨roots⟩ ← observed (source.roots = [.statement matchNode.id]) "defaulted roots shape"
  let ⟨found⟩ ← observed (source.lookupStatement? matchNode.id = some matchNode) "defaulted found"
  let ⟨form⟩ ← observed (matchNode.form = .matchWith resolution) "defaulted form"
  let ⟨scrutinee⟩ ← observed (resolution.scrutinee = branches.test.node.id) "defaulted scrutinee"
  let ⟨arms⟩ ← observed (resolution.cases = [arm]) "defaulted arms"
  let ⟨present⟩ ← observed (resolution.defaultBody = some [defaultReturn.node.id]) "defaulted present"
  let ⟨requirements⟩ ← observed (resolution.requirements = []) "defaulted requirements"
  let ⟨armBody⟩ ← observed (arm.body = [armReturn.node.id]) "defaulted armBody"
  let ⟨patternSource⟩ ← observed (arm.pattern.source = .binder patternSpan "true") "defaulted patternSource"
  let ⟨patternResolution⟩ ← observed (arm.pattern.resolution = .boolLiteral true) "defaulted patternResolution"
  let ⟨patternType⟩ ← observed (arm.pattern.type = .bool) "defaulted patternType"
  let ⟨patternRequirements⟩ ← observed (arm.pattern.requirements = []) "defaulted patternRequirements"
  let ⟨type⟩ ← observed (matchNode.type = .word) "defaulted type"
  return ⟨binder, matchNode, resolution, arm, patternSpan, branches, armReturn, defaultReturn, roots, found, form,
    scrutinee, arms, present, requirements, armBody, patternSource, patternResolution, patternType,
    patternRequirements, type⟩

structure DefaultedShape (function : CheckedFunction) (signature : ProgramFunctionSignature) where
  parts : DefaultedParts function.typedBody
  facts : WordSignature function signature parts.binder

theorem DefaultedShape.statementTyping {function : CheckedFunction} {signature : ProgramFunctionSignature}
    (shape : DefaultedShape function signature) (signatures : ProgramSignatures) :
    CheckedBodyStatementsHaveType signatures signature function := by
  intro statements roots
  have same : statements = [shape.parts.matchNode.id] :=
    statementRoots_injective (roots.symm.trans shape.parts.roots)
  subst statements
  rw [shape.facts.returns]
  let matchFacts : StatementFacts := {
    type := .word, hasValue := true, sawReturn := true
    control := (ControlSummary.returned.branches .returned).eraseValue }
  refine ⟨BodyFacts.singleton matchFacts, rfl, ?_⟩
  intro lexical extension
  obtain ⟨scheme, binders, lookup, localRequirements, _⟩ := shape.facts.context extension
  obtain ⟨testTyped, keptTyped, sumTyped⟩ :=
    shape.parts.branches.typed scheme shape.facts.requirements binders lookup localRequirements
  have patternTyped : TypedMatchPatternHasType lexical shape.parts.arm.pattern .bool [] 0 := {
    type_eq := shape.parts.patternType
    source_represents := by
      rw [shape.parts.patternSource, shape.parts.patternResolution]
      exact .boolLiteral rfl
    resolution_type := by
      rw [shape.parts.patternResolution, shape.parts.patternRequirements]
      exact .boolLiteral
    binders_distinct := ⟨by simp, by simp⟩ }
  have armTyped : MatchCaseHasType function.typedBody ⟨.word, 0⟩ lexical .bool shape.parts.arm
      (BodyFacts.singleton returned) :=
    .intro patternTyped (.nil _) (shape.parts.armBody.symm ▸ shape.parts.armReturn.typed keptTyped)
  have matchTyped : StatementHasType function.typedBody ⟨.word, 0⟩ lexical shape.parts.matchNode.id lexical
      matchFacts := by
    apply StatementHasType.matchWithDefault (scrutineeType := .bool) (caseFacts := [BodyFacts.singleton returned])
      (defaultFacts := BodyFacts.singleton returned) (summary := ControlSummary.returned.branches .returned)
      (lookupStatement?_sound shape.parts.found) shape.parts.form shape.parts.present
    · rw [shape.parts.scrutinee]; exact testTyped
    · rw [shape.parts.arms]; exact .cons armTyped (.nil _ _ _)
    · exact shape.parts.defaultReturn.typed sumTyped
    · rw [shape.parts.requirements, shape.parts.arms]; simp [shape.parts.patternRequirements]
    · rfl
    · exact shape.parts.type
  exact ⟨_, .singleton matchTyped⟩

def observeDefaulted (function : CheckedFunction) (signature : ProgramFunctionSignature) :
    IO (DefaultedShape function signature) := do
  let parts ← observeDefaultedParts function.typedBody
  let ⟨facts⟩ ← observeWordSignature function signature parts.binder "defaulted"
  return ⟨parts, facts⟩

/-- `copied`'s body: the match of the input with one catch-all binder arm `copy` that returns `copy + copy`, and
no default. -/
structure CopiedParts (source : TypedSource) where
  binder : TypedBinder
  copy : TypedBinder
  matchNode : StatementNode
  resolution : MatchResolution
  arm : TypedMatchCase
  patternSpan : Syntax.SourceSpan
  scrutineeRead : Read source binder .word
  sumLeft : Read source copy .word
  sumRight : Read source copy .word
  sum : Operation source sumLeft.node.id .add sumRight.node.id .word
  armReturn : Return source sum.node.id
  roots : source.roots = [.statement matchNode.id]
  found : source.lookupStatement? matchNode.id = some matchNode
  form : matchNode.form = .matchWith resolution
  scrutinee : resolution.scrutinee = scrutineeRead.node.id
  arms : resolution.cases = [arm]
  noDefault : resolution.defaultBody = none
  requirements : resolution.requirements = []
  armBody : arm.body = [armReturn.node.id]
  patternSource : arm.pattern.source = .binder patternSpan copy.name
  patternResolution : arm.pattern.resolution = .binder copy
  patternType : arm.pattern.type = .word
  patternRequirements : arm.pattern.requirements = []
  type : matchNode.type = .word

def observeCopiedParts (source : TypedSource) : IO (CopiedParts source) := do
  let [binder] := source.inputs | throw (IO.userError "copied input")
  let [.statement matchId] := source.roots | throw (IO.userError "copied roots")
  let some matchNode := source.lookupStatement? matchId | throw (IO.userError "copied match")
  let .matchWith resolution := matchNode.form | throw (IO.userError "copied match form")
  let [arm] := resolution.cases | throw (IO.userError "copied single arm")
  let .binder copy := arm.pattern.resolution | throw (IO.userError "copied binder pattern")
  let .binder patternSpan _ := arm.pattern.source | throw (IO.userError "copied original binder pattern")
  let [armId] := arm.body | throw (IO.userError "copied arm body")
  let some armNode := source.lookupStatement? armId | throw (IO.userError "copied arm return")
  let .returnStmt (some sumId) := armNode.form | throw (IO.userError "copied arm return form")
  let some sumNode := source.lookupExpression? sumId | throw (IO.userError "copied sum")
  let .binary sumLeftId _ sumRightId := sumNode.form | throw (IO.userError "copied sum form")
  let scrutineeRead ← observeReadAt source binder resolution.scrutinee .word "copied scrutinee"
  let sumLeft ← observeReadAt source copy sumLeftId .word "copied sum left"
  let sumRight ← observeReadAt source copy sumRightId .word "copied sum right"
  let sum ← observeOperation source sumLeft.node.id .add sumRight.node.id .word sumNode
  let armReturn ← observeReturn source sum.node.id armId "copied arm"
  let ⟨roots⟩ ← observed (source.roots = [.statement matchNode.id]) "copied roots shape"
  let ⟨found⟩ ← observed (source.lookupStatement? matchNode.id = some matchNode) "copied found"
  let ⟨form⟩ ← observed (matchNode.form = .matchWith resolution) "copied form"
  let ⟨scrutinee⟩ ← observed (resolution.scrutinee = scrutineeRead.node.id) "copied scrutinee"
  let ⟨arms⟩ ← observed (resolution.cases = [arm]) "copied arms"
  let ⟨noDefault⟩ ← observed (resolution.defaultBody = none) "copied noDefault"
  let ⟨requirements⟩ ← observed (resolution.requirements = []) "copied requirements"
  let ⟨armBody⟩ ← observed (arm.body = [armReturn.node.id]) "copied armBody"
  let ⟨patternSource⟩ ← observed (arm.pattern.source = .binder patternSpan copy.name) "copied patternSource"
  let ⟨patternResolution⟩ ← observed (arm.pattern.resolution = .binder copy) "copied patternResolution"
  let ⟨patternType⟩ ← observed (arm.pattern.type = .word) "copied patternType"
  let ⟨patternRequirements⟩ ← observed (arm.pattern.requirements = []) "copied patternRequirements"
  let ⟨type⟩ ← observed (matchNode.type = .word) "copied type"
  return ⟨binder, copy, matchNode, resolution, arm, patternSpan, scrutineeRead, sumLeft, sumRight, sum, armReturn,
    roots, found, form, scrutinee, arms, noDefault, requirements, armBody, patternSource, patternResolution,
    patternType, patternRequirements, type⟩

/-- `copied`'s body with its signature and the arm binder's facts. -/
structure CopiedShape (function : CheckedFunction) (signature : ProgramFunctionSignature) where
  parts : CopiedParts function.typedBody
  facts : WordSignature function signature parts.binder
  owner : function.typedBody.owner = signature.id
  copy : LocalBinder function.typedBody.owner parts.binder parts.copy .word
  copyOrdinary : parts.copy.comptime = false

theorem CopiedShape.statementTyping {function : CheckedFunction} {signature : ProgramFunctionSignature}
    (shape : CopiedShape function signature) (signatures : ProgramSignatures) :
    CheckedBodyStatementsHaveType signatures signature function := by
  intro statements roots
  have same : statements = [shape.parts.matchNode.id] :=
    statementRoots_injective (roots.symm.trans shape.parts.roots)
  subst statements
  rw [shape.facts.returns]
  let matchFacts : StatementFacts :=
    {type := .word, hasValue := true, sawReturn := true, control := ControlSummary.returned.eraseValue}
  refine ⟨BodyFacts.singleton matchFacts, rfl, ?_⟩
  intro lexical extension
  obtain ⟨scheme, binders, lookup, localRequirements, head⟩ := shape.facts.context extension
  have word : TypeAdmissible lexical .word := ⟨binders, .builtin .word⟩
  have scrutineeTyped := shape.parts.scrutineeRead.typed scheme shape.facts.requirements word lookup
    localRequirements
  let armContext := lexical.withLocal shape.parts.copy.id shape.parts.copy.scheme shape.parts.copy.schemeRequirements
  have copyExtended : BinderExtends function.typedBody.owner lexical shape.parts.copy armContext :=
    shape.copy.extends head word
  have armWord : TypeAdmissible armContext .word := ⟨binders, .builtin .word⟩
  have readCopy := fun (read : Read function.typedBody shape.parts.copy .word) =>
    read.typed shape.copy.scheme shape.copy.requirements armWord copyExtended.local_self
      copyExtended.local_scheme_requirements_self
  have sumTyped := shape.parts.sum.typed armWord (readCopy shape.parts.sumLeft) (readCopy shape.parts.sumRight)
    (.wordArithmetic .add)
  have patternSource : MatchPatternSourceRepresents lexical shape.parts.arm.pattern.source
      shape.parts.arm.pattern.resolution 0 := by
    rw [shape.parts.patternSource, shape.parts.patternResolution]
    exact .binder rfl
  have patternBinder : PatternBinderValid lexical .word shape.parts.copy := {
    scheme_eq := shape.copy.scheme
    runtime := shape.copyOrdinary
    wellFormed := by
      intro declaration current
      have same : declaration = function.typedBody.owner := by
        rw [head.context_fields.2.1] at current
        have owner : signature.id = declaration := Option.some.inj current
        exact owner.symm.trans shape.owner.symm
      rw [same]
      cases copyExtended with
      | intro wellFormed _ => exact wellFormed }
  have patternTyped : TypedMatchPatternHasType lexical shape.parts.arm.pattern .word [shape.parts.copy] 0 := {
    type_eq := shape.parts.patternType
    source_represents := patternSource
    resolution_type := by
      rw [shape.parts.patternResolution, shape.parts.patternRequirements]
      exact .binder patternBinder
    binders_distinct := ⟨by simp, by simp⟩ }
  have armTyped : MatchCaseHasType function.typedBody ⟨.word, 0⟩ lexical .word shape.parts.arm
      (BodyFacts.singleton returned) :=
    .intro patternTyped (.cons copyExtended (.nil _)) (shape.parts.armBody.symm ▸ shape.parts.armReturn.typed sumTyped)
  have matchTyped : StatementHasType function.typedBody ⟨.word, 0⟩ lexical shape.parts.matchNode.id lexical
      matchFacts := by
    apply StatementHasType.matchWithoutDefault (scrutineeType := .word) (caseFacts := [BodyFacts.singleton returned])
      (summary := .returned) (lookupStatement?_sound shape.parts.found) shape.parts.form shape.parts.noDefault
    · rw [shape.parts.scrutinee]; exact scrutineeTyped
    · rw [shape.parts.arms]; exact .cons armTyped (.nil _ _ _)
    · rw [shape.parts.requirements, shape.parts.arms]; simp [shape.parts.patternRequirements]
    · rw [shape.parts.arms]
      apply MatchExhaustive.catchall (matchCase := shape.parts.arm) (.head _)
      refine ⟨0, patternSource, ?_⟩
      rw [shape.parts.patternResolution]
      exact .binder
    · rfl
    · exact shape.parts.type
  exact ⟨_, .singleton matchTyped⟩

def observeCopied (function : CheckedFunction) (signature : ProgramFunctionSignature) :
    IO (CopiedShape function signature) := do
  let parts ← observeCopiedParts function.typedBody
  let ⟨facts⟩ ← observeWordSignature function signature parts.binder "copied"
  let ⟨owner⟩ ← observed (function.typedBody.owner = signature.id) "copied owner"
  let ⟨copy⟩ ← observeLocalBinder function.typedBody.owner parts.binder parts.copy .word "copied copy"
  let ⟨copyOrdinary⟩ ← observed (parts.copy.comptime = false) "copied copyOrdinary"
  return ⟨parts, facts, owner, copy, copyOrdinary⟩

/-- `blocked`'s body: a block that returns `value + value`, then a block that returns `value`. -/
structure BlockedParts (source : TypedSource) where
  binder : TypedBinder
  first : StatementNode
  second : StatementNode
  sumLeft : Read source binder .word
  sumRight : Read source binder .word
  sum : Operation source sumLeft.node.id .add sumRight.node.id .word
  kept : Read source binder .word
  firstReturn : Return source sum.node.id
  secondReturn : Return source kept.node.id
  roots : source.roots = [.statement first.id, .statement second.id]
  firstFound : source.lookupStatement? first.id = some first
  firstForm : first.form = .block [firstReturn.node.id]
  firstType : first.type = .word
  secondFound : source.lookupStatement? second.id = some second
  secondForm : second.form = .block [secondReturn.node.id]
  secondType : second.type = .word

def observeBlockedParts (source : TypedSource) : IO (BlockedParts source) := do
  let [binder] := source.inputs | throw (IO.userError "blocked input")
  let [.statement firstId, .statement secondId] := source.roots | throw (IO.userError "blocked roots")
  let some first := source.lookupStatement? firstId | throw (IO.userError "blocked first block")
  let some second := source.lookupStatement? secondId | throw (IO.userError "blocked second block")
  let .block [firstReturnId] := first.form | throw (IO.userError "blocked first block form")
  let .block [secondReturnId] := second.form | throw (IO.userError "blocked second block form")
  let some firstReturnNode := source.lookupStatement? firstReturnId | throw (IO.userError "blocked first return")
  let .returnStmt (some sumId) := firstReturnNode.form | throw (IO.userError "blocked first return form")
  let some secondReturnNode := source.lookupStatement? secondReturnId | throw (IO.userError "blocked second return")
  let .returnStmt (some keptId) := secondReturnNode.form | throw (IO.userError "blocked second return form")
  let some sumNode := source.lookupExpression? sumId | throw (IO.userError "blocked sum")
  let .binary sumLeftId _ sumRightId := sumNode.form | throw (IO.userError "blocked sum form")
  let sumLeft ← observeReadAt source binder sumLeftId .word "blocked sum left"
  let sumRight ← observeReadAt source binder sumRightId .word "blocked sum right"
  let sum ← observeOperation source sumLeft.node.id .add sumRight.node.id .word sumNode
  let kept ← observeReadAt source binder keptId .word "blocked kept"
  let firstReturn ← observeReturn source sum.node.id firstReturnId "blocked first"
  let secondReturn ← observeReturn source kept.node.id secondReturnId "blocked second"
  let ⟨roots⟩ ← observed (source.roots = [.statement first.id, .statement second.id]) "blocked roots shape"
  let ⟨firstFound⟩ ← observed (source.lookupStatement? first.id = some first) "blocked firstFound"
  let ⟨firstForm⟩ ← observed (first.form = .block [firstReturn.node.id]) "blocked firstForm"
  let ⟨firstType⟩ ← observed (first.type = .word) "blocked firstType"
  let ⟨secondFound⟩ ← observed (source.lookupStatement? second.id = some second) "blocked secondFound"
  let ⟨secondForm⟩ ← observed (second.form = .block [secondReturn.node.id]) "blocked secondForm"
  let ⟨secondType⟩ ← observed (second.type = .word) "blocked secondType"
  return ⟨binder, first, second, sumLeft, sumRight, sum, kept, firstReturn, secondReturn, roots, firstFound,
    firstForm, firstType, secondFound, secondForm, secondType⟩

structure BlockedShape (function : CheckedFunction) (signature : ProgramFunctionSignature) where
  parts : BlockedParts function.typedBody
  facts : WordSignature function signature parts.binder

theorem BlockedShape.statementTyping {function : CheckedFunction} {signature : ProgramFunctionSignature}
    (shape : BlockedShape function signature) (signatures : ProgramSignatures) :
    CheckedBodyStatementsHaveType signatures signature function := by
  intro statements roots
  have same : statements = [shape.parts.first.id, shape.parts.second.id] :=
    statementRoots_injective (roots.symm.trans shape.parts.roots)
  subst statements
  rw [shape.facts.returns]
  let blockFacts : StatementFacts :=
    {type := .word, hasValue := true, sawReturn := true, control := ControlSummary.returned.eraseValue}
  refine ⟨BodyFacts.cons blockFacts (BodyFacts.singleton blockFacts), rfl, ?_⟩
  intro lexical extension
  obtain ⟨scheme, binders, lookup, localRequirements, _⟩ := shape.facts.context extension
  have word : TypeAdmissible lexical .word := ⟨binders, .builtin .word⟩
  have read := fun (read : Read function.typedBody shape.parts.binder .word) =>
    read.typed scheme shape.facts.requirements word lookup localRequirements
  have sumTyped := shape.parts.sum.typed word (read shape.parts.sumLeft) (read shape.parts.sumRight)
    (.wordArithmetic .add)
  exact ⟨_, .cons (.block (lookupStatement?_sound shape.parts.firstFound) shape.parts.firstForm
      (shape.parts.firstReturn.typed sumTyped) shape.parts.firstType)
    (.singleton (.block (lookupStatement?_sound shape.parts.secondFound) shape.parts.secondForm
      (shape.parts.secondReturn.typed (read shape.parts.kept)) shape.parts.secondType))⟩

def observeBlocked (function : CheckedFunction) (signature : ProgramFunctionSignature) :
    IO (BlockedShape function signature) := do
  let parts ← observeBlockedParts function.typedBody
  let ⟨facts⟩ ← observeWordSignature function signature parts.binder "blocked"
  return ⟨parts, facts⟩

/-- The facts of a bare assignment. -/
abbrev assigned : StatementFacts := {type := .unit, hasValue := false, sawReturn := false, control := .ordinary .unit}

/-- `value = value * value`, the last statement of a row, which no run reaches. -/
structure Squared (source : TypedSource) (binder : TypedBinder) where
  left : Read source binder .word
  right : Read source binder .word
  square : Operation source left.node.id .multiply right.node.id .word
  assignment : Assignment source binder square.node.id

def observeSquared (source : TypedSource) (binder : TypedBinder) (id : StatementId) (label : String) :
    IO (Squared source binder) := do
  let some node := source.lookupStatement? id | throw (IO.userError s!"{label} assignment")
  let .assignValue _ _ squareId := node.form | throw (IO.userError s!"{label} assignment form")
  let some squareNode := source.lookupExpression? squareId | throw (IO.userError s!"{label} square")
  let .binary leftId _ rightId := squareNode.form | throw (IO.userError s!"{label} square form")
  let left ← observeReadAt source binder leftId .word s!"{label} square left"
  let right ← observeReadAt source binder rightId .word s!"{label} square right"
  let square ← observeOperation source left.node.id .multiply right.node.id .word squareNode
  let assignment ← observeAssignment source binder square.node.id node
  return ⟨left, right, square, assignment⟩

/-- The assignment is typed where the input is a `word` local. -/
theorem Squared.typed {source : TypedSource} {binder : TypedBinder} (parts : Squared source binder)
    {context : SourceSemantics.Context} (scheme : binder.scheme = .mono .word)
    (requirements : binder.schemeRequirements = []) (binders : TypeParameterBindersWellFormed context)
    (lookup : context.LocalLookup binder.id binder.scheme)
    (localRequirements : context.LocalSchemeRequirementsLookup binder.id binder.schemeRequirements) :
    StatementHasType source ⟨.word, 0⟩ context parts.assignment.node.id context assigned := by
  have word : TypeAdmissible context .word := ⟨binders, .builtin .word⟩
  have read := fun (read : Read source binder .word) => read.typed scheme requirements word lookup localRequirements
  exact parts.assignment.typed scheme word lookup
    (parts.square.typed word (read parts.left) (read parts.right) (.wordArithmetic .multiply))

/-- `blockedSquare`'s body: a block that returns `value + value`, then `value = value * value`. -/
structure BlockedSquareParts (source : TypedSource) where
  binder : TypedBinder
  block : StatementNode
  sumLeft : Read source binder .word
  sumRight : Read source binder .word
  sum : Operation source sumLeft.node.id .add sumRight.node.id .word
  blockReturn : Return source sum.node.id
  squared : Squared source binder
  roots : source.roots = [.statement block.id, .statement squared.assignment.node.id]
  found : source.lookupStatement? block.id = some block
  form : block.form = .block [blockReturn.node.id]
  type : block.type = .word

def observeBlockedSquareParts (source : TypedSource) : IO (BlockedSquareParts source) := do
  let [binder] := source.inputs | throw (IO.userError "blockedSquare input")
  let [.statement blockId, .statement assignmentId] := source.roots | throw (IO.userError "blockedSquare roots")
  let some block := source.lookupStatement? blockId | throw (IO.userError "blockedSquare block")
  let .block [returnId] := block.form | throw (IO.userError "blockedSquare block form")
  let some returnNode := source.lookupStatement? returnId | throw (IO.userError "blockedSquare return")
  let .returnStmt (some sumId) := returnNode.form | throw (IO.userError "blockedSquare return form")
  let some sumNode := source.lookupExpression? sumId | throw (IO.userError "blockedSquare sum")
  let .binary sumLeftId _ sumRightId := sumNode.form | throw (IO.userError "blockedSquare sum form")
  let sumLeft ← observeReadAt source binder sumLeftId .word "blockedSquare sum left"
  let sumRight ← observeReadAt source binder sumRightId .word "blockedSquare sum right"
  let sum ← observeOperation source sumLeft.node.id .add sumRight.node.id .word sumNode
  let blockReturn ← observeReturn source sum.node.id returnId "blockedSquare"
  let squared ← observeSquared source binder assignmentId "blockedSquare"
  let ⟨roots⟩ ← observed (source.roots = [.statement block.id, .statement squared.assignment.node.id])
    "blockedSquare roots shape"
  let ⟨found⟩ ← observed (source.lookupStatement? block.id = some block) "blockedSquare found"
  let ⟨form⟩ ← observed (block.form = .block [blockReturn.node.id]) "blockedSquare form"
  let ⟨type⟩ ← observed (block.type = .word) "blockedSquare type"
  return ⟨binder, block, sumLeft, sumRight, sum, blockReturn, squared, roots, found, form, type⟩

structure BlockedSquareShape (function : CheckedFunction) (signature : ProgramFunctionSignature) where
  parts : BlockedSquareParts function.typedBody
  facts : WordSignature function signature parts.binder

theorem BlockedSquareShape.statementTyping {function : CheckedFunction} {signature : ProgramFunctionSignature}
    (shape : BlockedSquareShape function signature) (signatures : ProgramSignatures) :
    CheckedBodyStatementsHaveType signatures signature function := by
  intro statements roots
  have same : statements = [shape.parts.block.id, shape.parts.squared.assignment.node.id] :=
    statementRoots_injective (roots.symm.trans shape.parts.roots)
  subst statements
  rw [shape.facts.returns]
  let blockFacts : StatementFacts :=
    {type := .word, hasValue := true, sawReturn := true, control := ControlSummary.returned.eraseValue}
  refine ⟨BodyFacts.cons blockFacts (BodyFacts.singleton assigned), rfl, ?_⟩
  intro lexical extension
  obtain ⟨scheme, binders, lookup, localRequirements, _⟩ := shape.facts.context extension
  have word : TypeAdmissible lexical .word := ⟨binders, .builtin .word⟩
  have read := fun (read : Read function.typedBody shape.parts.binder .word) =>
    read.typed scheme shape.facts.requirements word lookup localRequirements
  have sumTyped := shape.parts.sum.typed word (read shape.parts.sumLeft) (read shape.parts.sumRight)
    (.wordArithmetic .add)
  exact ⟨_, .cons (.block (lookupStatement?_sound shape.parts.found) shape.parts.form
      (shape.parts.blockReturn.typed sumTyped) shape.parts.type)
    (.singleton (shape.parts.squared.typed scheme shape.facts.requirements binders lookup localRequirements))⟩

def observeBlockedSquare (function : CheckedFunction) (signature : ProgramFunctionSignature) :
    IO (BlockedSquareShape function signature) := do
  let parts ← observeBlockedSquareParts function.typedBody
  let ⟨facts⟩ ← observeWordSignature function signature parts.binder "blockedSquare"
  return ⟨parts, facts⟩

/-- `chosenSquare`'s body: `chosen`'s conditional, then `value = value * value`. -/
structure ChosenSquareParts (source : TypedSource) where
  binder : TypedBinder
  conditional : StatementNode
  branches : Branches source binder
  thenReturn : Return source branches.kept.node.id
  elseReturn : Return source branches.sum.node.id
  squared : Squared source binder
  roots : source.roots = [.statement conditional.id, .statement squared.assignment.node.id]
  found : source.lookupStatement? conditional.id = some conditional
  form : conditional.form = .ifThen branches.test.node.id [thenReturn.node.id] (some [elseReturn.node.id])
  type : conditional.type = .word

def observeChosenSquareParts (source : TypedSource) : IO (ChosenSquareParts source) := do
  let [binder] := source.inputs | throw (IO.userError "chosenSquare input")
  let [.statement conditionalId, .statement assignmentId] := source.roots
    | throw (IO.userError "chosenSquare roots")
  let some conditional := source.lookupStatement? conditionalId | throw (IO.userError "chosenSquare if")
  let .ifThen testId [thenId] (some [elseId]) := conditional.form | throw (IO.userError "chosenSquare if form")
  let some thenNode := source.lookupStatement? thenId | throw (IO.userError "chosenSquare then")
  let .returnStmt (some keptId) := thenNode.form | throw (IO.userError "chosenSquare then form")
  let some elseNode := source.lookupStatement? elseId | throw (IO.userError "chosenSquare else")
  let .returnStmt (some sumId) := elseNode.form | throw (IO.userError "chosenSquare else form")
  let branches ← observeBranches source binder testId keptId sumId "chosenSquare"
  let thenReturn ← observeReturn source branches.kept.node.id thenId "chosenSquare then"
  let elseReturn ← observeReturn source branches.sum.node.id elseId "chosenSquare else"
  let squared ← observeSquared source binder assignmentId "chosenSquare"
  let ⟨roots⟩ ← observed (source.roots = [.statement conditional.id, .statement squared.assignment.node.id])
    "chosenSquare roots shape"
  let ⟨found⟩ ← observed (source.lookupStatement? conditional.id = some conditional) "chosenSquare found"
  let ⟨form⟩ ← observed (conditional.form = .ifThen branches.test.node.id [thenReturn.node.id]
    (some [elseReturn.node.id])) "chosenSquare form"
  let ⟨type⟩ ← observed (conditional.type = .word) "chosenSquare type"
  return ⟨binder, conditional, branches, thenReturn, elseReturn, squared, roots, found, form, type⟩

structure ChosenSquareShape (function : CheckedFunction) (signature : ProgramFunctionSignature) where
  parts : ChosenSquareParts function.typedBody
  facts : WordSignature function signature parts.binder

theorem ChosenSquareShape.statementTyping {function : CheckedFunction} {signature : ProgramFunctionSignature}
    (shape : ChosenSquareShape function signature) (signatures : ProgramSignatures) :
    CheckedBodyStatementsHaveType signatures signature function := by
  intro statements roots
  have same : statements = [shape.parts.conditional.id, shape.parts.squared.assignment.node.id] :=
    statementRoots_injective (roots.symm.trans shape.parts.roots)
  subst statements
  rw [shape.facts.returns]
  let ifFacts : StatementFacts := {
    type := .word, hasValue := true, sawReturn := true
    control := ControlSummary.returned.branches .returned }
  refine ⟨BodyFacts.cons ifFacts (BodyFacts.singleton assigned), rfl, ?_⟩
  intro lexical extension
  obtain ⟨scheme, binders, lookup, localRequirements, _⟩ := shape.facts.context extension
  obtain ⟨testTyped, keptTyped, sumTyped⟩ :=
    shape.parts.branches.typed scheme shape.facts.requirements binders lookup localRequirements
  exact ⟨_, .cons (.ifWithElse (lookupStatement?_sound shape.parts.found) shape.parts.form testTyped
      (shape.parts.thenReturn.typed keptTyped) (shape.parts.elseReturn.typed sumTyped) shape.parts.type)
    (.singleton (shape.parts.squared.typed scheme shape.facts.requirements binders lookup localRequirements))⟩

def observeChosenSquare (function : CheckedFunction) (signature : ProgramFunctionSignature) :
    IO (ChosenSquareShape function signature) := do
  let parts ← observeChosenSquareParts function.typedBody
  let ⟨facts⟩ ← observeWordSignature function signature parts.binder "chosenSquare"
  return ⟨parts, facts⟩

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
  | [chosenFunction, defaultedFunction, copiedFunction, blockedFunction, blockedSquareFunction,
      chosenSquareFunction],
    [chosenSignature, defaultedSignature, copiedSignature, blockedSignature, blockedSquareSignature,
      chosenSquareSignature] =>
    let chosenShape ← observeChosen chosenFunction chosenSignature
    let defaultedShape ← observeDefaulted defaultedFunction defaultedSignature
    let copiedShape ← observeCopied copiedFunction copiedSignature
    let blockedShape ← observeBlocked blockedFunction blockedSignature
    let blockedSquareShape ← observeBlockedSquare blockedSquareFunction blockedSquareSignature
    let chosenSquareShape ← observeChosenSquare chosenSquareFunction chosenSquareSignature
    let ⟨methods⟩ ← observed (program.methods = []) "fallthrough methods"
    let ⟨chosenDeclaration⟩ ← observed (chosenFunction.declaration = chosenSignature.id) "chosen declaration"
    let ⟨defaultedDeclaration⟩ ← observed (defaultedFunction.declaration = defaultedSignature.id)
      "defaulted declaration"
    let ⟨copiedDeclaration⟩ ← observed (copiedFunction.declaration = copiedSignature.id) "copied declaration"
    let ⟨blockedDeclaration⟩ ← observed (blockedFunction.declaration = blockedSignature.id) "blocked declaration"
    let ⟨blockedSquareDeclaration⟩ ← observed (blockedSquareFunction.declaration = blockedSquareSignature.id)
      "blockedSquare declaration"
    let ⟨chosenSquareDeclaration⟩ ← observed (chosenSquareFunction.declaration = chosenSquareSignature.id)
      "chosenSquare declaration"
    let ⟨distinct⟩ ← observed ((program.signatures.functions.map (·.id)).Nodup) "fallthrough distinct signatures"
    let deep : CheckedProgramBodiesHaveStatementTyping program options.checkingFuel := {
      functions := by
        intro actual member candidate candidateMember accepted
        have declared := checkFunctionBody_success_declaration accepted
        have selects : ∀ {signature}, signature ∈ program.signatures.functions →
            actual.declaration = signature.id → candidate = signature := fun signatureMember same =>
          signature_of_id distinct candidateMember signatureMember (declared.symm.trans same)
        simp only [functions, List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl | rfl | rfl | rfl | rfl
        · obtain rfl := selects (by simp [signatures]) chosenDeclaration
          exact chosenShape.statementTyping program.signatures
        · obtain rfl := selects (by simp [signatures]) defaultedDeclaration
          exact defaultedShape.statementTyping program.signatures
        · obtain rfl := selects (by simp [signatures]) copiedDeclaration
          exact copiedShape.statementTyping program.signatures
        · obtain rfl := selects (by simp [signatures]) blockedDeclaration
          exact blockedShape.statementTyping program.signatures
        · obtain rfl := selects (by simp [signatures]) blockedSquareDeclaration
          exact blockedSquareShape.statementTyping program.signatures
        · obtain rfl := selects (by simp [signatures]) chosenSquareDeclaration
          exact chosenSquareShape.statementTyping program.signatures
      methods := by intro method member; simp only [methods, List.not_mem_nil] at member
      builtinMethods := builtinMethodStatementTyping_vacuous (.inl methods) }
    return ⟨programWellFormed_ofCheckProgram_statements checked deep⟩
  | _, _ => throw (IO.userError "fallthrough declaration count")

end Tests.SourceCoreAcceptedFallthrough
end

section
/-! The accepted-body public theorems at the call root, for the family of the planned instantiations. Runtime
checks place every expression node of the rows among the nested sites at the regime of the route with lambdas,
given that the family admits every planned instantiation and that no binding of the local inventory has a
materialized instance; no row has a lambda site, so the node-level decision is vacuous; and each statement list
has a supported shape. The complete inventory turns the rows into a family of lambda rows, and
`reached_of_lambda_family` gives each body's meaning at its reached expressions, so the call root's `_reached`
twins apply at each row's first public call in both directions at the root's own staged scope: the reflection at
every native completion, and the output and sufficiency theorems at every staged trace, among them the trace the
reflection reconstructs. No Source execution is lifted. -/
set_option autoImplicit false
set_option Elab.async false
namespace Tests.SourceCoreAcceptedFallthrough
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
structure AcceptedRow (selected : SelectedInventory whole row) (word : Word)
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
theorem AcceptedRow.round_trip {selected : SelectedInventory whole row} {word : Word}
    {started : Started fixture row.original.key [.word word]} (accepted : AcceptedRow selected word started)
    {fuel : Nat} {value : Value} {finalStore : Store}
    (completed : accepted.start.checkpoint.NativeDone fuel value finalStore) :
    ∃ (again : Value) (againStore : Store) (required : Nat),
      ∀ fuel, required ≤ fuel → accepted.start.checkpoint.NativeDone fuel again againStore := by
  obtain ⟨size, environment, bound, finalContext, outcome, after, allocated, staged, _result⟩ :=
    accepted.reflects fuel value finalStore completed
  exact accepted.native size environment bound finalContext outcome after allocated staged

/-- Every premise is an original checked or static observation, a runtime check of the program's rows, the plan's
admission of the planned instantiations, the inventory's empty instances, or an actual public start. The body's
meaning at its reached expressions, a branch's after a statement whose branches return included, comes from the
family of the checked rows at the regime of the route with lambdas, `lambdaRegime`, passed by name. -/
theorem accepted_row (selected : SelectedInventory whole row) {called : DeclarationInstantiation → Prop}
    (calls : LambdaCallRows fixture called fixture.recipe.compiled.indexed.base.functions)
    (covers : CoversPlan fixture.recipe.compiled.indexed.base.plan called)
    (empty : InstancesEmpty fixture.recipe.compiled.indexed.base.locals) (word : Word)
    (wellFormed : ProgramWellFormed (Program.ofChecked fixture.recipe.compiled.sourceProgram))
    (started : Started fixture row.original.key [.word word])
    (callableProfile : fixture.recipe.compiled.compatible.checked.catalog.callableContracts = true)
    {binder : TypedBinder} (inputs : row.original.function.typedBody.inputs = [binder])
    (scheme : binder.scheme = .mono .word) :
    Nonempty (AcceptedRow selected word started) := by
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

/-- The whole-row checks with C2′ (no lambda in a match arm) of every row of a list. -/
def observeWholeArms : (functions : List SourceCoreGeneralFunctions.Function) →
    IO (PLift (∀ named ∈ functions,
      CellAwareInvocationAcceptedLambdaChecks.WholeArms (CallableIndexedNamedGeneration.source named)))
  | [] => pure ⟨fun _ member => by cases member⟩
  | named :: rest => do
    let some ⟨head⟩ := CellAwareInvocationAcceptedLambdaChecks.wholeArms?
        (CallableIndexedNamedGeneration.source named)
      | throw (IO.userError "fallthrough row outside the whole-row checks with C2′")
    let ⟨tail⟩ ← observeWholeArms rest
    return ⟨fun other member => by
      rcases List.mem_cons.mp member with same | member
      · subst same
        exact head
      · exact tail other member⟩

/-- The receipts that the runtime checks observe: the compiled program, its cache, the inventory's empty
instances, the rows' checks for the family of the planned instantiations, their whole-row checks with C2′, the
program typing and the callable profile. -/
structure Observed where
  fixture : CompiledFixture workspace options
  cache : ObservedCache fixture fixture.recipe.compiled.indexed.base.functions
  empty : InstancesEmpty fixture.recipe.compiled.indexed.base.locals
  calls : LambdaCallRows fixture (Tests.SourceCoreAcceptedIndirect.Planned fixture.recipe.compiled.indexed.base.plan)
    fixture.recipe.compiled.indexed.base.functions
  whole : ∀ named ∈ fixture.recipe.compiled.indexed.base.functions,
    CellAwareInvocationAcceptedLambdaChecks.WholeArms (CallableIndexedNamedGeneration.source named)
  wellFormed : ProgramWellFormed (Program.ofChecked fixture.recipe.compiled.sourceProgram)
  callableProfile : fixture.recipe.compiled.compatible.checked.catalog.callableContracts = true

def observe : IO Observed := do
  let fixture ← compileFixture workspace options
  let cache ← observeCache fixture fixture.recipe.compiled.indexed.base.functions
  let ⟨empty⟩ ← observed (InstancesEmpty fixture.recipe.compiled.indexed.base.locals) "fallthrough empty instances"
  let calls ← observeLambdaCallRows fixture
    (Tests.SourceCoreAcceptedIndirect.Planned fixture.recipe.compiled.indexed.base.plan)
    (Tests.SourceCoreAcceptedIndirect.Planned.covers fixture.recipe.compiled.indexed.base.plan) empty
    fixture.recipe.compiled.indexed.base.functions
  let ⟨whole⟩ ← observeWholeArms fixture.recipe.compiled.indexed.base.functions
  let ⟨wellFormed⟩ ← observeWellFormed fixture.checked
  let ⟨callableProfile⟩ ← observed (fixture.recipe.compiled.compatible.checked.catalog.callableContracts = true)
    "fallthrough actual callable profile"
  return ⟨fixture, cache, empty, calls, whole, wellFormed, callableProfile⟩

namespace AcceptedFallthroughRuntime

/-- The words at which each row is called: `value < value * value` holds at 2 and 7, and fails at 0, 1 and
2^256 - 1, whose square is 1. -/
def words : List Word := [Word.zero, Word.ofNatModulo 1, Word.ofNatModulo 2, Word.ofNatModulo 7, Word.maximum]

/-- A row's word at an argument, modulo 2^256: `chosen`, `defaulted` and `chosenSquare` return `value` when
`value < value * value` and `value + value` otherwise; `copied`, `blocked` and `blockedSquare` return
`value + value`. -/
def expected (name : String) (word : Word) : Word :=
  if (name == "chosen" || name == "defaulted" || name == "chosenSquare") && word.val < (word.mul word).val then word
  else word.add word

/-- At each row, the first public call at each word. Each call starts a fresh actual session; the plan is
kernel-checked against whatever the observed compile, check, row and start receipts are, and the resume runs the
real compiled code, whose word is `expected` of the row and the argument. -/
def run : IO Unit := do
  let observed ← observe
  for name in ["chosen", "defaulted", "copied", "blocked", "blockedSquare", "chosenSquare"] do
    let row ← observeRow observed.fixture name
    let input ← observeWordInput row.original.function.typedBody
    for word in words do
      let started ← observeStarted observed.fixture row.original.key [.word word]
      have _plan : ∃ (whole : WholeInventory observed.fixture) (selected : SelectedInventory whole row),
          Nonempty (AcceptedRow selected word started) := by
        obtain ⟨whole⟩ := observed.fixture.inventory observed.cache observed.wellFormed
        obtain ⟨selected⟩ := whole.select row
        exact ⟨whole, selected, accepted_row selected observed.calls
          (Tests.SourceCoreAcceptedIndirect.Planned.covers _) observed.empty word observed.wellFormed started
          observed.callableProfile input.inputs input.scheme⟩
      let result ← started.call.checkpoint.resumeWithReceipt runOptions.executionFuel
        runOptions.outputValidationFuel
      match result.val with
      | .succeeded returned =>
        unless returned.value == .word (expected name word) do
          throw (IO.userError s!"accepted fallthrough {name} output changed")
      | _ => throw (IO.userError s!"accepted fallthrough {name} call did not succeed")
  IO.println "ACCEPTED_FALLTHROUGH_PUBLIC_PASS: chosen (an if/else), defaulted (a match with a default) and copied \
    (a match without one), whose branches return, and blocked (a returning block, then one no run reaches), each \
    ending in that statement, and blockedSquare and chosenSquare (a returning block and an if/else whose branches \
    return, each followed by an assignment no run reaches), at 0, 1, 2, 7 and 2^256-1, by reached_of_lambda_family"

end AcceptedFallthroughRuntime

end Tests.SourceCoreAcceptedFallthrough
end
