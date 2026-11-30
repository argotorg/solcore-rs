import Solcore.Frontend.SourceCompiler

/-!
# The selection of a literal's `fromInteger`

A literal at a program's type (`ExpressionForm.fromIntegerLiteral`) is a call of its type's
`fromInteger` on its value, as upstream calls `Int.fromInteger` there. `Int` unit 3 selects it
(`SourceCompilationPlan.checkedFromIntegerMethod`, over
`ExecutableImplMethods.checkBuiltinIntMethod` and `builtinIntTraitMethod`) and the plan's pass
holds it (`extendFromIntegerPlan`):
- S01, S02: it selects the implementation's `fromInteger` from the literal's requirement, checks
  it under its own signature and specializes it at the literal's type, at an enum and at a
  generic implementation's head under `where a: Int`.
- S03, S04: it refuses another node and evidence for another trait.
- S05: a declared trait's selection still refuses the builtin trait.
- S06: the prepared plan holds the selected `fromInteger`'s specialization and the literal's
  outer edge, at an enum and at a generic head.
- S07: lowering does not take the literal yet, so the compiler refuses it there, at the literal.
- S08: a literal at a type parameter that `word` instantiates, here in a generic `fromInteger`'s
  own body, is refused at the plan's evidence: the builtin's evidence has no body to select.
-/

set_option autoImplicit false

namespace Tests.FromIntegerSelection

open Solcore Solcore.Frontend

private def assertTrue (condition : Bool) (label : String) : IO Unit := do
  unless condition do
    throw (IO.userError label)

private def workspace (declarations : List String) (body : String) : Workspace.RawWorkspace := {
  entry := "main.solc"
  mainSources := [
    { path := "main.solc", content := String.intercalate "\n" (["pragma solcore;"] ++
        declarations ++ [s!"function main(a0: word) returns (word) " ++ body]) }]
  externalLibraries := []
}

private def tag : List String := [
  "enum Tag { T(word) }",
  "function untag(t: Tag) returns (word) { match (t) { case Tag.T(w) { return w; } } }",
  "impl Int<Tag> { function fromInteger(comptime x: integer) returns (Tag) { " ++
    "let w: comptime<word> = wordFromInteger(x); return Tag.T(w); } }"]

private def box : List String := [
  "enum Box<a> { B(a) }",
  "function first<a>(b: Box<a>) returns (a) { match (b) { case Box.B(x) { return x; } } }",
  "impl<a> Int<Box<a>> where a: Int { function fromInteger(comptime x: integer) " ++
    "returns (Box<a>) { return Box.B(7); } }"]

/-- A generic head whose `fromInteger` has no literal at its parameter. -/
private def tagged : List String := [
  "enum Tagged<a> { T(word) }",
  "function untagged<a>(t: Tagged<a>) returns (word) { " ++
    "match (t) { case Tagged.T(w) { return w; } } }",
  "impl<a> Int<Tagged<a>> where a: Int { function fromInteger(comptime x: integer) " ++
    "returns (Tagged<a>) { let w: comptime<word> = wordFromInteger(x); return Tagged.T(w); } }"]

private def add : List String := [
  "trait Add<a> { function add(x: a, y: a) returns (a); }",
  "impl Add<Tag> { function add(x: Tag, y: Tag) returns (Tag) { return x; } }"]

private def tagBody : String := "{ let t: Tag = 5; return untag(t); }"

/-- The checked program and `main`'s specialization in the worklist's plan from `main`. -/
private def prepared (raw : Workspace.RawWorkspace) :
    IO (CheckedProgram × SourceSpecialization.SpecializedFunction) := do
  let loaded ← match loadProgram raw with
    | .ok loaded => pure loaded
    | .error errors => throw (IO.userError s!"not loaded: {reprStr errors}")
  let program ← match checkLoadedProgram loaded 4096 with
    | .ok program => pure program
    | .error errors => throw (IO.userError s!"not checked: {reprStr errors}")
  let main ← match program.signatures.functions.find? (·.name == "main") with
    | some main => pure main
    | none => throw (IO.userError "no main")
  let plan ← match SourceSpecializationWorklist.run program
      [{ declaration := main.id, parameterSubstitution := [] }] 64 with
    | .ok (.complete plan) => pure plan
    | _ => throw (IO.userError "the worklist did not close main's plan")
  match plan.specializations.find? (·.declaration == main.id) with
  | some specialized => pure (program, specialized)
  | none => throw (IO.userError "main is not specialized")

/-- The specialization's one literal at a program's type. -/
private def literal (specialized : SourceSpecialization.SpecializedFunction) :
    IO SourceInference.ExpressionNode := do
  let nodes := specialized.function.typedBody.nodes.filterMap fun
    | .expression node => match node.form with
      | .fromIntegerLiteral _ _ => some node
      | _ => none
    | .statement _ => none
  match nodes with
  | [node] => pure node
  | found => throw (IO.userError s!"expected one literal at a program's type, found {found.length}")

private def select (program : CheckedProgram)
    (specialized : SourceSpecialization.SpecializedFunction)
    (node : SourceInference.ExpressionNode) :
    IO (Except SourceTypedRuntime.RuntimeError
      SourceCompilationPlan.CheckedRuntimeOperatorMethod) := do
  let available ← match SourceCompilationPlan.resolveRuntimeEvidenceEnvironment program
      specialized.key specialized.assumptions with
    | .ok available => pure available
    | .error error => throw (IO.userError s!"no evidence environment: {reprStr error}")
  pure (SourceCompilationPlan.checkedFromIntegerMethod program specialized node available)

private def resolved (program : CheckedProgram) (goal : ProgramPredicate) :
    IO TypedTraitResolution.Evidence :=
  match (TypedTraitResolution.resolve program.signatures.resolutionRules 32 goal).outcome with
  | .success evidence => pure evidence
  | outcome => throw (IO.userError s!"{reprStr goal} did not resolve: {reprStr outcome}")

/-- S01: `Tag`'s `fromInteger`, the method of the builtin `Int` at the head, checked under its own
signature, its key the method's (index 0), its input `integer` (comptime) and its result `Tag`. -/
def testEnum : IO Unit := do
  let (program, specialized) ← prepared (workspace tag tagBody)
  let node ← literal specialized
  let .fromIntegerLiteral _ resolution := node.form
    | throw (IO.userError "S01 the literal's form")
  let implementation ← match program.signatures.implementations with
    | [implementation] => pure implementation
    | found => throw (IO.userError s!"expected one implementation, found {found.length}")
  let declared ← match implementation.methods with
    | [method] => pure method
    | found => throw (IO.userError s!"expected one method, found {found.length}")
  match ← select program specialized node with
  | .error error => throw (IO.userError s!"S01 refused: {reprStr error}")
  | .ok selection =>
      let method := selection.method
      assertTrue (decide (selection.primaryRequirement = resolution.requirement ∧
          method.id = declared.id ∧
          method.traitMethod.id = builtinIntMethodId implementation.id ∧
          method.traitMethod.name = "fromInteger" ∧
          method.traitMethod.returnTypes = [resolution.targetType] ∧
          method.traitMethod.parameterComptime = [true] ∧
          method.traitMethod.wherePredicates = [] ∧
          method.traitPredicates = [] ∧ method.methodPredicates = [] ∧
          method.implementationPredicates = [] ∧ method.declaredPredicates = [] ∧
          method.specialized.declaration = implementation.id ∧
          method.specialized.key.method = some 0 ∧
          method.specialized.function.typedBody.inputs.map (·.scheme.body) =
            [TypeSystem.Ty.integer] ∧
          method.specialized.function.inferredBodyType = resolution.targetType ∧
          method.synthetic.returnTypes = [resolution.targetType]))
        "S01 Tag's fromInteger, checked under its own signature at Tag"

/-- S02: the generic `fromInteger` of `Int<Box<a>> where a: Int`, at `Box<word>`, with `Int<word>`
as its implementation's premise and its one assumption. Its trait method is the builtin's at the
generic head, `Box<a>`, as a declared trait's method is stated at the trait's parameters. -/
def testGeneric : IO Unit := do
  let (program, specialized) ← prepared
    (workspace box "{ let b: Box<word> = 5; return first(b); }")
  let node ← literal specialized
  let .fromIntegerLiteral _ resolution := node.form
    | throw (IO.userError "S02 the literal's form")
  let implementation ← match program.signatures.implementations with
    | [implementation] => pure implementation
    | found => throw (IO.userError s!"expected one implementation, found {found.length}")
  let intWord := ProgramSignatures.builtinIntPredicate .word
  match ← select program specialized node with
  | .error error => throw (IO.userError s!"S02 refused: {reprStr error}")
  | .ok selection =>
      let method := selection.method
      assertTrue (decide (method.implementationPredicates = [intWord] ∧
          method.implementationPremises.map (·.goal) = [intWord] ∧
          method.specialized.assumptions = [intWord]))
        s!"S02 Int<word> as the premise: {reprStr method.implementationPredicates}"
      assertTrue (decide (method.specialized.parameterSubstitution.map Prod.snd = [.word]))
        s!"S02 at word: {reprStr method.specialized.parameterSubstitution}"
      assertTrue (decide (method.traitMethod.returnTypes = [implementation.head.subject] ∧
          implementation.head.subject ≠ resolution.targetType))
        s!"S02 the builtin's method at the head: {reprStr method.traitMethod.returnTypes}"
      assertTrue (decide (method.specialized.function.inferredBodyType = resolution.targetType))
        s!"S02 Box<word>: {reprStr method.specialized.function.inferredBodyType}"

/-- S03 to S05: a node that is no such literal is refused, evidence for another trait is refused,
and a declared trait's selection refuses the builtin trait, as before. -/
def testRefusals : IO Unit := do
  let (program, specialized) ← prepared (workspace (tag ++ add) tagBody)
  let node ← literal specialized
  let .fromIntegerLiteral _ resolution := node.form
    | throw (IO.userError "S03 the literal's form")
  let call := specialized.function.typedBody.nodes.findSome? fun
    | .expression node => match node.form with
      | .call _ _ _ => some node
      | _ => none
    | .statement _ => none
  let call ← match call with
    | some call => pure call
    | none => throw (IO.userError "S03 no call")
  match ← select program specialized call with
  | .error (.unsupportedRequirements _) => pure ()
  | .error error => throw (IO.userError s!"S03 a call refused with {reprStr error}")
  | .ok _ => throw (IO.userError "S03 a call was selected as a literal")
  let addTrait ← match program.signatures.traits.find? (·.name == "Add") with
    | some trait => pure trait
    | none => throw (IO.userError "no Add")
  let addTag : ProgramPredicate :=
    { trait := .declaration addTrait.id, subject := resolution.targetType, arguments := [] }
  match ExecutableImplMethods.checkBuiltinIntMethod program (← resolved program addTag) with
  | .error (.notBuiltinIntGoal goal) =>
      assertTrue (decide (goal = addTag)) "S04 the refusal names Add<Tag>"
  | .error error => throw (IO.userError s!"S04 Add<Tag> refused with {reprStr error}")
  | .ok _ => throw (IO.userError "S04 Add<Tag>'s evidence selected a fromInteger")
  let intTag := ProgramSignatures.builtinIntPredicate resolution.targetType
  let evidence ← resolved program intTag
  match ExecutableImplMethods.checkMethodWithEvidenceAndArity program evidence [] 1
      "fromInteger" with
  | .error (.builtinTraitNotExecutable .int) => pure ()
  | .error error => throw (IO.userError s!"S05 refused with {reprStr error}")
  | .ok _ => throw (IO.userError "S05 a declared trait's selection took the builtin Int")
  match ExecutableImplMethods.checkBuiltinIntMethod program evidence with
  | .ok method =>
      assertTrue (decide (method.specialized.key.method = some 0))
        "S05 the builtin Int's selection takes the same evidence"
  | .error error => throw (IO.userError s!"S05 the builtin Int's selection: {reprStr error}")

/-- The checked program, `main`'s plan from the worklist and `main`'s specialization in it. -/
private def planned (raw : Workspace.RawWorkspace) :
    IO (CheckedProgram × SourceSpecializationWorklist.Plan ×
      SourceSpecialization.SpecializedFunction) := do
  let (program, specialized) ← prepared raw
  let main ← match program.signatures.functions.find? (·.name == "main") with
    | some main => pure main
    | none => throw (IO.userError "no main")
  match SourceSpecializationWorklist.run program
      [{ declaration := main.id, parameterSubstitution := [] }] 64 with
  | .ok (.complete plan) => pure (program, plan, specialized)
  | _ => throw (IO.userError "the worklist did not close main's plan")

/-- S06: the prepared plan holds the selected `fromInteger`'s specialization, at the literal's
type, and the literal's outer edge from `main`. -/
def testPrepared (label : String) (raw : Workspace.RawWorkspace) : IO Unit := do
  let (program, plan, specialized) ← planned raw
  let node ← literal specialized
  let .fromIntegerLiteral _ resolution := node.form
    | throw (IO.userError s!"{label} the literal's form")
  let implementation ← match program.signatures.implementations.filter
      (·.head.trait == .builtin .int) with
    | [implementation] => pure implementation
    | found =>
      throw (IO.userError s!"{label} expected one Int implementation, found {found.length}")
  let preparedPlan ← match SourceCompilationPlan.prepareExecutablePlanEvidence program plan with
    | .ok preparedPlan => pure preparedPlan
    | .error error => throw (IO.userError s!"{label} the plan refused: {reprStr error}")
  let row ← match preparedPlan.specializations.filter (·.declaration == implementation.id) with
    | [row] => pure row
    | found => throw (IO.userError s!"{label} expected one fromInteger row, found {found.length}")
  assertTrue (decide (row.key.method = some 0 ∧
      row.function.inferredBodyType = resolution.targetType ∧
      plan.specializations.all (·.declaration != implementation.id)))
    s!"{label} the fromInteger row, at the literal's type, added by the pass"
  assertTrue (preparedPlan.callEdges.contains
      { caller := specialized.key, occurrence := node.id, callee := row.key })
    s!"{label} the literal's outer edge"

/-- The program checked and compiled from `main`, or the compiler's refusal. -/
private def compiled (raw : Workspace.RawWorkspace) :
    IO (CheckedProgram × Except SourceCoreExecution.CompileError SourceCompiler.Compiled) := do
  let loaded ← match loadProgram raw with
    | .ok loaded => pure loaded
    | .error errors => throw (IO.userError s!"not loaded: {reprStr errors}")
  let checked ← match checkLoadedProgram loaded 4096 with
    | .ok checked => pure checked
    | .error errors => throw (IO.userError s!"not checked: {reprStr errors}")
  let seed := SourceCompiler.Seed.named loaded.workspace.entry.toModuleId "main"
  pure (checked, SourceCompiler.compileChecked checked [seed]
    {checkingFuel := 4096, compilationFuel := 4096, specializationBudget := 1024})

/-- S07: lowering has no rule for the literal yet, so its traversal runs out at the literal's own
occurrence in `main`. -/
def testLowering : IO Unit := do
  let (checked, outcome) ← compiled (workspace tag tagBody)
  let main ← match checked.functions.find? (fun function =>
      function.typedBody.nodes.any fun
        | .expression node => match node.form with
          | .fromIntegerLiteral _ _ => true
          | _ => false
        | .statement _ => false) with
    | some main => pure main
    | none => throw (IO.userError "S07 no checked body holds the literal")
  let literalIds := main.typedBody.nodes.filterMap fun
    | .expression node => match node.form with
      | .fromIntegerLiteral _ _ => some node.id.occurrence
      | _ => none
    | .statement _ => none
  match outcome with
  | .error (.compilation (.compilation (.compatible (.functions (.lowering
      (.traversalExhausted (.occurrence occurrence))))))) =>
      assertTrue (literalIds.contains occurrence)
        s!"S07 lowering ran out at another node: {reprStr occurrence}"
  | .error error => throw (IO.userError s!"S07 refused with {(reprStr error).take 400}")
  | .ok _ => throw (IO.userError "S07 compiled")

/-- S08: `Box`'s `fromInteger` returns `Box.B(7)`, a literal at `a`, which `Box<word>` makes
`word`; its evidence is the builtin `Int<word>`, which has no body to select. -/
def testCarrier : IO Unit := do
  let (_, outcome) ← compiled (workspace box "{ let b: Box<word> = 5; return first(b); }")
  match outcome with
  | .error (.compilation (.planEvidence (.executableMethodCall _ _
      (.builtinImplementationNotExecutable .intWord)))) => pure ()
  | .error error => throw (IO.userError s!"S08 refused with {(reprStr error).take 400}")
  | .ok _ => throw (IO.userError "S08 compiled")

def run : IO Unit := do
  testEnum
  testGeneric
  testRefusals
  testPrepared "S06 Tag" (workspace tag tagBody)
  testPrepared "S06 Tagged<word>"
    (workspace tagged "{ let t: Tagged<word> = 5; return untagged(t); }")
  testLowering
  testCarrier
  IO.println ("a literal's fromInteger: selected at an enum and a generic head, its refusals, " ++
    "held by the prepared plan, refused while lowering, and the carrier refused GREEN")

end Tests.FromIntegerSelection
