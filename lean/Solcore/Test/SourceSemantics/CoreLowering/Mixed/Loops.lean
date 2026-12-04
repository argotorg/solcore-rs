import Solcore.Test.Frontend.Source.CompilerFeatureSupport
import Solcore.Frontend.SourceCompiler
import Solcore.SourceSemantics.CoreLowering.Internal.CellAware.ImperativeBodies
import Solcore.SourceSemantics.CoreLowering.Internal.RecursiveNamed.CatalogAndSpecialization
import Solcore.SourceSemantics.CoreLowering.Internal.Callable.CallEvidence
import Solcore.SourceSemantics.CoreLowering.Internal.Selected.CatalogOrigins
import Solcore.SourceSemantics.CoreLowering.Internal.RecursiveNamed.PublicRoots
import Solcore.Test.SourceSemantics.CoreLowering.Mixed.Control
import Solcore.SourceSemantics.CoreLowering.Internal.Selected.NamedAdmission
import Solcore.SourceSemantics.CoreLowering.PublicSupport
import Solcore.SourceSemantics.CoreLowering.Internal.CellAware.PublicHandles
import Solcore.SourceSemantics.CoreLowering.CellAwarePublicForward
import Solcore.SourceSemantics.CoreLowering.PublicSessions

/-!
# Mixed loop tests

One unchanged body that mixes generalized identities and ordinary cells, in `for` and `while` loops.
-/

section
-- leanmerge: from Solcore.Test.SourceCoreMixedForProbe
/-! One unchanged original body combines a generalized identity, mutable ordinary
cells, and an actual for loop with zero or exactly two body iterations. Continue runs the post increment; break skips it. This probe observes actual acceptance and runtime;
independent Source and public correspondence use the same unchanged workspace. -/
set_option autoImplicit false
set_option Elab.async false
namespace Tests.SourceCoreMixedFor
open Solcore Frontend SourceInference
open Tests.SourceCompilerFeatureSupport (get require boot word)

def workspace : Workspace.RawWorkspace := {
  entry := "main.solc", externalLibraries := [], mainSources := [{path := "main.solc", content := "pragma solcore;\n" ++ String.intercalate "\n" [
    "function mixedFor(flag: bool) returns (word, bool) {",
    "  let f = lam(value) { return value; };",
    "  let first = true;",
    "  let counter = 0;",
    "  for (let active = flag; active; counter += 1) {",
    "    if (first) { first = false; continue; } else { break; }",
    "  }",
    "  return (f(counter), f(flag));",
    "}" ]}] }
def options : SourceCoreCompiler.Options :=
  {checkingFuel := 1000, compilationFuel := 1000, specializationBudget := 128}
def runOptions : SourceCoreExecution.RunOptions :=
  {executionFuel := 300000, outputValidationFuel := 1000}

private def succeeded {artifact : SourceCoreExecution.Artifact}
    (label : String) : Except SourceCoreIndexedSession.Error (SourceCoreExecution.Outcome artifact) →
    IO (SourceCoreExecution.Completion artifact)
  | .ok (.succeeded result) => pure result
  | .ok (.failed reason _) => throw (IO.userError s!"{label}: language failure {reprStr reason}")
  | .ok (.exportError error _) => throw (IO.userError s!"{label}: output {reprStr error}")
  | .ok (.outOfFuel _) => throw (IO.userError s!"{label}: fuel exhausted")
  | .error error => throw (IO.userError s!"{label}: {reprStr error}")

def probe : IO Unit := do
  let program ← get "check mixed for" (checkProgram workspace options.checkingFuel)
  let source ← get "compile mixed for" (SourceCoreCompiler.compileChecked program
    (program.signatures.functions.map fun signature => SourceCompiler.Seed.declaration signature.id) options)
  let some cached := source.artifact? | throw (IO.userError "mixed for cache absent")
  require (program.functions.length == 1 && cached.indexed.base.functions.length == 1) "complete mixed cache changed"
  let recipe ← get "prepare mixed for" (SourceCoreIndexedSession.Recipe.prepare cached)
  let some root := recipe.roots[0]? | throw (IO.userError "mixed root absent")
  let facade ← get "public mixed for" (SourceCoreExecution.prepare source)
  let artifact ← facade.open
  let initial ← boot artifact
  let first ← succeeded "two iterations" (← initial.run root.key [.bool true] runOptions)
  require (first.value == .product (.word (word 1)) (.bool true)) "mixed true result"
  let second ← succeeded "zero iterations" (← first.session.run root.key [.bool false] runOptions)
  require (second.value == .product (.word (word 0)) (.bool false)) "mixed false result"
  let repeated ← succeeded "two iterations reused" (← second.session.run root.key [.bool true] runOptions)
  require (repeated.value == .product (.word (word 1)) (.bool true)) "mixed reused result"
  IO.println s!"MIXED_FOR_NATIVE_HEAPS: {[initial.heapSize,first.session.heapSize,second.session.heapSize,repeated.session.heapSize]}"
  IO.println "MIXED_FOR_ORIGINAL_INVENTORY: originals1/cache1"
  IO.println "MIXED_FOR_PROBE_PASS"

end Tests.SourceCoreMixedFor
end

section
-- leanmerge: from Solcore.Test.SourceCoreMixedForFixture
set_option autoImplicit false
set_option Elab.async false
namespace Tests.SourceCoreMixedFor
open Solcore Core Frontend SourceInference SourceSemantics CoreLowering

def observed (p : Prop) [Decidable p] (message : String) : IO (PLift p) :=
  if witness : p then pure ⟨witness⟩ else throw (IO.userError message)

structure CompiledFixture where
  recipe : SourceCoreIndexedSession.Recipe
  checked : checkProgram workspace options.checkingFuel = .ok recipe.compiled.sourceProgram
  seeds : List SourceCompiler.Seed
  facade : SourceCoreExecution.Compiled
  accepted : SourceCompiler.compileChecked recipe.compiled.sourceProgram seeds options = .ok facade
  selected : RecursiveNamedPreparedStageContracts.PublicRecipe facade recipe

def compileFixture : IO CompiledFixture := do
  match checked : checkProgram workspace options.checkingFuel with
  | .error errors => throw (IO.userError (reprStr errors))
  | .ok program =>
    let seeds := program.signatures.functions.map (fun signature => SourceCompiler.Seed.declaration signature.id)
    match generated : SourceCoreCompiler.compileChecked program seeds options with
    | .error error => throw (IO.userError (reprStr error))
    | .ok source =>
      match present : source.artifact? with
      | none => throw (IO.userError "mixed for artifact absent")
      | some cached =>
        match prepared : SourceCoreIndexedSession.Recipe.prepare cached with
        | .error error => throw (IO.userError (reprStr error))
        | .ok recipe =>
          match facade : SourceCoreExecution.prepare source with
          | .error error => throw (IO.userError (reprStr error))
          | .ok publicCompiled =>
            have sameProgram : recipe.compiled.sourceProgram = program :=
              (congrArg (·.sourceProgram) (SourceCoreIndexedSession.Recipe.prepare_compiled prepared)).trans
                ((source.artifact_fields present).1.trans (SourceCoreCompiler.compileChecked_program generated))
            return {
              recipe := recipe
              checked := by rw [sameProgram]; exact checked
              seeds := seeds
              facade := publicCompiled
              accepted := by
                rw [sameProgram]
                simpa only [SourceCoreExecution.compileChecked, generated, Except.mapError, bind, Except.bind] using facade
              selected := RecursiveNamedPreparedStageContracts.public_preparation present prepared facade }


structure Row (fixture : CompiledFixture) where
  original : SourceSpecialization.SpecializedFunction
  member : original ∈ fixture.recipe.compiled.validationPlan.specializations
  global : SourceCoreCalls.Signature
  index : Nat
  slot : CallableNamedMetadata.Slot fixture.recipe.compiled.indexed.base.globals index global
  globalKey : global.key = original.key
  substitution : original.parameterSubstitution = []
  ordinary : original.function.returnComptime = false
  ordinaryInputs : ∀ binder ∈ original.function.typedBody.inputs, binder.comptime = false

def observeRow (fixture : CompiledFixture) (name : String) : IO (Row fixture) := do
  let some signature := fixture.recipe.compiled.sourceProgram.signatures.functions.find? (fun signature => signature.name == name)
    | throw (IO.userError "mixed for original signature")
  match found : fixture.recipe.compiled.validationPlan.specializations.find?
      (fun row => decide (row.function.typedBody.owner = signature.id)) with
  | none => throw (IO.userError "mixed for original row")
  | some original =>
    match slot : fixture.recipe.compiled.indexed.base.globals.zipIdx.filter
        (fun pair => decide (pair.1.key = original.key)) with
    | [(global, index)] =>
      let ⟨globalKey⟩ ← observed (global.key = original.key) "mixed for global key"
      let ⟨substitution⟩ ← observed (original.parameterSubstitution = []) "mixed for substitution"
      let ⟨ordinary⟩ ← observed (original.function.returnComptime = false) "mixed for ordinary return"
      let ⟨ordinaryInputs⟩ ← observed (original.function.typedBody.inputs.all (fun binder => !binder.comptime) = true) "mixed for ordinary parameters"
      return {
        original := original
        member := List.mem_of_find?_eq_some found
        global := global
        index := index
        slot := by unfold CallableNamedMetadata.Slot; rw [globalKey]; exact slot
        globalKey := globalKey
        substitution := substitution
        ordinary := ordinary
        ordinaryInputs := by
          intro binder member
          have selected := List.all_eq_true.mp ordinaryInputs binder member
          cases marker : binder.comptime <;> simp_all }
    | _ => throw (IO.userError "mixed for unique physical slot")

structure ProfiledFixture where
  original : CompiledFixture
  originals : original.recipe.compiled.sourceProgram.functions.length = 1
  cached : original.recipe.compiled.indexed.base.functions.length = 1
  profiles : CellAwareImperativeNamedProgramProfiles.Profile original.recipe.compiled.indexed

def compileProfiledFixture : IO ProfiledFixture := do
  let original ← compileFixture
  let ⟨originals⟩ ← observed (original.recipe.compiled.sourceProgram.functions.length = 1)
    "mixed for complete original program"
  let ⟨cached⟩ ← observed (original.recipe.compiled.indexed.base.functions.length = 1)
    "mixed for complete compiler cache"
  let some profiles := CellAwareImperativeNamedProgramProfiles.profile? original.recipe.compiled.indexed
    | throw (IO.userError "mixed for complete profile rejected")
  return ⟨original, originals, cached, profiles⟩

theorem ProfiledFixture.ready (fixture : ProfiledFixture) :
    SourceCoreIndexedSession.Recipe.prepare fixture.original.recipe.compiled = .ok fixture.original.recipe := by
  obtain ⟨_, _, _, ready⟩ := RecursiveNamedPreparedStageContracts.public_compilation
    fixture.original.accepted fixture.original.selected
  exact ready

def profileProbe : IO Unit := do
  let fixture ← compileProfiledFixture
  let _row ← observeRow fixture.original "mixedFor"
  IO.println "MIXED_FOR_COMPLETE_PROFILE: originals1/cache1/profile1"

end Tests.SourceCoreMixedFor
end

section
-- leanmerge: from Solcore.Test.SourceCoreMixedForInventory
/-! The actual original row supplies the complete one-position named inventory.
Its selected compiler packet is retained through public root selection; no
other cached row is removed or replaced by a body execution assumption. -/
set_option autoImplicit false
set_option Elab.async false
namespace Tests.SourceCoreMixedFor
open Solcore Core Frontend SourceInference SourceSemantics CoreLowering
open CallableIndexedOwnedPreparedFiniteNamedInventories (Input Issued Inventory headers)

structure SelectedInventory (fixture : ProfiledFixture) (row : Row fixture.original) where
  input : Input fixture.original.recipe.compiled
  original : input.row = row.original
  packet : Issued input
  position : input.prepared.index = 0
  complete : fixture.original.recipe.compiled.indexed.base.functions = [input.prepared.named]

def SelectedInventory.rows {fixture : ProfiledFixture} {row : Row fixture.original}
    (selected : SelectedInventory fixture row) : Inventory [selected.input] :=
  .cons selected.packet .nil

theorem SelectedInventory.distinct {fixture : ProfiledFixture} {row : Row fixture.original}
    (selected : SelectedInventory fixture row) :
    ([selected.input].map (fun input => input.prepared.index)).Nodup := by
  simp

theorem ProfiledFixture.inventory (fixture : ProfiledFixture) (row : Row fixture.original)
    (wellFormed : ProgramWellFormed (Program.ofChecked fixture.original.recipe.compiled.sourceProgram)) :
    Nonempty (SelectedInventory fixture row) := by
  obtain ⟨prepared⟩ := RecursiveNamedPublicSpecializationMeaning.of_public_compile
    fixture.original.accepted fixture.original.selected row.member
  have range : SourceSemantics.ParameterSubstitution.RangeWellFormed
      (Context.ofSignatures fixture.original.recipe.compiled.sourceProgram.signatures)
      row.original.parameterSubstitution := by
    rw [row.substitution]
    intro name value found
    cases found
  let input : Input fixture.original.recipe.compiled := {
    row := row.original
    prepared := prepared
    range := range
    ordinaryReturn := row.ordinary
    ordinaryParameters := fun binder member => row.ordinaryInputs binder member
    target := by
      have target := SelectedCompilationCatalog.retained_target fixture.original.recipe.compiled
        wellFormed.signatures prepared.selected (prepared.same.symm ▸ prepared.origin)
      simpa only [prepared.same] using target
    slot := CallableIndexedOwnedPreparedOrdinaryCachedInputs.cached_slot
      fixture.original.recipe.compiled prepared.selected }
  obtain ⟨packet⟩ := CallableIndexedOwnedPreparedFiniteNamedInventories.issue wellFormed input
  have bound := (List.getElem?_eq_some_iff.mp prepared.selected).1
  rw [fixture.cached] at bound
  have position : prepared.index = 0 := by omega
  obtain ⟨named, complete⟩ := List.length_eq_one_iff.mp fixture.cached
  have selected := prepared.selected
  rw [complete, position] at selected
  have same : named = prepared.named := Option.some.inj selected
  exact ⟨⟨input, rfl, packet, position, by simpa only [same] using complete⟩⟩

theorem SelectedInventory.root_selection {fixture : ProfiledFixture} {row : Row fixture.original}
    (selected : SelectedInventory fixture row)
    {root : SourceCoreIndexedSession.Root fixture.original.recipe.compiled}
    (member : root ∈ fixture.original.recipe.roots) :
    RecursiveNamedPublicRootMeaning.RootSelection
      (values := .initial fixture.original.recipe.compiled.compatible.checked)
      (ambient := CallableIndexedAmbient.ambientDefinitions fixture.original.recipe.compiled.indexed)
      (program := Program.ofChecked fixture.original.recipe.compiled.sourceProgram)
      (headers selected.rows) root selected.packet.header := by
  obtain ⟨entry, present, shape⟩ := SourceCoreIndexedSession.Recipe.prepare_roots fixture.ready member
  obtain ⟨named, index, found, rest⟩ := shape
  have atIndex : fixture.original.recipe.compiled.indexed.base.functions[index]? = some named :=
    List.mk_mem_zipIdx_iff_getElem?.mp (List.mem_of_find?_eq_some found)
  have bound := (List.getElem?_eq_some_iff.mp atIndex).1
  rw [fixture.cached] at bound
  have indexEq : index = 0 := by omega
  have sourceSelected := selected.input.prepared.selected
  rw [selected.position] at sourceSelected
  rw [indexEq] at atIndex
  have same : selected.input.prepared.named = named := Option.some.inj (sourceSelected.symm.trans atIndex)
  refine ⟨by exact List.mem_cons_self, entry, present, ⟨named, index, found, rest⟩, ?_⟩
  rw [selected.packet.aligned.named, selected.packet.aligned.slot]
  change _ = some (selected.input.prepared.named, selected.input.prepared.index)
  simpa only [selected.position, same, indexEq] using found

theorem SelectedInventory.header_original {fixture : ProfiledFixture} {row : Row fixture.original}
    (selected : SelectedInventory fixture row) :
    selected.packet.header.named.specialized = row.original :=
  (congrArg (·.specialized) selected.packet.aligned.named).trans
    (selected.input.prepared.same.trans selected.original)

theorem SelectedInventory.profile {fixture : ProfiledFixture} {row : Row fixture.original}
    (selected : SelectedInventory fixture row) :
    Nonempty (CellAwareImperativeNamedProgramProfiles.Entry fixture.original.recipe.compiled.indexed
      selected.packet.header.named) := by
  rw [selected.packet.aligned.named]
  exact fixture.profiles.at_slot selected.input.prepared.selected

end Tests.SourceCoreMixedFor
end

section
-- leanmerge: from Solcore.Test.SourceCoreMixedForSource
/-! Every field is checked against the unchanged original loop body. -/
set_option autoImplicit false
set_option Elab.async false
namespace Tests.SourceCoreMixedFor
open Solcore Core Frontend SourceInference SourceSemantics
open Tests.SourceCoreGeneralizedIdentity (IdentityShape)
open Tests.SourceCoreSelectedInterleavedLocal (WordNode CallShape)
open Tests.SourceCoreMixedImperative (StatementAt BooleanAt)

structure Shape (source : TypedSource) where
  flag : TypedBinder
  active : TypedBinder
  first : TypedBinder
  counter : TypedBinder
  f : IdentityShape source
  zero : WordNode source
  one : WordNode source
  trueNode : BooleanAt source true
  firstFalse : BooleanAt source false
  inputRead : Tests.SourceCoreNamedBranch.Read source flag .bool
  guardRead : Tests.SourceCoreNamedBranch.Read source active .bool
  phaseRead : Tests.SourceCoreNamedBranch.Read source first .bool
  counterRead : Tests.SourceCoreNamedBranch.Read source counter .word
  flagRead : Tests.SourceCoreNamedBranch.Read source flag .bool
  wordCall : CallShape source f.binder counterRead.node.id .word
  boolCall : CallShape source f.binder flagRead.node.id .bool
  fLet : StatementAt source (.letDecl f.binder (some f.lambda.id))
  firstLet : StatementAt source (.letDecl first (some trueNode.node.id))
  counterLet : StatementAt source (.letDecl counter (some zero.node.id))
  firstWrite : StatementAt source (.assignValue ⟨⟨first.id,[],.bool⟩,[]⟩ .equal firstFalse.node.id)
  continuing : StatementAt source .continueStmt
  breaking : StatementAt source .breakStmt
  branch : StatementAt source (.ifThen phaseRead.node.id [firstWrite.node.id,continuing.node.id] (some [breaking.node.id]))
  loop : StatementAt source (.forLoop [.letDecl active (some inputRead.node.id)] guardRead.node.id
    [.assignValue ⟨⟨counter.id,[],.word⟩,[]⟩ .add one.node.id] [branch.node.id])
  tuple : ExpressionNode
  tupleFound : source.lookupExpression? tuple.id = some tuple
  tupleForm : tuple.form = .tuple [wordCall.node.id,boolCall.node.id]
  tupleRequirements : tuple.requirements = []
  tupleCoercions : tuple.coercions = []
  returned : StatementAt source (.returnStmt (some tuple.id))
  inputs : source.inputs = [flag]
  roots : source.roots = [.statement fLet.node.id,
    .statement firstLet.node.id,.statement counterLet.node.id,.statement loop.node.id,.statement returned.node.id]
  flagScheme : flag.scheme = .mono .bool
  activeScheme : active.scheme = .mono .bool
  firstScheme : first.scheme = .mono .bool
  counterScheme : counter.scheme = .mono .word
  zeroValue : zero.resolution.rawValue = 0
  oneValue : one.resolution.rawValue = 1
  fFlag : f.binder.id ≠ flag.id
  activeFlag : active.id ≠ flag.id
  activeF : active.id ≠ f.binder.id
  firstFlag : first.id ≠ flag.id
  firstF : first.id ≠ f.binder.id
  firstActive : first.id ≠ active.id
  counterFlag : counter.id ≠ flag.id
  counterF : counter.id ≠ f.binder.id
  counterActive : counter.id ≠ active.id
  counterFirst : counter.id ≠ first.id

private def observed_variant (p : Prop) [Decidable p] (message : String) : IO (PLift p) :=
  if witness : p then pure ⟨witness⟩ else throw (IO.userError message)

private def statementAt (source : TypedSource) (node : StatementNode) (form : StatementForm) :
    IO (StatementAt source form) := do
  let ⟨found⟩ ← observed_variant (source.lookupStatement? node.id = some node) "imperative statement identity"
  let ⟨formEq⟩ ← observed_variant (node.form = form) "imperative original statement form"
  return ⟨node,found,formEq⟩

private def identity (source : TypedSource) (binder : TypedBinder)
    (lambda parameterNode : ExpressionNode) (returned : StatementNode) : IO (IdentityShape source) := do
  let .lambda [parameter] (.variable typeVar) _ := lambda.form | throw (IO.userError "identity original lambda")
  let parameterRead ← Tests.SourceCoreNamedBranch.observeRead source parameter parameterNode (.variable typeVar)
  let ⟨scheme⟩ ← observed_variant (binder.scheme = ⟨[typeVar], .function (.variable typeVar) (.variable typeVar)⟩) "identity principal scheme"
  let ⟨requirements⟩ ← observed_variant (binder.schemeRequirements = []) "identity scheme requirements"
  let ⟨parameterScheme⟩ ← observed_variant (parameter.scheme = .mono (.variable typeVar)) "identity parameter"
  let ⟨parameterRequirements⟩ ← observed_variant (parameter.schemeRequirements = []) "identity parameter requirements"
  let ⟨found⟩ ← observed_variant (source.lookupExpression? lambda.id = some lambda) "identity lambda occurrence"
  let ⟨form⟩ ← observed_variant (lambda.form = .lambda [parameter] (.variable typeVar) [returned.id]) "identity body"
  let ⟨raw⟩ ← observed_variant (lambda.rawType = binder.scheme.body) "identity raw type"
  let ⟨type⟩ ← observed_variant (lambda.type = binder.scheme.body) "identity type"
  let ⟨lambdaRequirements⟩ ← observed_variant (lambda.requirements = []) "identity lambda requirements"
  let ⟨coercions⟩ ← observed_variant (lambda.coercions = []) "identity lambda coercions"
  let ⟨returnFound⟩ ← observed_variant (source.lookupStatement? returned.id = some returned) "identity return identity"
  let ⟨returnForm⟩ ← observed_variant (returned.form = .returnStmt (some parameterRead.node.id)) "identity return parameter"
  return ⟨binder,parameter,typeVar,lambda,returned,parameterRead,scheme,requirements,parameterScheme,
    parameterRequirements,found,form,raw,type,lambdaRequirements,coercions,returnFound,returnForm⟩

private def wordNode (source : TypedSource) (node : ExpressionNode) : IO (WordNode source) := do
  let .integerLiteral literal resolution := node.form | throw (IO.userError "imperative Word literal")
  let ⟨found⟩ ← observed_variant (source.lookupExpression? node.id = some node) "Word identity"
  let ⟨form⟩ ← observed_variant (node.form = .integerLiteral literal resolution) "Word form"
  let ⟨target⟩ ← observed_variant (resolution.targetType = .word) "Word target"
  let ⟨requirements⟩ ← observed_variant (node.requirements = [resolution.requirement]) "Word requirements"
  let ⟨coercions⟩ ← observed_variant (node.coercions = []) "Word coercions"
  let ⟨positive⟩ ← observed_variant (Frontend.isNegativeLiteral literal = false) "Word sign"
  return ⟨node,literal,resolution,found,form,target,requirements,coercions,positive⟩

private def booleanNode (source : TypedSource) (node : ExpressionNode) (value : Bool) :
    IO (BooleanAt source value) := do
  let .reference name _ := node.form | throw (IO.userError "loop Boolean form")
  let ⟨found⟩ ← observed_variant (source.lookupExpression? node.id = some node) "loop Boolean identity"
  let ⟨form⟩ ← observed_variant (node.form = .reference name (.builtinBoolean value)) "loop Boolean value"
  let ⟨requirements⟩ ← observed_variant (node.requirements = []) "loop Boolean requirements"
  let ⟨coercions⟩ ← observed_variant (node.coercions = []) "loop Boolean coercions"
  return ⟨node,name,found,form,requirements,coercions⟩

def observeShape (source : TypedSource) : IO (Shape source) := do
  let [flag] := source.inputs | throw (IO.userError "loop input")
  let .expression fRead :: .statement fReturn :: .expression fLambda :: .statement fInit ::
      .expression trueExpr :: .statement firstInit :: .expression zeroExpr :: .statement counterInit ::
      .expression inputNode :: .expression guardNode :: .expression phaseNode ::
      .expression firstFalseExpr :: .statement firstWriteNode :: .statement continuingNode ::
      .statement breakingNode :: .statement branchNode :: .expression oneExpr :: .statement loopNode ::
      .expression counterNode :: .expression wordCallee :: .expression wordCallNode ::
      .expression flagNode :: .expression boolCallee :: .expression boolCallNode ::
      .expression tuple :: .statement returnNode :: [] := source.nodes
    | throw (IO.userError "for original graph")
  let .letDecl fBinder _ := fInit.form | throw (IO.userError "loop f declaration")
  let .forLoop [.letDecl active _] _ _ _ := loopNode.form | throw (IO.userError "for active header declaration")
  let .letDecl first _ := firstInit.form | throw (IO.userError "loop first declaration")
  let .letDecl counter _ := counterInit.form | throw (IO.userError "loop counter declaration")
  let f ← identity source fBinder fLambda fRead fReturn
  let zero ← wordNode source zeroExpr
  let one ← wordNode source oneExpr
  let trueNode ← booleanNode source trueExpr true
  let firstFalse ← booleanNode source firstFalseExpr false
  let inputRead ← Tests.SourceCoreNamedBranch.observeRead source flag inputNode .bool
  let guardRead ← Tests.SourceCoreNamedBranch.observeRead source active guardNode .bool
  let phaseRead ← Tests.SourceCoreNamedBranch.observeRead source first phaseNode .bool
  let counterRead ← Tests.SourceCoreNamedBranch.observeRead source counter counterNode .word
  let flagRead ← Tests.SourceCoreNamedBranch.observeRead source flag flagNode .bool
  let wordCall ← Tests.SourceCoreSelectedInterleavedLocal.observeCall source f.binder counterRead.node.id .word wordCallee wordCallNode
  let boolCall ← Tests.SourceCoreSelectedInterleavedLocal.observeCall source f.binder flagRead.node.id .bool boolCallee boolCallNode
  let fLet ← statementAt source fInit (.letDecl f.binder (some f.lambda.id))
  let firstLet ← statementAt source firstInit (.letDecl first (some trueNode.node.id))
  let counterLet ← statementAt source counterInit (.letDecl counter (some zero.node.id))
  let firstWrite ← statementAt source firstWriteNode (.assignValue ⟨⟨first.id,[],.bool⟩,[]⟩ .equal firstFalse.node.id)
  let continuing ← statementAt source continuingNode .continueStmt
  let breaking ← statementAt source breakingNode .breakStmt
  let branch ← statementAt source branchNode (.ifThen phaseRead.node.id [firstWrite.node.id,continuing.node.id] (some [breaking.node.id]))
  let loop ← statementAt source loopNode (.forLoop [.letDecl active (some inputRead.node.id)] guardRead.node.id
    [.assignValue ⟨⟨counter.id,[],.word⟩,[]⟩ .add one.node.id] [branch.node.id])
  let returned ← statementAt source returnNode (.returnStmt (some tuple.id))
  let ⟨tupleFound⟩ ← observed_variant (source.lookupExpression? tuple.id = some tuple) "loop tupleFound"
  let ⟨tupleForm⟩ ← observed_variant (tuple.form = .tuple [wordCall.node.id,boolCall.node.id]) "loop tupleForm"
  let ⟨tupleRequirements⟩ ← observed_variant (tuple.requirements = []) "loop tupleRequirements"
  let ⟨tupleCoercions⟩ ← observed_variant (tuple.coercions = []) "loop tupleCoercions"
  let ⟨inputs⟩ ← observed_variant (source.inputs = [flag]) "loop inputs"
  let ⟨roots⟩ ← observed_variant (source.roots = [.statement fLet.node.id,.statement firstLet.node.id,.statement counterLet.node.id,.statement loop.node.id,.statement returned.node.id]) "loop roots"
  let ⟨flagScheme⟩ ← observed_variant (flag.scheme = .mono .bool) "loop flagScheme"
  let ⟨activeScheme⟩ ← observed_variant (active.scheme = .mono .bool) "loop activeScheme"
  let ⟨firstScheme⟩ ← observed_variant (first.scheme = .mono .bool) "loop firstScheme"
  let ⟨counterScheme⟩ ← observed_variant (counter.scheme = .mono .word) "loop counterScheme"
  let ⟨zeroValue⟩ ← observed_variant (zero.resolution.rawValue = 0) "loop zeroValue"
  let ⟨oneValue⟩ ← observed_variant (one.resolution.rawValue = 1) "loop oneValue"
  let ⟨fFlag⟩ ← observed_variant (f.binder.id ≠ flag.id) "loop fFlag"
  let ⟨activeFlag⟩ ← observed_variant (active.id ≠ flag.id) "loop activeFlag"
  let ⟨activeF⟩ ← observed_variant (active.id ≠ f.binder.id) "loop activeF"
  let ⟨firstFlag⟩ ← observed_variant (first.id ≠ flag.id) "loop firstFlag"
  let ⟨firstF⟩ ← observed_variant (first.id ≠ f.binder.id) "loop firstF"
  let ⟨firstActive⟩ ← observed_variant (first.id ≠ active.id) "loop firstActive"
  let ⟨counterFlag⟩ ← observed_variant (counter.id ≠ flag.id) "loop counterFlag"
  let ⟨counterF⟩ ← observed_variant (counter.id ≠ f.binder.id) "loop counterF"
  let ⟨counterActive⟩ ← observed_variant (counter.id ≠ active.id) "loop counterActive"
  let ⟨counterFirst⟩ ← observed_variant (counter.id ≠ first.id) "loop counterFirst"
  return {
    flag := flag
    active := active
    first := first
    counter := counter
    f := f
    zero := zero
    one := one
    trueNode := trueNode
    firstFalse := firstFalse
    inputRead := inputRead
    guardRead := guardRead
    phaseRead := phaseRead
    counterRead := counterRead
    flagRead := flagRead
    wordCall := wordCall
    boolCall := boolCall
    fLet := fLet
    firstLet := firstLet
    counterLet := counterLet
    firstWrite := firstWrite
    continuing := continuing
    breaking := breaking
    branch := branch
    loop := loop
    tuple := tuple
    returned := returned
    tupleFound := tupleFound
    tupleForm := tupleForm
    tupleRequirements := tupleRequirements
    tupleCoercions := tupleCoercions
    inputs := inputs
    roots := roots
    flagScheme := flagScheme
    activeScheme := activeScheme
    firstScheme := firstScheme
    counterScheme := counterScheme
    zeroValue := zeroValue
    oneValue := oneValue
    fFlag := fFlag
    activeFlag := activeFlag
    activeF := activeF
    firstFlag := firstFlag
    firstF := firstF
    firstActive := firstActive
    counterFlag := counterFlag
    counterF := counterF
    counterActive := counterActive
    counterFirst := counterFirst
  }

end Tests.SourceCoreMixedFor
end

section
-- leanmerge: from Solcore.Test.SourceCoreMixedForSourceLoop
/-! Actual header allocation, continue/post, and break execution preserve the
earlier generalized descriptor. The header environment is restored on exit. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
namespace Tests.SourceCoreMixedFor
open Solcore Core Frontend SourceInference SourceSemantics
open Tests.SourceCoreMixedImperative

def outerHeap (base : Dynamic.Heap) (first : Bool) (counter : Word) : Dynamic.Heap :=
  { base with cells := base.cells ++ [⟨.bool,some (.bool first),none⟩,⟨.word,some (.word counter),none⟩] }
def phaseHeap (base : Dynamic.Heap) (active first : Bool) (counter : Word) : Dynamic.Heap :=
  { base with cells := base.cells ++ [⟨.bool,some (.bool first),none⟩,
    ⟨.word,some (.word counter),none⟩,⟨.bool,some (.bool active),none⟩] }
def outerEnvironment {source : TypedSource} (shape : Shape source)
    (base : Dynamic.Heap) (environment : Dynamic.Environment) : Dynamic.Environment :=
  (shape.counter.id,⟨base.cells.length + 1⟩) :: (shape.first.id,⟨base.cells.length⟩) :: environment
def phaseEnvironment {source : TypedSource} (shape : Shape source)
    (base : Dynamic.Heap) (environment : Dynamic.Environment) : Dynamic.Environment :=
  (shape.active.id,⟨base.cells.length + 2⟩) :: outerEnvironment shape base environment

theorem outerHeap.prefix (base : Dynamic.Heap) (first : Bool) (counter : Word) :
    HeapAppends base (outerHeap base first counter) := ⟨_,rfl⟩
theorem phaseHeap.prefix (base : Dynamic.Heap) (active first : Bool) (counter : Word) :
    HeapAppends base (phaseHeap base active first counter) := ⟨_,rfl⟩

private theorem cell_append (earlier : List Dynamic.Cell) {tail : List Dynamic.Cell}
    {index : Nat} {cell : Dynamic.Cell} (read : Dynamic.Heap.CellAt tail index cell) :
    Dynamic.Heap.CellAt (earlier ++ tail) (earlier.length + index) cell := by
  induction earlier with
  | nil => simpa using read
  | cons head rest ih => simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using Dynamic.Heap.CellAt.tail ih

private theorem write_append (earlier : List Dynamic.Cell) {before after : List Dynamic.Cell}
    {index : Nat} {cell : Dynamic.Cell} (write : Dynamic.Heap.CellsWrite before index cell after) :
    Dynamic.Heap.CellsWrite (earlier ++ before) (earlier.length + index) cell (earlier ++ after) := by
  induction earlier with
  | nil => simpa using write
  | cons head rest ih => simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using Dynamic.Heap.CellsWrite.tail ih

theorem phaseHeap.active (base : Dynamic.Heap) (active first : Bool) (counter : Word) :
    Dynamic.Heap.Reads (phaseHeap base active first counter) ⟨base.cells.length+2⟩ ⟨.bool,some (.bool active),none⟩ :=
  .intro (cell_append base.cells (.tail (.tail .head)))
theorem phaseHeap.first (base : Dynamic.Heap) (active first : Bool) (counter : Word) :
    Dynamic.Heap.Reads (phaseHeap base active first counter) ⟨base.cells.length⟩ ⟨.bool,some (.bool first),none⟩ := by
  exact .intro (by simpa only [phaseHeap,Nat.add_zero] using cell_append base.cells (Dynamic.Heap.CellAt.head (cells := [⟨.word,some (.word counter),none⟩,⟨.bool,some (.bool active),none⟩])))
theorem phaseHeap.counter (base : Dynamic.Heap) (active first : Bool) (counter : Word) :
    Dynamic.Heap.Reads (phaseHeap base active first counter) ⟨base.cells.length+1⟩ ⟨.word,some (.word counter),none⟩ :=
  .intro (cell_append base.cells (.tail .head))
theorem phaseHeap.write_first (base : Dynamic.Heap) (active first next : Bool) (counter : Word) :
    Dynamic.Heap.Writes (phaseHeap base active first counter) ⟨base.cells.length⟩ (some (.bool next))
      (phaseHeap base active next counter) := by
  exact .intro (phaseHeap.first base active first counter) (by simpa only [phaseHeap,Nat.add_zero] using write_append base.cells (Dynamic.Heap.CellsWrite.head))
theorem phaseHeap.write_counter (base : Dynamic.Heap) (active first : Bool) (counter next : Word) :
    Dynamic.Heap.Writes (phaseHeap base active first counter) ⟨base.cells.length+1⟩ (some (.word next))
      (phaseHeap base active first next) :=
  .intro (phaseHeap.counter base active first counter) (write_append base.cells (.tail .head))

theorem Shape.active_stored {source : TypedSource} (shape : Shape source) (base : Dynamic.Heap)
    (environment : Dynamic.Environment) (active first : Bool) (counter : Word) :
    StoredValue shape.active (phaseEnvironment shape base environment) (phaseHeap base active first counter) (.bool active) :=
  ⟨_,_,.head,phaseHeap.active base active first counter,rfl,rfl⟩
theorem Shape.first_stored {source : TypedSource} (shape : Shape source) (base : Dynamic.Heap)
    (environment : Dynamic.Environment) (active first : Bool) (counter : Word) :
    StoredValue shape.first (phaseEnvironment shape base environment) (phaseHeap base active first counter) (.bool first) :=
  ⟨_,_,.tail (Ne.symm shape.firstActive) (.tail shape.counterFirst .head),phaseHeap.first base active first counter,rfl,rfl⟩
theorem Shape.counter_stored {source : TypedSource} (shape : Shape source) (base : Dynamic.Heap)
    (environment : Dynamic.Environment) (active first : Bool) (counter : Word) :
    StoredValue shape.counter (outerEnvironment shape base environment) (phaseHeap base active first counter) (.word counter) :=
  ⟨_,_,.head,phaseHeap.counter base active first counter,rfl,rfl⟩

private theorem bare_assign {program : SourceSemantics.Program} {source : TypedSource}
    {context : SourceSemantics.Context} {evidence : Dynamic.EvidenceEnvironment}
    {environment : Dynamic.Environment} {before after : Dynamic.Heap}
    {binder : Resolved.LocalId} {type : TypeSystem.Ty} {operator : Syntax.ValueAssignOp}
    {rhs : ExpressionId} {location : Dynamic.Location} {old right updated : Dynamic.Value}
    (lookup : Dynamic.Environment.LooksUp environment binder location)
    (read : Dynamic.Heap.Reads before location ⟨type,some old,none⟩)
    (evaluates : Dynamic.ExpressionEvaluates program context evidence source environment before rhs right before)
    (operation : Dynamic.AssignmentValueApplies operator (some old) right updated)
    (write : Dynamic.Heap.Writes before location (some updated) after)
    (plain : ∀ fixed, type = .fixed fixed → ¬ FixedCheckedCompound operator := by intro _ same; cases same) :
    Dynamic.SourcePlaceAssignment program context evidence source (Dynamic.CompoundAssignmentApplies type operator)
      environment before ⟨binder,[],type⟩ rhs updated after :=
  .intro (.intro lookup read .nil read .initialized .nil) evaluates
    (.intro read rfl .initialized (.leaf (.primitive plain operation)) write)

private theorem Shape.post_trace {program : SourceSemantics.Program} {source : TypedSource}
    (shape : Shape source) {context : SourceSemantics.Context} (evidence : Dynamic.EvidenceEnvironment)
    (base : Dynamic.Heap) (environment : Dynamic.Environment) (counter : Word)
    (unique : NodeOccurrencesUnique source) (oneTyped : ExpressionHasType source context shape.one.node.id .word) :
    Dynamic.ForItemsExecute program context evidence source (phaseEnvironment shape base environment)
      (phaseHeap base true false counter)
      [.assignValue ⟨⟨shape.counter.id,[],.word⟩,[]⟩ .add shape.one.node.id] context
      (phaseEnvironment shape base environment) (phaseHeap base true false (counter.add (Word.ofNatModulo 1))) := by
  have literal := shape.one.evaluates (program := program) evidence (phaseEnvironment shape base environment)
    (phaseHeap base true false counter) unique oneTyped
  rw [shape.oneValue] at literal
  exact .cons (.assignValue (bare_assign (.tail (Ne.symm shape.counterActive) .head)
    (phaseHeap.counter base true false counter) literal (.add (.wordAdd _ _))
    (phaseHeap.write_counter base true false counter _))) .nil

private theorem Shape.branch_first {program : SourceSemantics.Program} {source : TypedSource}
    (shape : Shape source) (context : SourceSemantics.Context) (evidence : Dynamic.EvidenceEnvironment)
    (base : Dynamic.Heap) (environment : Dynamic.Environment) (counter : Word) :
    Dynamic.StatementExecutes program context evidence source (phaseEnvironment shape base environment)
      (phaseHeap base true true counter) shape.branch.node.id context
      (.continuing (phaseEnvironment shape base environment)) (phaseHeap base true false counter) := by
  have assigned := Dynamic.StatementExecutes.assignValue (program := program) (context := context)
    (evidence := evidence) (environment := phaseEnvironment shape base environment)
    (lookupStatement?_sound shape.firstWrite.found) shape.firstWrite.formEq
    (bare_assign (.tail (Ne.symm shape.firstActive) (.tail shape.counterFirst .head))
      (phaseHeap.first base true true counter) (boolean_value shape.firstFalse)
      (.equal _ _) (phaseHeap.write_first base true true false counter))
  exact .ifTrue (lookupStatement?_sound shape.branch.found) shape.branch.formEq
    (read_value shape.phaseRead (shape.first_stored base environment true true counter))
    (.cons assigned (.terminal (.continueStmt (lookupStatement?_sound shape.continuing.found) shape.continuing.formEq) (.continuing _)))

private theorem Shape.branch_second {program : SourceSemantics.Program} {source : TypedSource}
    (shape : Shape source) (context : SourceSemantics.Context) (evidence : Dynamic.EvidenceEnvironment)
    (base : Dynamic.Heap) (environment : Dynamic.Environment) (counter : Word) :
    Dynamic.StatementExecutes program context evidence source (phaseEnvironment shape base environment)
      (phaseHeap base true false counter) shape.branch.node.id context
      (.breaking (phaseEnvironment shape base environment)) (phaseHeap base true false counter) :=
  .ifFalseWithElse (lookupStatement?_sound shape.branch.found) shape.branch.formEq
    (read_value shape.phaseRead (shape.first_stored base environment true false counter))
    (.terminal (.breakStmt (lookupStatement?_sound shape.breaking.found) shape.breaking.formEq) (.breaking _))

def loopCounter (flag : Bool) : Word := Word.ofNatModulo (if flag then 1 else 0)

theorem Shape.loop_trace {program : SourceSemantics.Program} {source : TypedSource} (shape : Shape source)
    {context final : SourceSemantics.Context} {control : ControlContext} {facts : StatementFacts}
    (evidence : Dynamic.EvidenceEnvironment) (base : Dynamic.Heap) (environment : Dynamic.Environment)
    (unique : NodeOccurrencesUnique source)
    (typed : StatementHasType source control context shape.loop.node.id final facts) (flag : Bool)
    (flagStored : StoredValue shape.flag (outerEnvironment shape base environment)
      (outerHeap base true (Word.ofNatModulo 0)) (.bool flag)) :
    Dynamic.StatementExecutes program context evidence source (outerEnvironment shape base environment)
      (outerHeap base true (Word.ofNatModulo 0)) shape.loop.node.id final
      (.fallthrough (outerEnvironment shape base environment)) (phaseHeap base flag (!flag) (loopCounter flag)) := by
  have form := form_at unique shape.loop.found typed
  rw [shape.loop.formEq] at form
  cases form with
  | @forLoop _ _ _ _ loopContext _ _ _ initial _ _ post =>
    cases initial with
    | cons initialized tail =>
      cases tail
      cases initialized with
      | letInitialized _ mono _ extended =>
        cases post with
        | cons assigned tail =>
          cases assigned with
          | assignValue assigned =>
            have oneTyped : ExpressionHasType source loopContext shape.one.node.id .word := by
              cases assigned with
              | wordCompound _ _ value _ => exact value
              | fixedCompound _ place _ _ => exact absurd place.type_eq (by intro same; cases same)
              | shiftCompound kind _ _ _ _ _ => cases kind
            have allocated : Dynamic.Heap.Allocates (outerHeap base true (Word.ofNatModulo 0))
                shape.active.scheme.body (some (.bool flag)) ⟨base.cells.length+2⟩
                (phaseHeap base flag true (Word.ofNatModulo 0)) := by
              rw [shape.activeScheme]
              simpa only [outerHeap,phaseHeap,TypeSystem.Scheme.mono,List.length_append,List.length_cons,
                List.length_nil,List.append_assoc,List.cons_append,List.nil_append] using
                (Dynamic.Heap.Allocates.append (heap := outerHeap base true (Word.ofNatModulo 0))
                  (type := .bool) (value := some (.bool flag)))
            apply Dynamic.StatementExecutes.forLoop (program := program) (evidence := evidence)
              (loopFinalContext := loopContext) (outcome := .fallthrough (phaseEnvironment shape base environment))
              (lookupStatement?_sound shape.loop.found) shape.loop.formEq
              (.cons (.letInitialized (read_value shape.inputRead flagStored) mono extended allocated) .nil)
            cases flag with
            | false => exact .done (read_value shape.guardRead (shape.active_stored base environment false true _))
            | true =>
              have postTrace := shape.post_trace (program := program) evidence base environment (Word.ofNatModulo 0) unique oneTyped
              have add0 : (Word.ofNatModulo 0).add (Word.ofNatModulo 1) = Word.ofNatModulo 1 := by decide
              rw [add0] at postTrace
              exact .nextContinue (read_value shape.guardRead (shape.active_stored base environment true true _))
                (.terminal (shape.branch_first _ evidence base environment _) (.continuing _)) postTrace
                (.breaks (read_value shape.guardRead (shape.active_stored base environment true false _))
                  (.terminal (shape.branch_second _ evidence base environment _) (.breaking _)))
      | letInitializedGeneralized impossible _ _ _ _ =>
        exact (impossible (by rw [shape.activeScheme]; rfl)).elim

end Tests.SourceCoreMixedFor
end

section
-- leanmerge: from Solcore.Test.SourceCoreMixedForSourceFirst
/-! The complete ordinary Source body constructs its descriptor, runs the real
zero/two-iteration for loop with continue and break, then invokes the same descriptor at Word and Bool. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
namespace Tests.SourceCoreMixedFor
open Solcore Core Frontend SourceInference SourceSemantics
open Tests.SourceCoreMixedImperative

private theorem initializer_typed {source : TypedSource} {binder : TypedBinder} {initializer : ExpressionId}
    (site : StatementAt source (.letDecl binder (some initializer)))
    {context final : SourceSemantics.Context} {control : ControlContext} {facts : StatementFacts}
    (unique : NodeOccurrencesUnique source) (mono : binder.scheme.quantified = [])
    (typed : StatementHasType source control context site.node.id final facts) :
    ExpressionHasType source context initializer binder.scheme.body := by
  have form := form_at unique site.found typed
  rw [site.formEq] at form
  cases form with
  | letInitialized value _ _ => exact value
  | letInitializedGeneralized impossible _ _ _ _ => exact (impossible mono).elim

private theorem tuple_typed {source : TypedSource} (shape : Shape source)
    {context : SourceSemantics.Context} {type : TypeSystem.Ty}
    (unique : NodeOccurrencesUnique source) (typed : ExpressionHasType source context shape.tuple.id type) :
    ∃ left right, ExpressionHasType source context shape.wordCall.node.id left ∧
      ExpressionHasType source context shape.boolCall.node.id right := by
  cases typed with
  | intro contains raw _ _ _ _ =>
    cases Option.some.inj ((lookupExpression?_complete unique contains).symm.trans shape.tupleFound)
    rw [shape.tupleForm] at raw
    cases raw with
    | tuple elements =>
      cases elements with
      | cons first rest =>
        cases rest with
        | cons second _ => exact ⟨_,_,first,second⟩

theorem Shape.body_from_source {program : SourceSemantics.Program} {source : TypedSource} (shape : Shape source)
    {context final : SourceSemantics.Context} {control : ControlContext} {facts : BodyFacts}
    {evidence : Dynamic.EvidenceEnvironment} {environment : Dynamic.Environment} {before : Dynamic.Heap}
    (state : SourceState program source context evidence environment before) (wellFormed : ProgramWellFormed program)
    (typed : StatementsHaveType source control context
      [shape.fLet.node.id,shape.firstLet.node.id,shape.counterLet.node.id,
       shape.loop.node.id,shape.returned.node.id] final facts)
    (flag : Bool) (flagStored : StoredValue shape.flag environment before (.bool flag)) :
    ∃ finalContext after, Dynamic.FunctionStatementsExecute program context evidence source environment before
      [shape.fLet.node.id,shape.firstLet.node.id,shape.counterLet.node.id,
       shape.loop.node.id,shape.returned.node.id] finalContext
      (.returned (.product (.word (loopCounter flag)) (.bool flag))) after ∧ HeapAppends before after := by
  obtain ⟨fContext,_,_,fTyped,tail1⟩ := head_tail typed
  obtain ⟨firstContext,_,_,firstTyped,tail2⟩ := head_tail tail1
  obtain ⟨counterContext,_,_,counterTyped,tail3⟩ := head_tail tail2
  obtain ⟨loopContext,_,_,loopTyped,tail4⟩ := head_tail tail3
  obtain ⟨_,_,_,returnTyped,_⟩ := head_tail tail4
  obtain ⟨fTrace,fState,fStored,_fExtended⟩ := generalized_step shape.f shape.fLet state wellFormed fTyped
  let base := identityHeap shape.f context environment before
  let outer : Dynamic.Environment := (shape.f.binder.id,(identityLocation source environment before)) :: environment
  have baseAppend : HeapAppends before base := identityHeap_appends shape.f context environment before
  have flagAtF := (flagStored.mono baseAppend).under (identityLocation source environment before) shape.fFlag
  obtain ⟨firstTrace,firstState,_,firstExtended⟩ := ordinary_step shape.firstLet fState wellFormed
    (by rw [shape.firstScheme]; rfl) firstTyped (boolean_value shape.trueNode)
  let firstHeap := valueHeap base shape.first (.bool true)
  have zeroTyped := initializer_typed shape.counterLet state.runtime.graph.nodeOccurrencesUnique
    (by rw [shape.counterScheme]; rfl) counterTyped
  have zeroTrace := shape.zero.evaluates (program := program) evidence
    ((shape.first.id,⟨base.cells.length⟩) :: outer)
    firstHeap state.runtime.graph.nodeOccurrencesUnique zeroTyped
  rw [shape.zeroValue] at zeroTrace
  obtain ⟨counterTrace,counterState,_,counterExtended⟩ := ordinary_step shape.counterLet firstState wellFormed
    (by rw [shape.counterScheme]; rfl) counterTyped zeroTrace
  have sameHeap : valueHeap firstHeap shape.counter (.word (Word.ofNatModulo 0)) =
      outerHeap base true (Word.ofNatModulo 0) := by
    simp only [firstHeap,valueHeap,outerHeap,shape.firstScheme,shape.counterScheme,
      TypeSystem.Scheme.mono,List.append_assoc,List.cons_append,List.nil_append]
  have sameEnvironment :
      (shape.counter.id,⟨firstHeap.cells.length⟩) :: (shape.first.id,⟨base.cells.length⟩) :: outer =
      outerEnvironment shape base outer := by
    simp only [firstHeap,valueHeap,outerEnvironment,List.length_append,List.length_cons,List.length_nil]
  rw [sameHeap,sameEnvironment] at counterState counterTrace
  have flagAtOuter : StoredValue shape.flag (outerEnvironment shape base outer)
      (outerHeap base true (Word.ofNatModulo 0)) (.bool flag) :=
    ((flagAtF.mono (outerHeap.prefix base true (Word.ofNatModulo 0))).under
      ⟨base.cells.length⟩ shape.firstFlag).under ⟨base.cells.length+1⟩ shape.counterFlag
  have loopTrace := shape.loop_trace (program := program) evidence base outer
    state.runtime.graph.nodeOccurrencesUnique loopTyped flag flagAtOuter
  have loopForm := form_at state.runtime.graph.nodeOccurrencesUnique shape.loop.found loopTyped
  rw [shape.loop.formEq] at loopForm
  cases loopForm with
  | forLoop _ _ _ _ =>
    have afterState := counterState.after_statement wellFormed loopTyped loopTrace
    have fAtLoop : StoredIdentity shape.f counterContext (outerEnvironment shape base outer)
        (phaseHeap base flag (!flag) (loopCounter flag)) := by
      rcases fStored with ⟨definitionContext,captured,location,cell,lookup,read,descriptor,fields⟩
      exact ⟨definitionContext,captured,location,cell,
        .tail shape.counterF (.tail shape.firstF lookup),
        (phaseHeap.prefix base flag (!flag) (loopCounter flag)).read read,descriptor,
        (fields.trans (.ofBinderExtends firstExtended)).trans (.ofBinderExtends counterExtended)⟩
    have flagAtLoop : StoredValue shape.flag (outerEnvironment shape base outer)
        (phaseHeap base flag (!flag) (loopCounter flag)) (.bool flag) :=
      ((flagAtF.mono (phaseHeap.prefix base flag (!flag) (loopCounter flag))).under
        ⟨base.cells.length⟩ shape.firstFlag).under ⟨base.cells.length+1⟩ shape.counterFlag
    have returnForm := form_at state.runtime.graph.nodeOccurrencesUnique shape.returned.found returnTyped
    rw [shape.returned.formEq] at returnForm
    cases returnForm with
    | returnValue tupleTyped =>
      obtain ⟨_,_,wordTyped,boolTyped⟩ := tuple_typed shape state.runtime.graph.nodeOccurrencesUnique tupleTyped
      obtain ⟨wordHeap,wordTrace,wordAppend⟩ := fAtLoop.invoke afterState wellFormed shape.wordCall
        (.inl rfl) wordTyped (read_value shape.counterRead (shape.counter_stored base outer flag (!flag) (loopCounter flag)))
      have wordState := afterState.after_expression wellFormed wordTyped wordTrace
      obtain ⟨after,boolTrace,boolAppend⟩ := (fAtLoop.mono wordAppend).invoke wordState wellFormed shape.boolCall
        (.inr rfl) boolTyped (read_value shape.flagRead (flagAtLoop.mono wordAppend))
      have tupleTrace : Dynamic.ExpressionEvaluates program counterContext evidence source
          (outerEnvironment shape base outer) (phaseHeap base flag (!flag) (loopCounter flag)) shape.tuple.id
          (.product (.word (loopCounter flag)) (.bool flag)) after := by
        apply Dynamic.ExpressionEvaluates.intro (lookupExpression?_sound shape.tupleFound)
        · rw [shape.tupleForm]
          exact .tuple (by rw [shape.tupleRequirements,shape.tupleCoercions]; rfl)
            (.cons wordTrace (.cons boolTrace .nil)) (.cons (.singleton _))
        · rw [shape.tupleCoercions]; exact .nil
      have returned := Dynamic.StatementExecutes.returnValue (lookupStatement?_sound shape.returned.found)
        shape.returned.formEq tupleTrace
      refine ⟨counterContext,after,.cons fTrace (.cons firstTrace (.cons counterTrace (.cons loopTrace ?_))),
        baseAppend.trans ((phaseHeap.prefix base flag (!flag) (loopCounter flag)).trans (wordAppend.trans boolAppend))⟩
      apply Dynamic.FunctionStatementsExecute.singleton (lookupStatement?_sound shape.returned.found)
      · intro expression impossible; rw [shape.returned.formEq] at impossible; cases impossible
      · exact returned

end Tests.SourceCoreMixedFor
end

section
-- leanmerge: from Solcore.Test.SourceCoreMixedForSelectedSource
/-! The selected actual header receives the original Bool argument by Source
allocation. Original program typing then constructs the complete Source body
execution, before any target execution is considered. -/
set_option autoImplicit false
set_option Elab.async false
namespace Tests.SourceCoreMixedFor
open Solcore Core Frontend SourceInference SourceSemantics CoreLowering
open Tests.SourceCoreMixedImperative (SourceState StoredValue)

private theorem roots_injective {left right : List StatementId}
    (same : left.map NodeId.statement = right.map NodeId.statement) : left = right := by
  induction left generalizing right with
  | nil => cases right <;> simp at same ⊢
  | cons head rest ih =>
    cases right with
    | nil => simp at same
    | cons other tail =>
      simp only [List.map_cons, List.cons.injEq] at same
      cases same.1
      exact congrArg (List.cons head) (ih same.2)

variable {fixture : ProfiledFixture} {row : Row fixture.original}

theorem SelectedInventory.source_eq (selected : SelectedInventory fixture row) :
    selected.packet.header.function.source = row.original.function.typedBody :=
  selected.packet.header.agreement.source.trans
    (congrArg (fun named => named.function.typedBody) selected.header_original)

def SelectedInventory.shape (selected : SelectedInventory fixture row)
    (original : Shape row.original.function.typedBody) :
    Shape selected.packet.header.function.source :=
  selected.source_eq.symm ▸ original

theorem SelectedInventory.parameters (selected : SelectedInventory fixture row)
    (shape : Shape selected.packet.header.function.source) :
    selected.packet.header.function.parameters = [shape.flag] :=
  selected.packet.header.parameters.trans (selected.packet.header.inputs.symm.trans shape.inputs)

theorem SelectedInventory.input_types (selected : SelectedInventory fixture row)
    (shape : Shape selected.packet.header.function.source) :
    selected.packet.header.types = [.bool] := by
  have types := Dynamic.MonoBindersExtend.bodyTypes_eq selected.packet.header.extended
  simpa only [selected.parameters shape, List.map_cons, List.map_nil,
    shape.flagScheme, TypeSystem.Scheme.mono] using types.symm

theorem SelectedInventory.statements (selected : SelectedInventory fixture row)
    (shape : Shape selected.packet.header.function.source) :
    selected.packet.header.function.body = [shape.fLet.node.id, shape.firstLet.node.id, shape.counterLet.node.id, shape.loop.node.id, shape.returned.node.id] :=
  roots_injective (selected.packet.header.agreement.roots.symm.trans shape.roots)

def flagHeap (before : Dynamic.Heap) (flag : Bool) : Dynamic.Heap :=
  { before with cells := before.cells ++ [{type := .bool, value := some (.bool flag)}] }

def flagEnvironment (binder : TypedBinder) (before : Dynamic.Heap) : Dynamic.Environment :=
  [(binder.id, ⟨before.cells.length⟩)]

/-- Source parameters and the complete independent body are obtained from the
actual selected Header and the original program typing certificate. -/
theorem SelectedInventory.source_body (selected : SelectedInventory fixture row)
    (shape : Shape selected.packet.header.function.source)
    (wellFormed : ProgramWellFormed (Program.ofChecked fixture.original.recipe.compiled.sourceProgram))
    (before : Dynamic.Heap) (flag : Bool)
    (heapTyped : Dynamic.HeapWellTyped selected.packet.header.function.context before) :
    Dynamic.BindersAllocate [] before selected.packet.header.function.parameters [.bool flag]
      (flagEnvironment shape.flag before) (flagHeap before flag) ∧
    ∃ final after, Dynamic.FunctionStatementsExecute
      (Program.ofChecked fixture.original.recipe.compiled.sourceProgram)
      selected.packet.header.context selected.packet.header.function.evidence
      selected.packet.header.function.source (flagEnvironment shape.flag before) (flagHeap before flag)
      selected.packet.header.function.body final
      (.returned (.product (.word (loopCounter flag)) (.bool flag)))
      after := by
  let header := selected.packet.header
  have allocation : Dynamic.Heap.Allocates before .bool (some (.bool flag))
      ⟨before.cells.length⟩ (flagHeap before flag) := .append
  have bound : Dynamic.BindersAllocate [] before header.function.parameters [.bool flag]
      (flagEnvironment shape.flag before) (flagHeap before flag) := by
    rw [selected.parameters shape]
    exact .cons (by simpa only [shape.flagScheme, TypeSystem.Scheme.mono] using allocation) (.nil _ _)
  have initialLocals : header.function.context.locals = [] := by
    rw [header.frame.context]
    cases header.frame.instantiated with
    | intro _ _ _ _ _ _ _ contextEq => rw [contextEq]; rfl
  have locals : Dynamic.EnvironmentAgrees (flagHeap before flag) header.context.locals
      (flagEnvironment shape.flag before) := by
    rw [header.extended.locals_eq, selected.parameters shape, initialLocals]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.map_cons, List.map_nil,
      List.append_nil]
    exact .cons allocation.reads_new (by rw [shape.flagScheme]; rfl)
      (.ordinary (by rw [shape.flagScheme]; rfl) rfl) .nil
  have certified : SelectedCompilationNamedSourceTyping.Certified header :=
    RecursiveNamedHeaderSourceTyping.certificate header wellFormed
  have fields := Dynamic.MonoBindersExtend.runtimeContextFields header.extended
  have runtime := certified.runtime.transport fields
  have covers : header.function.evidence.Covers header.context :=
    fields.covers (header.frame.context.symm ▸ header.frame.covers)
  obtain ⟨final, facts, typed, _⟩ := certified.statements
  rw [selected.statements shape] at typed
  have allocatedTyped := heapTyped.allocate (.some (.bool flag)) allocation
  have boundTyped : Dynamic.HeapWellTyped header.context (flagHeap before flag) :=
    allocatedTyped.transportClosed fields.signatures certified.runtime.closed runtime.closed
      certified.runtime.variables_closed runtime.residual_variables_open
  have state : SourceState (Program.ofChecked fixture.original.recipe.compiled.sourceProgram)
      header.function.source header.context header.function.evidence
      (flagEnvironment shape.flag before) (flagHeap before flag) :=
    ⟨runtime, covers, locals, boundTyped⟩
  have stored : StoredValue shape.flag (flagEnvironment shape.flag before) (flagHeap before flag) (.bool flag) :=
    ⟨_, _, .head, allocation.reads_new, rfl, rfl⟩
  obtain ⟨next, after, body, _append⟩ := shape.body_from_source state wellFormed typed flag stored
  exact ⟨bound, next, after, selected.statements shape ▸ body⟩

end Tests.SourceCoreMixedFor
end

section
-- leanmerge: from Solcore.Test.SourceCoreMixedForTyping
/-! The loop regression shares the original declarative typing observer. -/
set_option autoImplicit false
set_option Elab.async false
namespace Tests.SourceCoreMixedFor
abbrev BodyTyping := Tests.SourceCoreMixedImperative.BodyTyping
abbrev observeBodyTyping := Tests.SourceCoreMixedImperative.observeBodyTyping
end Tests.SourceCoreMixedFor
end

section
-- leanmerge: from Solcore.Test.SourceCoreMixedForWellFormed
/-! Whole-program validity of the unchanged one-function regression follows
from its actual checker result and the constructed declarative body proof. -/
set_option autoImplicit false
set_option Elab.async false
namespace Tests.SourceCoreMixedFor
open Solcore Core Frontend SourceInference SourceSemantics
open Tests.SourceCoreSelectedGeneralizedLocal.TypingValidation

structure OriginalTyping (fixture : CompiledFixture) where
  function : CheckedFunction
  signature : ProgramFunctionSignature
  functions : fixture.recipe.compiled.sourceProgram.functions = [function]
  methods : fixture.recipe.compiled.sourceProgram.methods = []
  member : signature ∈ fixture.recipe.compiled.sourceProgram.signatures.functions
  owner : function.declaration = signature.id
  body : BodyTyping fixture.recipe.compiled.sourceProgram.signatures function signature

theorem OriginalTyping.wellFormed {fixture : CompiledFixture} (original : OriginalTyping fixture) :
    ProgramWellFormed (Program.ofChecked fixture.recipe.compiled.sourceProgram) := by
  apply programWellFormed_ofCheckProgram_statements fixture.checked
  constructor
  · intro function member signature signatureMember accepted
    rw [original.functions] at member
    have same := List.mem_singleton.mp member
    subst function
    have signatureEq : signature = original.signature := by
      apply eq_of_mem_of_nodup_map (SignatureCatalogWellFormed.ofCheckProgram fixture.checked).function_ids
        signatureMember original.member
      exact (checkFunctionBody_success_declaration accepted).symm.trans original.owner
    subst signature
    exact original.body.statements_typed
  · intro method member
    rw [original.methods] at member
    cases member
  · exact builtinMethodStatementTyping_vacuous (.inl original.methods)

def observeOriginalTyping (fixture : CompiledFixture) : IO (OriginalTyping fixture) := do
  match functions : fixture.recipe.compiled.sourceProgram.functions with
  | [function] =>
    let ⟨methodCount⟩ ← observe (fixture.recipe.compiled.sourceProgram.methods.length = 0)
      "mixed for full original method list"
    match found : fixture.recipe.compiled.sourceProgram.signatures.functions.find?
        (fun signature => decide (signature.id = function.declaration)) with
    | none => throw (IO.userError "mixed for original signature membership")
    | some signature =>
      let body ← observeBodyTyping fixture.recipe.compiled.sourceProgram.signatures function signature
      return {
        function := function
        signature := signature
        functions := functions
        methods := List.length_eq_zero_iff.mp methodCount
        member := List.mem_of_find?_eq_some found
        owner := (of_decide_eq_true (List.find?_some
          (p := fun signature : ProgramFunctionSignature => decide (signature.id = function.declaration)) found)).symm
        body := body }
  | _ => throw (IO.userError "mixed for original single function")

def typingProbe : IO Unit := do
  let fixture ← compileFixture
  let original ← observeOriginalTyping fixture
  let _wellFormed : ProgramWellFormed (Program.ofChecked fixture.recipe.compiled.sourceProgram) := original.wellFormed
  unless fixture.recipe.compiled.indexed.base.functions.length == 1 do
    throw (IO.userError "mixed for original complete cache size")
  IO.println "MIXED_FOR_ORIGINAL_TYPING: originals1/cache1"
  IO.println "MIXED_FOR_DECLARATIVE_TYPING_PASS"

end Tests.SourceCoreMixedFor
end

section
-- leanmerge: from Solcore.Test.SourceCoreMixedForPublicStart
/-! Actual opening, export-aware bootstrap and public input receipt, recorded
before resuming the selected function. -/
set_option autoImplicit false
set_option Elab.async false
namespace Tests.SourceCoreMixedFor
open Solcore Core Frontend SourceInference SourceSemantics CoreLowering
open SelectedCompilationPublicSessionState (StartedCall)

structure Started (fixture : CompiledFixture) (key : SourceCoreIndexedSession.Key)
    (arguments : List SourceCorePublicValues.Value) where
  artifact : SourceCoreExecution.Artifact
  opened : artifact.CompiledAt fixture.facade
  bootstrap : SourceCoreExecution.Bootstrap artifact
  fresh : bootstrap.FreshAt
  authority : bootstrap.ExportAuthorityAt
  session : SourceCoreExecution.Session artifact
  ready : bootstrap.resume 100000 = .ready session
  call : StartedCall session key arguments runOptions

def observeStarted (fixture : CompiledFixture) (key : SourceCoreIndexedSession.Key)
    (arguments : List SourceCorePublicValues.Value) : IO (Started fixture key arguments) := do
  let opened ← fixture.facade.openWithReceipt
  let bootstrap ← opened.val.bootstrapWithExportReceipt
  match ready : bootstrap.val.resume 100000 with
  | .error error => throw (IO.userError (reprStr error))
  | .outOfFuel _ => throw (IO.userError "generalized local bootstrap exhausted")
  | .ready session =>
    match started : session.start key arguments runOptions.inputValidationFuel with
    | .error error => throw (IO.userError (reprStr error))
    | .ok checkpoint => return ⟨opened.val, opened.property, bootstrap.val, bootstrap.property.1,
        bootstrap.property.2, session, ready, checkpoint, started⟩


end Tests.SourceCoreMixedFor
end

section
-- leanmerge: from Solcore.Test.SourceCoreMixedForPublic
/-! The complete original cache supplies the real initial public receiver.
Independent Source parameter/body traces are constructed before target resume. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
namespace Tests.SourceCoreMixedFor
open Solcore Core Frontend SourceInference SourceSemantics CoreLowering
open CallableIndexedOwnedPreparedFiniteNamedInventories (headers)
open CallableIndexedOwnedPreparedBootstrapRootState (keys owner)

variable {fixture : ProfiledFixture} {row : Row fixture.original}

theorem SelectedInventory.invocation (selected : SelectedInventory fixture row) :
    ∃ sidecar : SourceCoreStageContracts.Sidecar,
      SourceCoreStageContracts.prepareSidecar fixture.original.recipe.compiled.indexed.base.plan
        selected.packet.header.named.signature.key = .ok sidecar ∧
      (SelectedCompilationPhysicalProgramSupport.stages fixture.original.recipe.compiled).Closure
        selected.packet.header.function (RecursiveStageRegistry.scope sidecar [] selected.packet.header.function) := by
  obtain ⟨rawD, function, sourceAt⟩ :=
    (CallableIndexedOwnedPreparedFiniteNamedInventories.source_receipts selected.rows).receipts
      selected.packet.header (by exact List.mem_cons_self)
  obtain ⟨descriptor⟩ := SelectedCompilationCertifiedPublicSession.header_descriptor selected.packet.header
  obtain ⟨sidecar, issued, _same, globalSelected, _declaration, _local, _evidence, _return, _analysis⟩ :=
    CallableIndexedOwnedPreparedStagedNamedSourceScopeReceipts.selected sourceAt (CallableIndexedOwnedSelectedNamedHeaderReceipts.reissued selected.input.prepared selected.packet.selected)
      selected.packet.aligned (SelectedCompilationPhysicalProgramSupport.stagePrepared fixture.original.recipe.compiled)
      descriptor
  refine ⟨sidecar, ?_, ?_⟩
  · simpa only [selected.packet.aligned.named, CallableIndexedOwnedSelectedNamedHeaderReceipts.reissued,
      RecursiveNamedPreparedCallEvidence.Prepared.signature_key selected.input.prepared] using issued
  · rw [CallableIndexedOwnedPreparedStagedNamedSourceScopeReceipts.global_view sourceAt] at globalSelected
    exact globalSelected

structure SourceTrace (selected : SelectedInventory fixture row)
    (shape : Shape row.original.function.typedBody) (before : Dynamic.Heap) (flag : Bool) where
  finalContext : SourceSemantics.Context
  after : Dynamic.Heap
  allocated : Dynamic.BindersAllocate [] before selected.packet.header.function.parameters [.bool flag]
    (flagEnvironment (selected.shape shape).flag before) (flagHeap before flag)
  trace : Dynamic.FunctionStatementsExecute (Program.ofChecked fixture.original.recipe.compiled.sourceProgram)
    selected.packet.header.context selected.packet.header.function.evidence selected.packet.header.function.source
    (flagEnvironment (selected.shape shape).flag before) (flagHeap before flag)
    selected.packet.header.function.body finalContext
    (.returned (.product (.word (loopCounter flag)) (.bool flag))) after

structure InitialForward (selected : SelectedInventory fixture row)
    (shape : Shape row.original.function.typedBody) (flag : Bool)
    (started : Started fixture.original row.original.key [.bool flag])
    (callableProfile : fixture.original.recipe.compiled.compatible.checked.catalog.callableContracts = true) where
  start : SelectedCompilationPublicSessionInitial.Started selected.rows fixture.ready selected.packet.header started.call
  origin : CallableIndexedOwnedPublicFaultReceivers.Receiver fixture.original.recipe.compiled.indexed
  initial : CellAwarePublicInitialStart.Ready callableProfile origin.result.context.registry
    (CallableIndexedOwnedPublicDecodedCallFaults.faults origin.result.diagnostics) start [.bool flag]
  source : SourceTrace selected shape ⟨[], default⟩ flag
  forward : CellAwarePublicNamedForward.ValueForward callableProfile
    (completion := initial.receiving) (header := selected.packet.header)
    (bodyRegistry := origin.result.context.registry)
    (semanticFaults := CallableIndexedOwnedPublicDecodedCallFaults.faults origin.result.diagnostics)
    (owner fixture.original.recipe.compiled) initial.caller.base.val
    (payloads := start.native) (nativeCheckpoint := start.checkpoint)
    (publicCheckpoint := started.call.checkpoint)
    (.product (.word (loopCounter flag)) (.bool flag))
    source.after

/-- Every premise is an original checked/static observation or an actual public
start. Source execution is constructed inside, before the target is resumed. -/
theorem initial_from_source (selected : SelectedInventory fixture row)
    (shape : Shape row.original.function.typedBody) (flag : Bool)
    (typing : OriginalTyping fixture.original)
    (started : Started fixture.original row.original.key [.bool flag])
    (callableProfile : fixture.original.recipe.compiled.compatible.checked.catalog.callableContracts = true) :
    Nonempty (InitialForward selected shape flag started callableProfile) := by
  obtain ⟨start⟩ := CellAwarePublicInitialStart.from_call
    (rows := selected.rows) (prepared := fixture.ready) (header := selected.packet.header) (call := started.call)
    fixture.original.accepted fixture.original.selected started.opened started.bootstrap started.fresh
    started.authority (.single started.ready) (fun _ member => selected.root_selection member)
  let actualShape := selected.shape shape
  have inputTypes : RecursiveNamedPublicDataArgumentReceipts.PublicDataTypes
      selected.packet.header.function.context [.bool flag] selected.packet.header.types := by
    rw [selected.input_types actualShape]
    exact .cons ⟨.bool flag, by simp [SourceCoreIndexedSession.DataInput.publicValue], .bool flag⟩ .nil
  have inputMeanings : RecursiveNamedPublicDataInputs.Meanings [.bool flag] [.bool flag] :=
    .cons ⟨.bool flag, by simp [SourceCoreIndexedSession.DataInput.publicValue], .bool flag⟩ .nil
  obtain ⟨origin, _contextAt, _issued, _extension⟩ := CellAwarePublicInitialStart.receiver start
  obtain ⟨initial⟩ := CellAwarePublicInitialStart.of_started selected.distinct callableProfile
    origin.result.context.registry (CallableIndexedOwnedPublicDecodedCallFaults.faults origin.result.diagnostics)
    (SelectedCompilationBodyTyping.Bodies.of_program typing.wellFormed) start inputTypes inputMeanings
  let prepared := CallableIndexedOwnedSelectedNamedHeaderReceipts.reissued selected.input.prepared selected.packet.selected
  have diagnostic : CallableIndexedOwnedPublicDiagnosticReceipts.Receipt prepared :=
    ⟨selected.packet.selected.diagnostics, selected.packet.selected.found, rfl⟩
  obtain ⟨profile⟩ := fixture.profiles.at_slot prepared.selected
  obtain ⟨sidecar, issued, bodySelected⟩ := selected.invocation
  obtain ⟨allocated, final, after, sourceTrace⟩ := selected.source_body actualShape typing.wellFormed ⟨[], default⟩ flag initial.heapTyped
  obtain ⟨sourceSize, measured⟩ := RecursiveNamedCallBounds.FunctionOutcome.has_size (.control sourceTrace)
  have forward := CellAwarePublicImperativeNamedForward.first_value callableProfile initial.issued initial.extension
    prepared selected.packet.aligned fixture.ready diagnostic typing.wellFormed
    (profile.for_compilation prepared.compilation) start.selected
    (owner fixture.original.recipe.compiled) initial.caller.base.val initial.globalReference initial.keyPhysical
    initial.caller.physical initial.stable initial.heapTyped initial.argumentsTyped issued bodySelected
    initial.represented initial.heaps rfl start.started start.atCheckpoint
    (congrArg SourceCoreCompatibleValues.Context.registry initial.contextAt) initial.exportsReady allocated measured
  exact ⟨⟨start, origin, initial, ⟨final,after,allocated,sourceTrace⟩, forward⟩⟩

end Tests.SourceCoreMixedFor
end

section
-- leanmerge: from Solcore.Test.SourceCoreMixedForRetained
/-! A later invocation uses the exact physical Source/native state returned
by the first public call. Its independent Source execution is reconstructed
at that retained heap, before evaluating the new target call. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
namespace Tests.SourceCoreMixedFor
open Solcore Core Frontend SourceInference SourceSemantics CoreLowering
open CallableIndexedOwnedPreparedBootstrapRootState (keys owner)
open SelectedCompilationPublicSessionState (StartedCall)

variable {fixture : ProfiledFixture} {row : Row fixture.original}
  {selected : SelectedInventory fixture row} {shape : Shape row.original.function.typedBody}
  {firstFlag : Bool} {firstStart : Started fixture.original row.original.key [.bool firstFlag]}
  {callableProfile : fixture.original.recipe.compiled.compatible.checked.catalog.callableContracts = true}

def InitialForward.functions (first : InitialForward selected shape firstFlag firstStart callableProfile) :=
  CellAwareSelectedPublicSessionState.functions selected.rows first.origin callableProfile

def InitialForward.cells (first : InitialForward selected shape firstFlag firstStart callableProfile) :=
  CellAwareSelectedPublicSessionState.cells selected.rows first.origin callableProfile

structure InitialForward.Retained (first : InitialForward selected shape firstFlag firstStart callableProfile)
    {artifact : SourceCoreExecution.Artifact} (session : SourceCoreExecution.Session artifact)
    (entries : List RecursiveNamedPublicFunctionHistory.Entry) where
  state : CellAwarePublicSessionState.State selected.rows first.functions first.cells selected.packet.header
    first.initial.receiving fixture.original.recipe session entries
  exportsReady : state.session.ExportsReady

structure NextForward (first : InitialForward selected shape firstFlag firstStart callableProfile)
    {artifact : SourceCoreExecution.Artifact} {session : SourceCoreExecution.Session artifact}
    {entries : List RecursiveNamedPublicFunctionHistory.Entry}
    (retained : first.Retained session entries) (flag : Bool)
    (call : StartedCall session row.original.key [.bool flag] runOptions) where
  start : CellAwarePublicNextStart.Started (header := selected.packet.header) retained.state call
  ready : CellAwarePublicNextStart.Ready retained.state call start [.bool flag]
  source : SourceTrace selected shape retained.state.heap flag
  forward : CellAwarePublicNamedContinuation.ValueForward callableProfile
    (completion := ready.receiving) (header := selected.packet.header)
    (bodyRegistry := first.origin.result.context.registry)
    (semanticFaults := CallableIndexedOwnedPublicDecodedCallFaults.faults first.origin.result.diagnostics)
    (owner fixture.original.recipe.compiled) retained.state.caller
    (payloads := start.payloads) (nativeCheckpoint := start.checkpoint)
    (publicCheckpoint := call.checkpoint) entries
    (.product (.word (loopCounter flag)) (.bool flag))
    source.after

/-- A retained state is produced by prior public output. No trace or result of
the new call is assumed; its complete original Source body is constructed here. -/
theorem next_from_source (first : InitialForward selected shape firstFlag firstStart callableProfile)
    {artifact : SourceCoreExecution.Artifact} {session : SourceCoreExecution.Session artifact}
    {entries : List RecursiveNamedPublicFunctionHistory.Entry}
    (retained : first.Retained session entries) (flag : Bool)
    (typing : OriginalTyping fixture.original)
    (call : StartedCall session row.original.key [.bool flag] runOptions) :
    Nonempty (NextForward first retained flag call) := by
  obtain ⟨start⟩ := CellAwarePublicNextStart.from_call (prepared := fixture.ready)
    (header := selected.packet.header) retained.state call
    (fun _ found => selected.root_selection (List.mem_of_find?_eq_some found))
  let actualShape := selected.shape shape
  have inputTypes : RecursiveNamedPublicDataArgumentReceipts.PublicDataTypes
      selected.packet.header.function.context [.bool flag] selected.packet.header.types := by
    rw [selected.input_types actualShape]
    exact .cons ⟨.bool flag, by simp [SourceCoreIndexedSession.DataInput.publicValue], .bool flag⟩ .nil
  have inputMeanings : RecursiveNamedPublicDataInputs.Meanings [.bool flag] [.bool flag] :=
    .cons ⟨.bool flag, by simp [SourceCoreIndexedSession.DataInput.publicValue], .bool flag⟩ .nil
  obtain ⟨ready⟩ := CellAwarePublicNextStart.of_started retained.state call
    (CellAwarePublicCells.generalized_extends_registry _ _)
    (SelectedCompilationBodyTyping.Bodies.of_program typing.wellFormed) start inputTypes inputMeanings
  let prepared := CallableIndexedOwnedSelectedNamedHeaderReceipts.reissued selected.input.prepared selected.packet.selected
  have diagnostic : CallableIndexedOwnedPublicDiagnosticReceipts.Receipt prepared :=
    ⟨selected.packet.selected.diagnostics, selected.packet.selected.found, rfl⟩
  obtain ⟨profile⟩ := fixture.profiles.at_slot prepared.selected
  obtain ⟨sidecar, issued, bodySelected⟩ := selected.invocation
  obtain ⟨allocated, final, after, sourceTrace⟩ := selected.source_body actualShape typing.wellFormed retained.state.heap flag ready.heapTyped
  obtain ⟨sourceSize, measured⟩ := RecursiveNamedCallBounds.FunctionOutcome.has_size (.control sourceTrace)
  have forward := CellAwarePublicImperativeNamedContinuation.after_value callableProfile ready.issued ready.receiving.result.extension
    prepared selected.packet.aligned fixture.ready diagnostic typing.wellFormed
    (profile.for_compilation prepared.compilation) start.selected
    (owner fixture.original.recipe.compiled) retained.state.caller ready.globalReference
    (CallableIndexedOwnedPreparedPhysicalBootstrap.key_physical _ _) ready.history.physical ready.stable
    ready.heapTyped ready.argumentsTyped issued bodySelected ready.represented ready.history.semantic.current.2.1
    rfl start.started start.atCheckpoint (congrArg SourceCoreCompatibleValues.Context.registry ready.contextAt)
    retained.exportsReady ready.history allocated measured
  exact ⟨⟨start, ready, ⟨final,after,allocated,sourceTrace⟩, forward⟩⟩

end Tests.SourceCoreMixedFor
end

section
-- leanmerge: from Solcore.Test.SourceCoreMixedForObserved
/-! Actual completed public calls retain the Source-derived continuation without
requiring the observer to guess a sufficient execution or export budget. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
namespace Tests.SourceCoreMixedFor
open Solcore Core Frontend SourceInference SourceSemantics CoreLowering
open CallableIndexedOwnedPreparedBootstrapRootState (keys owner)
open SelectedCompilationPublicSessionState (StartedCall)

variable {fixture : ProfiledFixture} {row : Row fixture.original}
  {selected : SelectedInventory fixture row} {shape : Shape row.original.function.typedBody}
  {firstFlag : Bool} {firstStart : Started fixture.original row.original.key [.bool firstFlag]}
  {callableProfile : fixture.original.recipe.compiled.compatible.checked.catalog.callableContracts = true}

/-- The initial independent body and actual observed export retain the same
heap, decoder and original complete compiler inventory. -/
theorem InitialForward.observed_retained
    (first : InitialForward selected shape firstFlag firstStart callableProfile)
    (typing : OriginalTyping fixture.original)
    {executionFuel outputFuel : Nat} {returned : SourceCoreExecution.Completion firstStart.artifact}
    (resumed : firstStart.call.checkpoint.ResumeAt executionFuel outputFuel (.succeeded returned)) :
    Nonempty (first.Retained returned.session []) := by
  let prepared := CallableIndexedOwnedSelectedNamedHeaderReceipts.reissued selected.input.prepared selected.packet.selected
  have diagnostic : CallableIndexedOwnedPublicDiagnosticReceipts.Receipt prepared :=
    ⟨selected.packet.selected.diagnostics, selected.packet.selected.found, rfl⟩
  obtain ⟨profile⟩ := fixture.profiles.at_slot prepared.selected
  obtain ⟨sidecar, issued, bodySelected⟩ := selected.invocation
  obtain ⟨sourceSize, measured⟩ := RecursiveNamedCallBounds.FunctionOutcome.has_size (.control first.source.trace)
  obtain ⟨capture, stagedContext, stagedOutcome, heap, native, store, mapping, world, required, adapted, run, result⟩ :=
    CellAwarePublicImperativeSourceRoot.checkpoint_has_sufficient_fuel callableProfile first.initial.issued first.initial.extension
      prepared selected.packet.aligned fixture.ready diagnostic typing.wellFormed
      (profile.for_compilation prepared.compilation) first.start.selected
      (owner fixture.original.recipe.compiled) first.initial.caller.base.val first.initial.globalReference first.initial.keyPhysical
      first.initial.caller.physical first.initial.stable first.initial.heapTyped first.initial.argumentsTyped issued bodySelected
      first.initial.represented first.initial.heaps rfl first.start.started first.source.allocated measured
  cases adapted with
  | completed matched =>
    cases matched
    have publicResult := result.context
      (SelectedCompilationPublicReturnedValues.header_context_supports selected.packet.header selected.packet.header
        (SelectedCompilationBodyTyping.Bodies.of_program typing.wellFormed)).2
    obtain ⟨actual, generation, caller, _exported, atReturned, _related, history, registry, exportsReady⟩ :=
      CellAwarePublicNamedObservedOutput.first_success _ _ first.start.selected first.start.started
        (congrArg SourceCoreCompatibleValues.Context.registry first.initial.contextAt)
        first.initial.exportsReady first.start.atCheckpoint publicResult (run required (Nat.le_refl _)) resumed
        first.initial.caller.physical
    exact ⟨⟨{
      artifact := first.start.artifact, session := actual.session,
      mapping := mapping, world := world,
      heap := first.source.after,
      store := store, caller := caller, atSession := atReturned.2.2.2,
      atRecipe := first.start.started.recipe_eq, receiving := first.initial.receiving,
      issued := first.initial.issued, extension := .refl _, registry := registry, history := history
      }, exportsReady⟩⟩
  | rejected origin call reason stagedContext reached =>
    obtain ⟨actual, generation, exported, _atReturned⟩ :=
      CellAwarePublicNamedObservedOutput.actual_result first.start.atCheckpoint (run required (Nat.le_refl _)) resumed
    obtain ⟨payload, _extension, _slots, _encoded, decoded, _rest⟩ := exported.2
    have represented := result.2.1
    cases represented with
    | fault _ => cases decoded

variable {first : InitialForward selected shape firstFlag firstStart callableProfile}
  {artifact : SourceCoreExecution.Artifact} {session : SourceCoreExecution.Session artifact}
  {entries : List RecursiveNamedPublicFunctionHistory.Entry}
  {retained : first.Retained session entries} {flag : Bool}
  {call : StartedCall session row.original.key [.bool flag] runOptions}

/-- Each actual later success keeps the previous handles and captured cells,
using the independently reconstructed Source execution at the prior heap. -/
theorem NextForward.observed_retained (next : NextForward first retained flag call)
    (typing : OriginalTyping fixture.original)
    {executionFuel outputFuel : Nat} {returned : SourceCoreExecution.Completion artifact}
    (resumed : call.checkpoint.ResumeAt executionFuel outputFuel (.succeeded returned)) :
    Nonempty (first.Retained returned.session entries) := by
  let prepared := CallableIndexedOwnedSelectedNamedHeaderReceipts.reissued selected.input.prepared selected.packet.selected
  have diagnostic : CallableIndexedOwnedPublicDiagnosticReceipts.Receipt prepared :=
    ⟨selected.packet.selected.diagnostics, selected.packet.selected.found, rfl⟩
  obtain ⟨profile⟩ := fixture.profiles.at_slot prepared.selected
  obtain ⟨sidecar, issued, bodySelected⟩ := selected.invocation
  obtain ⟨sourceSize, measured⟩ := RecursiveNamedCallBounds.FunctionOutcome.has_size (.control next.source.trace)
  obtain ⟨capture, stagedContext, stagedOutcome, heap, native, store, mapping, world, required, adapted, run, result⟩ :=
    CellAwarePublicImperativeSourceRoot.checkpoint_has_sufficient_fuel callableProfile next.ready.issued next.ready.receiving.result.extension
      prepared selected.packet.aligned fixture.ready diagnostic typing.wellFormed
      (profile.for_compilation prepared.compilation) next.start.selected
      (owner fixture.original.recipe.compiled) retained.state.caller next.ready.globalReference
      (CallableIndexedOwnedPreparedPhysicalBootstrap.key_physical _ _)
      next.ready.history.physical next.ready.stable next.ready.heapTyped next.ready.argumentsTyped issued bodySelected
      next.ready.represented next.ready.history.semantic.current.2.1 rfl next.start.started next.source.allocated measured
  cases adapted with
  | completed matched =>
    cases matched
    have publicResult := result.context
      (SelectedCompilationPublicReturnedValues.header_context_supports selected.packet.header selected.packet.header
        (SelectedCompilationBodyTyping.Bodies.of_program typing.wellFormed)).2
    obtain ⟨actual, generation, caller, _exported, atReturned, _related, history, registry, exportsReady⟩ :=
      CellAwarePublicNamedObservedOutput.after_success _ _ next.start.selected next.start.started
        (congrArg SourceCoreCompatibleValues.Context.registry next.ready.contextAt)
        retained.exportsReady next.start.atCheckpoint publicResult (run required (Nat.le_refl _)) resumed
        next.ready.history
    exact ⟨⟨{
      artifact := retained.state.artifact, session := actual.session,
      mapping := mapping, world := world,
      heap := next.source.after,
      store := store, caller := caller, atSession := atReturned.2.2.2,
      atRecipe := retained.state.atRecipe, receiving := next.ready.receiving,
      issued := next.ready.issued, extension := next.ready.extension, registry := registry, history := history
      }, exportsReady⟩⟩
  | rejected origin stageCall reason stagedContext reached =>
    obtain ⟨actual, generation, exported, _atReturned⟩ :=
      CellAwarePublicNamedObservedOutput.actual_result next.start.atCheckpoint (run required (Nat.le_refl _)) resumed
    obtain ⟨payload, _extension, _slots, _encoded, decoded, _rest⟩ := exported.2
    have represented := result.2.1
    cases represented with
    | fault _ => cases decoded

end Tests.SourceCoreMixedFor
end

section
-- leanmerge: from Solcore.Test.SourceCoreMixedForRuntime
/-! Each runtime request constructs its independent Source continuation before
resuming, then retains the exact receipt returned by that one public action. -/
set_option autoImplicit false
set_option Elab.async false
namespace Tests.SourceCoreMixedFor.ObservedRuntime
open Solcore Core Frontend SourceInference SourceSemantics CoreLowering
open SelectedCompilationPublicSessionState (StartedCall)

variable {fixture : ProfiledFixture} {row : Row fixture.original}
  {shape : Shape row.original.function.typedBody}
  {callableProfile : fixture.original.recipe.compiled.compatible.checked.catalog.callableContracts = true}
  {artifact : SourceCoreExecution.Artifact} {session : SourceCoreExecution.Session artifact}

def CertifiedSession (fixture : ProfiledFixture) (row : Row fixture.original)
    (shape : Shape row.original.function.typedBody)
    (callableProfile : fixture.original.recipe.compiled.compatible.checked.catalog.callableContracts = true)
    {artifact : SourceCoreExecution.Artifact} (session : SourceCoreExecution.Session artifact) : Prop :=
  ∃ (selected : SelectedInventory fixture row)
    (firstStart : Started fixture.original row.original.key [.bool true])
    (first : InitialForward selected shape true firstStart callableProfile),
    Nonempty (first.Retained session [])

def Planned (fixture : ProfiledFixture) (row : Row fixture.original)
    (shape : Shape row.original.function.typedBody)
    (callableProfile : fixture.original.recipe.compiled.compatible.checked.catalog.callableContracts = true)
    {artifact : SourceCoreExecution.Artifact} {session : SourceCoreExecution.Session artifact}
    (flag : Bool) (call : StartedCall session row.original.key [.bool flag] runOptions) : Prop :=
  ∃ (selected : SelectedInventory fixture row)
    (firstStart : Started fixture.original row.original.key [.bool true])
    (first : InitialForward selected shape true firstStart callableProfile)
    (retained : first.Retained session []), Nonempty (NextForward first retained flag call)

/-- Only the previous public history and the actual new input are used. -/
theorem plan (certified : CertifiedSession fixture row shape callableProfile session)
    (typing : OriginalTyping fixture.original) (flag : Bool)
    (call : StartedCall session row.original.key [.bool flag] runOptions) :
    Planned fixture row shape callableProfile flag call := by
  obtain ⟨selected, firstStart, first, ⟨retained⟩⟩ := certified
  exact ⟨selected, firstStart, first, retained, next_from_source first retained flag typing call⟩

/-- The observation belongs to the exact call whose Source proof was planned. -/
theorem retained {flag : Bool} {call : StartedCall session row.original.key [.bool flag] runOptions}
    (planned : Planned fixture row shape callableProfile flag call)
    (typing : OriginalTyping fixture.original)
    {executionFuel outputFuel : Nat} {returned : SourceCoreExecution.Completion artifact}
    (resumed : call.checkpoint.ResumeAt executionFuel outputFuel (.succeeded returned)) :
    CertifiedSession fixture row shape callableProfile returned.session := by
  obtain ⟨selected, firstStart, first, previous, ⟨next⟩⟩ := planned
  exact ⟨selected, firstStart, first, next.observed_retained typing resumed⟩

private def require (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

def observeCall {artifact : SourceCoreExecution.Artifact} (session : SourceCoreExecution.Session artifact)
    (key : SourceCoreIndexedSession.Key) (flag : Bool) : IO (StartedCall session key [.bool flag] runOptions) := do
  match started : session.start key [.bool flag] runOptions.inputValidationFuel with
  | .error error => throw (IO.userError (reprStr error))
  | .ok checkpoint => pure ⟨checkpoint, started⟩

/-- Three calls use the actual current session and an independently constructed
Source proof before every resume. All three observed heaps retain those proofs. -/
def run : IO Unit := do
  let fixture ← compileProfiledFixture
  let row ← observeRow fixture.original "mixedFor"
  let shape ← observeShape row.original.function.typedBody
  let typing ← observeOriginalTyping fixture.original
  if callableProfile : fixture.original.recipe.compiled.compatible.checked.catalog.callableContracts = true then
    let firstStart ← observeStarted fixture.original row.original.key [.bool true]
    have firstPlan : ∃ selected : SelectedInventory fixture row,
        Nonempty (InitialForward selected shape true firstStart callableProfile) := by
      obtain ⟨selected⟩ := fixture.inventory row typing.wellFormed
      exact ⟨selected, initial_from_source selected shape true typing firstStart callableProfile⟩
    let firstObserved ← firstStart.call.checkpoint.resumeWithReceipt 100000 10000
    match firstResult : firstObserved.val with
    | .succeeded firstReturned =>
      have firstReceipt := firstResult ▸ firstObserved.property
      have firstCertified : CertifiedSession fixture row shape callableProfile firstReturned.session := by
        obtain ⟨selected, ⟨first⟩⟩ := firstPlan
        exact ⟨selected, firstStart, first, first.observed_retained typing firstReceipt⟩
      require (firstReturned.value == .product (.word (Word.ofNatModulo 1)) (.bool true))
        "first mixed for retained Source value changed"
      let secondCall ← observeCall firstReturned.session row.original.key false
      have secondPlan := plan firstCertified typing false secondCall
      let secondObserved ← secondCall.checkpoint.resumeWithReceipt 100000 10000
      match secondResult : secondObserved.val with
      | .succeeded secondReturned =>
        have secondReceipt := secondResult ▸ secondObserved.property
        have secondCertified := retained secondPlan typing secondReceipt
        require (secondReturned.value == .product (.word (Word.ofNatModulo 0)) (.bool false))
          "second mixed for retained Source value changed"
        let thirdCall ← observeCall secondReturned.session row.original.key true
        have thirdPlan := plan secondCertified typing true thirdCall
        let thirdObserved ← thirdCall.checkpoint.resumeWithReceipt 100000 10000
        match thirdResult : thirdObserved.val with
        | .succeeded thirdReturned =>
          have thirdReceipt := thirdResult ▸ thirdObserved.property
          have _thirdCertified := retained thirdPlan typing thirdReceipt
          require (thirdReturned.value == .product (.word (Word.ofNatModulo 1)) (.bool true))
            "third mixed for retained Source value changed"
          let heaps := [firstStart.session.heapSize, firstReturned.session.heapSize,
            secondReturned.session.heapSize, thirdReturned.session.heapSize]
          require (heaps == [2,33,64,95]) "mixed for Source-certified repeated native heaps changed"
          IO.println "MIXED_FOR_SOURCE_PUBLIC: originals1/cache1/typing1/profile1; proof before every resume"
          IO.println s!"MIXED_FOR_SOURCE_HEAPS: {heaps}"
          IO.println "MIXED_FOR_SOURCE_PUBLIC_PASS"
        | _ => throw (IO.userError "third mixed for certified call did not succeed")
      | _ => throw (IO.userError "second mixed for certified call did not succeed")
    | _ => throw (IO.userError "first mixed for certified call did not succeed")
  else throw (IO.userError "mixed for callable catalog disabled")

end Tests.SourceCoreMixedFor.ObservedRuntime
end

section
-- leanmerge: from Solcore.Test.SourceCoreMixedWhileProbe
/-! One unchanged original body combines a generalized identity, mutable ordinary
cells, and an actual while loop with zero or exactly two iterations. This probe observes actual acceptance and runtime;
independent Source and public correspondence use the same unchanged workspace. -/
set_option autoImplicit false
set_option Elab.async false
namespace Tests.SourceCoreMixedWhile
open Solcore Frontend SourceInference
open Tests.SourceCompilerFeatureSupport (get require boot word)

def workspace : Workspace.RawWorkspace := {
  entry := "main.solc", externalLibraries := [], mainSources := [{path := "main.solc", content := "pragma solcore;\n" ++ String.intercalate "\n" [
    "function mixedWhile(flag: bool) returns (word, bool) {",
    "  let f = lam(value) { return value; };",
    "  let active = flag;",
    "  let first = true;",
    "  let counter = 0;",
    "  while (active) {",
    "    counter += 1;",
    "    if (first) { first = false; } else { active = false; }",
    "  }",
    "  return (f(counter), f(flag));",
    "}" ]}] }
def options : SourceCoreCompiler.Options :=
  {checkingFuel := 1000, compilationFuel := 1000, specializationBudget := 128}
def runOptions : SourceCoreExecution.RunOptions :=
  {executionFuel := 300000, outputValidationFuel := 1000}

private def succeeded {artifact : SourceCoreExecution.Artifact}
    (label : String) : Except SourceCoreIndexedSession.Error (SourceCoreExecution.Outcome artifact) →
    IO (SourceCoreExecution.Completion artifact)
  | .ok (.succeeded result) => pure result
  | .ok (.failed reason _) => throw (IO.userError s!"{label}: language failure {reprStr reason}")
  | .ok (.exportError error _) => throw (IO.userError s!"{label}: output {reprStr error}")
  | .ok (.outOfFuel _) => throw (IO.userError s!"{label}: fuel exhausted")
  | .error error => throw (IO.userError s!"{label}: {reprStr error}")

def probe : IO Unit := do
  let program ← get "check mixed while" (checkProgram workspace options.checkingFuel)
  let source ← get "compile mixed while" (SourceCoreCompiler.compileChecked program
    (program.signatures.functions.map fun signature => SourceCompiler.Seed.declaration signature.id) options)
  let some cached := source.artifact? | throw (IO.userError "mixed while cache absent")
  require (program.functions.length == 1 && cached.indexed.base.functions.length == 1) "complete mixed cache changed"
  let recipe ← get "prepare mixed while" (SourceCoreIndexedSession.Recipe.prepare cached)
  let some root := recipe.roots[0]? | throw (IO.userError "mixed root absent")
  let facade ← get "public mixed while" (SourceCoreExecution.prepare source)
  let artifact ← facade.open
  let initial ← boot artifact
  let first ← succeeded "two iterations" (← initial.run root.key [.bool true] runOptions)
  require (first.value == .product (.word (word 2)) (.bool true)) "mixed true result"
  let second ← succeeded "zero iterations" (← first.session.run root.key [.bool false] runOptions)
  require (second.value == .product (.word (word 0)) (.bool false)) "mixed false result"
  let repeated ← succeeded "two iterations reused" (← second.session.run root.key [.bool true] runOptions)
  require (repeated.value == .product (.word (word 2)) (.bool true)) "mixed reused result"
  IO.println s!"MIXED_WHILE_NATIVE_HEAPS: {[initial.heapSize,first.session.heapSize,second.session.heapSize,repeated.session.heapSize]}"
  IO.println "MIXED_WHILE_ORIGINAL_INVENTORY: originals1/cache1"
  IO.println "MIXED_WHILE_PROBE_PASS"

end Tests.SourceCoreMixedWhile
end

section
-- leanmerge: from Solcore.Test.SourceCoreMixedWhileFixture
set_option autoImplicit false
set_option Elab.async false
namespace Tests.SourceCoreMixedWhile
open Solcore Core Frontend SourceInference SourceSemantics CoreLowering

def observed (p : Prop) [Decidable p] (message : String) : IO (PLift p) :=
  if witness : p then pure ⟨witness⟩ else throw (IO.userError message)

structure CompiledFixture where
  recipe : SourceCoreIndexedSession.Recipe
  checked : checkProgram workspace options.checkingFuel = .ok recipe.compiled.sourceProgram
  seeds : List SourceCompiler.Seed
  facade : SourceCoreExecution.Compiled
  accepted : SourceCompiler.compileChecked recipe.compiled.sourceProgram seeds options = .ok facade
  selected : RecursiveNamedPreparedStageContracts.PublicRecipe facade recipe

def compileFixture : IO CompiledFixture := do
  match checked : checkProgram workspace options.checkingFuel with
  | .error errors => throw (IO.userError (reprStr errors))
  | .ok program =>
    let seeds := program.signatures.functions.map (fun signature => SourceCompiler.Seed.declaration signature.id)
    match generated : SourceCoreCompiler.compileChecked program seeds options with
    | .error error => throw (IO.userError (reprStr error))
    | .ok source =>
      match present : source.artifact? with
      | none => throw (IO.userError "mixed while artifact absent")
      | some cached =>
        match prepared : SourceCoreIndexedSession.Recipe.prepare cached with
        | .error error => throw (IO.userError (reprStr error))
        | .ok recipe =>
          match facade : SourceCoreExecution.prepare source with
          | .error error => throw (IO.userError (reprStr error))
          | .ok publicCompiled =>
            have sameProgram : recipe.compiled.sourceProgram = program :=
              (congrArg (·.sourceProgram) (SourceCoreIndexedSession.Recipe.prepare_compiled prepared)).trans
                ((source.artifact_fields present).1.trans (SourceCoreCompiler.compileChecked_program generated))
            return {
              recipe := recipe
              checked := by rw [sameProgram]; exact checked
              seeds := seeds
              facade := publicCompiled
              accepted := by
                rw [sameProgram]
                simpa only [SourceCoreExecution.compileChecked, generated, Except.mapError, bind, Except.bind] using facade
              selected := RecursiveNamedPreparedStageContracts.public_preparation present prepared facade }


structure Row (fixture : CompiledFixture) where
  original : SourceSpecialization.SpecializedFunction
  member : original ∈ fixture.recipe.compiled.validationPlan.specializations
  global : SourceCoreCalls.Signature
  index : Nat
  slot : CallableNamedMetadata.Slot fixture.recipe.compiled.indexed.base.globals index global
  globalKey : global.key = original.key
  substitution : original.parameterSubstitution = []
  ordinary : original.function.returnComptime = false
  ordinaryInputs : ∀ binder ∈ original.function.typedBody.inputs, binder.comptime = false

def observeRow (fixture : CompiledFixture) (name : String) : IO (Row fixture) := do
  let some signature := fixture.recipe.compiled.sourceProgram.signatures.functions.find? (fun signature => signature.name == name)
    | throw (IO.userError "mixed while original signature")
  match found : fixture.recipe.compiled.validationPlan.specializations.find?
      (fun row => decide (row.function.typedBody.owner = signature.id)) with
  | none => throw (IO.userError "mixed while original row")
  | some original =>
    match slot : fixture.recipe.compiled.indexed.base.globals.zipIdx.filter
        (fun pair => decide (pair.1.key = original.key)) with
    | [(global, index)] =>
      let ⟨globalKey⟩ ← observed (global.key = original.key) "mixed while global key"
      let ⟨substitution⟩ ← observed (original.parameterSubstitution = []) "mixed while substitution"
      let ⟨ordinary⟩ ← observed (original.function.returnComptime = false) "mixed while ordinary return"
      let ⟨ordinaryInputs⟩ ← observed (original.function.typedBody.inputs.all (fun binder => !binder.comptime) = true) "mixed while ordinary parameters"
      return {
        original := original
        member := List.mem_of_find?_eq_some found
        global := global
        index := index
        slot := by unfold CallableNamedMetadata.Slot; rw [globalKey]; exact slot
        globalKey := globalKey
        substitution := substitution
        ordinary := ordinary
        ordinaryInputs := by
          intro binder member
          have selected := List.all_eq_true.mp ordinaryInputs binder member
          cases marker : binder.comptime <;> simp_all }
    | _ => throw (IO.userError "mixed while unique physical slot")

structure ProfiledFixture where
  original : CompiledFixture
  originals : original.recipe.compiled.sourceProgram.functions.length = 1
  cached : original.recipe.compiled.indexed.base.functions.length = 1
  profiles : CellAwareImperativeNamedProgramProfiles.Profile original.recipe.compiled.indexed

def compileProfiledFixture : IO ProfiledFixture := do
  let original ← compileFixture
  let ⟨originals⟩ ← observed (original.recipe.compiled.sourceProgram.functions.length = 1)
    "mixed while complete original program"
  let ⟨cached⟩ ← observed (original.recipe.compiled.indexed.base.functions.length = 1)
    "mixed while complete compiler cache"
  let some profiles := CellAwareImperativeNamedProgramProfiles.profile? original.recipe.compiled.indexed
    | throw (IO.userError "mixed while complete profile rejected")
  return ⟨original, originals, cached, profiles⟩

theorem ProfiledFixture.ready (fixture : ProfiledFixture) :
    SourceCoreIndexedSession.Recipe.prepare fixture.original.recipe.compiled = .ok fixture.original.recipe := by
  obtain ⟨_, _, _, ready⟩ := RecursiveNamedPreparedStageContracts.public_compilation
    fixture.original.accepted fixture.original.selected
  exact ready

def profileProbe : IO Unit := do
  let fixture ← compileProfiledFixture
  let _row ← observeRow fixture.original "mixedWhile"
  IO.println "MIXED_WHILE_COMPLETE_PROFILE: originals1/cache1/profile1"

end Tests.SourceCoreMixedWhile
end

section
-- leanmerge: from Solcore.Test.SourceCoreMixedWhileInventory
/-! The actual original row supplies the complete one-position named inventory.
Its selected compiler packet is retained through public root selection; no
other cached row is removed or replaced by a body execution assumption. -/
set_option autoImplicit false
set_option Elab.async false
namespace Tests.SourceCoreMixedWhile
open Solcore Core Frontend SourceInference SourceSemantics CoreLowering
open CallableIndexedOwnedPreparedFiniteNamedInventories (Input Issued Inventory headers)

structure SelectedInventory (fixture : ProfiledFixture) (row : Row fixture.original) where
  input : Input fixture.original.recipe.compiled
  original : input.row = row.original
  packet : Issued input
  position : input.prepared.index = 0
  complete : fixture.original.recipe.compiled.indexed.base.functions = [input.prepared.named]

def SelectedInventory.rows {fixture : ProfiledFixture} {row : Row fixture.original}
    (selected : SelectedInventory fixture row) : Inventory [selected.input] :=
  .cons selected.packet .nil

theorem SelectedInventory.distinct {fixture : ProfiledFixture} {row : Row fixture.original}
    (selected : SelectedInventory fixture row) :
    ([selected.input].map (fun input => input.prepared.index)).Nodup := by
  simp

theorem ProfiledFixture.inventory (fixture : ProfiledFixture) (row : Row fixture.original)
    (wellFormed : ProgramWellFormed (Program.ofChecked fixture.original.recipe.compiled.sourceProgram)) :
    Nonempty (SelectedInventory fixture row) := by
  obtain ⟨prepared⟩ := RecursiveNamedPublicSpecializationMeaning.of_public_compile
    fixture.original.accepted fixture.original.selected row.member
  have range : SourceSemantics.ParameterSubstitution.RangeWellFormed
      (Context.ofSignatures fixture.original.recipe.compiled.sourceProgram.signatures)
      row.original.parameterSubstitution := by
    rw [row.substitution]
    intro name value found
    cases found
  let input : Input fixture.original.recipe.compiled := {
    row := row.original
    prepared := prepared
    range := range
    ordinaryReturn := row.ordinary
    ordinaryParameters := fun binder member => row.ordinaryInputs binder member
    target := by
      have target := SelectedCompilationCatalog.retained_target fixture.original.recipe.compiled
        wellFormed.signatures prepared.selected (prepared.same.symm ▸ prepared.origin)
      simpa only [prepared.same] using target
    slot := CallableIndexedOwnedPreparedOrdinaryCachedInputs.cached_slot
      fixture.original.recipe.compiled prepared.selected }
  obtain ⟨packet⟩ := CallableIndexedOwnedPreparedFiniteNamedInventories.issue wellFormed input
  have bound := (List.getElem?_eq_some_iff.mp prepared.selected).1
  rw [fixture.cached] at bound
  have position : prepared.index = 0 := by omega
  obtain ⟨named, complete⟩ := List.length_eq_one_iff.mp fixture.cached
  have selected := prepared.selected
  rw [complete, position] at selected
  have same : named = prepared.named := Option.some.inj selected
  exact ⟨⟨input, rfl, packet, position, by simpa only [same] using complete⟩⟩

theorem SelectedInventory.root_selection {fixture : ProfiledFixture} {row : Row fixture.original}
    (selected : SelectedInventory fixture row)
    {root : SourceCoreIndexedSession.Root fixture.original.recipe.compiled}
    (member : root ∈ fixture.original.recipe.roots) :
    RecursiveNamedPublicRootMeaning.RootSelection
      (values := .initial fixture.original.recipe.compiled.compatible.checked)
      (ambient := CallableIndexedAmbient.ambientDefinitions fixture.original.recipe.compiled.indexed)
      (program := Program.ofChecked fixture.original.recipe.compiled.sourceProgram)
      (headers selected.rows) root selected.packet.header := by
  obtain ⟨entry, present, shape⟩ := SourceCoreIndexedSession.Recipe.prepare_roots fixture.ready member
  obtain ⟨named, index, found, rest⟩ := shape
  have atIndex : fixture.original.recipe.compiled.indexed.base.functions[index]? = some named :=
    List.mk_mem_zipIdx_iff_getElem?.mp (List.mem_of_find?_eq_some found)
  have bound := (List.getElem?_eq_some_iff.mp atIndex).1
  rw [fixture.cached] at bound
  have indexEq : index = 0 := by omega
  have sourceSelected := selected.input.prepared.selected
  rw [selected.position] at sourceSelected
  rw [indexEq] at atIndex
  have same : selected.input.prepared.named = named := Option.some.inj (sourceSelected.symm.trans atIndex)
  refine ⟨by exact List.mem_cons_self, entry, present, ⟨named, index, found, rest⟩, ?_⟩
  rw [selected.packet.aligned.named, selected.packet.aligned.slot]
  change _ = some (selected.input.prepared.named, selected.input.prepared.index)
  simpa only [selected.position, same, indexEq] using found

theorem SelectedInventory.header_original {fixture : ProfiledFixture} {row : Row fixture.original}
    (selected : SelectedInventory fixture row) :
    selected.packet.header.named.specialized = row.original :=
  (congrArg (·.specialized) selected.packet.aligned.named).trans
    (selected.input.prepared.same.trans selected.original)

theorem SelectedInventory.profile {fixture : ProfiledFixture} {row : Row fixture.original}
    (selected : SelectedInventory fixture row) :
    Nonempty (CellAwareImperativeNamedProgramProfiles.Entry fixture.original.recipe.compiled.indexed
      selected.packet.header.named) := by
  rw [selected.packet.aligned.named]
  exact fixture.profiles.at_slot selected.input.prepared.selected

end Tests.SourceCoreMixedWhile
end

section
-- leanmerge: from Solcore.Test.SourceCoreMixedWhileSource
/-! Every field is checked against the unchanged original loop body. -/
set_option autoImplicit false
set_option Elab.async false
namespace Tests.SourceCoreMixedWhile
open Solcore Core Frontend SourceInference SourceSemantics
open Tests.SourceCoreGeneralizedIdentity (IdentityShape)
open Tests.SourceCoreSelectedInterleavedLocal (WordNode CallShape)
open Tests.SourceCoreMixedImperative (StatementAt BooleanAt)

structure Shape (source : TypedSource) where
  flag : TypedBinder
  active : TypedBinder
  first : TypedBinder
  counter : TypedBinder
  f : IdentityShape source
  zero : WordNode source
  one : WordNode source
  trueNode : BooleanAt source true
  firstFalse : BooleanAt source false
  activeFalse : BooleanAt source false
  inputRead : Tests.SourceCoreNamedBranch.Read source flag .bool
  guardRead : Tests.SourceCoreNamedBranch.Read source active .bool
  phaseRead : Tests.SourceCoreNamedBranch.Read source first .bool
  counterRead : Tests.SourceCoreNamedBranch.Read source counter .word
  flagRead : Tests.SourceCoreNamedBranch.Read source flag .bool
  wordCall : CallShape source f.binder counterRead.node.id .word
  boolCall : CallShape source f.binder flagRead.node.id .bool
  fLet : StatementAt source (.letDecl f.binder (some f.lambda.id))
  activeLet : StatementAt source (.letDecl active (some inputRead.node.id))
  firstLet : StatementAt source (.letDecl first (some trueNode.node.id))
  counterLet : StatementAt source (.letDecl counter (some zero.node.id))
  increment : StatementAt source (.assignValue ⟨⟨counter.id,[],.word⟩,[]⟩ .add one.node.id)
  firstWrite : StatementAt source (.assignValue ⟨⟨first.id,[],.bool⟩,[]⟩ .equal firstFalse.node.id)
  activeWrite : StatementAt source (.assignValue ⟨⟨active.id,[],.bool⟩,[]⟩ .equal activeFalse.node.id)
  branch : StatementAt source (.ifThen phaseRead.node.id [firstWrite.node.id] (some [activeWrite.node.id]))
  loop : StatementAt source (.whileLoop guardRead.node.id [increment.node.id,branch.node.id])
  tuple : ExpressionNode
  tupleFound : source.lookupExpression? tuple.id = some tuple
  tupleForm : tuple.form = .tuple [wordCall.node.id,boolCall.node.id]
  tupleRequirements : tuple.requirements = []
  tupleCoercions : tuple.coercions = []
  returned : StatementAt source (.returnStmt (some tuple.id))
  inputs : source.inputs = [flag]
  roots : source.roots = [.statement fLet.node.id,.statement activeLet.node.id,
    .statement firstLet.node.id,.statement counterLet.node.id,.statement loop.node.id,.statement returned.node.id]
  flagScheme : flag.scheme = .mono .bool
  activeScheme : active.scheme = .mono .bool
  firstScheme : first.scheme = .mono .bool
  counterScheme : counter.scheme = .mono .word
  zeroValue : zero.resolution.rawValue = 0
  oneValue : one.resolution.rawValue = 1
  fFlag : f.binder.id ≠ flag.id
  activeFlag : active.id ≠ flag.id
  activeF : active.id ≠ f.binder.id
  firstFlag : first.id ≠ flag.id
  firstF : first.id ≠ f.binder.id
  firstActive : first.id ≠ active.id
  counterFlag : counter.id ≠ flag.id
  counterF : counter.id ≠ f.binder.id
  counterActive : counter.id ≠ active.id
  counterFirst : counter.id ≠ first.id

private def observed_variant (p : Prop) [Decidable p] (message : String) : IO (PLift p) :=
  if witness : p then pure ⟨witness⟩ else throw (IO.userError message)

private def statementAt (source : TypedSource) (node : StatementNode) (form : StatementForm) :
    IO (StatementAt source form) := do
  let ⟨found⟩ ← observed_variant (source.lookupStatement? node.id = some node) "imperative statement identity"
  let ⟨formEq⟩ ← observed_variant (node.form = form) "imperative original statement form"
  return ⟨node,found,formEq⟩

private def identity (source : TypedSource) (binder : TypedBinder)
    (lambda parameterNode : ExpressionNode) (returned : StatementNode) : IO (IdentityShape source) := do
  let .lambda [parameter] (.variable typeVar) _ := lambda.form | throw (IO.userError "identity original lambda")
  let parameterRead ← Tests.SourceCoreNamedBranch.observeRead source parameter parameterNode (.variable typeVar)
  let ⟨scheme⟩ ← observed_variant (binder.scheme = ⟨[typeVar], .function (.variable typeVar) (.variable typeVar)⟩) "identity principal scheme"
  let ⟨requirements⟩ ← observed_variant (binder.schemeRequirements = []) "identity scheme requirements"
  let ⟨parameterScheme⟩ ← observed_variant (parameter.scheme = .mono (.variable typeVar)) "identity parameter"
  let ⟨parameterRequirements⟩ ← observed_variant (parameter.schemeRequirements = []) "identity parameter requirements"
  let ⟨found⟩ ← observed_variant (source.lookupExpression? lambda.id = some lambda) "identity lambda occurrence"
  let ⟨form⟩ ← observed_variant (lambda.form = .lambda [parameter] (.variable typeVar) [returned.id]) "identity body"
  let ⟨raw⟩ ← observed_variant (lambda.rawType = binder.scheme.body) "identity raw type"
  let ⟨type⟩ ← observed_variant (lambda.type = binder.scheme.body) "identity type"
  let ⟨lambdaRequirements⟩ ← observed_variant (lambda.requirements = []) "identity lambda requirements"
  let ⟨coercions⟩ ← observed_variant (lambda.coercions = []) "identity lambda coercions"
  let ⟨returnFound⟩ ← observed_variant (source.lookupStatement? returned.id = some returned) "identity return identity"
  let ⟨returnForm⟩ ← observed_variant (returned.form = .returnStmt (some parameterRead.node.id)) "identity return parameter"
  return ⟨binder,parameter,typeVar,lambda,returned,parameterRead,scheme,requirements,parameterScheme,
    parameterRequirements,found,form,raw,type,lambdaRequirements,coercions,returnFound,returnForm⟩

private def wordNode (source : TypedSource) (node : ExpressionNode) : IO (WordNode source) := do
  let .integerLiteral literal resolution := node.form | throw (IO.userError "imperative Word literal")
  let ⟨found⟩ ← observed_variant (source.lookupExpression? node.id = some node) "Word identity"
  let ⟨form⟩ ← observed_variant (node.form = .integerLiteral literal resolution) "Word form"
  let ⟨target⟩ ← observed_variant (resolution.targetType = .word) "Word target"
  let ⟨requirements⟩ ← observed_variant (node.requirements = [resolution.requirement]) "Word requirements"
  let ⟨coercions⟩ ← observed_variant (node.coercions = []) "Word coercions"
  let ⟨positive⟩ ← observed_variant (Frontend.isNegativeLiteral literal = false) "Word sign"
  return ⟨node,literal,resolution,found,form,target,requirements,coercions,positive⟩

private def booleanNode (source : TypedSource) (node : ExpressionNode) (value : Bool) :
    IO (BooleanAt source value) := do
  let .reference name _ := node.form | throw (IO.userError "loop Boolean form")
  let ⟨found⟩ ← observed_variant (source.lookupExpression? node.id = some node) "loop Boolean identity"
  let ⟨form⟩ ← observed_variant (node.form = .reference name (.builtinBoolean value)) "loop Boolean value"
  let ⟨requirements⟩ ← observed_variant (node.requirements = []) "loop Boolean requirements"
  let ⟨coercions⟩ ← observed_variant (node.coercions = []) "loop Boolean coercions"
  return ⟨node,name,found,form,requirements,coercions⟩

def observeShape (source : TypedSource) : IO (Shape source) := do
  let [flag] := source.inputs | throw (IO.userError "loop input")
  let .expression fRead :: .statement fReturn :: .expression fLambda :: .statement fInit ::
      .expression inputNode :: .statement activeInit :: .expression trueExpr :: .statement firstInit ::
      .expression zeroExpr :: .statement counterInit :: .expression guardNode :: .expression oneExpr ::
      .statement incrementNode :: .expression phaseNode :: .expression firstFalseExpr :: .statement firstWriteNode ::
      .expression activeFalseExpr :: .statement activeWriteNode :: .statement branchNode :: .statement loopNode ::
      .expression counterNode :: .expression wordCallee :: .expression wordCallNode ::
      .expression flagNode :: .expression boolCallee :: .expression boolCallNode ::
      .expression tuple :: .statement returnNode :: [] := source.nodes
    | throw (IO.userError "loop original graph")
  let .letDecl fBinder _ := fInit.form | throw (IO.userError "loop f declaration")
  let .letDecl active _ := activeInit.form | throw (IO.userError "loop active declaration")
  let .letDecl first _ := firstInit.form | throw (IO.userError "loop first declaration")
  let .letDecl counter _ := counterInit.form | throw (IO.userError "loop counter declaration")
  let f ← identity source fBinder fLambda fRead fReturn
  let zero ← wordNode source zeroExpr
  let one ← wordNode source oneExpr
  let trueNode ← booleanNode source trueExpr true
  let firstFalse ← booleanNode source firstFalseExpr false
  let activeFalse ← booleanNode source activeFalseExpr false
  let inputRead ← Tests.SourceCoreNamedBranch.observeRead source flag inputNode .bool
  let guardRead ← Tests.SourceCoreNamedBranch.observeRead source active guardNode .bool
  let phaseRead ← Tests.SourceCoreNamedBranch.observeRead source first phaseNode .bool
  let counterRead ← Tests.SourceCoreNamedBranch.observeRead source counter counterNode .word
  let flagRead ← Tests.SourceCoreNamedBranch.observeRead source flag flagNode .bool
  let wordCall ← Tests.SourceCoreSelectedInterleavedLocal.observeCall source f.binder counterRead.node.id .word wordCallee wordCallNode
  let boolCall ← Tests.SourceCoreSelectedInterleavedLocal.observeCall source f.binder flagRead.node.id .bool boolCallee boolCallNode
  let fLet ← statementAt source fInit (.letDecl f.binder (some f.lambda.id))
  let activeLet ← statementAt source activeInit (.letDecl active (some inputRead.node.id))
  let firstLet ← statementAt source firstInit (.letDecl first (some trueNode.node.id))
  let counterLet ← statementAt source counterInit (.letDecl counter (some zero.node.id))
  let increment ← statementAt source incrementNode (.assignValue ⟨⟨counter.id,[],.word⟩,[]⟩ .add one.node.id)
  let firstWrite ← statementAt source firstWriteNode (.assignValue ⟨⟨first.id,[],.bool⟩,[]⟩ .equal firstFalse.node.id)
  let activeWrite ← statementAt source activeWriteNode (.assignValue ⟨⟨active.id,[],.bool⟩,[]⟩ .equal activeFalse.node.id)
  let branch ← statementAt source branchNode (.ifThen phaseRead.node.id [firstWrite.node.id] (some [activeWrite.node.id]))
  let loop ← statementAt source loopNode (.whileLoop guardRead.node.id [increment.node.id,branch.node.id])
  let returned ← statementAt source returnNode (.returnStmt (some tuple.id))
  let ⟨tupleFound⟩ ← observed_variant (source.lookupExpression? tuple.id = some tuple) "loop tupleFound"
  let ⟨tupleForm⟩ ← observed_variant (tuple.form = .tuple [wordCall.node.id,boolCall.node.id]) "loop tupleForm"
  let ⟨tupleRequirements⟩ ← observed_variant (tuple.requirements = []) "loop tupleRequirements"
  let ⟨tupleCoercions⟩ ← observed_variant (tuple.coercions = []) "loop tupleCoercions"
  let ⟨inputs⟩ ← observed_variant (source.inputs = [flag]) "loop inputs"
  let ⟨roots⟩ ← observed_variant (source.roots = [.statement fLet.node.id,.statement activeLet.node.id,.statement firstLet.node.id,.statement counterLet.node.id,.statement loop.node.id,.statement returned.node.id]) "loop roots"
  let ⟨flagScheme⟩ ← observed_variant (flag.scheme = .mono .bool) "loop flagScheme"
  let ⟨activeScheme⟩ ← observed_variant (active.scheme = .mono .bool) "loop activeScheme"
  let ⟨firstScheme⟩ ← observed_variant (first.scheme = .mono .bool) "loop firstScheme"
  let ⟨counterScheme⟩ ← observed_variant (counter.scheme = .mono .word) "loop counterScheme"
  let ⟨zeroValue⟩ ← observed_variant (zero.resolution.rawValue = 0) "loop zeroValue"
  let ⟨oneValue⟩ ← observed_variant (one.resolution.rawValue = 1) "loop oneValue"
  let ⟨fFlag⟩ ← observed_variant (f.binder.id ≠ flag.id) "loop fFlag"
  let ⟨activeFlag⟩ ← observed_variant (active.id ≠ flag.id) "loop activeFlag"
  let ⟨activeF⟩ ← observed_variant (active.id ≠ f.binder.id) "loop activeF"
  let ⟨firstFlag⟩ ← observed_variant (first.id ≠ flag.id) "loop firstFlag"
  let ⟨firstF⟩ ← observed_variant (first.id ≠ f.binder.id) "loop firstF"
  let ⟨firstActive⟩ ← observed_variant (first.id ≠ active.id) "loop firstActive"
  let ⟨counterFlag⟩ ← observed_variant (counter.id ≠ flag.id) "loop counterFlag"
  let ⟨counterF⟩ ← observed_variant (counter.id ≠ f.binder.id) "loop counterF"
  let ⟨counterActive⟩ ← observed_variant (counter.id ≠ active.id) "loop counterActive"
  let ⟨counterFirst⟩ ← observed_variant (counter.id ≠ first.id) "loop counterFirst"
  return {
    flag := flag
    active := active
    first := first
    counter := counter
    f := f
    zero := zero
    one := one
    trueNode := trueNode
    firstFalse := firstFalse
    activeFalse := activeFalse
    inputRead := inputRead
    guardRead := guardRead
    phaseRead := phaseRead
    counterRead := counterRead
    flagRead := flagRead
    wordCall := wordCall
    boolCall := boolCall
    fLet := fLet
    activeLet := activeLet
    firstLet := firstLet
    counterLet := counterLet
    increment := increment
    firstWrite := firstWrite
    activeWrite := activeWrite
    branch := branch
    loop := loop
    tuple := tuple
    returned := returned
    tupleFound := tupleFound
    tupleForm := tupleForm
    tupleRequirements := tupleRequirements
    tupleCoercions := tupleCoercions
    inputs := inputs
    roots := roots
    flagScheme := flagScheme
    activeScheme := activeScheme
    firstScheme := firstScheme
    counterScheme := counterScheme
    zeroValue := zeroValue
    oneValue := oneValue
    fFlag := fFlag
    activeFlag := activeFlag
    activeF := activeF
    firstFlag := firstFlag
    firstF := firstF
    firstActive := firstActive
    counterFlag := counterFlag
    counterF := counterF
    counterActive := counterActive
    counterFirst := counterFirst
  }

end Tests.SourceCoreMixedWhile
end

section
-- leanmerge: from Solcore.Test.SourceCoreMixedWhileSourceLoop
/-! The loop executes twice when enabled and zero times otherwise. Every write
updates one real ordinary Source cell; the earlier descriptor stays in the prefix. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
namespace Tests.SourceCoreMixedWhile
open Solcore Core Frontend SourceInference SourceSemantics
open Tests.SourceCoreMixedImperative

def phaseHeap (base : Dynamic.Heap) (active first : Bool) (counter : Word) : Dynamic.Heap :=
  { base with cells := base.cells ++ [⟨.bool,some (.bool active),none⟩,
    ⟨.bool,some (.bool first),none⟩,⟨.word,some (.word counter),none⟩] }
def phaseEnvironment {source : TypedSource} (shape : Shape source)
    (base : Dynamic.Heap) (environment : Dynamic.Environment) : Dynamic.Environment :=
  (shape.counter.id,⟨base.cells.length + 2⟩) :: (shape.first.id,⟨base.cells.length + 1⟩) ::
    (shape.active.id,⟨base.cells.length⟩) :: environment

theorem phaseHeap.prefix (base : Dynamic.Heap) (active first : Bool) (counter : Word) :
    HeapAppends base (phaseHeap base active first counter) := ⟨_,rfl⟩

private theorem cell_append (earlier : List Dynamic.Cell) {tail : List Dynamic.Cell}
    {index : Nat} {cell : Dynamic.Cell} (read : Dynamic.Heap.CellAt tail index cell) :
    Dynamic.Heap.CellAt (earlier ++ tail) (earlier.length + index) cell := by
  induction earlier with
  | nil => simpa using read
  | cons head rest ih => simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using Dynamic.Heap.CellAt.tail ih

private theorem write_append (earlier : List Dynamic.Cell) {before after : List Dynamic.Cell}
    {index : Nat} {cell : Dynamic.Cell} (write : Dynamic.Heap.CellsWrite before index cell after) :
    Dynamic.Heap.CellsWrite (earlier ++ before) (earlier.length + index) cell (earlier ++ after) := by
  induction earlier with
  | nil => simpa using write
  | cons head rest ih => simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using Dynamic.Heap.CellsWrite.tail ih

theorem phaseHeap.active (base : Dynamic.Heap) (active first : Bool) (counter : Word) :
    Dynamic.Heap.Reads (phaseHeap base active first counter) ⟨base.cells.length⟩ ⟨.bool,some (.bool active),none⟩ := by
  exact .intro (by simpa only [phaseHeap,Nat.add_zero] using cell_append base.cells (Dynamic.Heap.CellAt.head (cells := [⟨.bool,some (.bool first),none⟩,⟨.word,some (.word counter),none⟩])))
theorem phaseHeap.first (base : Dynamic.Heap) (active first : Bool) (counter : Word) :
    Dynamic.Heap.Reads (phaseHeap base active first counter) ⟨base.cells.length+1⟩ ⟨.bool,some (.bool first),none⟩ := by
  exact .intro (cell_append base.cells (.tail .head))
theorem phaseHeap.counter (base : Dynamic.Heap) (active first : Bool) (counter : Word) :
    Dynamic.Heap.Reads (phaseHeap base active first counter) ⟨base.cells.length+2⟩ ⟨.word,some (.word counter),none⟩ := by
  exact .intro (cell_append base.cells (.tail (.tail .head)))

theorem phaseHeap.write_active (base : Dynamic.Heap) (active first next : Bool) (counter : Word) :
    Dynamic.Heap.Writes (phaseHeap base active first counter) ⟨base.cells.length⟩ (some (.bool next))
      (phaseHeap base next first counter) := by
  exact .intro (phaseHeap.active base active first counter) (by simpa only [phaseHeap,Nat.add_zero] using write_append base.cells (Dynamic.Heap.CellsWrite.head))
theorem phaseHeap.write_first (base : Dynamic.Heap) (active first next : Bool) (counter : Word) :
    Dynamic.Heap.Writes (phaseHeap base active first counter) ⟨base.cells.length+1⟩ (some (.bool next))
      (phaseHeap base active next counter) := by
  exact .intro (phaseHeap.first base active first counter) (write_append base.cells (.tail .head))
theorem phaseHeap.write_counter (base : Dynamic.Heap) (active first : Bool) (counter next : Word) :
    Dynamic.Heap.Writes (phaseHeap base active first counter) ⟨base.cells.length+2⟩ (some (.word next))
      (phaseHeap base active first next) := by
  exact .intro (phaseHeap.counter base active first counter) (write_append base.cells (.tail (.tail .head)))

theorem Shape.active_stored {source : TypedSource} (shape : Shape source) (base : Dynamic.Heap)
    (environment : Dynamic.Environment) (active first : Bool) (counter : Word) :
    StoredValue shape.active (phaseEnvironment shape base environment) (phaseHeap base active first counter) (.bool active) :=
  ⟨_,_,.tail shape.counterActive (.tail shape.firstActive .head),phaseHeap.active base active first counter,rfl,rfl⟩
theorem Shape.first_stored {source : TypedSource} (shape : Shape source) (base : Dynamic.Heap)
    (environment : Dynamic.Environment) (active first : Bool) (counter : Word) :
    StoredValue shape.first (phaseEnvironment shape base environment) (phaseHeap base active first counter) (.bool first) :=
  ⟨_,_,.tail shape.counterFirst .head,phaseHeap.first base active first counter,rfl,rfl⟩
theorem Shape.counter_stored {source : TypedSource} (shape : Shape source) (base : Dynamic.Heap)
    (environment : Dynamic.Environment) (active first : Bool) (counter : Word) :
    StoredValue shape.counter (phaseEnvironment shape base environment) (phaseHeap base active first counter) (.word counter) :=
  ⟨_,_,.head,phaseHeap.counter base active first counter,rfl,rfl⟩

private theorem bare_assign {program : SourceSemantics.Program} {source : TypedSource}
    {context : SourceSemantics.Context} {evidence : Dynamic.EvidenceEnvironment}
    {environment : Dynamic.Environment} {before after : Dynamic.Heap}
    {binder : Resolved.LocalId} {type : TypeSystem.Ty} {operator : Syntax.ValueAssignOp}
    {rhs : ExpressionId} (site : StatementAt source (.assignValue ⟨⟨binder,[],type⟩,[]⟩ operator rhs))
    {location : Dynamic.Location} {old right updated : Dynamic.Value}
    (lookup : Dynamic.Environment.LooksUp environment binder location)
    (read : Dynamic.Heap.Reads before location ⟨type,some old,none⟩)
    (evaluates : Dynamic.ExpressionEvaluates program context evidence source environment before rhs right before)
    (operation : Dynamic.AssignmentValueApplies operator (some old) right updated)
    (write : Dynamic.Heap.Writes before location (some updated) after)
    (plain : ∀ fixed, type = .fixed fixed → ¬ FixedCheckedCompound operator := by intro _ same; cases same) :
    Dynamic.StatementExecutes program context evidence source environment before site.node.id context
      (.fallthrough environment) after := by
  apply Dynamic.StatementExecutes.assignValue (updatedRoot := updated) (lookupStatement?_sound site.found) site.formEq
  refine .intro (.intro lookup read .nil read .initialized .nil) evaluates ?_
  exact .intro read rfl .initialized (.leaf (.primitive plain operation)) write

private theorem Shape.increment_trace {program : SourceSemantics.Program} {source : TypedSource}
    (shape : Shape source) {context : SourceSemantics.Context} (evidence : Dynamic.EvidenceEnvironment)
    (base : Dynamic.Heap) (environment : Dynamic.Environment) (active first : Bool) (counter : Word)
    (unique : NodeOccurrencesUnique source) (oneTyped : ExpressionHasType source context shape.one.node.id .word) :
    Dynamic.StatementExecutes program context evidence source (phaseEnvironment shape base environment)
      (phaseHeap base active first counter) shape.increment.node.id context
      (.fallthrough (phaseEnvironment shape base environment))
      (phaseHeap base active first (counter.add (Word.ofNatModulo 1))) := by
  have literal := shape.one.evaluates (program := program) evidence (phaseEnvironment shape base environment)
    (phaseHeap base active first counter) unique oneTyped
  rw [shape.oneValue] at literal
  exact bare_assign shape.increment .head (phaseHeap.counter base active first counter) literal
    (.add (.wordAdd _ _)) (phaseHeap.write_counter base active first counter _)

private theorem Shape.branch_first {program : SourceSemantics.Program} {source : TypedSource}
    (shape : Shape source) (context : SourceSemantics.Context) (evidence : Dynamic.EvidenceEnvironment)
    (base : Dynamic.Heap) (environment : Dynamic.Environment) (counter : Word) :
    Dynamic.StatementExecutes program context evidence source (phaseEnvironment shape base environment)
      (phaseHeap base true true counter) shape.branch.node.id context
      (.fallthrough (phaseEnvironment shape base environment)) (phaseHeap base true false counter) := by
  have assigned := bare_assign (program := program) (context := context) (evidence := evidence)
    (environment := phaseEnvironment shape base environment)
    shape.firstWrite (.tail shape.counterFirst .head) (phaseHeap.first base true true counter)
    (boolean_value shape.firstFalse) (.equal _ _) (phaseHeap.write_first base true true false counter)
  exact .ifTrue (lookupStatement?_sound shape.branch.found) shape.branch.formEq
    (read_value shape.phaseRead (shape.first_stored base environment true true counter)) (.cons assigned .nil)

private theorem Shape.branch_second {program : SourceSemantics.Program} {source : TypedSource}
    (shape : Shape source) (context : SourceSemantics.Context) (evidence : Dynamic.EvidenceEnvironment)
    (base : Dynamic.Heap) (environment : Dynamic.Environment) (counter : Word) :
    Dynamic.StatementExecutes program context evidence source (phaseEnvironment shape base environment)
      (phaseHeap base true false counter) shape.branch.node.id context
      (.fallthrough (phaseEnvironment shape base environment)) (phaseHeap base false false counter) := by
  have assigned := bare_assign (program := program) (context := context) (evidence := evidence)
    (environment := phaseEnvironment shape base environment)
    shape.activeWrite (.tail shape.counterActive (.tail shape.firstActive .head)) (phaseHeap.active base true false counter)
    (boolean_value shape.activeFalse) (.equal _ _) (phaseHeap.write_active base true false false counter)
  exact .ifFalseWithElse (lookupStatement?_sound shape.branch.found) shape.branch.formEq
    (read_value shape.phaseRead (shape.first_stored base environment true false counter)) (.cons assigned .nil)

def loopCounter (flag : Bool) : Word := Word.ofNatModulo (if flag then 2 else 0)

theorem Shape.loop_trace {program : SourceSemantics.Program} {source : TypedSource} (shape : Shape source)
    {context final : SourceSemantics.Context} {control : ControlContext} {facts : StatementFacts}
    (evidence : Dynamic.EvidenceEnvironment) (base : Dynamic.Heap) (environment : Dynamic.Environment)
    (unique : NodeOccurrencesUnique source)
    (typed : StatementHasType source control context shape.loop.node.id final facts) (flag : Bool) :
    Dynamic.StatementExecutes program context evidence source (phaseEnvironment shape base environment)
      (phaseHeap base flag true (Word.ofNatModulo 0)) shape.loop.node.id final
      (.fallthrough (phaseEnvironment shape base environment)) (phaseHeap base false (!flag) (loopCounter flag)) := by
  have form := form_at unique shape.loop.found typed
  rw [shape.loop.formEq] at form
  cases form with
  | whileLoop _ body =>
    obtain ⟨_,_,_,incrementTyped,_⟩ := head_tail body
    have incrementForm := form_at unique shape.increment.found incrementTyped
    rw [shape.increment.formEq] at incrementForm
    cases incrementForm with
    | assignValue assigned =>
      have oneTyped : ExpressionHasType source context shape.one.node.id .word := by
        cases assigned with
        | wordCompound _ _ value _ => exact value
        | fixedCompound _ place _ _ => exact absurd place.type_eq (by intro same; cases same)
        | shiftCompound kind _ _ _ _ _ => cases kind
      apply Dynamic.StatementExecutes.whileLoop (finalContext := context)
        (outcome := .fallthrough (phaseEnvironment shape base environment))
        (lookupStatement?_sound shape.loop.found) shape.loop.formEq
      cases flag with
      | false => exact .done (read_value shape.guardRead (shape.active_stored base environment false true _))
      | true =>
        have first := shape.increment_trace (program := program) evidence base environment true true (Word.ofNatModulo 0) unique oneTyped
        have second := shape.increment_trace (program := program) evidence base environment true false (Word.ofNatModulo 1) unique oneTyped
        have add0 : (Word.ofNatModulo 0).add (Word.ofNatModulo 1) = Word.ofNatModulo 1 := by decide
        have add1 : (Word.ofNatModulo 1).add (Word.ofNatModulo 1) = Word.ofNatModulo 2 := by decide
        rw [add0] at first
        rw [add1] at second
        exact .nextFallthrough (read_value shape.guardRead (shape.active_stored base environment true true _))
          (.cons first (.cons (shape.branch_first context evidence base environment _) .nil))
          (.nextFallthrough (read_value shape.guardRead (shape.active_stored base environment true false _))
            (.cons second (.cons (shape.branch_second context evidence base environment _) .nil))
            (.done (read_value shape.guardRead (shape.active_stored base environment false false _))))

end Tests.SourceCoreMixedWhile
end

section
-- leanmerge: from Solcore.Test.SourceCoreMixedWhileSourceFirst
/-! The complete ordinary Source body constructs its descriptor, runs the real
zero/two-iteration loop, then invokes the same descriptor at Word and Bool. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
namespace Tests.SourceCoreMixedWhile
open Solcore Core Frontend SourceInference SourceSemantics
open Tests.SourceCoreMixedImperative

private theorem initializer_typed {source : TypedSource} {binder : TypedBinder} {initializer : ExpressionId}
    (site : StatementAt source (.letDecl binder (some initializer)))
    {context final : SourceSemantics.Context} {control : ControlContext} {facts : StatementFacts}
    (unique : NodeOccurrencesUnique source) (mono : binder.scheme.quantified = [])
    (typed : StatementHasType source control context site.node.id final facts) :
    ExpressionHasType source context initializer binder.scheme.body := by
  have form := form_at unique site.found typed
  rw [site.formEq] at form
  cases form with
  | letInitialized value _ _ => exact value
  | letInitializedGeneralized impossible _ _ _ _ => exact (impossible mono).elim

private theorem tuple_typed {source : TypedSource} (shape : Shape source)
    {context : SourceSemantics.Context} {type : TypeSystem.Ty}
    (unique : NodeOccurrencesUnique source) (typed : ExpressionHasType source context shape.tuple.id type) :
    ∃ left right, ExpressionHasType source context shape.wordCall.node.id left ∧
      ExpressionHasType source context shape.boolCall.node.id right := by
  cases typed with
  | intro contains raw _ _ _ _ =>
    cases Option.some.inj ((lookupExpression?_complete unique contains).symm.trans shape.tupleFound)
    rw [shape.tupleForm] at raw
    cases raw with
    | tuple elements =>
      cases elements with
      | cons first rest =>
        cases rest with
        | cons second _ => exact ⟨_,_,first,second⟩

theorem Shape.body_from_source {program : SourceSemantics.Program} {source : TypedSource} (shape : Shape source)
    {context final : SourceSemantics.Context} {control : ControlContext} {facts : BodyFacts}
    {evidence : Dynamic.EvidenceEnvironment} {environment : Dynamic.Environment} {before : Dynamic.Heap}
    (state : SourceState program source context evidence environment before) (wellFormed : ProgramWellFormed program)
    (typed : StatementsHaveType source control context
      [shape.fLet.node.id,shape.activeLet.node.id,shape.firstLet.node.id,shape.counterLet.node.id,
       shape.loop.node.id,shape.returned.node.id] final facts)
    (flag : Bool) (flagStored : StoredValue shape.flag environment before (.bool flag)) :
    ∃ finalContext after, Dynamic.FunctionStatementsExecute program context evidence source environment before
      [shape.fLet.node.id,shape.activeLet.node.id,shape.firstLet.node.id,shape.counterLet.node.id,
       shape.loop.node.id,shape.returned.node.id] finalContext
      (.returned (.product (.word (loopCounter flag)) (.bool flag))) after ∧ HeapAppends before after := by
  obtain ⟨fContext,_,_,fTyped,tail1⟩ := head_tail typed
  obtain ⟨activeContext,_,_,activeTyped,tail2⟩ := head_tail tail1
  obtain ⟨firstContext,_,_,firstTyped,tail3⟩ := head_tail tail2
  obtain ⟨counterContext,_,_,counterTyped,tail4⟩ := head_tail tail3
  obtain ⟨loopContext,_,_,loopTyped,tail5⟩ := head_tail tail4
  obtain ⟨_,_,_,returnTyped,_⟩ := head_tail tail5
  obtain ⟨fTrace,fState,fStored,fExtended⟩ := generalized_step shape.f shape.fLet state wellFormed fTyped
  let base := identityHeap shape.f context environment before
  let outer : Dynamic.Environment := (shape.f.binder.id,(identityLocation source environment before)) :: environment
  have baseAppend : HeapAppends before base := identityHeap_appends shape.f context environment before
  have flagAtF := (flagStored.mono baseAppend).under (identityLocation source environment before) shape.fFlag
  obtain ⟨activeTrace,activeState,_,activeExtended⟩ := ordinary_step shape.activeLet fState wellFormed
    (by rw [shape.activeScheme]; rfl) activeTyped (read_value shape.inputRead flagAtF)
  let activeHeap := valueHeap base shape.active (.bool flag)
  obtain ⟨firstTrace,firstState,_,firstExtended⟩ := ordinary_step shape.firstLet activeState wellFormed
    (by rw [shape.firstScheme]; rfl) firstTyped (boolean_value shape.trueNode)
  let firstHeap := valueHeap activeHeap shape.first (.bool true)
  have zeroTyped := initializer_typed shape.counterLet state.runtime.graph.nodeOccurrencesUnique
    (by rw [shape.counterScheme]; rfl) counterTyped
  have zeroTrace := shape.zero.evaluates (program := program) evidence
    ((shape.first.id,⟨activeHeap.cells.length⟩) :: (shape.active.id,⟨base.cells.length⟩) :: outer)
    firstHeap state.runtime.graph.nodeOccurrencesUnique zeroTyped
  rw [shape.zeroValue] at zeroTrace
  obtain ⟨counterTrace,counterState,_,counterExtended⟩ := ordinary_step shape.counterLet firstState wellFormed
    (by rw [shape.counterScheme]; rfl) counterTyped zeroTrace
  have sameHeap : valueHeap firstHeap shape.counter (.word (Word.ofNatModulo 0)) =
      phaseHeap base flag true (Word.ofNatModulo 0) := by
    simp only [firstHeap,activeHeap,valueHeap,phaseHeap,shape.activeScheme,shape.firstScheme,shape.counterScheme,
      TypeSystem.Scheme.mono,List.append_assoc,List.cons_append,List.nil_append]
  have sameEnvironment :
      (shape.counter.id,⟨firstHeap.cells.length⟩) ::
        (shape.first.id,⟨activeHeap.cells.length⟩) :: (shape.active.id,⟨base.cells.length⟩) :: outer =
      phaseEnvironment shape base outer := by
    simp only [firstHeap,activeHeap,valueHeap,phaseEnvironment,List.length_append,List.length_cons,List.length_nil]
  rw [sameHeap,sameEnvironment] at counterState counterTrace
  have loopTrace := shape.loop_trace (program := program) evidence base outer state.runtime.graph.nodeOccurrencesUnique loopTyped flag
  have loopForm := form_at state.runtime.graph.nodeOccurrencesUnique shape.loop.found loopTyped
  rw [shape.loop.formEq] at loopForm
  cases loopForm with
  | whileLoop _ _ =>
    have afterState := counterState.after_statement wellFormed loopTyped loopTrace
    have fAtLoop : StoredIdentity shape.f counterContext (phaseEnvironment shape base outer)
        (phaseHeap base false (!flag) (loopCounter flag)) := by
      rcases fStored with ⟨definitionContext,captured,location,cell,lookup,read,descriptor,fields⟩
      exact ⟨definitionContext,captured,location,cell,
        .tail shape.counterF (.tail shape.firstF (.tail shape.activeF lookup)),
        (phaseHeap.prefix base false (!flag) (loopCounter flag)).read read,descriptor,
        ((fields.trans (.ofBinderExtends activeExtended)).trans (.ofBinderExtends firstExtended)).trans
          (.ofBinderExtends counterExtended)⟩
    have flagAtLoop : StoredValue shape.flag (phaseEnvironment shape base outer)
        (phaseHeap base false (!flag) (loopCounter flag)) (.bool flag) :=
      (((flagAtF.mono (phaseHeap.prefix base false (!flag) (loopCounter flag))).under
        ⟨base.cells.length⟩ shape.activeFlag).under ⟨base.cells.length+1⟩ shape.firstFlag).under
        ⟨base.cells.length+2⟩ shape.counterFlag
    have returnForm := form_at state.runtime.graph.nodeOccurrencesUnique shape.returned.found returnTyped
    rw [shape.returned.formEq] at returnForm
    cases returnForm with
    | returnValue tupleTyped =>
      obtain ⟨_,_,wordTyped,boolTyped⟩ := tuple_typed shape state.runtime.graph.nodeOccurrencesUnique tupleTyped
      obtain ⟨wordHeap,wordTrace,wordAppend⟩ := fAtLoop.invoke afterState wellFormed shape.wordCall
        (.inl rfl) wordTyped (read_value shape.counterRead (shape.counter_stored base outer false (!flag) (loopCounter flag)))
      have wordState := afterState.after_expression wellFormed wordTyped wordTrace
      obtain ⟨after,boolTrace,boolAppend⟩ := (fAtLoop.mono wordAppend).invoke wordState wellFormed shape.boolCall
        (.inr rfl) boolTyped (read_value shape.flagRead (flagAtLoop.mono wordAppend))
      have tupleTrace : Dynamic.ExpressionEvaluates program counterContext evidence source
          (phaseEnvironment shape base outer) (phaseHeap base false (!flag) (loopCounter flag)) shape.tuple.id
          (.product (.word (loopCounter flag)) (.bool flag)) after := by
        apply Dynamic.ExpressionEvaluates.intro (lookupExpression?_sound shape.tupleFound)
        · rw [shape.tupleForm]
          exact .tuple (by rw [shape.tupleRequirements,shape.tupleCoercions]; rfl)
            (.cons wordTrace (.cons boolTrace .nil)) (.cons (.singleton _))
        · rw [shape.tupleCoercions]; exact .nil
      have returned := Dynamic.StatementExecutes.returnValue (lookupStatement?_sound shape.returned.found)
        shape.returned.formEq tupleTrace
      refine ⟨counterContext,after,.cons fTrace (.cons activeTrace (.cons firstTrace (.cons counterTrace (.cons loopTrace ?_)))) ,
        baseAppend.trans ((phaseHeap.prefix base false (!flag) (loopCounter flag)).trans (wordAppend.trans boolAppend))⟩
      apply Dynamic.FunctionStatementsExecute.singleton (lookupStatement?_sound shape.returned.found)
      · intro expression impossible; rw [shape.returned.formEq] at impossible; cases impossible
      · exact returned

end Tests.SourceCoreMixedWhile
end

section
-- leanmerge: from Solcore.Test.SourceCoreMixedWhileSelectedSource
/-! The selected actual header receives the original Bool argument by Source
allocation. Original program typing then constructs the complete Source body
execution, before any target execution is considered. -/
set_option autoImplicit false
set_option Elab.async false
namespace Tests.SourceCoreMixedWhile
open Solcore Core Frontend SourceInference SourceSemantics CoreLowering
open Tests.SourceCoreMixedImperative (SourceState StoredValue)

private theorem roots_injective {left right : List StatementId}
    (same : left.map NodeId.statement = right.map NodeId.statement) : left = right := by
  induction left generalizing right with
  | nil => cases right <;> simp at same ⊢
  | cons head rest ih =>
    cases right with
    | nil => simp at same
    | cons other tail =>
      simp only [List.map_cons, List.cons.injEq] at same
      cases same.1
      exact congrArg (List.cons head) (ih same.2)

variable {fixture : ProfiledFixture} {row : Row fixture.original}

theorem SelectedInventory.source_eq (selected : SelectedInventory fixture row) :
    selected.packet.header.function.source = row.original.function.typedBody :=
  selected.packet.header.agreement.source.trans
    (congrArg (fun named => named.function.typedBody) selected.header_original)

def SelectedInventory.shape (selected : SelectedInventory fixture row)
    (original : Shape row.original.function.typedBody) :
    Shape selected.packet.header.function.source :=
  selected.source_eq.symm ▸ original

theorem SelectedInventory.parameters (selected : SelectedInventory fixture row)
    (shape : Shape selected.packet.header.function.source) :
    selected.packet.header.function.parameters = [shape.flag] :=
  selected.packet.header.parameters.trans (selected.packet.header.inputs.symm.trans shape.inputs)

theorem SelectedInventory.input_types (selected : SelectedInventory fixture row)
    (shape : Shape selected.packet.header.function.source) :
    selected.packet.header.types = [.bool] := by
  have types := Dynamic.MonoBindersExtend.bodyTypes_eq selected.packet.header.extended
  simpa only [selected.parameters shape, List.map_cons, List.map_nil,
    shape.flagScheme, TypeSystem.Scheme.mono] using types.symm

theorem SelectedInventory.statements (selected : SelectedInventory fixture row)
    (shape : Shape selected.packet.header.function.source) :
    selected.packet.header.function.body = [shape.fLet.node.id, shape.activeLet.node.id, shape.firstLet.node.id, shape.counterLet.node.id, shape.loop.node.id, shape.returned.node.id] :=
  roots_injective (selected.packet.header.agreement.roots.symm.trans shape.roots)

def flagHeap (before : Dynamic.Heap) (flag : Bool) : Dynamic.Heap :=
  { before with cells := before.cells ++ [{type := .bool, value := some (.bool flag)}] }

def flagEnvironment (binder : TypedBinder) (before : Dynamic.Heap) : Dynamic.Environment :=
  [(binder.id, ⟨before.cells.length⟩)]

/-- Source parameters and the complete independent body are obtained from the
actual selected Header and the original program typing certificate. -/
theorem SelectedInventory.source_body (selected : SelectedInventory fixture row)
    (shape : Shape selected.packet.header.function.source)
    (wellFormed : ProgramWellFormed (Program.ofChecked fixture.original.recipe.compiled.sourceProgram))
    (before : Dynamic.Heap) (flag : Bool)
    (heapTyped : Dynamic.HeapWellTyped selected.packet.header.function.context before) :
    Dynamic.BindersAllocate [] before selected.packet.header.function.parameters [.bool flag]
      (flagEnvironment shape.flag before) (flagHeap before flag) ∧
    ∃ final after, Dynamic.FunctionStatementsExecute
      (Program.ofChecked fixture.original.recipe.compiled.sourceProgram)
      selected.packet.header.context selected.packet.header.function.evidence
      selected.packet.header.function.source (flagEnvironment shape.flag before) (flagHeap before flag)
      selected.packet.header.function.body final
      (.returned (.product (.word (loopCounter flag)) (.bool flag)))
      after := by
  let header := selected.packet.header
  have allocation : Dynamic.Heap.Allocates before .bool (some (.bool flag))
      ⟨before.cells.length⟩ (flagHeap before flag) := .append
  have bound : Dynamic.BindersAllocate [] before header.function.parameters [.bool flag]
      (flagEnvironment shape.flag before) (flagHeap before flag) := by
    rw [selected.parameters shape]
    exact .cons (by simpa only [shape.flagScheme, TypeSystem.Scheme.mono] using allocation) (.nil _ _)
  have initialLocals : header.function.context.locals = [] := by
    rw [header.frame.context]
    cases header.frame.instantiated with
    | intro _ _ _ _ _ _ _ contextEq => rw [contextEq]; rfl
  have locals : Dynamic.EnvironmentAgrees (flagHeap before flag) header.context.locals
      (flagEnvironment shape.flag before) := by
    rw [header.extended.locals_eq, selected.parameters shape, initialLocals]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.map_cons, List.map_nil,
      List.append_nil]
    exact .cons allocation.reads_new (by rw [shape.flagScheme]; rfl)
      (.ordinary (by rw [shape.flagScheme]; rfl) rfl) .nil
  have certified : SelectedCompilationNamedSourceTyping.Certified header :=
    RecursiveNamedHeaderSourceTyping.certificate header wellFormed
  have fields := Dynamic.MonoBindersExtend.runtimeContextFields header.extended
  have runtime := certified.runtime.transport fields
  have covers : header.function.evidence.Covers header.context :=
    fields.covers (header.frame.context.symm ▸ header.frame.covers)
  obtain ⟨final, facts, typed, _⟩ := certified.statements
  rw [selected.statements shape] at typed
  have allocatedTyped := heapTyped.allocate (.some (.bool flag)) allocation
  have boundTyped : Dynamic.HeapWellTyped header.context (flagHeap before flag) :=
    allocatedTyped.transportClosed fields.signatures certified.runtime.closed runtime.closed
      certified.runtime.variables_closed runtime.residual_variables_open
  have state : SourceState (Program.ofChecked fixture.original.recipe.compiled.sourceProgram)
      header.function.source header.context header.function.evidence
      (flagEnvironment shape.flag before) (flagHeap before flag) :=
    ⟨runtime, covers, locals, boundTyped⟩
  have stored : StoredValue shape.flag (flagEnvironment shape.flag before) (flagHeap before flag) (.bool flag) :=
    ⟨_, _, .head, allocation.reads_new, rfl, rfl⟩
  obtain ⟨next, after, body, _append⟩ := shape.body_from_source state wellFormed typed flag stored
  exact ⟨bound, next, after, selected.statements shape ▸ body⟩

end Tests.SourceCoreMixedWhile
end

section
-- leanmerge: from Solcore.Test.SourceCoreMixedWhileTyping
/-! The loop regression shares the original declarative typing observer. -/
set_option autoImplicit false
set_option Elab.async false
namespace Tests.SourceCoreMixedWhile
abbrev BodyTyping := Tests.SourceCoreMixedImperative.BodyTyping
abbrev observeBodyTyping := Tests.SourceCoreMixedImperative.observeBodyTyping
end Tests.SourceCoreMixedWhile
end

section
-- leanmerge: from Solcore.Test.SourceCoreMixedWhileWellFormed
/-! Whole-program validity of the unchanged one-function regression follows
from its actual checker result and the constructed declarative body proof. -/
set_option autoImplicit false
set_option Elab.async false
namespace Tests.SourceCoreMixedWhile
open Solcore Core Frontend SourceInference SourceSemantics
open Tests.SourceCoreSelectedGeneralizedLocal.TypingValidation

structure OriginalTyping (fixture : CompiledFixture) where
  function : CheckedFunction
  signature : ProgramFunctionSignature
  functions : fixture.recipe.compiled.sourceProgram.functions = [function]
  methods : fixture.recipe.compiled.sourceProgram.methods = []
  member : signature ∈ fixture.recipe.compiled.sourceProgram.signatures.functions
  owner : function.declaration = signature.id
  body : BodyTyping fixture.recipe.compiled.sourceProgram.signatures function signature

theorem OriginalTyping.wellFormed {fixture : CompiledFixture} (original : OriginalTyping fixture) :
    ProgramWellFormed (Program.ofChecked fixture.recipe.compiled.sourceProgram) := by
  apply programWellFormed_ofCheckProgram_statements fixture.checked
  constructor
  · intro function member signature signatureMember accepted
    rw [original.functions] at member
    have same := List.mem_singleton.mp member
    subst function
    have signatureEq : signature = original.signature := by
      apply eq_of_mem_of_nodup_map (SignatureCatalogWellFormed.ofCheckProgram fixture.checked).function_ids
        signatureMember original.member
      exact (checkFunctionBody_success_declaration accepted).symm.trans original.owner
    subst signature
    exact original.body.statements_typed
  · intro method member
    rw [original.methods] at member
    cases member
  · exact builtinMethodStatementTyping_vacuous (.inl original.methods)

def observeOriginalTyping (fixture : CompiledFixture) : IO (OriginalTyping fixture) := do
  match functions : fixture.recipe.compiled.sourceProgram.functions with
  | [function] =>
    let ⟨methodCount⟩ ← observe (fixture.recipe.compiled.sourceProgram.methods.length = 0)
      "mixed while full original method list"
    match found : fixture.recipe.compiled.sourceProgram.signatures.functions.find?
        (fun signature => decide (signature.id = function.declaration)) with
    | none => throw (IO.userError "mixed while original signature membership")
    | some signature =>
      let body ← observeBodyTyping fixture.recipe.compiled.sourceProgram.signatures function signature
      return {
        function := function
        signature := signature
        functions := functions
        methods := List.length_eq_zero_iff.mp methodCount
        member := List.mem_of_find?_eq_some found
        owner := (of_decide_eq_true (List.find?_some
          (p := fun signature : ProgramFunctionSignature => decide (signature.id = function.declaration)) found)).symm
        body := body }
  | _ => throw (IO.userError "mixed while original single function")

def typingProbe : IO Unit := do
  let fixture ← compileFixture
  let original ← observeOriginalTyping fixture
  let _wellFormed : ProgramWellFormed (Program.ofChecked fixture.recipe.compiled.sourceProgram) := original.wellFormed
  unless fixture.recipe.compiled.indexed.base.functions.length == 1 do
    throw (IO.userError "mixed while original complete cache size")
  IO.println "MIXED_WHILE_ORIGINAL_TYPING: originals1/cache1"
  IO.println "MIXED_WHILE_DECLARATIVE_TYPING_PASS"

end Tests.SourceCoreMixedWhile
end

section
-- leanmerge: from Solcore.Test.SourceCoreMixedWhilePublicStart
/-! Actual opening, export-aware bootstrap and public input receipt, recorded
before resuming the selected function. -/
set_option autoImplicit false
set_option Elab.async false
namespace Tests.SourceCoreMixedWhile
open Solcore Core Frontend SourceInference SourceSemantics CoreLowering
open SelectedCompilationPublicSessionState (StartedCall)

structure Started (fixture : CompiledFixture) (key : SourceCoreIndexedSession.Key)
    (arguments : List SourceCorePublicValues.Value) where
  artifact : SourceCoreExecution.Artifact
  opened : artifact.CompiledAt fixture.facade
  bootstrap : SourceCoreExecution.Bootstrap artifact
  fresh : bootstrap.FreshAt
  authority : bootstrap.ExportAuthorityAt
  session : SourceCoreExecution.Session artifact
  ready : bootstrap.resume 100000 = .ready session
  call : StartedCall session key arguments runOptions

def observeStarted (fixture : CompiledFixture) (key : SourceCoreIndexedSession.Key)
    (arguments : List SourceCorePublicValues.Value) : IO (Started fixture key arguments) := do
  let opened ← fixture.facade.openWithReceipt
  let bootstrap ← opened.val.bootstrapWithExportReceipt
  match ready : bootstrap.val.resume 100000 with
  | .error error => throw (IO.userError (reprStr error))
  | .outOfFuel _ => throw (IO.userError "generalized local bootstrap exhausted")
  | .ready session =>
    match started : session.start key arguments runOptions.inputValidationFuel with
    | .error error => throw (IO.userError (reprStr error))
    | .ok checkpoint => return ⟨opened.val, opened.property, bootstrap.val, bootstrap.property.1,
        bootstrap.property.2, session, ready, checkpoint, started⟩


end Tests.SourceCoreMixedWhile
end

section
-- leanmerge: from Solcore.Test.SourceCoreMixedWhilePublic
/-! The complete original cache supplies the real initial public receiver.
Independent Source parameter/body traces are constructed before target resume. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
namespace Tests.SourceCoreMixedWhile
open Solcore Core Frontend SourceInference SourceSemantics CoreLowering
open CallableIndexedOwnedPreparedFiniteNamedInventories (headers)
open CallableIndexedOwnedPreparedBootstrapRootState (keys owner)

variable {fixture : ProfiledFixture} {row : Row fixture.original}

theorem SelectedInventory.invocation (selected : SelectedInventory fixture row) :
    ∃ sidecar : SourceCoreStageContracts.Sidecar,
      SourceCoreStageContracts.prepareSidecar fixture.original.recipe.compiled.indexed.base.plan
        selected.packet.header.named.signature.key = .ok sidecar ∧
      (SelectedCompilationPhysicalProgramSupport.stages fixture.original.recipe.compiled).Closure
        selected.packet.header.function (RecursiveStageRegistry.scope sidecar [] selected.packet.header.function) := by
  obtain ⟨rawD, function, sourceAt⟩ :=
    (CallableIndexedOwnedPreparedFiniteNamedInventories.source_receipts selected.rows).receipts
      selected.packet.header (by exact List.mem_cons_self)
  obtain ⟨descriptor⟩ := SelectedCompilationCertifiedPublicSession.header_descriptor selected.packet.header
  obtain ⟨sidecar, issued, _same, globalSelected, _declaration, _local, _evidence, _return, _analysis⟩ :=
    CallableIndexedOwnedPreparedStagedNamedSourceScopeReceipts.selected sourceAt (CallableIndexedOwnedSelectedNamedHeaderReceipts.reissued selected.input.prepared selected.packet.selected)
      selected.packet.aligned (SelectedCompilationPhysicalProgramSupport.stagePrepared fixture.original.recipe.compiled)
      descriptor
  refine ⟨sidecar, ?_, ?_⟩
  · simpa only [selected.packet.aligned.named, CallableIndexedOwnedSelectedNamedHeaderReceipts.reissued,
      RecursiveNamedPreparedCallEvidence.Prepared.signature_key selected.input.prepared] using issued
  · rw [CallableIndexedOwnedPreparedStagedNamedSourceScopeReceipts.global_view sourceAt] at globalSelected
    exact globalSelected

structure SourceTrace (selected : SelectedInventory fixture row)
    (shape : Shape row.original.function.typedBody) (before : Dynamic.Heap) (flag : Bool) where
  finalContext : SourceSemantics.Context
  after : Dynamic.Heap
  allocated : Dynamic.BindersAllocate [] before selected.packet.header.function.parameters [.bool flag]
    (flagEnvironment (selected.shape shape).flag before) (flagHeap before flag)
  trace : Dynamic.FunctionStatementsExecute (Program.ofChecked fixture.original.recipe.compiled.sourceProgram)
    selected.packet.header.context selected.packet.header.function.evidence selected.packet.header.function.source
    (flagEnvironment (selected.shape shape).flag before) (flagHeap before flag)
    selected.packet.header.function.body finalContext
    (.returned (.product (.word (loopCounter flag)) (.bool flag))) after

structure InitialForward (selected : SelectedInventory fixture row)
    (shape : Shape row.original.function.typedBody) (flag : Bool)
    (started : Started fixture.original row.original.key [.bool flag])
    (callableProfile : fixture.original.recipe.compiled.compatible.checked.catalog.callableContracts = true) where
  start : SelectedCompilationPublicSessionInitial.Started selected.rows fixture.ready selected.packet.header started.call
  origin : CallableIndexedOwnedPublicFaultReceivers.Receiver fixture.original.recipe.compiled.indexed
  initial : CellAwarePublicInitialStart.Ready callableProfile origin.result.context.registry
    (CallableIndexedOwnedPublicDecodedCallFaults.faults origin.result.diagnostics) start [.bool flag]
  source : SourceTrace selected shape ⟨[], default⟩ flag
  forward : CellAwarePublicNamedForward.ValueForward callableProfile
    (completion := initial.receiving) (header := selected.packet.header)
    (bodyRegistry := origin.result.context.registry)
    (semanticFaults := CallableIndexedOwnedPublicDecodedCallFaults.faults origin.result.diagnostics)
    (owner fixture.original.recipe.compiled) initial.caller.base.val
    (payloads := start.native) (nativeCheckpoint := start.checkpoint)
    (publicCheckpoint := started.call.checkpoint)
    (.product (.word (loopCounter flag)) (.bool flag))
    source.after

/-- Every premise is an original checked/static observation or an actual public
start. Source execution is constructed inside, before the target is resumed. -/
theorem initial_from_source (selected : SelectedInventory fixture row)
    (shape : Shape row.original.function.typedBody) (flag : Bool)
    (typing : OriginalTyping fixture.original)
    (started : Started fixture.original row.original.key [.bool flag])
    (callableProfile : fixture.original.recipe.compiled.compatible.checked.catalog.callableContracts = true) :
    Nonempty (InitialForward selected shape flag started callableProfile) := by
  obtain ⟨start⟩ := CellAwarePublicInitialStart.from_call
    (rows := selected.rows) (prepared := fixture.ready) (header := selected.packet.header) (call := started.call)
    fixture.original.accepted fixture.original.selected started.opened started.bootstrap started.fresh
    started.authority (.single started.ready) (fun _ member => selected.root_selection member)
  let actualShape := selected.shape shape
  have inputTypes : RecursiveNamedPublicDataArgumentReceipts.PublicDataTypes
      selected.packet.header.function.context [.bool flag] selected.packet.header.types := by
    rw [selected.input_types actualShape]
    exact .cons ⟨.bool flag, by simp [SourceCoreIndexedSession.DataInput.publicValue], .bool flag⟩ .nil
  have inputMeanings : RecursiveNamedPublicDataInputs.Meanings [.bool flag] [.bool flag] :=
    .cons ⟨.bool flag, by simp [SourceCoreIndexedSession.DataInput.publicValue], .bool flag⟩ .nil
  obtain ⟨origin, _contextAt, _issued, _extension⟩ := CellAwarePublicInitialStart.receiver start
  obtain ⟨initial⟩ := CellAwarePublicInitialStart.of_started selected.distinct callableProfile
    origin.result.context.registry (CallableIndexedOwnedPublicDecodedCallFaults.faults origin.result.diagnostics)
    (SelectedCompilationBodyTyping.Bodies.of_program typing.wellFormed) start inputTypes inputMeanings
  let prepared := CallableIndexedOwnedSelectedNamedHeaderReceipts.reissued selected.input.prepared selected.packet.selected
  have diagnostic : CallableIndexedOwnedPublicDiagnosticReceipts.Receipt prepared :=
    ⟨selected.packet.selected.diagnostics, selected.packet.selected.found, rfl⟩
  obtain ⟨profile⟩ := fixture.profiles.at_slot prepared.selected
  obtain ⟨sidecar, issued, bodySelected⟩ := selected.invocation
  obtain ⟨allocated, final, after, sourceTrace⟩ := selected.source_body actualShape typing.wellFormed ⟨[], default⟩ flag initial.heapTyped
  obtain ⟨sourceSize, measured⟩ := RecursiveNamedCallBounds.FunctionOutcome.has_size (.control sourceTrace)
  have forward := CellAwarePublicImperativeNamedForward.first_value callableProfile initial.issued initial.extension
    prepared selected.packet.aligned fixture.ready diagnostic typing.wellFormed
    (profile.for_compilation prepared.compilation) start.selected
    (owner fixture.original.recipe.compiled) initial.caller.base.val initial.globalReference initial.keyPhysical
    initial.caller.physical initial.stable initial.heapTyped initial.argumentsTyped issued bodySelected
    initial.represented initial.heaps rfl start.started start.atCheckpoint
    (congrArg SourceCoreCompatibleValues.Context.registry initial.contextAt) initial.exportsReady allocated measured
  exact ⟨⟨start, origin, initial, ⟨final,after,allocated,sourceTrace⟩, forward⟩⟩

end Tests.SourceCoreMixedWhile
end

section
-- leanmerge: from Solcore.Test.SourceCoreMixedWhileRetained
/-! A later invocation uses the exact physical Source/native state returned
by the first public call. Its independent Source execution is reconstructed
at that retained heap, before evaluating the new target call. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
namespace Tests.SourceCoreMixedWhile
open Solcore Core Frontend SourceInference SourceSemantics CoreLowering
open CallableIndexedOwnedPreparedBootstrapRootState (keys owner)
open SelectedCompilationPublicSessionState (StartedCall)

variable {fixture : ProfiledFixture} {row : Row fixture.original}
  {selected : SelectedInventory fixture row} {shape : Shape row.original.function.typedBody}
  {firstFlag : Bool} {firstStart : Started fixture.original row.original.key [.bool firstFlag]}
  {callableProfile : fixture.original.recipe.compiled.compatible.checked.catalog.callableContracts = true}

def InitialForward.functions (first : InitialForward selected shape firstFlag firstStart callableProfile) :=
  CellAwareSelectedPublicSessionState.functions selected.rows first.origin callableProfile

def InitialForward.cells (first : InitialForward selected shape firstFlag firstStart callableProfile) :=
  CellAwareSelectedPublicSessionState.cells selected.rows first.origin callableProfile

structure InitialForward.Retained (first : InitialForward selected shape firstFlag firstStart callableProfile)
    {artifact : SourceCoreExecution.Artifact} (session : SourceCoreExecution.Session artifact)
    (entries : List RecursiveNamedPublicFunctionHistory.Entry) where
  state : CellAwarePublicSessionState.State selected.rows first.functions first.cells selected.packet.header
    first.initial.receiving fixture.original.recipe session entries
  exportsReady : state.session.ExportsReady

structure NextForward (first : InitialForward selected shape firstFlag firstStart callableProfile)
    {artifact : SourceCoreExecution.Artifact} {session : SourceCoreExecution.Session artifact}
    {entries : List RecursiveNamedPublicFunctionHistory.Entry}
    (retained : first.Retained session entries) (flag : Bool)
    (call : StartedCall session row.original.key [.bool flag] runOptions) where
  start : CellAwarePublicNextStart.Started (header := selected.packet.header) retained.state call
  ready : CellAwarePublicNextStart.Ready retained.state call start [.bool flag]
  source : SourceTrace selected shape retained.state.heap flag
  forward : CellAwarePublicNamedContinuation.ValueForward callableProfile
    (completion := ready.receiving) (header := selected.packet.header)
    (bodyRegistry := first.origin.result.context.registry)
    (semanticFaults := CallableIndexedOwnedPublicDecodedCallFaults.faults first.origin.result.diagnostics)
    (owner fixture.original.recipe.compiled) retained.state.caller
    (payloads := start.payloads) (nativeCheckpoint := start.checkpoint)
    (publicCheckpoint := call.checkpoint) entries
    (.product (.word (loopCounter flag)) (.bool flag))
    source.after

/-- A retained state is produced by prior public output. No trace or result of
the new call is assumed; its complete original Source body is constructed here. -/
theorem next_from_source (first : InitialForward selected shape firstFlag firstStart callableProfile)
    {artifact : SourceCoreExecution.Artifact} {session : SourceCoreExecution.Session artifact}
    {entries : List RecursiveNamedPublicFunctionHistory.Entry}
    (retained : first.Retained session entries) (flag : Bool)
    (typing : OriginalTyping fixture.original)
    (call : StartedCall session row.original.key [.bool flag] runOptions) :
    Nonempty (NextForward first retained flag call) := by
  obtain ⟨start⟩ := CellAwarePublicNextStart.from_call (prepared := fixture.ready)
    (header := selected.packet.header) retained.state call
    (fun _ found => selected.root_selection (List.mem_of_find?_eq_some found))
  let actualShape := selected.shape shape
  have inputTypes : RecursiveNamedPublicDataArgumentReceipts.PublicDataTypes
      selected.packet.header.function.context [.bool flag] selected.packet.header.types := by
    rw [selected.input_types actualShape]
    exact .cons ⟨.bool flag, by simp [SourceCoreIndexedSession.DataInput.publicValue], .bool flag⟩ .nil
  have inputMeanings : RecursiveNamedPublicDataInputs.Meanings [.bool flag] [.bool flag] :=
    .cons ⟨.bool flag, by simp [SourceCoreIndexedSession.DataInput.publicValue], .bool flag⟩ .nil
  obtain ⟨ready⟩ := CellAwarePublicNextStart.of_started retained.state call
    (CellAwarePublicCells.generalized_extends_registry _ _)
    (SelectedCompilationBodyTyping.Bodies.of_program typing.wellFormed) start inputTypes inputMeanings
  let prepared := CallableIndexedOwnedSelectedNamedHeaderReceipts.reissued selected.input.prepared selected.packet.selected
  have diagnostic : CallableIndexedOwnedPublicDiagnosticReceipts.Receipt prepared :=
    ⟨selected.packet.selected.diagnostics, selected.packet.selected.found, rfl⟩
  obtain ⟨profile⟩ := fixture.profiles.at_slot prepared.selected
  obtain ⟨sidecar, issued, bodySelected⟩ := selected.invocation
  obtain ⟨allocated, final, after, sourceTrace⟩ := selected.source_body actualShape typing.wellFormed retained.state.heap flag ready.heapTyped
  obtain ⟨sourceSize, measured⟩ := RecursiveNamedCallBounds.FunctionOutcome.has_size (.control sourceTrace)
  have forward := CellAwarePublicImperativeNamedContinuation.after_value callableProfile ready.issued ready.receiving.result.extension
    prepared selected.packet.aligned fixture.ready diagnostic typing.wellFormed
    (profile.for_compilation prepared.compilation) start.selected
    (owner fixture.original.recipe.compiled) retained.state.caller ready.globalReference
    (CallableIndexedOwnedPreparedPhysicalBootstrap.key_physical _ _) ready.history.physical ready.stable
    ready.heapTyped ready.argumentsTyped issued bodySelected ready.represented ready.history.semantic.current.2.1
    rfl start.started start.atCheckpoint (congrArg SourceCoreCompatibleValues.Context.registry ready.contextAt)
    retained.exportsReady ready.history allocated measured
  exact ⟨⟨start, ready, ⟨final,after,allocated,sourceTrace⟩, forward⟩⟩

end Tests.SourceCoreMixedWhile
end

section
-- leanmerge: from Solcore.Test.SourceCoreMixedWhileObserved
/-! Actual completed public calls retain the Source-derived continuation without
requiring the observer to guess a sufficient execution or export budget. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
namespace Tests.SourceCoreMixedWhile
open Solcore Core Frontend SourceInference SourceSemantics CoreLowering
open CallableIndexedOwnedPreparedBootstrapRootState (keys owner)
open SelectedCompilationPublicSessionState (StartedCall)

variable {fixture : ProfiledFixture} {row : Row fixture.original}
  {selected : SelectedInventory fixture row} {shape : Shape row.original.function.typedBody}
  {firstFlag : Bool} {firstStart : Started fixture.original row.original.key [.bool firstFlag]}
  {callableProfile : fixture.original.recipe.compiled.compatible.checked.catalog.callableContracts = true}

/-- The initial independent body and actual observed export retain the same
heap, decoder and original complete compiler inventory. -/
theorem InitialForward.observed_retained
    (first : InitialForward selected shape firstFlag firstStart callableProfile)
    (typing : OriginalTyping fixture.original)
    {executionFuel outputFuel : Nat} {returned : SourceCoreExecution.Completion firstStart.artifact}
    (resumed : firstStart.call.checkpoint.ResumeAt executionFuel outputFuel (.succeeded returned)) :
    Nonempty (first.Retained returned.session []) := by
  let prepared := CallableIndexedOwnedSelectedNamedHeaderReceipts.reissued selected.input.prepared selected.packet.selected
  have diagnostic : CallableIndexedOwnedPublicDiagnosticReceipts.Receipt prepared :=
    ⟨selected.packet.selected.diagnostics, selected.packet.selected.found, rfl⟩
  obtain ⟨profile⟩ := fixture.profiles.at_slot prepared.selected
  obtain ⟨sidecar, issued, bodySelected⟩ := selected.invocation
  obtain ⟨sourceSize, measured⟩ := RecursiveNamedCallBounds.FunctionOutcome.has_size (.control first.source.trace)
  obtain ⟨capture, stagedContext, stagedOutcome, heap, native, store, mapping, world, required, adapted, run, result⟩ :=
    CellAwarePublicImperativeSourceRoot.checkpoint_has_sufficient_fuel callableProfile first.initial.issued first.initial.extension
      prepared selected.packet.aligned fixture.ready diagnostic typing.wellFormed
      (profile.for_compilation prepared.compilation) first.start.selected
      (owner fixture.original.recipe.compiled) first.initial.caller.base.val first.initial.globalReference first.initial.keyPhysical
      first.initial.caller.physical first.initial.stable first.initial.heapTyped first.initial.argumentsTyped issued bodySelected
      first.initial.represented first.initial.heaps rfl first.start.started first.source.allocated measured
  cases adapted with
  | completed matched =>
    cases matched
    have publicResult := result.context
      (SelectedCompilationPublicReturnedValues.header_context_supports selected.packet.header selected.packet.header
        (SelectedCompilationBodyTyping.Bodies.of_program typing.wellFormed)).2
    obtain ⟨actual, generation, caller, _exported, atReturned, _related, history, registry, exportsReady⟩ :=
      CellAwarePublicNamedObservedOutput.first_success _ _ first.start.selected first.start.started
        (congrArg SourceCoreCompatibleValues.Context.registry first.initial.contextAt)
        first.initial.exportsReady first.start.atCheckpoint publicResult (run required (Nat.le_refl _)) resumed
        first.initial.caller.physical
    exact ⟨⟨{
      artifact := first.start.artifact, session := actual.session,
      mapping := mapping, world := world,
      heap := first.source.after,
      store := store, caller := caller, atSession := atReturned.2.2.2,
      atRecipe := first.start.started.recipe_eq, receiving := first.initial.receiving,
      issued := first.initial.issued, extension := .refl _, registry := registry, history := history
      }, exportsReady⟩⟩
  | rejected origin call reason stagedContext reached =>
    obtain ⟨actual, generation, exported, _atReturned⟩ :=
      CellAwarePublicNamedObservedOutput.actual_result first.start.atCheckpoint (run required (Nat.le_refl _)) resumed
    obtain ⟨payload, _extension, _slots, _encoded, decoded, _rest⟩ := exported.2
    have represented := result.2.1
    cases represented with
    | fault _ => cases decoded

variable {first : InitialForward selected shape firstFlag firstStart callableProfile}
  {artifact : SourceCoreExecution.Artifact} {session : SourceCoreExecution.Session artifact}
  {entries : List RecursiveNamedPublicFunctionHistory.Entry}
  {retained : first.Retained session entries} {flag : Bool}
  {call : StartedCall session row.original.key [.bool flag] runOptions}

/-- Each actual later success keeps the previous handles and captured cells,
using the independently reconstructed Source execution at the prior heap. -/
theorem NextForward.observed_retained (next : NextForward first retained flag call)
    (typing : OriginalTyping fixture.original)
    {executionFuel outputFuel : Nat} {returned : SourceCoreExecution.Completion artifact}
    (resumed : call.checkpoint.ResumeAt executionFuel outputFuel (.succeeded returned)) :
    Nonempty (first.Retained returned.session entries) := by
  let prepared := CallableIndexedOwnedSelectedNamedHeaderReceipts.reissued selected.input.prepared selected.packet.selected
  have diagnostic : CallableIndexedOwnedPublicDiagnosticReceipts.Receipt prepared :=
    ⟨selected.packet.selected.diagnostics, selected.packet.selected.found, rfl⟩
  obtain ⟨profile⟩ := fixture.profiles.at_slot prepared.selected
  obtain ⟨sidecar, issued, bodySelected⟩ := selected.invocation
  obtain ⟨sourceSize, measured⟩ := RecursiveNamedCallBounds.FunctionOutcome.has_size (.control next.source.trace)
  obtain ⟨capture, stagedContext, stagedOutcome, heap, native, store, mapping, world, required, adapted, run, result⟩ :=
    CellAwarePublicImperativeSourceRoot.checkpoint_has_sufficient_fuel callableProfile next.ready.issued next.ready.receiving.result.extension
      prepared selected.packet.aligned fixture.ready diagnostic typing.wellFormed
      (profile.for_compilation prepared.compilation) next.start.selected
      (owner fixture.original.recipe.compiled) retained.state.caller next.ready.globalReference
      (CallableIndexedOwnedPreparedPhysicalBootstrap.key_physical _ _)
      next.ready.history.physical next.ready.stable next.ready.heapTyped next.ready.argumentsTyped issued bodySelected
      next.ready.represented next.ready.history.semantic.current.2.1 rfl next.start.started next.source.allocated measured
  cases adapted with
  | completed matched =>
    cases matched
    have publicResult := result.context
      (SelectedCompilationPublicReturnedValues.header_context_supports selected.packet.header selected.packet.header
        (SelectedCompilationBodyTyping.Bodies.of_program typing.wellFormed)).2
    obtain ⟨actual, generation, caller, _exported, atReturned, _related, history, registry, exportsReady⟩ :=
      CellAwarePublicNamedObservedOutput.after_success _ _ next.start.selected next.start.started
        (congrArg SourceCoreCompatibleValues.Context.registry next.ready.contextAt)
        retained.exportsReady next.start.atCheckpoint publicResult (run required (Nat.le_refl _)) resumed
        next.ready.history
    exact ⟨⟨{
      artifact := retained.state.artifact, session := actual.session,
      mapping := mapping, world := world,
      heap := next.source.after,
      store := store, caller := caller, atSession := atReturned.2.2.2,
      atRecipe := retained.state.atRecipe, receiving := next.ready.receiving,
      issued := next.ready.issued, extension := next.ready.extension, registry := registry, history := history
      }, exportsReady⟩⟩
  | rejected origin stageCall reason stagedContext reached =>
    obtain ⟨actual, generation, exported, _atReturned⟩ :=
      CellAwarePublicNamedObservedOutput.actual_result next.start.atCheckpoint (run required (Nat.le_refl _)) resumed
    obtain ⟨payload, _extension, _slots, _encoded, decoded, _rest⟩ := exported.2
    have represented := result.2.1
    cases represented with
    | fault _ => cases decoded

end Tests.SourceCoreMixedWhile
end

section
-- leanmerge: from Solcore.Test.SourceCoreMixedWhileRuntime
/-! Each runtime request constructs its independent Source continuation before
resuming, then retains the exact receipt returned by that one public action. -/
set_option autoImplicit false
set_option Elab.async false
namespace Tests.SourceCoreMixedWhile.ObservedRuntime
open Solcore Core Frontend SourceInference SourceSemantics CoreLowering
open SelectedCompilationPublicSessionState (StartedCall)

variable {fixture : ProfiledFixture} {row : Row fixture.original}
  {shape : Shape row.original.function.typedBody}
  {callableProfile : fixture.original.recipe.compiled.compatible.checked.catalog.callableContracts = true}
  {artifact : SourceCoreExecution.Artifact} {session : SourceCoreExecution.Session artifact}

def CertifiedSession (fixture : ProfiledFixture) (row : Row fixture.original)
    (shape : Shape row.original.function.typedBody)
    (callableProfile : fixture.original.recipe.compiled.compatible.checked.catalog.callableContracts = true)
    {artifact : SourceCoreExecution.Artifact} (session : SourceCoreExecution.Session artifact) : Prop :=
  ∃ (selected : SelectedInventory fixture row)
    (firstStart : Started fixture.original row.original.key [.bool true])
    (first : InitialForward selected shape true firstStart callableProfile),
    Nonempty (first.Retained session [])

def Planned (fixture : ProfiledFixture) (row : Row fixture.original)
    (shape : Shape row.original.function.typedBody)
    (callableProfile : fixture.original.recipe.compiled.compatible.checked.catalog.callableContracts = true)
    {artifact : SourceCoreExecution.Artifact} {session : SourceCoreExecution.Session artifact}
    (flag : Bool) (call : StartedCall session row.original.key [.bool flag] runOptions) : Prop :=
  ∃ (selected : SelectedInventory fixture row)
    (firstStart : Started fixture.original row.original.key [.bool true])
    (first : InitialForward selected shape true firstStart callableProfile)
    (retained : first.Retained session []), Nonempty (NextForward first retained flag call)

/-- Only the previous public history and the actual new input are used. -/
theorem plan (certified : CertifiedSession fixture row shape callableProfile session)
    (typing : OriginalTyping fixture.original) (flag : Bool)
    (call : StartedCall session row.original.key [.bool flag] runOptions) :
    Planned fixture row shape callableProfile flag call := by
  obtain ⟨selected, firstStart, first, ⟨retained⟩⟩ := certified
  exact ⟨selected, firstStart, first, retained, next_from_source first retained flag typing call⟩

/-- The observation belongs to the exact call whose Source proof was planned. -/
theorem retained {flag : Bool} {call : StartedCall session row.original.key [.bool flag] runOptions}
    (planned : Planned fixture row shape callableProfile flag call)
    (typing : OriginalTyping fixture.original)
    {executionFuel outputFuel : Nat} {returned : SourceCoreExecution.Completion artifact}
    (resumed : call.checkpoint.ResumeAt executionFuel outputFuel (.succeeded returned)) :
    CertifiedSession fixture row shape callableProfile returned.session := by
  obtain ⟨selected, firstStart, first, previous, ⟨next⟩⟩ := planned
  exact ⟨selected, firstStart, first, next.observed_retained typing resumed⟩

private def require (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

def observeCall {artifact : SourceCoreExecution.Artifact} (session : SourceCoreExecution.Session artifact)
    (key : SourceCoreIndexedSession.Key) (flag : Bool) : IO (StartedCall session key [.bool flag] runOptions) := do
  match started : session.start key [.bool flag] runOptions.inputValidationFuel with
  | .error error => throw (IO.userError (reprStr error))
  | .ok checkpoint => pure ⟨checkpoint, started⟩

/-- Three calls use the actual current session and an independently constructed
Source proof before every resume. All three observed heaps retain those proofs. -/
def run : IO Unit := do
  let fixture ← compileProfiledFixture
  let row ← observeRow fixture.original "mixedWhile"
  let shape ← observeShape row.original.function.typedBody
  let typing ← observeOriginalTyping fixture.original
  if callableProfile : fixture.original.recipe.compiled.compatible.checked.catalog.callableContracts = true then
    let firstStart ← observeStarted fixture.original row.original.key [.bool true]
    have firstPlan : ∃ selected : SelectedInventory fixture row,
        Nonempty (InitialForward selected shape true firstStart callableProfile) := by
      obtain ⟨selected⟩ := fixture.inventory row typing.wellFormed
      exact ⟨selected, initial_from_source selected shape true typing firstStart callableProfile⟩
    let firstObserved ← firstStart.call.checkpoint.resumeWithReceipt 100000 10000
    match firstResult : firstObserved.val with
    | .succeeded firstReturned =>
      have firstReceipt := firstResult ▸ firstObserved.property
      have firstCertified : CertifiedSession fixture row shape callableProfile firstReturned.session := by
        obtain ⟨selected, ⟨first⟩⟩ := firstPlan
        exact ⟨selected, firstStart, first, first.observed_retained typing firstReceipt⟩
      require (firstReturned.value == .product (.word (Word.ofNatModulo 2)) (.bool true))
        "first mixed while retained Source value changed"
      let secondCall ← observeCall firstReturned.session row.original.key false
      have secondPlan := plan firstCertified typing false secondCall
      let secondObserved ← secondCall.checkpoint.resumeWithReceipt 100000 10000
      match secondResult : secondObserved.val with
      | .succeeded secondReturned =>
        have secondReceipt := secondResult ▸ secondObserved.property
        have secondCertified := retained secondPlan typing secondReceipt
        require (secondReturned.value == .product (.word (Word.ofNatModulo 0)) (.bool false))
          "second mixed while retained Source value changed"
        let thirdCall ← observeCall secondReturned.session row.original.key true
        have thirdPlan := plan secondCertified typing true thirdCall
        let thirdObserved ← thirdCall.checkpoint.resumeWithReceipt 100000 10000
        match thirdResult : thirdObserved.val with
        | .succeeded thirdReturned =>
          have thirdReceipt := thirdResult ▸ thirdObserved.property
          have _thirdCertified := retained thirdPlan typing thirdReceipt
          require (thirdReturned.value == .product (.word (Word.ofNatModulo 2)) (.bool true))
            "third mixed while retained Source value changed"
          let heaps := [firstStart.session.heapSize, firstReturned.session.heapSize,
            secondReturned.session.heapSize, thirdReturned.session.heapSize]
          require (heaps == [2,33,64,95]) "mixed while Source-certified repeated native heaps changed"
          IO.println "MIXED_WHILE_SOURCE_PUBLIC: originals1/cache1/typing1/profile1; proof before every resume"
          IO.println s!"MIXED_WHILE_SOURCE_HEAPS: {heaps}"
          IO.println "MIXED_WHILE_SOURCE_PUBLIC_PASS"
        | _ => throw (IO.userError "third mixed while certified call did not succeed")
      | _ => throw (IO.userError "second mixed while certified call did not succeed")
    | _ => throw (IO.userError "first mixed while certified call did not succeed")
  else throw (IO.userError "mixed while callable catalog disabled")

end Tests.SourceCoreMixedWhile.ObservedRuntime
end
