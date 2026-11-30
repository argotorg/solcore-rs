import Solcore.Frontend.SourceCoreUnified
import Solcore.Frontend.SourceCore.Internal.DirectLinking
import Solcore.Frontend.SourceCore.RootTypes

/-!
# Core compiler

One compiler entry for an ordered root set. Main declarations: `SourceCoreCompiler.Compiled`,
`SourceCoreCompiler.Error`, `SourceCoreCompiler.Options`.
-/

/-! One compiler entry for an ordered source root set. Every root shares the
actual cached compatible/indexed Core program. The options select finite
checking and compilation bounds; they contain no runtime backend choice.
Owned session opening is a separate boundary. An empty root set retains its
validated empty plan and has no callable code to install.
`compileChecked` authenticates the plan but does not invent a raw checker
witness for a caller-supplied `CheckedProgram` record. -/
set_option autoImplicit false
namespace Solcore.Frontend.SourceCoreCompiler

abbrev Seed := SourceProgramExecution.Seed
abbrev Key := SourceSpecialization.SpecializationKey
abbrev Cached := SourceCoreUnifiedCompilation.Compiled
abbrev Plan := SourceSpecializationWorklist.Plan

namespace Seed
def declaration (id : Resolved.DeclarationId) (arguments : List TypeSystem.Ty := []) : Seed :=
  SourceProgramExecution.Seed.declaration id arguments
def named (moduleId : Workspace.ModuleId) (name : String) (arguments : List TypeSystem.Ty := []) : Seed :=
  SourceProgramExecution.Seed.named moduleId name arguments
end Seed

structure Options where
  checkingFuel : Nat := 1024
  specializationBudget : Nat := 1024
  compilationFuel : Nat := 1024
  /-- The Core steps each run while compiling may take: a comptime local's
  (`stageComptimeLocals`) or a literal's `fromInteger` (`stageFromIntegerLiterals`). -/
  stagingFuel : Nat := 1000000
  deriving Repr, DecidableEq

/-- Why a comptime local's run is not made (`stageComptimeLocals`). -/
inductive StagedRunGap where
  /-- It is a method's: a method is no function a slice could stand for. -/
  | method
  /-- Its initializer reads a compile-time binder that no `let` introduces, a pattern's, a loop
  header's or a lambda's parameter, which a slice does not hold. -/
  | unheldBinder (binder : Resolved.LocalId)
  /-- Its slice is not compiled or not run, at the stage the text names first. -/
  | slice (detail : String)
  deriving Repr

/-- Why a run while compiling refuses its program: a comptime local's (`stageComptimeLocals`), or a
literal's `fromInteger`, which reads no local (`stageFromIntegerLiterals`). -/
inductive StagedRunFailure where
  /-- Its initializer, or a `let` it reads, reads a value not known while compiling: a runtime
  parameter, a local whose initializer is runtime, an assigned local, a local with no
  initializer, or a binder that no `let` introduces and that is not compile-time. -/
  | readsRuntime (binder : Resolved.LocalId)
  /-- The run faults, as a failed conversion does. -/
  | fault (error : SourceTypedRuntime.RuntimeError)
  /-- The run reverts with a reason that no fault site of the run names: a panic
  (`SourceCorePanics.code?`), as a read outside a memory array is. -/
  | reverts (reason : Core.Word)
  /-- The run does not finish within the staging fuel. -/
  | outOfFuel (fuel : Nat)
  /-- Its initializer is deferred and its run is not made (`StagedRunGap`), so nothing shows
  its value known while compiling. A compile-time initializer in that case is left as Lean's
  staging has it. -/
  | notRun (gap : StagedRunGap)
  deriving Repr

inductive Error where
  | checking (errors : List ProgramCheckError)
  | seed (index : Nat) (seed : Seed) (error : SourceProgramExecution.SeedError)
  | worklist (error : SourceSpecializationWorklist.Error)
  | specializationBudgetExhausted (next : Key) (pendingCount : Nat)
  | invalidPlan (error : SourceCoreDirectLinking.Error)
  | planEvidence (error : SourceCompilationPlan.Error)
  | compilation (error : SourceCoreUnifiedCompilation.Error)
  | root (key : Key) (error : SourceCompilationPlan.Error)
  | rootCountMismatch (expected actual : Nat)
  | rootOrderMismatch
  /-- A root's parameter or result type has no public value: it holds a memory array, a slice or a
  memref (`SourceCoreRootTypes.holdsView`). -/
  | rootWithoutPublicValue (key : Key) (type : TypeSystem.Ty)
  /-- A comptime local's run while compiling refuses the program (`stageComptimeLocals`):
  upstream's `SC0409` for a value not known while compiling and for a fault, `SC0410` for a
  run that does not finish. -/
  | comptimeLocal (key : Key) (binder : Resolved.LocalId) (failure : StagedRunFailure)
  /-- A literal's run while compiling, its type's `fromInteger` on its value, refuses the program
  (`stageFromIntegerLiterals`): upstream's `SC0409` for a fault, `SC0410` for a run that does
  not finish. -/
  | fromIntegerLiteral (key : Key) (literal : SourceInference.ExpressionId)
      (failure : StagedRunFailure)
  deriving Repr

/-- Metadata comes from the exact original canonical specialization in this
artifact's validation plan, rather than from a native type projection. -/
structure Root (plan : Plan) where private mk ::
  seed : Seed
  key : Key
  private specialized : SourceSpecialization.SpecializedFunction
  private selected : SourceCompilationPlan.exactSpecialization plan key = .ok specialized

def Root.inputTypes {plan : Plan} (root : Root plan) : List TypeSystem.Ty :=
  root.specialized.function.typedBody.inputs.map (·.scheme.body)
def Root.resultType {plan : Plan} (root : Root plan) : TypeSystem.Ty :=
  root.specialized.function.inferredBodyType
/-- A root's parameter types, then its result type. -/
def Root.types {plan : Plan} (root : Root plan) : List TypeSystem.Ty :=
  root.inputTypes ++ [root.resultType]

/-- A root has an actual source-plan receipt, including its raw source types. -/
theorem Root.source_metadata {plan : Plan} (root : Root plan) :
    ∃ specialized,
      SourceCompilationPlan.exactSpecialization plan root.key = .ok specialized ∧
      root.inputTypes = specialized.function.typedBody.inputs.map (·.scheme.body) ∧
      root.resultType = specialized.function.inferredBodyType :=
  ⟨root.specialized, root.selected, rfl, rfl⟩

structure Compiled where private mk ::
  private sourceProgram : CheckedProgram
  private sourcePlan : Plan
  private cached : Option Cached
  private orderedRoots : List (Root sourcePlan)
  private matched : match cached with
    | none => orderedRoots = [] ∧ sourcePlan.seedKeys = []
    | some artifact => artifact.sourceProgram = sourceProgram ∧ artifact.validationPlan = sourcePlan ∧
        orderedRoots.map (·.key) = artifact.keys
  private validated : SourceCompilationPlan.validateExecutablePlanEvidence
    sourceProgram sourcePlan = .ok ()
  /-- Every root's parameter and result types have public values. -/
  private publicTypes : ∀ root ∈ orderedRoots, ∀ type ∈ root.types,
    SourceCoreRootTypes.holdsView sourceProgram.signatures type = false

/-- The cached code is the exact artifact used by all owned sessions opened
from this compilation. This accessor never compiles a root again. -/
def Compiled.artifact? (compiled : Compiled) : Option Cached := compiled.cached
def Compiled.program (compiled : Compiled) : CheckedProgram := compiled.sourceProgram
def Compiled.plan (compiled : Compiled) : Plan := compiled.sourcePlan
def Compiled.roots (compiled : Compiled) : List (Root compiled.plan) := compiled.orderedRoots
def Compiled.keys (compiled : Compiled) : List Key := compiled.roots.map (·.key)
def Compiled.rootCount (compiled : Compiled) : Nat := compiled.roots.length
def Compiled.root? (compiled : Compiled) (index : Nat) : Option (Root compiled.plan) :=
  compiled.roots[index]?

theorem Compiled.artifact_fields (compiled : Compiled) {cached : Cached}
    (selected : compiled.artifact? = some cached) :
    cached.sourceProgram = compiled.program ∧ cached.validationPlan = compiled.plan ∧ compiled.keys = cached.keys := by
  have matched := compiled.matched
  change compiled.cached = some cached at selected
  simpa only [selected, Compiled.program, Compiled.plan, Compiled.keys, Compiled.roots] using matched
theorem Compiled.no_artifact_empty (compiled : Compiled) (empty : compiled.artifact? = none) :
    compiled.roots = [] ∧ compiled.plan.seedKeys = [] := by
  have matched := compiled.matched
  change compiled.cached = none at empty
  simpa only [empty, Compiled.roots, Compiled.plan] using matched
theorem Compiled.plan_validated (compiled : Compiled) :
    SourceCompilationPlan.validateExecutablePlanEvidence compiled.program compiled.plan = .ok () := compiled.validated
/-- A root holds no memory array, slice or memref in its parameter or result types. -/
theorem Compiled.root_types_public (compiled : Compiled) {root : Root compiled.plan}
    (member : root ∈ compiled.roots) :
    ∀ type ∈ root.types, SourceCoreRootTypes.holdsView compiled.program.signatures type = false :=
  compiled.publicTypes root member

private def requests (program : CheckedProgram) (seeds : List Seed) :
    Except Error (List SourceSpecializationWorklist.Request) :=
  seeds.zipIdx.mapM fun (seed, index) =>
    (SourceProgramExecution.resolveSeed program seed).mapError (Error.seed index seed)

private def root (plan : Plan) (seed : Seed) (key : Key) : Except Error (Root plan) :=
  match selected : SourceCompilationPlan.exactSpecialization plan key with
  | .error error => .error (.root key error)
  | .ok specialized => .ok ⟨seed, key, specialized, selected⟩

/-- A root's types, with its key, that have no public value. -/
private def viewTypes (signatures : ProgramSignatures) {plan : Plan} (roots : List (Root plan)) :
    List (Key × TypeSystem.Ty) :=
  (roots.flatMap fun root => root.types.map fun type => (root.key, type)).filter
    fun entry => SourceCoreRootTypes.holdsView signatures entry.2

private theorem public_of_viewTypes {signatures : ProgramSignatures} {plan : Plan} {roots : List (Root plan)}
    (none : viewTypes signatures roots = []) :
    ∀ root ∈ roots, ∀ type ∈ root.types, SourceCoreRootTypes.holdsView signatures type = false := by
  intro root member type typeMember
  have absent := List.filter_eq_nil_iff.mp none (root.key, type)
    (List.mem_flatMap.mpr ⟨root, member, List.mem_map.mpr ⟨type, typeMember, rfl⟩⟩)
  simpa using absent

/-! ### Staged runs

A comptime local (`TypedBinder.comptimeLocal`) holds a value known while compiling, as upstream
requires its value to be known while staged. The compiler checks it by running its initializer once
while compiling: the initializer is cut from its specialization's body with the `let`s it reads, a
*slice*, which is compiled as a closed function of the program and run on Core from an empty state
within the staging fuel (`Options.stagingFuel`). The run's native outcome decides, and its final
heap and value are not exported (`SourceCoreUnifiedCompilation.Compiled.runNative`), so the run
takes what the compiled code's run of the initializer takes. The run decides admission only: the
emitted code is unchanged, and the initializer still runs where its function does. A program is
refused when the slice reads a value not known while compiling, or when its run faults or does not
finish. A comptime local that reads a comptime parameter of its function is not run in that
function, whose argument is not known there; a run that calls the function runs it with the
argument. A constant function's comptime locals are not run, as the plan does not check them, and
neither are a method's, as a method cannot be compiled on its own: one whose initializer is deferred
is refused. The slice stands for its function in the program it is compiled with, so a run that
reaches that function again reaches the slice. The run reads and leaves no state because every
builtin a function reaches is pure (`BuiltinFunctionId`: the integer functions, the conversions,
`std.opcodes`' word functions and `panic`, which only faults, so that a run that reaches it fails);
a builtin that reads or writes state must be refused by the run when one is added.

A literal at a program's type is its type's `fromInteger` run on its value
(`Dynamic.fromIntegerLiteralMethod`), which upstream runs while compiling. The compiler runs it
once for each type and value, a method's literal as a function's: the literal alone is a slice,
compiled as a function of its own at a declaration no source names (`StagedRun.literalProgram`),
so a run that reaches the literal's function, or any other, runs that function. A run that faults
or does not finish refuses the program (`stageFromIntegerLiterals`). A literal at a builtin integer
type, which a type parameter's instantiation makes, is the builtin's and has no run. -/

namespace StagedRun

open SourceInference TypeSystem

/-- The node with this identity, if the table holds one. -/
def node? (source : TypedSource) (id : NodeId) : Option Node :=
  source.nodes.find? fun node => decide (node.id = id)

/-- The nodes reachable from these roots through their child edges. The search visits each node
once, so its bound, twice the table's size and the roots, is never reached on a checked body. -/
def reachable (source : TypedSource) (roots : List NodeId) : List NodeId :=
  go (2 * (source.nodes.length + roots.length) + 1) roots []
where
  go : Nat → List NodeId → List NodeId → List NodeId
    | 0, _, seen => seen
    | _, [], seen => seen
    | fuel + 1, id :: pending, seen =>
        if seen.contains id then go fuel pending seen
        else go fuel (((node? source id).map Node.references).getD [] ++ pending) (id :: seen)

/-- The locals one node reads or writes by identity: a local reference and an assignment's root. -/
def touchedLocals : Node → List Resolved.LocalId
  | .expression { form := .reference _ (.local binder), .. } => [binder]
  | .statement { form := .assignValue assignment _ _, .. }
  | .statement { form := .assignBitNot assignment, .. } => [assignment.target.root]
  | .statement { form := .forLoop initializer _ post _, .. } =>
      (initializer ++ post).flatMap fun
        | .assignValue assignment _ _ | .assignBitNot assignment => [assignment.target.root]
        | _ => []
  | _ => []

/-- The `let` statement that introduces this binder, with its initializer. -/
def letStatement? (source : TypedSource) (binder : Resolved.LocalId) :
    Option (StatementId × Option ExpressionId) :=
  source.nodes.findSome? fun
    | .statement { id, form := .letDecl introduced initializer, .. } =>
        if introduced.id = binder then some (id, initializer) else none
    | _ => none

/-- A comptime local's slice: the `let` statements its initializer reads, directly or through
other such `let`s, in source order, and every node the initializer and those `let`s reach. -/
structure Slice where
  dependencies : List StatementId
  nodes : List NodeId
  /-- Whether the slice reads a comptime parameter of its function. -/
  readsParameter : Bool
  /-- A compile-time binder the slice reads and cannot hold, if any. -/
  unheld : Option Resolved.LocalId

/-- How the slice treats one local it reads that it does not introduce: a comptime parameter
is read, a `let` that is never assigned and whose initializer is not runtime is added, another
compile-time binder is one the slice cannot hold, and any other local is a value not known while
compiling. -/
inductive Read where
  | parameter
  | dependency (statement : StatementId)
  | unheld (binder : Resolved.LocalId)

def classify (source : TypedSource) (analysis : SourceStageAnalysis.Analysis)
    (mutable : List Resolved.LocalId) (binder : Resolved.LocalId) :
    Except Resolved.LocalId Read :=
  if source.inputs.any (fun input => decide (input.id = binder)) then
    match analysis.binderStage? binder with
    | some .comptime => pure .parameter
    | _ => throw binder
  else
    match letStatement? source binder, analysis.binderStage? binder with
    | some (statement, some _), some .comptime
    | some (statement, some _), some .deferred =>
        if mutable.contains binder then throw binder else pure (.dependency statement)
    | none, some .comptime => pure (.unheld binder)
    | _, _ => throw binder

/-- One round of a slice: the nodes the initializer and these `let` statements reach, the `let`
statements they read and do not hold, and whether they read a comptime parameter. -/
def round (source : TypedSource) (analysis : SourceStageAnalysis.Analysis)
    (initializer : ExpressionId) (dependencies : List StatementId) :
    Except Resolved.LocalId (List NodeId × List StatementId × Bool × Option Resolved.LocalId) := do
  let mutable := source.nodes.flatMap SourceStageAnalysis.Detail.mutableBindersInNode
  let nodes := reachable source
    (dependencies.map NodeId.statement ++ [NodeId.expression initializer])
  let held := nodes.filterMap (node? source)
  let introduced := held.flatMap Node.definedLocalIds
  let free := (held.flatMap touchedLocals).filter fun binder => !introduced.contains binder
  let reads ← free.mapM (classify source analysis mutable)
  let added := (reads.filterMap fun
    | .dependency statement => if dependencies.contains statement then none else some statement
    | .parameter | .unheld _ => none).eraseDups
  let unheld := reads.findSome? fun | .unheld binder => some binder | _ => none
  pure (nodes, added, reads.any (fun | .parameter => true | _ => false), unheld)

/-- A slice from its `let` statements, in source order. -/
def finish (dependencies : List StatementId) (nodes : List NodeId) (readsParameter : Bool)
    (unheld : Option Resolved.LocalId) : Slice := {
  dependencies := dependencies.mergeSort fun left right =>
    left.occurrence.index ≤ right.occurrence.index
  nodes
  readsParameter
  unheld
}

/-- Grow the slice of one initializer until it reads no `let` it does not hold. Each round adds a
`let` statement, so the table's size bounds the rounds. -/
def slice (source : TypedSource) (analysis : SourceStageAnalysis.Analysis)
    (initializer : ExpressionId) : Except Resolved.LocalId Slice :=
  go (source.nodes.length + 1) []
where
  go : Nat → List StatementId → Except Resolved.LocalId Slice
    | 0, dependencies => do
        let (nodes, _, readsParameter, unheld) ← round source analysis initializer dependencies
        pure (finish dependencies nodes readsParameter unheld)
    | fuel + 1, dependencies => do
        let (nodes, added, readsParameter, unheld) ← round source analysis initializer dependencies
        if added.isEmpty then pure (finish dependencies nodes readsParameter unheld)
        else go fuel (dependencies ++ added)

/-- The slice as a closed function of no parameters returning the initializer's value: its `let`
statements, then a return of the initializer, at a fresh occurrence. -/
def sliceFunction (function : CheckedFunction) (slice : Slice) (initializer : ExpressionNode) :
    CheckedFunction :=
  let source := function.typedBody
  let fresh : StatementId := ⟨{
    owner := source.owner
    index := (source.nodes.map fun node => node.occurrenceId.index).foldl max 0 + 1 }⟩
  let returned : Node := .statement {
    id := fresh
    span := initializer.span
    type := initializer.type
    form := .returnStmt (some initializer.id)
  }
  { function with
    type := .function (Ty.productMany []) initializer.type
    inferredBodyType := initializer.type
    returnComptime := false
    typedBody := {
      owner := source.owner
      inputs := []
      roots := slice.dependencies.map NodeId.statement ++ [NodeId.statement fresh]
      nodes := source.nodes.filter (fun node => slice.nodes.contains node.id) ++ [returned]
    } }

/-- The program in which the specialization's declaration is its slice, a function of no type
parameters whose predicates are the specialization's ground assumptions. -/
def sliceProgram (program : CheckedProgram) (specialized : SourceSpecialization.SpecializedFunction)
    (function : CheckedFunction) : Except String CheckedProgram := do
  let signature ← match program.signatures.functions.find? fun signature =>
      decide (signature.id = specialized.declaration) with
    | some signature => pure signature
    | none => throw "no signature for the comptime local's function"
  let sliced : ProgramFunctionSignature := {
    signature with
    parameters := []
    returnTypes := [function.inferredBodyType]
    returnComptime := false
    scheme := {
      parameters := []
      predicates := specialized.assumptions
      body := function.type
    }
    declaredPredicates := specialized.assumptions
  }
  pure { program with
    signatures := { program.signatures with
      functions := program.signatures.functions.map fun candidate =>
        if candidate.id = specialized.declaration then sliced else candidate }
    functions := program.functions.map fun candidate =>
      if candidate.declaration = specialized.declaration then function else candidate }

/-- Compile the program from this root, a function of no parameters, and run it, with no arguments,
from an empty state. -/
def runRoot (program : CheckedProgram) (root : Resolved.DeclarationId) (options : Options) :
    Except StagedRunFailure Unit := do
  let gap := fun detail => StagedRunFailure.notRun (.slice detail)
  let request : SourceSpecializationWorklist.Request :=
    { declaration := root, parameterSubstitution := [] }
  let outcome ← (SourceSpecializationWorklist.run program [request] options.specializationBudget).mapError
    fun error => gap s!"specialization: {reprStr error}"
  let plan ← match outcome with
    | .complete plan => pure plan
    | .budgetExhausted _ next _ => throw (gap s!"specialization budget exhausted at {reprStr next}")
  (SourceCoreDirectLinking.validatePlan program plan).mapError fun error =>
    gap s!"linking: {reprStr error}"
  (SourceCompilationPlan.validateExecutablePlanEvidence program plan).mapError fun error =>
    gap s!"plan validation: {reprStr error}"
  let cached ← (SourceCoreUnifiedCompilation.prepare program plan options.compilationFuel).mapError
    fun error => gap s!"core lowering: {reprStr error}"
  let key ← match plan.seedKeys with
    | [key] => pure key
    | _ => throw (gap "no single root")
  -- The run's native outcome decides, after the checks `run` makes before it: its value is never
  -- needed, as the emitted code is unchanged, so its final heap and value are not exported.
  match cached.runNative key [] options.checkingFuel options.stagingFuel with
  | .error error => throw (gap s!"run: {reprStr error}")
  | .ok none => throw (gap "run: the root's boundary refuses it")
  | .ok (some completion) =>
      match completion.result.native.observation with
      | .succeeded _ _ => pure ()
      | .failed reason _ =>
          match completion.result.diagnostics.diagnostic? reason with
          | some diagnostic => throw (.fault diagnostic.error)
          | none => throw (.reverts reason)
      | .outOfFuel _ => throw (.outOfFuel options.stagingFuel)
      | _ => throw (gap "run: an internal fault")

/-- Compile one slice with the program, standing for its function, and run it, with no arguments,
from an empty state. -/
def run (program : CheckedProgram) (specialized : SourceSpecialization.SpecializedFunction)
    (function : CheckedFunction) (options : Options) : Except StagedRunFailure Unit := do
  let program ← (sliceProgram program specialized function).mapError fun detail =>
    StagedRunFailure.notRun (.slice detail)
  runRoot program specialized.declaration options

/-- The comptime locals of one specialization, each with its initializer. A constant function's
are left out, as the plan's staging check leaves them out. -/
def comptimeLocals (specialized : SourceSpecialization.SpecializedFunction) :
    List (TypedBinder × ExpressionNode) :=
  let function := specialized.function
  if function.returnComptime ||
      SourceCompilationPlan.sourceTypeIsComptimeOnly function.inferredBodyType then []
  else function.typedBody.nodes.filterMap fun
    | .statement { form := .letDecl binder (some initializer), .. } =>
        if binder.comptimeLocal then
          (function.typedBody.lookupExpression? initializer).map fun node => (binder, node)
        else none
    | _ => none

/-- A literal's slice: the literal alone, which reads no local. -/
def literalSlice (node : ExpressionNode) : Slice :=
  { dependencies := [], nodes := [.expression node.id], readsParameter := false, unheld := none }

/-- A literal's run program: the program with one more function, at a declaration one past every
declaration's index, which no source names. Its body is the literal's slice, the literal and its
return, owned by that declaration, and its predicates are the literal's specialization's ground
assumptions. Nothing of the program is replaced, so a run that reaches a function of the program,
the literal's own among them, runs that function. Its signature and declaration are the program's
first function's, renamed. -/
def literalProgram (program : CheckedProgram) (assumptions : List ProgramPredicate)
    (slice : CheckedFunction) : Except String (Resolved.DeclarationId × CheckedProgram) := do
  let model := program.signatures.functions.findSome? fun signature =>
    (program.environment.declarations.find? fun declaration =>
      decide (declaration.id = signature.id)).map (signature, ·)
  let (signature, declaration) ← match model with
    | some model => pure model
    | none => throw "no function to model the literal's root on"
  let root : Resolved.DeclarationId := { signature.id with
    declarationIndex :=
      (program.environment.declarations.map (·.id.declarationIndex)).foldl max 0 + 1 }
  let owned := fun (occurrence : OccurrenceId) => ({ occurrence with owner := root } : OccurrenceId)
  let expression := fun (id : ExpressionId) => (⟨owned id.occurrence⟩ : ExpressionId)
  let nodes := slice.typedBody.nodes.map fun
    | .expression node => .expression { node with id := expression node.id }
    | .statement node => .statement { node with
        id := ⟨owned node.id.occurrence⟩
        form := match node.form with
          | .returnStmt (some returned) => .returnStmt (some (expression returned))
          | form => form }
  let roots := slice.typedBody.roots.map fun
    | .statement id => .statement ⟨owned id.occurrence⟩
    | .expression id => .expression (expression id)
  let function := { slice with
    declaration := root
    typedBody := { slice.typedBody with owner := root, nodes, roots } }
  let rooted : ProgramFunctionSignature := {
    signature with
    id := root
    name := "literal run"
    parameters := []
    returnTypes := [slice.inferredBodyType]
    returnComptime := false
    scheme := { parameters := [], predicates := assumptions, body := slice.type }
    declaredPredicates := assumptions
  }
  pure (root, { program with
    environment := { program.environment with
      declarations := program.environment.declarations ++
        [{ declaration with id := root, name := some "literal run" }] }
    signatures := { program.signatures with
      functions := program.signatures.functions ++ [rooted] }
    functions := program.functions ++ [function] })

/-- The literals at a program's type that one specialization holds, each with the key its run is
made once for: the literal's type, its type after its coercions and its signed value. A literal at
a builtin integer type is the builtin's and has no run
(`SourceCompilationPlan.fromIntegerAtCarrier`). -/
def fromIntegerLiterals (specialized : SourceSpecialization.SpecializedFunction) :
    List (ExpressionNode × Ty × Ty × Int) :=
  specialized.function.typedBody.nodes.filterMap fun
    | .expression node =>
        match node.form with
        | .fromIntegerLiteral literal resolution =>
            if SourceCompilationPlan.fromIntegerAtCarrier node then none
            else some (node, resolution.targetType, node.type,
              if Frontend.isNegativeLiteral literal then -(resolution.rawValue : Int)
              else resolution.rawValue)
        | _ => none
    | _ => none

end StagedRun

/-- Run every comptime local of every specialization of the executable plan, in its order
(`StagedRun`). The executable plan holds the methods that operators, coercions and method calls
select, and the functions they reach. A run that reads a runtime value, faults or runs out of fuel
refuses the program. A run that is not made, a method's local, a read of a compile-time binder that
no `let` introduces, or a slice that does not compile, refuses the program only where the
initializer is deferred, and leaves a compile-time one as Lean's staging has it. -/
def stageComptimeLocals (program : CheckedProgram) (plan : Plan) (options : Options) :
    Except Error Unit := do
  let holds (function : SourceInference.CheckedFunction) := function.typedBody.nodes.any fun
    | .statement { form := .letDecl binder _, .. } => binder.comptimeLocal
    | _ => false
  unless program.functions.any holds || program.methods.any (holds ·.checked) do return
  let executable ← (SourceCompilationPlan.prepareExecutablePlanEvidence program plan).mapError
    Error.planEvidence
  executable.specializations.forM fun specialized =>
    (StagedRun.comptimeLocals specialized).forM fun (binder, initializer) => do
      let refuse := Error.comptimeLocal specialized.key binder.id
      let slice ← (StagedRun.slice specialized.function.typedBody specialized.stageAnalysis
        initializer.id).mapError (refuse ∘ StagedRunFailure.readsRuntime)
      unless slice.readsParameter do
        let deferred := specialized.stageAnalysis.expressionStage? initializer.id == some .deferred
        let gapped := fun gap => if deferred then throw (refuse (.notRun gap)) else pure ()
        if !program.signatures.functions.any fun signature =>
            decide (signature.id = specialized.declaration) then gapped .method
        else match slice.unheld with
          | some binder => gapped (.unheldBinder binder)
          | none =>
              match StagedRun.run program specialized
                  (StagedRun.sliceFunction specialized.function slice initializer) options with
              | .ok () => pure ()
              | .error (.notRun gap) => gapped gap
              | .error failure => throw (refuse failure)

/-- Run the `fromInteger` of every literal at a program's type that the executable plan holds, once
for each run's key (`StagedRun.fromIntegerLiterals`), as upstream runs it while compiling, a
method's literal as a function's: each run starts at its own root, which no source names
(`StagedRun.literalProgram`). A run that faults or runs out of fuel refuses the program, and so
does one whose program does not compile (`StagedRunGap.slice`): nothing shows that its
`fromInteger` succeeds. -/
def stageFromIntegerLiterals (program : CheckedProgram) (plan : Plan) (options : Options) :
    Except Error Unit := do
  let holds (function : SourceInference.CheckedFunction) := function.typedBody.nodes.any fun
    | .expression { form := .fromIntegerLiteral .., .. } => true
    | _ => false
  unless program.functions.any holds || program.methods.any (holds ·.checked) do return
  let executable ← (SourceCompilationPlan.prepareExecutablePlanEvidence program plan).mapError
    Error.planEvidence
  discard <| executable.specializations.foldlM
    (init := ([] : List (TypeSystem.Ty × TypeSystem.Ty × Int))) fun ran specialized =>
      (StagedRun.fromIntegerLiterals specialized).foldlM (init := ran) fun ran (node, key) => do
        if ran.contains key then return ran
        let refuse := Error.fromIntegerLiteral specialized.key node.id
        let slice := StagedRun.sliceFunction specialized.function (StagedRun.literalSlice node) node
        let (root, rooted) ← (StagedRun.literalProgram program specialized.assumptions slice)
          |>.mapError fun detail => refuse (.notRun (.slice detail))
        match StagedRun.runRoot rooted root options with
        | .ok () => pure (key :: ran)
        | .error failure => throw (refuse failure)

/-- The runs while compiling: every comptime local's (`stageComptimeLocals`), then every literal's
at a program's type (`stageFromIntegerLiterals`). -/
def stageRuns (program : CheckedProgram) (plan : Plan) (options : Options) : Except Error Unit := do
  stageComptimeLocals program plan options
  stageFromIntegerLiterals program plan options

/-- Check each seed and discover one canonical frontier, then prepare one Core
artifact. Duplicate requested roots keep their positions in the root list. -/
def compileChecked (program : CheckedProgram) (seeds : List Seed) (options : Options := {}) :
    Except Error Compiled := do
  let requests ← requests program seeds
  let outcome ← (SourceSpecializationWorklist.run program requests options.specializationBudget).mapError Error.worklist
  let plan ← match outcome with
    | .complete plan => pure plan
    | .budgetExhausted _ next pending => throw (.specializationBudgetExhausted next pending.length)
  (SourceCoreDirectLinking.validatePlan program plan).mapError Error.invalidPlan
  match validated : SourceCompilationPlan.validateExecutablePlanEvidence program plan with
  | .error error => throw (.planEvidence error)
  | .ok () =>
    stageRuns program plan options
    if seeds = [] then
      if empty : plan.seedKeys = [] then
        pure ⟨program, plan, none, [], ⟨rfl, empty⟩, validated, by intro _ member; cases member⟩
      else throw (.rootCountMismatch 0 plan.seedKeys.length)
    else
      let cached ← match accepted : SourceCoreUnifiedCompilation.prepare program plan options.compilationFuel with
        | .error error => throw (.compilation error)
        | .ok cached => pure (⟨cached, SourceCoreUnifiedPreparationCertificates.prepare_fields accepted⟩ :
            {cached : Cached // cached.sourceProgram = program ∧ cached.validationPlan = plan ∧
              cached.compilationFuel = options.compilationFuel})
      if seeds.length = cached.val.keys.length then
        let roots ← (seeds.zip cached.val.keys).mapM fun (seed, key) => root plan seed key
        match views : viewTypes program.signatures roots with
        | (key, type) :: _ => throw (.rootWithoutPublicValue key type)
        | [] =>
          if ordered : roots.map (·.key) = cached.val.keys then
            pure ⟨program, plan, some cached.val, roots,
              ⟨cached.property.1, cached.property.2.1, ordered⟩, validated, public_of_viewTypes views⟩
          else throw .rootOrderMismatch
      else throw (.rootCountMismatch seeds.length cached.val.keys.length)

def compile (raw : Workspace.RawWorkspace) (seeds : List Seed) (options : Options := {}) :
    Except Error Compiled := do
  let program ← (checkProgram raw options.checkingFuel).mapError Error.checking
  compileChecked program seeds options

private theorem bind_ok {α β ε : Type} {action : Except ε α} {next : α → Except ε β} {output : β}
    (accepted : (action >>= next) = .ok output) :
    ∃ value, action = .ok value ∧ next value = .ok output := by
  cases action with
  | error error => cases accepted
  | ok value => exact ⟨value, rfl, accepted⟩

set_option linter.unusedSimpArgs false in
theorem compileChecked_program {program : CheckedProgram} {seeds : List Seed} {options : Options}
    {compiled : Compiled} (accepted : compileChecked program seeds options = .ok compiled) :
    compiled.program = program := by
  unfold compileChecked at accepted
  obtain ⟨requests, _, accepted⟩ := bind_ok accepted
  obtain ⟨outcome, _, accepted⟩ := bind_ok accepted
  cases outcome with
  | budgetExhausted partialPlan next pending =>
    simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at accepted
  | complete plan =>
    simp only [pure, Except.pure, bind, Except.bind] at accepted
    obtain ⟨checkedUnit, _, accepted⟩ := bind_ok accepted
    split at accepted
    · simp [throw, throwThe, MonadExceptOf.throw] at accepted
    · obtain ⟨stagedUnit, _, accepted⟩ := bind_ok accepted
      split at accepted
      · split at accepted
        · cases accepted
          rfl
        · simp [throw, throwThe, MonadExceptOf.throw] at accepted
      · split at accepted
        · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at accepted
        · split at accepted
          · obtain ⟨roots, _, accepted⟩ := bind_ok accepted
            split at accepted
            · simp [throw, throwThe, MonadExceptOf.throw] at accepted
            · split at accepted
              · cases accepted
                rfl
              · simp [throw, throwThe, MonadExceptOf.throw] at accepted
          · simp [throw, throwThe, MonadExceptOf.throw] at accepted

/-- Raw compilation retains actual checking provenance. This statement does
not substitute a checker witness for the independent source typing proof. -/
theorem compile_checked_source {raw : Workspace.RawWorkspace} {seeds : List Seed} {options : Options}
    {compiled : Compiled} (accepted : compile raw seeds options = .ok compiled) :
    checkProgram raw options.checkingFuel = .ok compiled.program := by
  unfold compile at accepted
  cases checked : checkProgram raw options.checkingFuel with
  | error error => simp [checked, Except.mapError, bind, Except.bind] at accepted
  | ok program =>
    simp only [checked, Except.mapError, bind, Except.bind] at accepted
    rw [compileChecked_program accepted]

end Solcore.Frontend.SourceCoreCompiler
