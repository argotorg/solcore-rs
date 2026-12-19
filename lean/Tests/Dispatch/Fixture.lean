import Comparison.Run
import Solcore.Frontend.Prepared.Dispatch.Selection
import Solcore.Frontend.StandardSources
import Solcore.Frontend.StandardWorkspace
import Solcore.Prove.Load.Canonical
import Solcore.Prove.Load.Labels
import Solcore.Prove.Load.PreludeDocument
import Solcore.SourceSemantics.ProgramCheckingSoundness

/-! Link the fragment under test at the reference catalog's public identities.
The generated bodies and dictionaries are excluded from the common dependencies. -/

open Lean Solcore Solcore.Frontend Solcore.Frontend.Prepared Solcore.Frontend.SourceInference
open Solcore.TypeSystem Solcore.Prove.Load Solcore.SourceSemantics

namespace Fixture

abbrev Result := Except String

def check (ok : Bool) (why : String) : Result Unit := unless ok do throw why

def get {ε α : Type} [Repr ε] (v : Except ε α) : Result α := v.mapError reprStr

def need {α : Type} (o : Option α) (why : String) : Result α :=
  match o with | some a => pure a | none => throw why

def program (lib : Library) : Program :=
  ⟨lib.ownSignatures, lib.definitions.toList.map Prod.snd, lib.methods.toList.map Prod.snd⟩

/-- A document read with its labels' values, so a body whose patterns wait for a label is read. -/
def readDoc (base : Library) (baseProgram : Program) (json : Json) : Result Library :=
  get (readLibraryWithLabels baseProgram (some base) json)

structure Source where
  env : ProgramEnvironment
  mod : Prepared.Module
  digest : String

def readSource (std : StandardWorkspace.Standard) (path : String) : IO Source := do
  let text ← IO.FS.readFile path
  let raw : Workspace.RawWorkspace := ⟨"main.sol", [⟨"main.sol", text⟩], []⟩
  let loaded ← IO.ofExcept (get (StandardWorkspace.load raw std))
  let env := (loaded.withSourceProfile .fullSource).environment
  let m ← IO.ofExcept (need (env.modules.find? (·.id == loaded.workspace.entry.toModuleId)) "missing main")
  -- Each contract's dispatch adapters go before its runtime: an adapter moves every declaration
  -- after it, so the module's IDs are those with its adapters.
  let prepared ← IO.ofExcept (get (prepareModule m))
  let prepared ← IO.ofExcept (get (Dispatch.withAdapters prepared env))
  return ⟨env, prepared, StandardSources.hex (StandardSources.sha256 text.toUTF8)⟩

/-- Only join the two ID spaces by name. Application types and positions still
come from native lexical resolution of the written syntax. -/
private def rebase (id : Resolved.DeclarationId → Result Resolved.DeclarationId) : Ty → Result Ty
  | .constructor (.declaration d) => return .constructor (.declaration (← id d))
  | .application f a => return .application (← rebase id f) (← rebase id a)
  | .product a b => return .product (← rebase id a) (← rebase id b)
  | .function a b => return .function (← rebase id a) (← rebase id b)
  | .parameter p => return .parameter ⟨← id p.owner, p.index⟩
  | .mapping a b => return .mapping (← rebase id a) (← rebase id b)
  | .comptime t => return .comptime (← rebase id t)
  | .proxy t => return .proxy (← rebase id t)
  | t => pure t

def link (src : Source) (source : Dispatch.Bindings) (lib : Library)
    (spelling : Resolved.DeclarationId → Option String) : Dispatch.Bindings :=
  let lookup name := need ((lib.catalog.ids[name]?).map Prod.snd) ("no linked declaration " ++ name)
  { id := fun k => (do
      let d ← need (src.mod.find? k) s!"missing prepared key {repr k}"
      lookup (Dispatch.qualifiedName src.mod.written.id d.path)).mapError Dispatch.Error.unresolved
    abi := { typeName := spelling }
    resolve := fun k t => do
      let ty ← source.resolve k t
      (rebase (fun d => do lookup (← need (source.abi.typeName d) "unknown native type")) ty).mapError
        Dispatch.Error.unresolved }

def selection (src : Source) (runtime : Resolved.DeclarationId) (s : ProgramSignatures) (pre : Library) :
    Result Dispatch.Select := do
  let (_, invokable) ← need (pre.catalog.ids[invokableName]?) "missing invokable"
  let ctx : SourceInference.Context := { environment := src.env, signatures := s, scope := ⟨src.mod.written.id, runtime, []⟩ }
  return Dispatch.selectRuntime ctx invokable fun arity => do
    let (_, id) ← pre.catalog.ids[invokableImplName arity]?
    return .declaration id

private def refName (s : ProgramSignatures) (id : Resolved.DeclarationId) :=
  (s.functions.find? (·.id == id)).map (·.name)

def canonical (s : ProgramSignatures) (f : CheckedFunction) : Result BodyDefinition := do
  return (← canonicalBody (refName s) (.ofChecked f)).body

def equalBody (actual expected : BodyDefinition) : Bool :=
  actual.type == expected.type && actual.resultType == expected.resultType &&
  actual.returnComptime == expected.returnComptime && actual.solvedRequirements == expected.solvedRequirements &&
  actual.source == expected.source

deriving instance ToJson for ContractField, ContractMethod, ContractFallback, ContractInfo

structure Case where
  label : String
  input : Comparison.Invocation
  outcome : Json
  /-- The evaluator's refusal of both programs, when it refuses this input. -/
  refused : Option String := none
  deriving FromJson

structure Project where
  label : String
  source : String
  doc : String
  cases : List Case
  plant : Bool := false
  abi : Option Json := none
  deriving FromJson

/-- Fails on a refusal, an unexpected terminal value, or a difference anywhere
in the certified state. A plant must also change the observed outcome. -/
def compareRun (names : Comparison.Names) (reference native : Program) (c : Case)
    (plant : Option Json := none) : Result Unit := do
  let left ← Comparison.execute reference names c.input
  let right ← Comparison.execute native names c.input
  if let some why := c.refused then
    -- The evaluator refuses this input on both programs; the refusal is what is compared.
    for (side, r) in [("reference", left), ("native", right)] do
      check ((r.getObjValAs? String "status").toOption == some "evaluatorRefusal" &&
          (r.getObjValAs? String "reason").toOption == some why)
        s!"{c.label}: expected the {side} run to be refused with {why}: {r.compress}"
    return
  for r in [left, right] do
    check ((r.getObjValAs? String "status").toOption == some "executed") s!"{c.label}: no certified execution: {r.compress}"
  let expected ← left.getObjVal? "outcome"
  check (expected == c.outcome) s!"{c.label}: expected {c.outcome.compress}, reference produced {expected.compress}"
  if let some wrong := plant then
    check (expected != wrong && (← right.getObjVal? "outcome") == wrong) s!"{c.label}: plant produced the wrong outcome"
  else
    check (left == right) s!"{c.label}: execution difference\n{left.compress}\n{right.compress}"

end Fixture
