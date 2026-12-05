import Solcore.Frontend.SourceCompiler
import Solcore.SourceSemantics.ProgramCheckingSoundness
import Solcore.SourceSemantics.Dynamic.MethodSelectionLaws
import Solcore.Prove.Eval.Evidence
import Solcore.Test.SourceSemantics.SelectionHarness
import Solcore.Prove.Eval.Primitive
import Solcore.Prove.Determinism.Functionality
import Solcore.Prove.Determinism.Selection

/-! Run the compiled Flag/Probe witness by the source rules. The test harness
uses the existing decision procedures for evidence, types and heap reads. -/
namespace Tests.FlagProbe
open Solcore Solcore.Frontend Solcore.Frontend.SourceInference
open Solcore.SourceSemantics Solcore.SourceSemantics.Dynamic Solcore.Prove.Eval

def raw : Workspace.RawWorkspace := {
  entry := "main.solc"
  mainSources := [{ path := "main.solc", content := String.intercalate "\n" [
    "pragma solcore;",
    "pragma no-patterson-condition;",
    "trait Flag<A> { function flag(x: A) returns (bool); }",
    "default impl<A> Flag<A> { function flag(x: A) returns (bool) { return false; } }",
    "impl Flag<word> { function flag(x: word) returns (bool) { return true; } }",
    "trait Probe<A> { function probe(x: A) returns (bool); }",
    "impl<A> Probe<A> where A: Flag { function probe(x: A) returns (bool) { return flag(x); } }",
    "function main(x: word) returns (bool) { return probe(x); }"] }]
  externalLibraries := [] }

def checked := checkProgram raw 4096
def compilation : Except String Unit := do
  let .ok loaded := loadProgram raw | throw "load"
  let .ok c := checked | throw "check"
  let seed := SourceCompiler.Seed.named loaded.workspace.entry.toModuleId "main"
  let .ok _ := SourceCompiler.compileChecked c [seed] {
    checkingFuel := 4096, compilationFuel := 4096, specializationBudget := 1024 }
    | throw "compile"
  pure ()

#guard compilation.isOk

open Tests.SelectionHarness
local instance : DecidableEq TraitEvidence := treeEq

private def wordParameters (i : ProgramImplementationSignature) : TypeSystem.ParameterSubstitution :=
  i.parameters.map (fun x => (x, .word))

private structure Frame where
  p : Program
  c : SourceSemantics.Context
  d : EvidenceEnvironment
  s : TypedSource
  env : Environment

private structure Evaluation (f : Frame) (id : ExpressionId) (h : Heap) where
  value : Value
  after : Heap
  evaluates : ExpressionEvaluates f.p f.c f.d f.s f.env h id value after

/-- Only the boolean constant and word parameter at the leaves of this fixture. -/
private def leaf (f : Frame) (id : ExpressionId) (h : Heap) : Option (Evaluation f id h) := do
  let some node := f.s.lookupExpression? id | none
  let contains ← testP (f.s.lookupExpression? id = some node)
  let owned ← testP (node.requirements = [])
  let clean ← testP (node.coercions = [])
  let atNode := lookupExpression?_sound contains.down
  match eq : node.form with
  | .reference _ (.builtinBoolean b) =>
    return ⟨.bool b, h, .intro atNode (by rw [eq, owned.down, clean.down]; exact .builtinBoolean rfl)
      (by rw [clean.down]; exact .nil)⟩
  | .reference _ (.local binder) =>
    match found : lookupLocal? f.env binder with
    | none => none
    | some loc =>
      match rd : readCell? h loc with
      | none => none
      | some cell =>
        match desc : cell.generalized, val : cell.value with
        | none, some v =>
          return ⟨v, h, .intro atNode (by
            rw [eq, owned.down, clean.down]
            exact .local rfl (lookupLocal?_sound found) (readCell?_sound rd) desc val)
            (by rw [clean.down]; exact .nil)⟩
        | _, _ => none
  | _ => none

private structure Invocation (p : Program) (b : BodyInstance) (ev : EvidenceEnvironment)
    (h : Heap) (arg : Value) where
  value : Value
  after : Heap
  run : BodyInvokes p b ev h [arg] value after

-- This program's bodies each have a word parameter and one explicit return.
private def oneReturn (p : Program) (b : BodyInstance) (ev : EvidenceEnvironment)
    (h : Heap) (arg : Value)
    (expr : (c : SourceSemantics.Context) → (env : Environment) → (id : ExpressionId) → (hp : Heap) →
      Option (Evaluation ⟨p,c,ev,b.source,env⟩ id hp)) :
    Option (Invocation p b ev h arg) := do
  let [x] := b.source.inputs | none
  let inputs ← testP (b.source.inputs = [x])
  let [.statement sid] := b.source.roots | none
  let roots ← testP (b.source.roots = [.statement sid])
  let some stmt := b.source.lookupStatement? sid | none
  let lookup ← testP (b.source.lookupStatement? sid = some stmt)
  let .returnStmt (some eid) := stmt.form | none
  let ret ← testP (stmt.form = .returnStmt (some eid))
  let scheme ← testP (x.scheme = .mono .word)
  let owned ← testP (x.id.owner = b.source.owner)
  let req ← testP (x.schemeRequirements = [])
  let fresh ← testP (x.id ∉ b.context.locals.map Prod.fst ∧
    x.id ∉ b.context.localSchemeRequirements.map Prod.fst)
  let wf ← testP (typeWellFormed b.context .word = true)
  let covers ← coverage b.context ev
  let c := b.context.withLocal x.id x.scheme x.schemeRequirements
  let env : Environment := [(x.id, ⟨h.cells.length⟩)]
  let hp : Heap := { h with cells := h.cells ++ [{ type := x.scheme.body, value := some arg }] }
  let r ← expr c env eid hp
  have ext : MonoBindersExtend b.source.owner b.context b.source.inputs [.word] c := by
    rw [inputs.down]
    apply MonoBindersExtend.cons scheme.down _ (.nil _)
    apply BinderExtends.intro _ fresh.down
    exact ⟨owned.down, scheme.down ▸ SchemeWellFormed.mono (typeWellFormed_sound wf.down),
      by simp [SchemeQuantifiersFresh, scheme.down, TypeSystem.Scheme.mono], fun _ => req.down⟩
  have st := lookupStatement?_sound lookup.down
  return ⟨r.value, r.after, .returned covers.down
    (roots.down ▸ StatementRoots.cons .nil) ext
    (inputs.down ▸ BindersAllocate.cons .append (.nil _ _))
    (.singleton st (by intro e h'; rw [ret.down] at h'; cases h')
      (.returnValue st ret.down r.evaluates)) rfl⟩

private def call (p : Program) (c : SourceSemantics.Context) (ev : EvidenceEnvironment)
    (s : TypedSource) (env : Environment) (id : ExpressionId) (h : Heap)
    (dict : EvidenceEnvironment)
    (body : (b : BodyInstance) → (hp : Heap) → (arg : Value) →
      Option (Invocation p b dict hp arg)) :
    Option (Evaluation ⟨p,c,ev,s,env⟩ id h) := do
  let some n := s.lookupExpression? id | none
  let node ← testP (s.lookupExpression? id = some n)
  let .methodCall trait name [] [aid] := n.form | none
  let form ← testP (n.form = .methodCall trait name [] [aid])
  let [rid] := n.requirements | none
  let req ← testP (n.requirements = [rid])
  let coe ← testP (n.coercions = [])
  let a ← leaf ⟨p,c,ev,s,env⟩ aid h
  let sel ← ordinary p c ev name rid [] dict wordParameters
  let r ← body sel.body a.after a.value
  return ⟨r.value, r.after, .intro (lookupExpression?_sound node.down)
    (by rw [form.down, req.down, coe.down]; exact .methodCall (owned := [rid]) rfl
          (.cons a.evaluates .nil) sel.selected r.run)
    (by rw [coe.down]; exact .nil)⟩

private def runBranch (p : Program) (main : BodyInstance) (caller dict : EvidenceEnvironment) :=
  oneReturn p main caller { evm := default } (.word Core.Word.zero) fun c env id h =>
    call p c caller main.source env id h dict fun probe hp v =>
      oneReturn p probe dict hp v fun c' env' id' h' =>
        call p c' dict probe.source env' id' h' [] fun flag hp' v' =>
          oneReturn p flag [] hp' v' (fun ctx env => leaf ⟨p,ctx,[],flag.source,env⟩)

private theorem refusesCompetitor {p c caller name rid d other} (s : Selection p c caller name [rid] d)
    (different : other ≠ d) {tr b} : ¬ MethodSelected p c caller tr name [] [rid] b other :=
  fun run => different (s.unique run).2

/-- An actual invocation, its only result, and the particular rival dictionary
ruled out at the call to Probe in this compiled main body. -/
private structure TrueRun (p : Program) where
  main : BodyInstance
  caller : EvidenceEnvironment
  after : Heap
  run : BodyInvokes p main caller { evm := default } [.word Core.Word.zero] (.bool true) after
  every {v k} : BodyInvokes p main caller { evm := default } [.word Core.Word.zero] v k → v = .bool true ∧ k = after
  callContext : SourceSemantics.Context
  id : RequirementId
  competing : ∀ {tr b}, ¬ MethodSelected p callContext caller tr "probe" [] [id] b caller

private def onlyTrue (p : Program) : Option (TrueRun p) := do
  let main ← p.functions.head?
  let t ← p.signatures.traits.find? (·.name == "Flag")
  let g : ProgramPredicate := ⟨.declaration t.id, .word, []⟩
  let d ← p.signatures.implementations.find? (·.isDefault)
  let i ← p.signatures.implementations.find? (fun i => i.head == g)
  let ordinary := [(g, TraitEvidence.implementation g (.declaration i.id) [])]
  let lexical := [(g, TraitEvidence.implementation g (.declaration d.id) [])]
  let mainBody : BodyInstance := ⟨declarationContext p.signatures main.body.owner [] []
    main.body.solvedRequirements, main.body.source, main.body.resultType⟩
  let good ← runBranch p mainBody lexical ordinary
  let some input := mainBody.source.inputs.head? | none
  let some callId := mainBody.source.nodes.findSome? (fun
    | .expression n => match n.form with
      | .methodCall _ "probe" [] _ => n.requirements.head?
      | _ => none
    | _ => none) | none
  let callCtx := mainBody.context.withLocal input.id input.scheme input.schemeRequirements
  let edge ← Tests.SelectionHarness.ordinary p callCtx lexical "probe" callId [] ordinary wordParameters
  let different ← testP (lexical ≠ ordinary)
  let cat ← testP (Prove.Determinism.programOK p = true)
  let ok ← testP (MethodSelection.selectionOK p = true)
  let src ← testP (Prove.Determinism.sourceOK mainBody.source = true)
  let ledger ← testP ((mainBody.context.solvedRequirements.map SolvedRequirement.id).Nodup)
  let laws := Prove.Determinism.selectionLaws (p := p)
    (fun frame => MethodSelection.method_functional ok.down frame.ledger)
    (fun frame _ => MethodSelection.integer_functional ok.down frame.ledger)
  let cmp := Prove.Determinism.ComparisonCatalog.of_programOK cat.down
  match result : good.value with
  | .bool true =>
    have run := result ▸ good.run
    have every {v k} (other : BodyInvokes p mainBody lexical { evm := default } [.word Core.Word.zero] v k) :
        v = .bool true ∧ k = good.after := by
      obtain ⟨same, heap⟩ := Prove.Determinism.body_functional cmp laws good.run ⟨src.down, rfl, ledger.down⟩ rfl rfl other
      exact ⟨same.symm.trans result, heap.symm⟩
    return ⟨mainBody, lexical, good.after, run, every,
      callCtx, callId, fun h => refusesCompetitor edge different.down h⟩
  | _ => none

#guard match checked with
  | .ok c => (onlyTrue (Program.ofChecked c)).isSome
  | .error _ => false

end Tests.FlagProbe
