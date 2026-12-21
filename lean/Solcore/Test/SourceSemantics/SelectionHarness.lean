import Solcore.SourceSemantics.Dynamic.MethodSelectionLaws
import Solcore.Prove.Eval.Evidence
import Solcore.Prove.Eval.Static

/-! Proof-producing checks used by the method selection fixtures. -/
namespace Tests.SelectionHarness
open Solcore Solcore.Frontend Solcore.Frontend.SourceInference Solcore.SourceSemantics Solcore.SourceSemantics.Dynamic Solcore.Prove.Eval

mutual
  def treeEq (a b : TraitEvidence) : Decidable (a = b) :=
    match a, b with
    | .assumption g, .assumption h => decidable_of_iff (g = h) (by simp)
    | .implementation g i ps, .implementation h j qs =>
      letI := forestEq ps qs
      decidable_of_iff (g = h ∧ i = j ∧ ps = qs) (by simp)
    | .assumption _, .implementation .. | .implementation .., .assumption _ =>
      isFalse (by intro h; cases h)
  termination_by structural a
  private def forestEq (a b : List TraitEvidence) : Decidable (a = b) :=
    match a, b with
    | [], [] => isTrue rfl
    | t::ts, r::rs =>
      letI := treeEq t r
      letI := forestEq ts rs
      decidable_of_iff (t = r ∧ ts = rs) (by simp)
    | [], _::_ | _::_, [] => isFalse (by intro h; cases h)
  termination_by structural a
end

local instance : DecidableEq TraitEvidence := treeEq

def testP (p : Prop) [Decidable p] : Option (PLift p) :=
  if h : p then some ⟨h⟩ else none

def coverage (c : SourceSemantics.Context) (d : EvidenceEnvironment) : Option (PLift (d.Covers c)) := do
  let covered ← testP (evidenceCovers c d = true)
  return ⟨evidenceCovers_sound covered.down⟩

private structure Entry (p : Program) (c : SourceSemantics.Context) (caller : EvidenceEnvironment)
    (name : String) (rid : RequirementId) where
  goal : ProgramPredicate
  tree : TraitEvidence
  ps : List TraitEvidence
  i : {i // i ∈ p.signatures.implementations}
  m : {m // m ∈ i.val.methods}
  d : {d // d ∈ p.methods}
  sub : TypeSystem.ParameterSubstitution
  selects : RequirementSelectsMethod p c caller rid goal name d.val tree
  shape : tree = .implementation goal (.declaration i.val.id) ps
  head : ImplementationHeadDetermines i.val goal sub
  methodName : m.val.name = name
  definitionId : d.val.id = m.val.id
  owner : d.val.body.owner = i.val.id
  range : SourceSemantics.ParameterSubstitution.RangeWellFormed (Context.ofSignatures p.signatures) sub
  children : i.val.wherePredicates.map (ProgramPredicate.applyParameters sub) = ps.map TraitEvidence.goal

private def entry? (p : Program) (c : SourceSemantics.Context) (caller : EvidenceEnvironment)
    (name : String) (rid : RequirementId) (substitution : ProgramImplementationSignature → TypeSystem.ParameterSubstitution) :
    Option (Entry p c caller name rid) := do
  let row ← findRequirement? c rid
  match found : produceEvidence? c caller rid row.predicate with
  | some (.implementation g (.declaration iid) ps) => do
    let i ← p.signatures.implementations.attach.find? (fun i => i.val.id == iid)
    let m ← i.val.methods.attach.find? (fun m => m.val.name == name)
    let d ← p.methods.attach.find? (fun d => d.val.id == m.val.id)
    let sub := substitution i.val
    let idEq ← testP (iid = i.val.id)
    let predicateEq ← testP (g = row.predicate)
    let headTrait ← testP (row.predicate.trait = i.val.head.trait)
    let methodName ← testP (m.val.name = name)
    let definitionId ← testP (d.val.id = m.val.id)
    let owner ← testP (d.val.body.owner = i.val.id)
    let headEq ← testP (ProgramPredicate.applyParameters sub i.val.head = row.predicate)
    let keys ← testP (sub.map Prod.fst = i.val.parameters)
    let exactI ← testP (SourceSemantics.ParameterSubstitution.Exact sub i.val.parameters)
    let rangeOk ← testP (rangeWellFormed (Context.ofSignatures p.signatures) sub = true)
    let children ← testP (i.val.wherePredicates.map (ProgramPredicate.applyParameters sub) = ps.map TraitEvidence.goal)
    have shape : TraitEvidence.implementation g (.declaration iid) ps =
        .implementation row.predicate (.declaration i.val.id) ps := by rw [idEq.down, predicateEq.down]
    have sel : EvidenceSelectsMethod p (.implementation g (.declaration iid) ps) name d.val := by
      rw [shape]
      exact .source i.property headTrait.down m.property methodName.down d.property definitionId.down
    return ⟨_, _, ps, i, m, d, sub, .intro (produceEvidence?_sound found) sel, shape,
      ⟨keys.down, exactI.down, headEq.down⟩, methodName.down, definitionId.down, owner.down,
      rangeWellFormed_sound rangeOk.down, children.down⟩
  | _ => none

private def Entry.body (e : Entry p c caller name rid) (goals : List ProgramPredicate) : BodyInstance := {
  context := declarationContext p.signatures e.d.val.body.owner [] goals
    (e.d.val.body.solvedRequirements.map (StructuralSubstitution.applySolvedRequirement e.sub))
  source := StructuralSubstitution.applyTypedSource e.sub e.d.val.body.source
  resultType := e.sub.apply e.d.val.body.resultType }

structure Selection (p : Program) (c : SourceSemantics.Context) (caller : EvidenceEnvironment)
    (name : String) (ids : List RequirementId) (dict : EvidenceEnvironment) where
  traitName : String
  body : BodyInstance
  selected : MethodSelected p c caller traitName name [] ids body dict
  unique {tr b other} : MethodSelected p c caller tr name [] ids b other → b = body ∧ other = dict

def ordinary (p : Program) (c : SourceSemantics.Context) (caller : EvidenceEnvironment)
    (name : String) (rid : RequirementId) (rest : List RequirementId) (dict : EvidenceEnvironment)
    (substitution : ProgramImplementationSignature → TypeSystem.ParameterSubstitution) :
    Option (Selection p c caller name (rid :: rest) dict) := do
  let e ← entry? p c caller name rid substitution
  let t ← p.signatures.traits.attach.find? (fun t => e.goal.trait == .declaration t.val.id)
  let traitEq ← testP (e.goal.trait = .declaration t.val.id)
  let methodOwner ← testP (e.m.val.traitMethod.trait = t.val.id)
  let exactM ← testP (SourceSemantics.ParameterSubstitution.Exact e.sub (e.i.val.parameters ++ e.m.val.typeParameters))
  let gs := (dispatchPredicates t.val e.i.val e.m.val).map (ProgramPredicate.applyParameters e.sub)
  match dispatched : produceEnvironment? c caller rest gs with
  | none => none
  | some dispatch => do
    let design ← testP (MethodDictionary.method? p.signatures.resolutionRules e.d.val.headerRecipe t.val e.i.val e.m.val
        e.sub e.ps dispatch = some dict)
    let b := e.body ((methodAssumptions t.val e.i.val e.m.val).map (ProgramPredicate.applyParameters e.sub))
    let covers ← coverage b.context dict
    let admitted ← testP (MethodSelection.selectionOK p = true)
    let ledger ← testP ((c.solvedRequirements.map SolvedRequirement.id).Nodup)
    have inst : TraitMethodInstantiates p e.i.val e.m.val t.val e.d.val e.sub b :=
      .intro e.i.property e.m.property t.property methodOwner.down e.d.property e.definitionId e.owner
        exactM.down e.range rfl rfl rfl
    have selected : MethodSelected p c caller t.val.name name [] (rid :: rest) b dict :=
      .intro e.selects ⟨_, e.shape⟩ e.i.property t.property rfl traitEq.down e.head e.m.property e.methodName
        methodOwner.down (produceEnvironment?_sound dispatched) inst
        ⟨by rw [e.shape]; exact e.children, by rw [e.shape]; exact design.down⟩ covers.down
    return ⟨_, b, selected, fun other => MethodSelection.method_functional admitted.down ledger.down other selected⟩

def literal (p : Program) (c : SourceSemantics.Context) (rid : RequirementId) (target : TypeSystem.Ty)
    (dict : EvidenceEnvironment) (sub : TypeSystem.ParameterSubstitution) :
    Option (PLift (∃ b, FromIntegerMethodSelected p c [] rid target b dict)) := do
  let e ← entry? p c [] "fromInteger" rid (fun _ => sub)
  let goalEq ← testP (e.goal = ProgramSignatures.builtinIntPredicate target)
  let design ← testP (MethodDictionary.integer? e.m.val e.sub e.ps = some dict)
  let b := e.body ((e.i.val.wherePredicates ++ e.m.val.wherePredicates).map (ProgramPredicate.applyParameters e.sub))
  let covers ← coverage b.context dict
  return ⟨⟨b, .intro (goalEq.down ▸ e.selects) ⟨_, e.shape.trans (by rw [goalEq.down])⟩
    e.i.property (goalEq.down ▸ e.head) e.m.property e.methodName e.d.property e.definitionId
    e.owner e.range rfl rfl rfl ⟨by rw [e.shape]; exact e.children, by rw [e.shape]; exact design.down⟩ covers.down⟩⟩

end Tests.SelectionHarness
