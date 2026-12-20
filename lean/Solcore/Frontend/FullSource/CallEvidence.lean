import Solcore.Frontend.SourceInference.Resolution

/-! Evidence for the closure of the declared predicates of a function or method
call. Select each written dictionary once and project its superclass slots. -/
namespace Solcore.Frontend.FullSourceEvidence
open SourceInference

private structure Projection where
  fromRow : RequirementId
  toRow : RequirementId
  count : Nat
  index : Nat

private def projections (traits : List ProgramTraitSignature) (ids : List RequirementId)
    (closed : List ProgramPredicate) (written : Nat) : List Projection := Id.run do
  let mut earlier := []
  let mut result := []
  for ((row, goal), i) in (ids.zip closed).zipIdx do
    if i ≥ written then
      if let some projection := earlier.findSome? (fun (id, p) => do
        let supers := superclassPredicatesIn traits p
        let j ← supers.idxOf? goal
        return ({fromRow := id, toRow := row, count := supers.length, index := j} : Projection)) then
        result := projection :: result
    earlier := earlier ++ [(row, goal)]
  return result.reverse

private def methodProjections (s : ProgramSignatures) (raw : List Requirement)
    (methodName : String) (ids : List RequirementId) : List Projection := Id.run do
  let primary :: own := ids | return []
  let some req := raw.find? (·.id == primary) | return []
  let some owner := req.predicate.trait.declaration? | return []
  let some tr := s.trait? owner | return []
  let some m := tr.methods.find? (·.name == methodName) | return []
  return projections s.traits own m.wherePredicates m.declaredWherePredicates.length

private def callProjections (s : ProgramSignatures) (raw : List Requirement)
    (node : ExpressionNode) : List Projection := Id.run do
  let coercions := node.coercions.flatMap (·.requirements)
  let own := node.requirements.filter (!coercions.contains ·)
  let method := fun name => methodProjections s raw name own
  let atCall := match node.form with
    | .call _ _ (.declaration inst) | .reference _ (.declaration inst) =>
      match s.functions.find? (·.id == inst.declaration) with
      | some f => projections s.traits own f.scheme.predicates f.declaredPredicates.length
      | none => []
    | .methodCall _ name _ _ => method name
    | .binary _ op _ => match Detail.binaryOperatorDispatch op with
      | .traitMethod _ name => method name | .function _ => []
    | .unary op _ => match Detail.unaryOperatorDispatch op with
      | .traitMethod _ name => method name | .function _ => []
    | _ => []
  return atCall ++ node.coercions.flatMap (fun c => methodProjections s raw "coerce" c.requirements)

private def projected (context : Context) (state : State) (p : Projection) (g : ProgramPredicate) :
    PredicateEvidence → Option PredicateEvidence
  | .implementation (.byImpl _ _ children) => do
    let chosen ← children[children.length - p.count + p.index]?
    guard (chosen.goal == g)
    match chosen with
    | .byAssumption given => return .assumption given
    | tree => return .implementation tree
  | .assumption _ | .implementation (.byAssumption _) =>
    if state.localSchemeAssumptions.contains p.toRow || Detail.requirementAssumption? context state g then
      some (.assumption g)
    else none

/-- The original ledger order and occurrence ownership are preserved. A slot
introduced by superclass closure takes its parent's proof even if a fresh
search in the caller would choose another implementation. Every other row, in
ledger order, takes `solveRows`: the ordinary solver unless a caller supplies
its own (the prelude's callable dictionaries). -/
def solveCallRequirements (context : Context) (state : State) (source : TypedSource)
    (solveRows : Context → State → List Requirement → Except Error (List SolvedRequirement) :=
      Detail.solveRequirements) :
    Except Error (List SolvedRequirement) := do
  let links := source.nodes.flatMap fun
    | .expression e => callProjections context.signatures state.requirements e
    | .statement _ => []
  if links.isEmpty then return ← solveRows context state state.requirements
  let mut solved : List SolvedRequirement :=
    (← solveRows context state (state.requirements.filter fun r => !links.any (·.toRow == r.id))).reverse
  for link in links do
    let some parent := solved.find? (·.id == link.fromRow) | throw (.missingRequirementLedgerRow link.fromRow)
    let some raw := state.requirements.find? (·.id == link.toRow) | throw (.missingRequirementLedgerRow link.toRow)
    let g := Detail.applyPredicate state raw.predicate
    let some evidence := projected context state link g parent.evidence | throw (.noTraitImplementation g)
    solved := ⟨raw.id, g, evidence⟩ :: solved
  state.requirements.mapM fun r => do
    let some row := solved.find? (·.id == r.id) | throw (.missingRequirementLedgerRow r.id)
    return row

end Solcore.Frontend.FullSourceEvidence
