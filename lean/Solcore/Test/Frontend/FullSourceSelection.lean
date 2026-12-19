import Lean
import Solcore.Test.Frontend.FullSourceSelection.Fixture

/-! Inspect the native ledger as well as the observable results in the comparison corpus. -/
namespace Solcore.Test.FullSourceSelection
open Frontend SourceInference TypeSystem

private def checked (text : String) : Except String CheckedProgram :=
  fixture ⟨"main.sol", [⟨"main.sol", text⟩], []⟩

private def ensure (b : Bool) (msg : String) : Except String Unit :=
  unless b do throw msg

private def rows (c : CheckedProgram) (name : String) : Except String (List SolvedRequirement) := do
  let some sig := c.signatures.functions.find? (·.name == name) | throw ("no signature for " ++ name)
  let some f := c.functions.find? (·.declaration == sig.id) | throw ("no body for " ++ name)
  return f.solvedRequirements

private def root (c : CheckedProgram) (e : TypedTraitResolution.Evidence) :
    Option (ProgramImplementationSignature × List TypedTraitResolution.Evidence) := do
  let .byImpl _ (.declaration id) children := e | none
  return (← c.signatures.implementation? id, children)

private def selected (c : CheckedProgram) (name : String) (traitName : String) :
    Except String (ProgramImplementationSignature × List TypedTraitResolution.Evidence) := do
  for r in ← rows c name do
    if let .implementation e := r.evidence then
      if let some (i, cs) := root c e then
        if i.source.value.traitName.value == traitName then return (i, cs)
  throw s!"{name} has no {traitName} evidence"

private def names (c : CheckedProgram) (cs : List TypedTraitResolution.Evidence) : List String :=
  cs.filterMap fun e => (root c e).map (fun (i,_) => i.source.value.traitName.value)

private def checkPremises : Except String Unit := do
  let flag ← checked (include_str "../../../Tests/FullSourceSelection/fixtures/flag/main.sol")
  let (_, [f]) ← selected flag "entry" "Probe" | throw "Probe must carry one Flag"
  ensure ((root flag f).any fun (i,_) => !i.isDefault && i.head.subject == .word)
    "the regular Flag<word> must displace the default"
  let text := include_str "../../../Tests/FullSourceSelection/fixtures/where/main.sol"
  let w ← checked text
  let (q, cs) ← selected w "entry" "Q"
  ensure (q.parameters.length == 2 && names w cs == ["P","Flag"]) "ordered where prerequisites"
  let [p,b] := cs | throw "expected the P and Flag rows"
  ensure (p.goal.subject == .word && p.goal.arguments == [.bool] && b.goal.subject == .bool)
    "the first prerequisite must fix b in the second"
  let loaded ← (loadProgram ⟨"main.sol", [⟨"main.sol", text⟩], []⟩).mapError reprStr
  ensure (match buildSourceProfileSignatures loaded.environment with | .error _ => true | _ => false)
    "the staged compiler profile keeps its head-only declaration check"
  let late ← checked (include_str "../../../Tests/FullSourceSelection/fixtures/late/main.sol")
  let (_, [a,b]) ← selected late "entry" "Q" | throw "expected two ordered premises"
  ensure (a.goal.arguments == [.bool] && b.goal.arguments == [.bool])
    "a later prerequisite must specialize the earlier dictionary"
  let dup ← checked (include_str "../../../Tests/FullSourceSelection/fixtures/duplicate/main.sol")
  let [x,y] ← rows dup "entry" | throw "duplicate declared slots were dropped"
  ensure (x.id != y.id && x.predicate == y.predicate && x.evidence == y.evidence)
    "equal givens must retain both ledger positions"
  let [given] ← rows dup "via" | throw "duplicate-given body must perform one lookup"
  ensure (given.evidence == .assumption given.predicate)
    "the method call must refer to its Tag assumption"
  let own ← checked (include_str "../../../Tests/FullSourceSelection/fixtures/own/main.sol")
  let dispatch := (← rows own "entry").filterMap fun r => match r.evidence with
    | .implementation e => some e | _ => none
  ensure (names own dispatch == ["Probe", "Tag", "Flag"])
    "a dispatched method must carry its class followed by its declared requirements"
  let some method := own.methods.find? (fun m => (own.signatures.implMethod? m.id).any (·.name == "probe"))
    | throw "missing implementation method"
  let [row] := method.checked.solvedRequirements | throw "implementation method lost its own condition"
  ensure (row.evidence == .assumption row.predicate &&
    (row.predicate.trait.declaration?.bind own.signatures.trait?).any (·.name == "Flag"))
    "the implementation body must use its declared Flag given"
  let ordered ← checked (include_str "../../../Tests/FullSourceSelection/fixtures/ordered/main.sol")
  let (_, [leaf,implied,header]) ← selected ordered "entry" "Probe" | throw "lost a superclass position"
  let some (_, [nested]) := root ordered leaf | throw "Leaf has no Root child"
  ensure (nested == implied && implied == header)
    "closed written premises then head supers, including the repeated Root"
  let (_, [nested]) ← selected ordered "projected" "Leaf" | throw "no Leaf superclass"
  let some r := (← rows ordered "projected").find? (fun r => r.evidence == .implementation nested)
    | throw "the function reference did not project its Leaf dictionary"
  ensure (r.predicate == nested.goal) "projection changed the goal"

private def checkScopes : Except String Unit := do
  let base := include_str "../../../Tests/FullSourceSelection/fixtures/extension/base.sol"
  let ext := include_str "../../../Tests/FullSourceSelection/fixtures/extension/main.sol"
  let old ← fixture ⟨"base.sol", [⟨"base.sol", base⟩], []⟩
  let new ← fixture ⟨"main.sol", [⟨"base.sol", base⟩, ⟨"main.sol", ext⟩], []⟩ (some "base.sol")
  let (_, [written,header]) ← selected new "entry" "Probe" | throw "extension lost the written or header slot"
  ensure (written == header && (root new written).any (fun (i,_) => !i.isDefault))
    "the designated primary must use the extension's regular Flag"
  let some m := new.methods.find? (fun m => old.methods.any (·.id == m.id))
    | throw "missing a checked method from the prefix"
  ensure (m.headerRules == old.signatures.resolutionRules && m.headerRules != new.signatures.resolutionRules)
    "an extension must preserve the original method header"
  let table := FullSourceEvidence.scope new.environment new.signatures
  let some (special,_) := root new written | throw "expected the project's Flag"
  ensure (!(table.visible m.id.implementation.moduleId).contains special.implRule &&
    (table.visible special.id.moduleId).contains special.implRule) "instances escaped their import closure"
  let reexport ← fixture ⟨"main.sol", [
    ⟨"defs.sol", include_str "../../../Tests/FullSourceSelection/fixtures/reexport/defs.sol"⟩,
    ⟨"via.sol", include_str "../../../Tests/FullSourceSelection/fixtures/reexport/via.sol"⟩,
    ⟨"main.sol", include_str "../../../Tests/FullSourceSelection/fixtures/reexport/main.sol"⟩], []⟩
  let (chosen,_) ← selected reexport "entry" "Flag"
  ensure (chosen.id.moduleId.path.render == "defs") "re-export lost the instance's defining identity"

private def checkDefaults : Except String Unit := do
  let d ← checked (include_str "../../../Tests/FullSourceSelection/fixtures/default/main.sol")
  let (regular, cs) ← selected d "wordBox" "T"
  let (fallback, _) ← selected d "plain" "T"
  ensure (!regular.isDefault && names d cs == ["Q"] && fallback.isDefault) "default precedence"
  for (text, reason) in [
      (include_str "../../../Tests/FullSourceSelection/fixtures/default-fail/main.sol","noTraitImplementation"),
      (include_str "../../../Tests/FullSourceSelection/fixtures/no-pragma/main.sol","implementationParameterNotInHead"),
      (include_str "../../../Tests/FullSourceSelection/fixtures/ambiguous/main.sol","inconclusiveTrait"),
      (include_str "../../../Tests/FullSourceSelection/fixtures/unconstrained/main.sol","inconclusiveTrait")] do
    let .error msg := checked text | throw s!"expected {reason} refusal"
    ensure (msg.contains reason) s!"expected {reason}, got {msg}"

/-- The ledger row of trait `traitName` in the method `name` of the implementation of
`implementationTrait` that `which` picks. -/
private def methodRow (c : CheckedProgram) (implementationTrait name traitName : String)
    (which : ProgramImplementationSignature → Bool) : Except String SolvedRequirement := do
  let some m := c.methods.find? fun m =>
      (c.signatures.implMethod? m.id).any (·.name == name) &&
      (c.signatures.implementation? m.id.implementation).any fun i =>
        i.source.value.traitName.value == implementationTrait && which i
    | throw s!"no method {implementationTrait}.{name}"
  let some row := m.checked.solvedRequirements.find? fun r =>
      (r.predicate.trait.declaration?.bind c.signatures.trait?).any (·.name == traitName)
    | throw s!"{implementationTrait}.{name} has no {traitName} row"
  return row

/-- A superclass of an implementation's head that its `where` list does not state, or a superclass
of one, takes the implementation that the declaration check finds, as the Rust compiler takes it
from the implementation (`super` of the `impl`); an implementation's own predicate stays a given. -/
private def checkHeadPredicates : Except String Unit := do
  let c ← checked (include_str "../../../Tests/FullSourceSelection/fixtures/head/main.sol")
  let concrete := fun (i : ProgramImplementationSignature) => i.parameters.isEmpty
  let generic := fun (i : ProgramImplementationSignature) => !i.parameters.isEmpty
  let .implementation wide := (← methodRow c "Shape" "wide" "Order" concrete).evidence
    | throw "Shape<Pair>.wide took Order<Pair> as a given"
  let some (order, [same]) := root c wide | throw "Order<Pair> is not by its implementation"
  ensure (order.source.value.traitName.value == "Order" && names c [same] == ["Same"])
    "Order<Pair> must be impl Order<Pair> over impl Same<Pair>"
  let .implementation even := (← methodRow c "Shape" "even" "Same" concrete).evidence
    | throw "Shape<Pair>.even took Same<Pair> as a given"
  ensure (names c [even] == ["Same"]) "Same<Pair> must be impl Same<Pair>"
  let .implementation boxed := (← methodRow c "Shape" "wide" "Order" generic).evidence
    | throw "Shape<Box<a>>.wide took Order<Box<a>> as a given"
  let some (_, given :: _) := root c boxed | throw "Order<Box<a>> is not by its implementation"
  ensure (given matches .byAssumption _) "Order<Box<a>> must rest on the given Order<a>"
  let .implementation evenBoxed := (← methodRow c "Shape" "even" "Same" generic).evidence
    | throw "Shape<Box<a>>.even took Same<Box<a>> as a given"
  ensure (names c [evenBoxed] == ["Same"]) "Same<Box<a>> must be impl Same<Box<a>>"
  let own ← methodRow c "Mark" "marked" "Order" fun _ => true
  ensure (own.evidence == .assumption own.predicate) "Mark's own Order<a> must stay a given"

run_cmd
  if let .error msg := checkPremises *> checkScopes *> checkDefaults *> checkHeadPredicates then
    throwError "{msg}"

end Solcore.Test.FullSourceSelection
