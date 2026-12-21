import Solcore.Prove.Load.Test.Reader

namespace Solcore.Prove.Load.Test
open Frontend.SourceInference SourceSemantics

/-- Reconstruct facts from the finished tables, without access to the reader's state. -/
private def checkAnnotations (name : String) (body : BodyDefinition) : IO Unit := do
  let mut seen := #[]
  for node in body.source.nodes.reverse do
    if let .statement s := node then
      let some facts := statementFacts? body.resultType
          (fun e => (body.source.lookupExpression? e).map (·.type))
          (fun id => (seen.find? (fun pair => pair.1 == id)).map Prod.snd) s.form
        | throw <| IO.userError s!"{name} has missing child facts at {s.id.occurrence.index}"
      unless facts.type == s.type do
        throw <| IO.userError s!"{name} statement {s.id.occurrence.index}: expected {repr facts.type}, got {repr s.type}"
      seen := seen.push (s.id, facts)

-- The statement grammar also permits a value without a trailing semicolon.
-- Exercise it directly, including a block and a branch with only one returning arm.
section
variable (e : ExpressionId) (s : StatementId) (child : StatementFacts)

private def annotation (form : StatementForm) (child : StatementFacts) :=
  (statementFacts? .bool (fun _ => some .word) (fun _ => some child) form).map (·.type)

example : annotation (.expression e false) child = some .word := rfl
example : annotation (.expression e true) child = some .unit := rfl
example : annotation (.returnStmt none) child = some .bool := rfl
example : annotation (.block [s]) ⟨.word, true, false, .ordinary .word⟩ = some .word := rfl
example : annotation (.ifThen e [s] (some [])) ⟨.bool, true, true, .returned⟩ = some .unit := rfl
example : annotation (.ifThen e [s] (some [s])) ⟨.bool, true, true, .returned⟩ = some .bool := rfl

end

#eval show IO Unit from do
  let f ← readFixtures
  let json ← readDocument
    (documentPath% "../../../../../crates/driver/tests/fixtures/sail/returning/main.sail.json")
  let returning ← IO.ofExcept ((readLibrary (some f.std) json).mapError reprStr)
  for (_, lib) in f.libraries ++ [("returning", returning)] do
    for (name, fn) in lib.definitions do checkAnnotations name fn.body
    for (name, m) in lib.methods do checkAnnotations name m.body

end Solcore.Prove.Load.Test
