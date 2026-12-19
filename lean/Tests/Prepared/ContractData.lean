import Solcore.Prove.Load.SourcePrelude.Native

/-! Check the contract fragment that source publication appends to the project. -/

open Solcore Solcore.Frontend Solcore.Frontend.SourceInference Solcore.TypeSystem
open Solcore.Prove.Load.SourcePrelude

private def preparedDir : System.FilePath :=
  let file := System.FilePath.mk (by_elab return Lean.mkStrLit (← Lean.getFileName))
  file.parent.getD "."

private def published (std : CheckedProgram) (fixture : String) : IO Contracts.Part := do
  let root := preparedDir / "fixtures/contract-data"
  let dir := root / fixture
  let raw ← StandardWorkspace.readProject dir (dir / "main.sol")
  let (ws, project) ← IO.ofExcept ((StandardWorkspace.loadOwn raw).mapError reprStr)
  let part ← IO.ofExcept ((FullSourceChecking.checkProject std project ws.entry.toModuleId).mapError reprStr)
  IO.ofExcept (Contracts.ofChecked (part.extend std) part.modules part.contracts)

private def body (part : Contracts.Part) (name : String) : IO CheckedFunction := do
  let some s := part.functions.find? (·.name == name) | throw (.userError s!"missing {name}")
  let some f := part.bodies.find? (·.declaration == s.id) | throw (.userError s!"no body for {name}")
  return f

private def checkCalls (part : Contracts.Part) (caller callee : String)
    (args : Resolved.DeclarationId → List Ty) : IO Unit := do
  let f ← body part caller
  let target ← body part callee
  let mut seen := #[]
  for n in f.typedBody.nodes do
    let .expression e := n | continue
    match e.form with
    | .reference _ (.declaration i) | .call _ _ (.declaration i) =>
      if i.declaration == target.declaration then
        unless i.parameterSubstitution.map Prod.snd == args f.declaration do
          throw (.userError s!"{caller} to {callee}: {repr i.parameterSubstitution}")
        seen := seen.push i.type
    | _ => pure ()
  unless seen.size == 2 && seen[0]? == seen[1]? do throw (.userError s!"reference and call of {callee}")

def main : IO Unit := do
  let files ← StandardWorkspace.readStandard (preparedDir / "../../../std")
  let lib ← IO.ofExcept ((StandardWorkspace.prepareStandard files).mapError reprStr)
  let (env, root) ← IO.ofExcept lib.environment
  let std ← IO.ofExcept ((FullSourceChecking.checkEnvironment env root).mapError reprStr)
  let part ← published std "applications"
  let some h := part.dataTypes.find? (·.name == "C.Holder") | throw (.userError "local Holder")
  let some c := part.dataTypes.find? (·.name == "C.Chain") | throw (.userError "local Chain")
  let t := fun (id : Resolved.DeclarationId) => Ty.parameter ⟨id, 0⟩
  let next := Ty.nominal h.id [t c.id, Ty.nominal c.id [t c.id]]
  unless h.parameters.length == 2 && c.parameters.length == 1 &&
      (c.constructors[1]?.map (·.payloadTypes)) == some [next] do throw (.userError "nested arguments")
  checkCalls part "C.twice" "C.make" (fun id => [t id])
  checkCalls part "C.fromWord" "C.make" (fun _ => [.word])
  let f ← body part "C.fromWord"
  let make ← body part "C.make"
  let result := Ty.nominal h.id [t f.declaration, .word]
  let mut checked := false
  for n in f.typedBody.nodes do
    match n with
    | .expression {form := .call _ _ (.declaration i), type := ty, ..} =>
      if i.declaration == make.declaration then
        unless i.type == .function .word (.nominal h.id [.word, .word]) && ty == result do
          throw (.userError "the reference instantiates the declaration, the call uses its enclosing slot")
        checked := true
    | .statement {form := .letDecl b _, ..} =>
      unless b.scheme.body == result do throw (.userError "binding type")
    | _ => pure ()
  unless checked do throw (.userError "missing instantiated result")
  let owners ← published std "both"
  let some both := owners.dataTypes.find? (·.name == "Both.Holder") | throw (.userError "Both.Holder")
  let some plain := owners.dataTypes.find? (·.name == "Plain.Holder") | throw (.userError "Plain.Holder")
  let some first := owners.functions.find? (·.name == "Both.first") | throw (.userError "Both.first")
  let args := (List.range 3).map fun i => Ty.parameter ⟨first.id, i⟩
  unless both.parameters.length == 3 && plain.parameters.length == 1 &&
      first.parameterTypes == [Ty.nominal both.id args] && first.returnTypes == [t first.id] &&
      owners.dataTypes.any (·.name == "C.Holder") do throw (.userError "two enclosing slots and one local slot")
  let phantom ← published std "phantom"
  checkCalls phantom "Box.main" "Box.get" (fun id => [t id])
  let closed ← published std "closed"
  let helper ← body closed "C.z.ref"
  unless closed.contracts.length == 1 && closed.leftOut.isEmpty &&
      closed.functions.any (fun s => s.id == helper.declaration && s.scheme.parameters.isEmpty) do
    throw (.userError "closed generic layout")
  checkCalls closed "C.get" "C.z.ref" (fun _ => [])
  for fixture in ["plain", "module"] do
    let ok ← published std fixture
    unless ok.contracts.length == 1 && ok.leftOut.isEmpty do throw (.userError fixture)
  for fixture in ["access", "shadow"] do
    let omitted ← published std fixture
    let absent := if fixture == "access" then ["C.get", "C.put", "C.constructor"] else []
    let reason := "refused by the writer: a field of a contract with type parameters"
    unless omitted.contracts.isEmpty && omitted.leftOut.length == absent.length + 1 &&
        omitted.leftOut.any (fun o => o.name == "main:main.C" && o.what == "contract" && o.reason == reason) &&
        !omitted.functions.any (fun s => s.name.endsWith ".ref") do throw (.userError fixture)
    for name in absent do
      let some s := omitted.functions.find? (·.name == name) | throw (.userError name)
      unless !omitted.bodies.any (·.declaration == s.id) && omitted.leftOut.any (fun o =>
          o.name == "main:main." ++ name && o.what == "body" && o.reason == reason) do
        throw (.userError name)
    let _ ← body omitted "C.main"
    if fixture == "access" then
      let _ ← body omitted "C.via"
      let _ ← body omitted "C.shadow"
      pure ()
