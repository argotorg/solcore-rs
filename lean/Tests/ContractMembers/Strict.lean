import Solcore.Frontend.Prepared
import Solcore.Frontend.StandardReach

/-! Exercise the strict public entry with a closed module and a forward member call. -/

open Solcore Solcore.Frontend Solcore.Frontend.Prepared
private def get {α ε : Type} [Repr ε] (x : Except ε α) : IO α := IO.ofExcept (x.mapError reprStr)

def main : IO Unit := do
  let text := "pragma solcore; function choose() returns(word) { return 9; }
    contract C { function main() public returns(word) { return choose(); }
    function choose() returns(word) { return 21; } }"
  let ws ← get (Workspace.validate ⟨"main.sol", [⟨"main.sol", text⟩], []⟩)
  let [wf] := ws.files | throw (IO.userError "source")
  let file ← get (StandardReach.parseWithin wf)
  let env := {← get (buildProgramEnvironment [file]) with profile := .fullSource}
  let [mod] := env.modules | throw (IO.userError "module")
  let m ← get (prepareModule mod)
  let some contract := m.declarations.find? (·.path == ["C"]) | throw (IO.userError "contract")
  let .contract _ runtime := contract.head | throw (IO.userError "runtime")
  let members ← get (Contract.check m env contract.origin.key)
  let body ← get (m.checkWritten env runtime)
  let some callee := members.find? (·.member.path == ["C", "choose"]) | throw (IO.userError "callee")
  unless body.typedBody.nodes.any (fun
    | .expression {form := .reference _ (.declaration f), ..} => f.declaration == callee.member.id
    | _ => false) do throw (IO.userError "forward call selected the enclosing function")
  let obligations ← get <| m.checkBodies fun _ d _ => m.checkWritten env d.origin.key
  unless obligations.length == members.length + 1 do throw (IO.userError "omitted body")
