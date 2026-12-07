import Solcore.Prove.Project.Load
import Solcore.Prove.Std

/-! Plant a fault-admission refusal in typed IR after reading the unchanged ERC20
document. The current writer and loader produce monomorphic initialized lets. -/

open Lean Elab Command
open Solcore.Prove Solcore.Frontend.SourceInference

private def plantBinder : Node → Node
  | .statement n =>
    match n.form with
    | .letDecl b (some init) =>
      if b.name == "msg_sender" then
        .statement { n with form := .letDecl { b with scheme.quantified := [⟨0⟩] } (some init) }
      else .statement n
    | _ => .statement n
  | n => n

elab "plant_admission " id:ident " from " path:str &" hash " hash:str : command => do
  let doc ← Load.readDocument path hash
  let definitions ← doc.library.definitions.mapM fun (name, f) => do
    if name != "main:main.MiniERC20.approve" then return (name, f)
    let body := { f.body with source.nodes := f.body.source.nodes.map plantBinder }
    if let .error e := Load.validateBody body then throwError "{e}"
    return (name, { f with body })
  Project.loadDocument id { doc with library.definitions := definitions }

plant_admission Planted from ".solcore/Sol/main.sail.json"
  hash "3dda22c301598d30bdbc1f504dda000564b6c82a3dc44c45cc43f62c7ff56b15"

run_cmd do
  if (← getEnv).contains `Planted.faultCatalog then
    throwError "unexpected certificate for the planted binder"
