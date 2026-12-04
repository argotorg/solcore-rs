import Solcore.Prove.Project.Load

/-! A project whose dependency contains a raw index still loads. Its diagnosis
identifies the dependency body, including after an ordinary uncertified load. -/

open Lean Elab Command
open Solcore.Prove.Load Solcore.Frontend.SourceInference

private def rawIndex : Node → Node
  | .expression n =>
    match n.form with
    | .call callee [arg] _ => .expression { n with form := .index callee arg }
    | _ => .expression n
  | n => n

elab "plant_index_dependency " id:ident " from " path:str &" hash " hash:str : command => do
  let doc ← readDocument path hash
  let definitions ← doc.library.definitions.mapM fun (name, f) => do
    let body := { f.body with source.nodes := f.body.source.nodes.map rawIndex }
    if let .error e := validateBody body then throwError "{e}"
    return (name, { f with body })
  ({ doc with library.definitions := definitions } : Document).register id

plant_index_dependency Prefix from "fixtures/planted-small.k.json" hash "planted-small"

/-- warning: Project has no fault catalog: std:t.f, occurrence 1: faultFormOK failed on index (raw indexing) -/
#guard_msgs in
set_option warningAsError false in
solcore_load_project Project from "fixtures/planted-main.k.json" hash "planted-main"

/-- info: Project has no fault catalog: std:t.f, occurrence 1: faultFormOK failed on index (raw indexing) -/
#guard_msgs in
#solcore_admission Project

example : Prefix.program.Extends Project.program := Project.extends

run_cmd do
  if (← getEnv).contains `Project.faultCatalog then throwError "unexpected certificate for Project"
