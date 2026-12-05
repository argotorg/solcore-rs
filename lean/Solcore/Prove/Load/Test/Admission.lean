import Solcore.Prove.Project.Load

/-! A project whose dependency contains a raw index still loads. Its certificate
checks that dependency even after an ordinary uncertified load. -/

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

plant_index_dependency Prefix from "fixtures/planted-small.sail.json" hash "planted-small"

solcore_load_project Project from "fixtures/planted-main.sail.json" hash "planted-main"

/-- info: Project passes fault admission -/
#guard_msgs in
#solcore_admission Project

example : Prefix.program.Extends Project.program := Project.extends
example : Solcore.Prove.Determinism.FaultCatalog Project.program := Project.faultCatalog
