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

plant_index_dependency Prefix from "fixtures/planted-small.sail.json" hash "6a6bfcb9fecf7a2e7f94c8d946e681923b5801a6bab68749f0ca2d91f7e15754"

solcore_load_project Project from "fixtures/planted-main.sail.json" hash "ea931971edf7399ffb9691236333e8cbe0b4582c3a879a0806f56cf20abf0800"

/-- info: Project passes fault admission -/
#guard_msgs in
#solcore_admission Project

example : Prefix.program.Extends Project.program := Project.extends
example : Solcore.Prove.Determinism.FaultCatalog Project.program := Project.faultCatalog
