import Solcore.Prove.Load

/-! Sparse binders, lexical scope and decoder errors through the library reader. -/

namespace Solcore.Prove.Load.Test

open Lean (Json)
open Frontend.SourceInference

private def assemblyLibrary : D Library :=
  let localWord := json% {k: "let", "local": 0, name: "out", ty: {builtin: "word"}}
  let copy := json% {k: "assembly", body: [
    {k: "assign", names: [{"local": 0, name: "out"}], value: {k: "param", index: 1, name: "w"}}]}
  let nonword := json% {k: "assembly", body: [
    {k: "expr", e: {k: "param", index: 0, name: "flag"}}]}
  let unknown := json% {k: "assembly", body: [
    {k: "expr", e: {k: "call", name: {opcode: "unknown"}, args: []}}]}
  let function (name : String) (body : List Json) := json% {
    name: $(name), typeParams: [], params: [
      {name: "flag", ty: {builtin: "bool"}}, {name: "w", ty: {builtin: "word"}}],
    ret: {builtin: "unit"}, body: $(body)}
  let words := (function "spec:words" [localWord, copy]).setObjVal! "params" (json% [
    {name: "unused", ty: {builtin: "word"}}, {name: "w", ty: {builtin: "word"}}])
  let functions := [function "spec:f" [localWord, copy], words, function "spec:nonword" [nonword],
    function "spec:scope" [json% {k: "block", body: [$(localWord)]}, copy],
    function "spec:decode" [unknown]]
  readLibrary none (json% {format: "solcore.sail/1", library: "spec", hash: "test", adts: [],
    traits: [], impls: [], functions: $(functions), contracts: []})

#guard show Bool from Id.run do
  let .ok library := assemblyLibrary | return false
  let #[(name, definition), (_, words)] := library.definitions | return false
  let some (Node.statement node) := definition.body.source.nodes[1]? | return false
  let some (Node.statement wordNode) := words.body.source.nodes[1]? | return false
  let owner := definition.body.owner
  let w := words.body.owner
  return name == "spec:f" && node.form == .assembly [⟨owner, 1⟩, ⟨owner, 2⟩]
    (.cons (.assign [.source 1] (.var (.source 0))) .nil) &&
    wordNode.form == .assembly [⟨w, 0⟩, ⟨w, 1⟩, ⟨w, 2⟩]
      (.cons (.assign [.source 2] (.var (.source 1))) .nil) &&
    library.waitsForAssembly.map (fun e => (e.name, e.reason)) == #[
      ("spec:nonword", s!"assembly: source binder 0 must have type word (has {reprStr TypeSystem.Ty.bool})"),
      ("spec:scope", "assembly: source binder 2 is out of scope"),
      ("spec:decode", "assembly: body[0].e.name.opcode: unknown opcode unknown")]

end Solcore.Prove.Load.Test
