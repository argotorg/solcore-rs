import Solcore.Prove.Load.Test.Reader
import Solcore.Prove.Determinism.Checks

/-! String conversions and first-class intrinsic references in small in-memory SAIL documents. -/

namespace Solcore.Prove.Load.Test.Strings

open Lean (Json toJson)
open Frontend Frontend.SourceInference TypeSystem SourceSemantics

private def adt (name : String) (args : List Json := []) : Json := json% {adt: $(name), args: $(args)}
private def raw := adt stdStringName
private def mem := adt stdMemoryName [raw]
private def err := adt "std:std.Error"
private def word := json% {builtin: "word"}
private def str (target : Json) := json% {trait: {builtin: "Str"}, main: $(target), args: []}
private def builtin (target : Json) := json% {builtin: $(str target)}
private def errorImpl := json% {impl: "std:std.impl#Str<Error>", tyArgs: [], sub: []}

private def literal (target : Json) (via : Option Json) : Json :=
  let e := json% {k: "str", ty: $(target), value: "A\x00é"}
  via.elim e (e.setObjVal! "via" ·)

private def param (ty : Json) := json% {k: "param", name: "s", index: 0, ty: $(ty)}
private def ret (e : Json) := json% {k: "return", value: $(e)}

private def function (name : String) (ty value : Json) := json% {
  name: $(name), typeParams: [], preds: [], params: [], ret: $(ty), body: [$(ret value)]}

private def convert (target operand : Json) := json% {
  k: "call", ty: $(target), args: [$(operand)], callee: {k: "builtin", name: "Str.fromString",
    ty: {fn: {params: [$(raw)], ret: $(target)}}, evidence: $(builtin target)}}

private def document (library : String) (functions : List Json) (adts traits deps : List Json := []) :=
  json% {format: "solcore.sail/1", library: $(library), hash: "test", depends: $(deps),
    adts: $(adts), traits: $(traits), impls: [], functions: $(functions), contracts: []}

private def project (std : Library) (functions : List Json) (adts traits : List Json := []) :=
  readLibrary (some std) (document "sample" functions adts traits
    [json% {library: "std", hash: $(std.hash)}])

/-- The writer keeps the marked function as a value and calls the local through invokable. -/
private def indirect : Json := Id.run do
  let ty := json% {fn: {params: [{comptime: $(raw)}], ret: $(word)}}
  let ref := json% {k: "fn", name: "std:std.keccakLit", ty: $(ty), tyArgs: [], evidence: []}
  let bind := json% {k: "let", name: "f", "local": 0, ty: $(ty), init: $(ref)}
  let call := json% {k: "call", ty: $(word), args: [$(literal raw (some (builtin raw)))],
    callee: {k: "local", name: "f", "local": 0, ty: $(ty)},
    invoke: {builtin: {trait: {builtin: "invokable"}, main: $(ty), args: [$(raw), $(word)]}}}
  return (function "sample:indirect" word call).setObjVal! "body" (json% [$(bind), $(ret call)])

private def bodyOf (lib : Library) (name : String) : D BodyDefinition := do
  let some (_, f) := lib.definitions.find? (·.1 == name) | bad s!"no loaded body for {name}"
  return f.body

private def rawLiteral (e : ExpressionNode) : Bool :=
  e.type == Ty.string && e.form == .stringPrim (.literal [0x41, 0, 0xc3, 0xa9]) [] &&
    e.requirements.isEmpty

private def checkPaths (std : Library) : D Unit := do
  let var := json% {var: 0}
  let sup := json% {trait: "sample:Text", main: $(var), args: []}
  let textTrait := json% {name: "sample:Text", typeParams: ["t"], head: $(sup),
    supers: [$(str var)], methods: []}
  let generic (name : String) (pred via : Json) :=
    ((function name var (literal var (some via))).setObjVal! "typeParams" (json% ["t"])
      ).setObjVal! "preds" (json% [$(pred)])
  let withParam := fun (f : Json) => f.setObjVal! "params" (json% [{name: "s", ty: $(raw)}])
  let shadow := adt "sample:std.string"
  let lib ← project std [
    function "sample:raw" raw (literal raw (some (builtin raw))),
    function "sample:std.keccakLit" raw (literal raw none),
    function "sample:memory" mem (literal mem (some (builtin mem))),
    function "sample:dictionary" err (literal err (some errorImpl)),
    generic "sample:given" (str var) (json% {given: 0}),
    generic "sample:super" sup (json% {super: {of: {given: 0}, index: 0}}),
    withParam (function "sample:identity" raw (convert raw (param raw))),
    (function "sample:shadow" shadow (param shadow)).setObjVal! "params"
      (json% [{name: "s", ty: $(shadow)}]), indirect]
    [json% {name: "sample:std.string", typeParams: [], ctors: []}] [textTrait]
  unless lib.leftOut.isEmpty do bad s!"left out: {repr lib.leftOut}"
  let own : Program := ⟨lib.ownSignatures, lib.definitions.toList.map (·.2), lib.methods.toList.map (·.2)⟩
  unless @Determinism.programOK .withFaults own do bad "the sample string program fails programOK"
  for name in ["sample:raw", "sample:std.keccakLit"] do
    let [.statement _, .expression raw] := (← bodyOf lib name).source.nodes | bad name
    unless rawLiteral raw do bad s!"{name}: wrong bytes"
  let [.statement _, .expression ref] := (← bodyOf lib "sample:identity").source.nodes | bad "identity"
  let .reference "s" (.local _) := ref.form | bad "explicit raw conversion must return its operand"
  let shadowId ← lib.catalog.id .data "sample:std.string"
  unless (← bodyOf lib "sample:shadow").resultType = Ty.nominal shadowId [] do bad "shadowed string type"
  let [.statement _, .expression outer, .expression alloc, .expression bytes] :=
    (← bodyOf lib "sample:memory").source.nodes | bad "memory literal"
  let .constructor ctor [arg] := outer.form | bad "memory constructor"
  let memory ← std.catalog.id .data stdMemoryName
  unless ctor.constructor == ⟨memory, 0⟩ && ctor.payloadTypes == [Ty.word] &&
      ctor.resultType == Ty.nominal memory [Ty.string] && arg == alloc.id && alloc.type == Ty.word &&
      alloc.form == .stringPrim .allocWord [bytes.id] && rawLiteral bytes do bad "memory allocation"
  let strId ← std.catalog.id .trait strName
  let impl ← std.catalog.id .implementation "std:std.impl#Str<Error>"
  for name in ["sample:dictionary", "sample:given", "sample:super"] do
    let body ← bodyOf lib name
    let [.statement _, .expression call, .expression bytes] := body.source.nodes | bad name
    let [row] := body.solvedRequirements | bad s!"{name}: expected one dictionary row"
    let goal : ProgramPredicate := ⟨.declaration strId, body.resultType, []⟩
    let evidence : PredicateEvidence := if name == "sample:dictionary" then
      .implementation (.byImpl goal (.declaration impl) []) else .assumption goal
    unless call.form == .methodCall strId "fromString" [] [bytes.id] && rawLiteral bytes &&
        call.requirements == [row.id] && row.predicate == goal && row.evidence == evidence do bad name
  let body ← bodyOf lib "sample:indirect"
  let [.statement letNode, .expression ref, .statement retNode, .expression call,
    .expression localRef, .expression bytes] := body.source.nodes | bad "indirect node table"
  let .letDecl binder (some init) := letNode.form | bad "indirect let"
  let .reference _ (.declaration inst) := ref.form | bad "first-class reference"
  let [row] := body.solvedRequirements | bad "indirect ledger"
  let invoke ← std.catalog.id .trait invokableName
  let unary ← std.catalog.id .implementation (invokableImplName 1)
  unless init == ref.id && inst.declaration == (← std.catalog.id .function "std:std.keccakLit") &&
      retNode.form == .returnStmt (some call.id) && localRef.form == .reference "f" (.local binder.id) &&
      call.form == .methodCall invoke "invoke" [] [localRef.id, bytes.id] && rawLiteral bytes &&
      call.requirements == [row.id] && row.evidence == .implementation (.byImpl row.predicate
        (.declaration unary) []) do bad "invocation of the stored keccakLit"

private def expectBad {α : Type} (result : D α) (fragments : List String) : D Unit := do
  match result with
  | .error (.bad message) =>
      unless fragments.all (fun fragment => message.contains fragment) do
        bad s!"expected {fragments} in {message}"
  | .error (.form message) => bad s!"expected a malformed SAIL document, got an omission: {message}"
  | .ok _ => bad s!"expected a malformed SAIL document mentioning {fragments}"

private def checkRefusals (f : Fixtures) : D Unit := do
  let failing (ty e : Json) := project f.std [function "sample:bad" ty e]
  for (ty, via) in [(raw, some (builtin mem)), (err, some (builtin err)),
      (raw, some errorImpl), (err, none),
      (raw, some ((builtin raw).setObjVal! "given" (toJson 0))),
      (raw, some (json% {builtin: {trait: {builtin: "Int"}, main: $(word), args: []}})),
      (raw, some (json% {builtin: {trait: {builtin: "Str"}, main: $(raw), args: [$(word)]}}))] do
    expectBad (failing ty (literal ty via)) ["sample:bad", "Str"]
  expectBad (failing (adt stdStringName [word]) (literal raw none)) [stdStringName, "arguments"]
  let operand := param word
  let explicit := convert raw operand
  expectBad (failing raw explicit) ["Str.fromString", "operand"]
  let forged := (function "sample:forged" raw (convert raw (param raw))).setObjVal! "params"
    (json% [{name: "s", ty: $(word)}])
  expectBad (project f.std [forged]) ["sample:forged", "binder"]
  let wrongImpl := json% {name: "sample:badImpl", typeParams: [], preds: [], head: $(str word),
    default: false, methods: [{method: "fromString", "function": "sample:fromString"}]}
  let wrongMethod := (function "sample:fromString" word operand).setObjVal! "params"
    (json% [{name: "s", ty: $(word)}])
  let implDoc := (document "sample" [wrongMethod] [] [] [json% {library: "std", hash: $(f.std.hash)}]
    ).setObjVal! "impls" (json% [$(wrongImpl)])
  expectBad (readLibrary (some f.std) implDoc) ["sample:fromString", "Str.fromString"]
  expectBad (failing raw (explicit.setObjVal! "args" (json% []))) ["Str.fromString", "one"]
  expectBad (failing word ((convert raw (literal raw none)).setObjVal! "ty" word)) ["Str.fromString", "type"]
  let readStd (functions adts : List Json) := readLibrary (some f.prelude) (document "std" functions adts)
  let stringAdt := json% {name: $(stdStringName), typeParams: [], ctors: []}
  expectBad (readStd [] [stringAdt.setObjVal! "typeParams" (json% ["t"])]) [stdStringName]
  expectBad (readStd [] [stringAdt.setObjVal! "ctors" (json% [{name: "text", fields: []}])]) [stdStringName]
  let badMem := json% {name: $(stdMemoryName), typeParams: ["t"], ctors: [{name: "memory", fields: [$(raw)]}]}
  expectBad (readStd [function "std:badMemory" mem (literal mem (some (builtin mem)))] [stringAdt, badMem])
    ["std:badMemory", "memory(word)"]
  let name := "std:std.keccakWordLit"
  let declaration := json% {name: $(name), typeParams: [], preds: [],
    params: [{name: "s", ty: {comptime: $(word)}, comptime: true}], ret: $(word)}
  let marker := declaration.setObjVal! "intrinsic" "keccakWordLit"
  let run (f : Json) := readStd [f] [stringAdt]
  for (key, value) in [
      ("typeParams", json% ["t"]), ("preds", json% [$(str raw)]), ("ret", raw),
      ("ret", json% {comptime: $(word)}), ("params", json% []),
      ("params", json% [{name: "s", ty: $(raw), comptime: true}]),
      ("params", json% [{name: "s", ty: {comptime: $(word)}, comptime: false}])] do
    expectBad (run (marker.setObjVal! key value)) [name, "intrinsic"]
  expectBad (run (marker.setObjVal! "intrinsic" "keccakLit")) [name, "keccakLit"]
  expectBad (run (marker.setObjVal! "intrinsic" "other")) [name, "other"]
  expectBad (run declaration) [name, "marker"]
  expectBad (readLibrary (some f.prelude) (document "other" [marker])) [name, "keccakWordLit"]
  -- A primitive has neither a body nor a refusal of the writer.
  expectBad (run (marker.setObjVal! "body" (json% [$(ret (param word))])))
    [s!"{name} is a compiler primitive and has a body"]
  expectBad (run (marker.setObjVal! "refused" "a form")) [s!"{name} is a compiler primitive and has a refusal"]

#eval show IO Unit from do
  let f ← readFixtures
  if let .error e := checkPaths f.std *> checkRefusals f then throw (IO.userError (reprStr e))

end Solcore.Prove.Load.Test.Strings
