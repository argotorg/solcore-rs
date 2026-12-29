import Solcore.Prove.Load
import Solcore.Prove.Load.Test.Reader

/-!
# A document the writer does not write is refused

Edited documents, each refused with the message of the check it fails. `fixtures/edited` holds a
document from the Rust compiler (`honest`: a trait `Kind` with impls at `word` and `bool`, and
`check(x: word)` calling `Kind.test(x)`), copies of it edited by hand, and a std-like document
whose compiler primitive `keccakWordLit` has a body. The structural checks run `readLibrary` on
the honest document with one edit each; the digest checks run the load commands.
-/

namespace Solcore.Prove.Load.Test.DocumentChecks

open Lean (Json)

private def expectBad {α : Type} (what : String) (result : D α) (message : String) : IO Unit :=
  match result with
  | .error (.bad found) =>
      unless found == message do
        throw (.userError s!"{what}: expected «{message}», got «{found}»")
  | .error (.form found) => throw (.userError s!"{what}: expected a refusal, got an omission: {found}")
  | .ok _ => throw (.userError s!"{what}: accepted")

private def entries (json : Json) (key : String) : Array Json :=
  (json.getObjValAs? (Array Json) key).toOption.getD #[]

/-- `json` with the entry of `key` named `name` changed by `edit`. -/
private def editEntry (json : Json) (key name : String) (edit : Json → Json) : Json :=
  json.setObjVal! key (.arr ((entries json key).map fun entry =>
    if (entry.getObjValAs? String "name").toOption == some name then edit entry else entry))

private def contract (methods fields : List Json) : Json :=
  Json.mkObj [("name", "main:main.C"), ("deploy", "main:main.identity"),
    ("runtime", "main:main.main"), ("methods", .arr methods.toArray), ("fields", .arr fields.toArray)]

private def method (signature selector : String) : Json :=
  Json.mkObj [("name", "go"), ("function", "main:main.identity"), ("selector", selector),
    ("signature", signature), ("payable", false)]

private def field (name : String) : Json :=
  Json.mkObj [("name", name), ("ref", "main:main.identity"), ("ty", Json.mkObj [("builtin", "word")])]

#eval show IO Unit from do
  let prelude ← IO.ofExcept (readPrelude.mapError reprStr)
  let honest ← readDocument (documentPath% "fixtures/edited/honest.sail.json")
  let read := readLibrary (some prelude)
  -- The Rust compiler's document loads with a contract of the writer's form.
  let go := method "go()" (selectorOf "go()")
  unless selectorOf "transfer(address,uint256)" == "0xa9059cbb" do throw (.userError "selector")
  let withContract := honest.setObjVal! "contracts" (.arr #[contract [go] [field "x"]])
  let .ok _ := read withContract | throw (.userError "the honest document is refused")
  -- The first declaration refers to itself and to a later declaration. Both capture t.
  let holder := "main:main.C.Holder"
  let chain := "main:main.C.Chain"
  let word := json% {builtin: "word"}
  let t := json% {var: 0}
  let app (name : String) (args : List Json) := json% {adt: $(name), args: $(args)}
  let chainTy := app chain [t]
  let holderDecl := json% {name: $(holder), typeParams: ["t", "a"],
    ctors: [{name: "Hold", fields: [$(t)]}]}
  let withData (args : List Json) :=
    let next := app holder args
    let decl := json% {name: $(chain), typeParams: ["t"],
      ctors: [{name: "End", fields: []}, {name: "Next", fields: [$(next)]}]}
    honest.setObjVal! "adts" (.arr #[decl, holderDecl])
  let .ok localLib := read (withData [t, chainTy]) | throw (.userError "nested captured type")
  for args in [[chainTy], [t, t, chainTy]] do
    expectBad "captured argument count" (read (withData args))
      s!"{chain}: the adt {holder} takes 2 type arguments, got {args.length}"
  -- In a constructor call the reader reconstructs the callee from the result.
  -- Its written type still has to apply the ADT to all of its arguments.
  let short := app holder [word]
  let ctor := json% {k: "ctor", name: "Hold", adt: $(holder), index: 0,
    ty: {fn: {params: [$(word)], ret: $(short)}}}
  let full := app holder [word, word]
  let call := json% {k: "call", callee: $(ctor), ty: $(full),
    args: [{k: "param", index: 0, name: "x", ty: $(word)}]}
  let build := json% {name: "main:main.C.build", typeParams: [], preds: [], ret: $(full),
    params: [{name: "x", ty: $(word)}], body: [{k: "return", value: $(call)}]}
  let malformed := ((withData [t, chainTy]).setObjVal! "functions" (.arr #[build])).setObjVal! "impls" (.arr #[])
  expectBad "constructor callee" (read malformed)
    s!"main:main.C.build: the adt {holder} takes 2 type arguments, got 1"
  let imported := json% {format: "solcore.sail/1", library: "consumer", hash: "test", sources: [],
    depends: [{library: "main", hash: $(localLib.hash)}], traits: [], impls: [], contracts: [],
    functions: [], adts: [{name: "consumer:use.Value", typeParams: [],
      ctors: [{name: "Value", fields: [$(app holder [word])]}]}]}
  expectBad "imported argument count" (readLibrary (some localLib) imported)
    s!"consumer:use.Value: the adt {holder} takes 2 type arguments, got 1"
  -- The reference instantiates the captured slot with word, independently of the caller.
  let make := "main:main.C.make"
  let result := app holder [t, word]
  let why := "a field of a contract with type parameters"
  let makeDecl := json% {name: $(make), typeParams: ["t"], preds: [],
    params: [{name: "x", ty: $(t), comptime: false}], ret: $(result), refused: $(why)}
  let refTy := json% {fn: {params: [$(word)], ret: $(app holder [word, word])}}
  let reference := json% {k: "fn", name: $(make), ty: $(refTy), evidence: []}
  let withFunction (ref : Json) :=
    let useRow := json% {name: "main:main.C.use", typeParams: ["t"], preds: [], params: [],
      ret: $(refTy), body: [{k: "return", value: $(ref)}]}
    ((withData [t, chainTy]).setObjVal! "functions" (.arr #[makeDecl, useRow])).setObjVal! "impls" (.arr #[])
  let withReference (args : List Json) :=
    withFunction (reference.setObjVal! "tyArgs" (.arr args.toArray))
  let .ok inferred := read (withFunction reference) | throw (.userError "inferred reference")
  unless inferred.definitions.any (·.1 == "main:main.C.use") do
    throw (.userError "omitted type arguments are inferred from the function type")
  let refused := json% {name: "main:main.C", refused: $(why), methods: []}
  let .ok used := read ((withReference [word]).setObjVal! "contracts" (.arr #[refused])) | throw (.userError "instantiated local result")
  unless used.definitions.any (·.1 == "main:main.C.use") do throw (.userError "missing reference")
  unless used.contracts.isEmpty && used.functions.any (·.1 == make) &&
      used.ids.any (·.1 == "main:main.C") && !used.definitions.any (·.1 == make) do
    throw (.userError "a refusal lost an identity or retained a body")
  for (name, what) in [("main:main.C", "contract"), (make, "body")] do
    unless used.leftOut.any (fun o => o.name == name && o.what == what &&
        o.reason == "refused by the writer: " ++ why) do throw (.userError "layout refusal")
  for args in [[], [word, word]] do
    expectBad "explicit function argument count" (read (withReference args))
      s!"main:main.C.use: a use of C.make states {args.length} type arguments, expected 1"
  expectBad "conflicting function argument" (read (withReference [t]))
    "main:main.C.use: a use of C.make states a type argument its type does not have"
  -- A row with a body and a refusal.
  expectBad "body and refusal" (read (editEntry honest "functions" "main:main.main"
      (·.setObjVal! "refused" "a form")))
    "main:main.main has both a body and a refusal"
  -- A method call whose evidence is of an impl at another type than its argument.
  let text ← IO.FS.readFile (documentPath% "fixtures/edited/honest.sail.json")
  let wrongEvidence ← IO.ofExcept (Json.parse (text.replace "\"impl\":\"main:main.impl#Kind<word>\""
    "\"impl\":\"main:main.impl#Kind<bool>\""))
  expectBad "evidence" (read wrongEvidence)
    "main:main.check: a call of main:main.Kind.test is not of the method's types at its evidence's"
  -- Traits and impls.
  let twice := editEntry honest "traits" "main:main.Kind" fun t =>
    t.setObjVal! "methods" (.arr ((entries t "methods") ++ entries t "methods"))
  expectBad "trait methods" (read twice) "main:main.Kind: the trait main:main.Kind has two methods named test"
  let noMethod := editEntry honest "impls" "main:main.impl#Kind<word>" (·.setObjVal! "methods" (.arr #[]))
  expectBad "impl methods" (read noMethod)
    "main:main.impl#Kind<word>: the impl main:main.impl#Kind<word> has no method test of its trait"
  let doubled := editEntry honest "impls" "main:main.impl#Kind<word>" fun i =>
    i.setObjVal! "methods" (.arr ((entries i "methods") ++ entries i "methods"))
  expectBad "impl methods twice" (read doubled)
    "main:main.impl#Kind<word>: the impl main:main.impl#Kind<word> lists the method test twice"
  let supers := editEntry honest "impls" "main:main.impl#Kind<word>"
    (·.setObjVal! "supers" (.arr #[Json.mkObj [("given", (999 : Nat))]]))
  expectBad "supers" (read supers)
    "main:main.impl#Kind<word>: the impl main:main.impl#Kind<word> has 1 pieces of superclass \
      evidence, and its trait 0 superclasses"
  -- Contracts.
  let ofContract (c : Json) := read (honest.setObjVal! "contracts" (.arr #[c]))
  expectBad "selector" (ofContract (contract [method "go()" "0x00000000"] []))
    s!"main:main.C: the selector of go() is {selectorOf "go()"}, not 0x00000000"
  expectBad "selectors" (ofContract (contract [go, go] []))
    s!"main:main.C: two of its methods have the selector {selectorOf "go()"}"
  expectBad "fields" (ofContract (contract [] [field "x", field "x"]))
    "main:main.C: two of its fields are named x"
  expectBad "runtime" (ofContract ((contract [] []).setObjVal! "runtime" "main:main.run"))
    "main:main.C: its runtime main:main.run is no function of the document"
  -- The hand-edited document: its first fault is a function with a body and a refusal.
  let metadata ← readDocument (documentPath% "fixtures/edited/metadata.sail.json")
  expectBad "metadata" (read metadata) "main:main.main has both a body and a refusal"
  -- The edited document read without its digest: its evidence is not at its argument's type.
  let edited ← readDocument (documentPath% "fixtures/edited/edited.sail.json")
  expectBad "edited" (read edited)
    "main:main.check: a call of main:main.Kind.test is not of the method's types at its evidence's"

/-! A document edited after its digest was stated is refused. -/

/--
error: fixtures/edited/edited.sail.json: the document's digest is 538c80a8a6fdb96bd8c4c4c41d07d876c5b78f77cd47bf07592a838e51eae65a; its header states a79ff8988635c646953e1be58b10a49b3fd56582b1cf7acda714d2cc75f2c016
-/
#guard_msgs in
solcore_load Edited from "fixtures/edited/edited.sail.json"
  hash "a79ff8988635c646953e1be58b10a49b3fd56582b1cf7acda714d2cc75f2c016"

/-- error: fixtures/edited/primitive.sail.json: std:std.keccakWordLit is a compiler primitive and has a body -/
#guard_msgs in
solcore_load Primitive from "fixtures/edited/primitive.sail.json"
  hash "aed986d831f166597485fd2717a1b89f44825d7429fec697b38c22403d8ab5b4"

/-! A later document's labels get the loaded program from the registered text, even when
the document's directory does not exist. -/

open Lean Elab Command

local elab "check_label_program " id:ident " from " path:str &" hash " hash:str
    changed:(&" with_other_text")? : command =>
  withoutModifyingEnv do
    let doc ← Load.readDocument path hash
    let missing : System.FilePath := documentPath% "fixtures/edited/missing"
    if ← missing.pathExists then throwError "expected {missing} to be absent"
    let doc := { doc with directory := some missing }
    if changed.isSome then
      let text ← IO.FS.readFile (documentPath% "fixtures/edited/reread.sail.json")
      { doc with text }.register id
    else
      doc.register id
    let name := (← getCurrNamespace) ++ id.getId
    let some entry := (Load.libraries.getState (← getEnv)).find? (·.namespaceName == name)
      | throwError "{name} is not loaded"
    let program ← Load.programOf entry
    let .ok prelude := readPrelude | throwError "could not read the prelude"
    let expected := prelude.ownProgram.extend doc.library.ownProgram
    unless program.functions.map (·.body.owner) == expected.functions.map (·.body.owner) &&
        program.methods.map (·.id) == expected.methods.map (·.id) do
      throwError "the program of {name} differs in its functions or methods"

check_label_program Honest from "fixtures/edited/honest.sail.json"
  hash "a79ff8988635c646953e1be58b10a49b3fd56582b1cf7acda714d2cc75f2c016"

/-! The other text states the same hash in its header, but its digest differs. -/

/--
error: library main's document has digest fffef518c410604828318f87b10b1e733565768652c91155cddd1dafe4126e09; it was loaded at a79ff8988635c646953e1be58b10a49b3fd56582b1cf7acda714d2cc75f2c016
-/
#guard_msgs in
check_label_program Changed from "fixtures/edited/honest.sail.json"
  hash "a79ff8988635c646953e1be58b10a49b3fd56582b1cf7acda714d2cc75f2c016" with_other_text

end Solcore.Prove.Load.Test.DocumentChecks
