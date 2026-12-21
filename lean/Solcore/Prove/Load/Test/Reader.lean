import Solcore.Prove.Load

/-!
# The reader, run on the documents

`readLibrary` is a plain function, so these checks run it by `#eval`, on the prelude's
document and on the documents of std and two contracts that the driver's tests keep: the three
structural checks of the inference pass on every loaded body, each one alone; every entry of a
document read, with its body; the prelude's impls that the two contracts' evidence names; and
the functions that ERC20's `mint`, `transferFrom` and `approve` reach, which all have
signatures and loaded bodies.

A function reaches the functions its body names, and every method of each impl its evidence
names (a callee that is given the impl may call any of them).
-/

namespace Solcore.Prove.Load.Test

open Lean (Json)
open Solcore.Frontend
open Solcore.Frontend.SourceInference
open Solcore.SourceSemantics

open Lean Elab Term in
/-- A document's path relative to this test module. -/
elab "documentPath% " path:str : term => do
  let directory := (System.FilePath.mk (← getFileName)).parent.getD "."
  return mkStrLit (directory / path.getString).toString

def readDocument (path : String) : IO Json := do
  IO.ofExcept (Json.parse (← IO.FS.readFile path))

/-- The prelude, std on it, and the two contracts, each on std. The three documents are the
ones the driver's tests compare with the Rust compiler's output. -/
structure Fixtures where
  prelude : Library
  stdJson : Json
  std : Library
  erc20Json : Json
  erc20 : Library
  ownableJson : Json
  ownable : Library

def readFixtures : IO Fixtures := do
  let ofD {α : Type} (result : D α) : IO α :=
    match result with
    | .ok value => pure value
    | .error (.bad message) => throw (.userError message)
    | .error (.form form) => throw (.userError form)
  let prelude ← ofD readPrelude
  let documents : System.FilePath := documentPath% "../../../../../crates/driver/tests/fixtures/sail"
  let stdJson ← readDocument (documents / "std.sail.json").toString
  let std ← ofD (readLibrary (some prelude) stdJson)
  let erc20Json ← readDocument (documents / "128minierc20.sail.json").toString
  let erc20 ← ofD (readLibrary (some std) erc20Json)
  let ownableJson ← readDocument (documents / "ownable.sail.json").toString
  let ownable ← ofD (readLibrary (some std) ownableJson)
  pure { prelude, stdJson, std, erc20Json, erc20, ownableJson, ownable }

def Fixtures.libraries (fixtures : Fixtures) : List (String × Library) :=
  [("prelude", fixtures.prelude), ("std", fixtures.std), ("128minierc20", fixtures.erc20),
    ("ownable", fixtures.ownable)]

/-- The three libraries read from a document, each with its document. -/
def Fixtures.documents (fixtures : Fixtures) : List (String × Json × Library) :=
  [("std", fixtures.stdJson, fixtures.std), ("128minierc20", fixtures.erc20Json, fixtures.erc20),
    ("ownable", fixtures.ownableJson, fixtures.ownable)]

/-- Every object under a value. -/
def objects : Nat → Json → Array Json → Array Json
  | 0, _, found => found
  | fuel + 1, json, found =>
      match json with
      | .arr items => items.foldl (fun found item => objects fuel item found) found
      | .obj fields =>
          fields.foldl (fun found _ value => objects fuel value found) (found.push json)
      | _ => found

/-! ## The structural checks -/

def bodies (library : Library) : Array BodyDefinition :=
  library.definitions.map (·.2.body) ++ library.methods.map (·.2.body)

private def assemblyCount (library : Library) : Nat :=
  (bodies library).foldl (init := 0) fun count body =>
    count + body.source.nodes.countP fun
      | .statement { form := .assembly .., .. } => true
      | _ => false

def passes (library : Library) : Nat × Nat × Nat × Nat :=
  let all := bodies library
  let count (check : BodyDefinition → Bool) : Nat := (all.filter check).size
  (all.size,
    count fun body => (Detail.validateSourceGraph body.source).isOk,
    count fun body => (Detail.validateSourceLocalIdentities body.source).isOk,
    count fun body =>
      (Detail.validateSourceRequirementOwnership body.source
        (body.solvedRequirements.map fun row => { id := row.id, predicate := row.predicate })).isOk)

/-- Every loaded body passes each check. -/
def checked (name : String) (library : Library) : String :=
  let (all, graph, identities, ownership) := passes library
  let failing (passed : Nat) : String :=
    if passed = all then "all pass" else s!"{all - passed} fail"
  if all = 0 then s!"{name}: no body is loaded"
  else s!"{name}: validateSourceGraph {failing graph}, validateSourceLocalIdentities \
    {failing identities}, validateSourceRequirementOwnership {failing ownership}"

/--
info: prelude: validateSourceGraph all pass, validateSourceLocalIdentities all pass,
validateSourceRequirementOwnership all pass
std: validateSourceGraph all pass, validateSourceLocalIdentities all pass,
validateSourceRequirementOwnership all pass
128minierc20: validateSourceGraph all pass, validateSourceLocalIdentities all pass,
validateSourceRequirementOwnership all pass
ownable: validateSourceGraph all pass, validateSourceLocalIdentities all pass,
validateSourceRequirementOwnership all pass
-/
#guard_msgs in
#eval show IO Unit from do
  for (name, library) in (← readFixtures).libraries do
    IO.println (checked name library)

/-! ## What loads -/

/-- The entries of the catalog and the bodies that load: functions that are no impl's
method, then methods. -/
def counts (name : String) (library : Library) : String :=
  s!"{name}: {library.dataTypes.size} adts, {library.traits.size} traits, \
    {library.implementations.size} impls, {library.functions.size} functions, \
    {library.methodFunctions.size} methods; bodies of {library.definitions.size} and \
    {library.methods.size}; {assemblyCount library} assembly statements; {library.leftOut.size} left out"

/-- The reader has an entry for everything the document lists, a body for every function and
every assembly statement, and leaves nothing out. The document's own lists give the numbers,
so the check follows a document that changes. -/
def complete (document : Json) (library : Library) : Bool :=
  let list (key : String) : Array Json :=
    (document.getObjValAs? (Array Json) key).toOption.getD #[]
  let assembly := (objects 1000 (.arr (list "functions")) #[]).countP fun node =>
    (node.getObjValAs? String "k").toOption == some "assembly"
  library.dataTypes.size == (list "adts").size && library.traits.size == (list "traits").size &&
    library.implementations.size == (list "impls").size &&
    library.functions.size + library.methodFunctions.size == (list "functions").size &&
    library.definitions.size == library.functions.size &&
    library.methods.size == library.methodFunctions.size &&
    assemblyCount library == assembly && library.leftOut.isEmpty

/--
info: prelude: 1 adts, 2 traits, 9 impls, 0 functions, 9 methods; bodies of 0 and 9; 0 assembly statements; 0 left out
std: every entry of the document is read, with every body
128minierc20: every entry of the document is read, with every body
ownable: every entry of the document is read, with every body
-/
#guard_msgs in
#eval show IO Unit from do
  let fixtures ← readFixtures
  IO.println (counts "prelude" fixtures.prelude)
  for (name, document, library) in fixtures.documents do
    IO.println (if complete document library then
      s!"{name}: every entry of the document is read, with every body" else counts name library)

/-- Ownable exposes both external methods. A table entry can also carry a fallback and
omit the source constructor and runtime wrapper. All references go through the catalog. -/
private def checkOwnable (library : Library) : D Bool := do
  let #[contract] := library.contracts | return false
  let [field] := contract.fields | return false
  let addr ← library.catalog.id .data "std:std.address"
  let function (n : String) := library.catalog.id .function ("main:main.Ownable." ++ n)
  let json := json% {name: "main:main.Ownable", fields: [], methods: [],
                     deploy: "main:main.Ownable.$solcore$constructor$start"}
  -- The document's row of the deployment entry, which the table names.
  let rows := #[json% {name: "main:main.Ownable.$solcore$constructor$start"}]
  let read (j : Json) := readContract library.catalog rows defaultFuel j
  let withFallback (name : String) (payable : Bool) :=
    json.setObjVal! "fallback" (json% {function: $(name), payable: $(payable)})
  for payable in [false, true] do
    let variant ← read (withFallback "main:main.Ownable.getOwner" payable)
    unless variant.fallback == some ⟨← function "getOwner", payable⟩ &&
        variant.constructor.isNone && variant.runtime.isNone do return false
  let .error (.bad _) := read (withFallback "missing" false) | return false
  let .error (.bad _) := read (json.setObjVal! "deploy" "std:std.address") | return false
  return field.name == "owner" && field.type == .nominal addr [] &&
    field.ref == (← function "owner.ref") && contract.fallback.isNone &&
    contract.methods.map (fun m => (m.name, m.function, m.selector, m.signature, m.payable)) ==
      [("getOwner", ← function "getOwner", "0x893d20e8", "getOwner()", false),
       ("changeOwner", ← function "changeOwner", "0xa6f9dae1", "changeOwner(address)", false)]

/-- info: true -/
#guard_msgs in
#eval show IO Bool from do
  return (checkOwnable (← readFixtures).ownable).toOption == some true

/-- error: fixtures/planted-fallback.sail.json: main:t.C: fallback must be an object with function and payable fields -/
#guard_msgs in
solcore_load Planted from "fixtures/planted-fallback.sail.json" hash "2b21c8fa51690ea4074acfd3602c5a70224685bfda468af3c4682b445d730061"

/-! ## Evidence of `invokable` -/

/-- The impls of the prelude that evidence in a library's bodies names. -/
def preludeImpls : Nat → TypedTraitResolution.Evidence → Array Nat → Array Nat
  | 0, _, found => found
  | fuel + 1, .byImpl _ implementation premises, found =>
      let found := match implementation with
        | .declaration id =>
            if id.moduleId.library = .external ⟨⟨preludeName, rfl⟩⟩ then
              found.push id.declarationIndex
            else found
        | _ => found
      premises.foldl (fun found premise => preludeImpls fuel premise found) found
  | _, .byAssumption _, found => found

/-- For each impl of `invokable` that a contract's evidence names, the impl and the number
of times: a contract's methods are given to std's dispatch as functions, and builtin
evidence at a function type is the impl of its parameter count. -/
def invokableUses (prelude library : Library) : List (String × Nat) :=
  let used := (bodies library).foldl (init := #[]) fun found body =>
    body.solvedRequirements.foldl (init := found) fun found row =>
      match row.evidence with
      | .implementation evidence => preludeImpls 1000 evidence found
      | _ => found
  prelude.implementations.toList.filterMap fun (name, signature) =>
    let count := (used.filter (· == signature.id.declarationIndex)).size
    if count = 0 then none else some (name, count)

/--
info: 128minierc20: [(prelude:invokable0, 2)]
ownable: [(prelude:invokable0, 2), (prelude:invokable1, 1)]
-/
#guard_msgs in
#eval show IO Unit from do
  let fixtures ← readFixtures
  IO.println s!"128minierc20: {invokableUses fixtures.prelude fixtures.erc20}"
  IO.println s!"ownable: {invokableUses fixtures.prelude fixtures.ownable}"

/-! ## Generated signature methods -/

/-- The generated dispatch-name methods return their selector's name as raw bytes. -/
private def signatureStrings (library : Library) : List (String × String) :=
  library.methods.toList.filterMap fun (name, m) => do
    let [.statement ret, .expression e] := m.body.source.nodes | none
    guard (ret.form == .returnStmt (some e.id) && e.type == TypeSystem.Ty.string)
    let .stringPrim (.literal bytes) [] := e.form | none
    return (name, ← String.fromUTF8? bytes.toByteArray)

/--
info: [(main:main.impl#SigString<DispatchNameTy_MiniERC20_run>.sigStr, run)]
[(main:main.impl#SigString<DispatchNameTy_Ownable_getOwner>.sigStr, getOwner), (main:main.impl#SigString<DispatchNameTy_Ownable_changeOwner>.sigStr, changeOwner)]
-/
#guard_msgs in
#eval show IO Unit from do
  let f ← readFixtures
  IO.println (signatureStrings f.erc20)
  IO.println (signatureStrings f.ownable)

/-! ## What the three methods reach -/

/-- The impls an evidence names. -/
def implsOf : Nat → Json → Array String → Array String
  | 0, _, found => found
  | fuel + 1, evidence, found =>
      match evidence.getObjValAs? String "impl" with
      | .error _ => found
      | .ok name =>
          ((evidence.getObjValAs? (Array Json) "sub").toOption.getD #[]).foldl
            (fun found premise => implsOf fuel premise found) (found.push name)

/-- The functions a function's body reaches in one step. -/
def callees (methodsOf : Std.HashMap String (Array String)) (function : Json) : Array String :=
  let nodes := objects 1000 ((function.getObjVal? "body").toOption.getD (.arr #[])) #[]
  nodes.foldl (init := #[]) fun found node =>
    let kind := (node.getObjValAs? String "k").toOption.getD ""
    let evidence : Array Json :=
      if kind == "fn" then (node.getObjValAs? (Array Json) "evidence").toOption.getD #[]
      else if kind == "method" then ((node.getObjVal? "evidence").toOption.map (#[·])).getD #[]
      else #[]
    let named :=
      if kind == "fn" then ((node.getObjValAs? String "name").toOption.map (#[·])).getD #[]
      else #[]
    let impls := evidence.foldl (fun impls entry => implsOf 1000 entry impls) #[]
    found ++ named ++ impls.flatMap fun impl => methodsOf[impl]?.getD #[]

def reach (functions : Std.HashMap String Json) (methodsOf : Std.HashMap String (Array String)) :
    Nat → List String → Std.HashSet String → Std.HashSet String
  | 0, _, seen => seen
  | _, [], seen => seen
  | fuel + 1, name :: rest, seen =>
      if seen.contains name then reach functions methodsOf fuel rest seen
      else
        let next := (functions[name]?.map (callees methodsOf)).getD #[]
        reach functions methodsOf fuel (next.toList ++ rest) (seen.insert name)

def tables (documents : List Json) :
    Std.HashMap String Json × Std.HashMap String (Array String) :=
  documents.foldl (init := ({}, {})) fun (functions, methodsOf) document =>
    let list (key : String) : Array Json :=
      (document.getObjValAs? (Array Json) key).toOption.getD #[]
    let name (json : Json) (key : String) : String :=
      (json.getObjValAs? String key).toOption.getD ""
    ((list "functions").foldl (fun table function => table.insert (name function "name") function)
        functions,
      (list "impls").foldl (init := methodsOf) fun table impl =>
        table.insert (name impl "name")
          (((impl.getObjValAs? (Array Json) "methods").toOption.getD #[]).map (name · "function")))

/--
info: the three methods reach std, and every function they reach has a signature and a loaded body
-/
#guard_msgs in
#eval show IO Unit from do
  let fixtures ← readFixtures
  let (std, main) := (fixtures.std, fixtures.erc20)
  let (functions, methodsOf) := tables [fixtures.stdJson, fixtures.erc20Json]
  let roots := ["main:main.MiniERC20.mint", "main:main.MiniERC20.transferFrom",
    "main:main.MiniERC20.approve"]
  -- The loader's names: a function that has an adt's name is under another name.
  let reached := (reach functions methodsOf 100000 roots {}).toArray.map
    (main.catalog.key .function)
  let signed : Std.HashSet String := Std.HashSet.ofArray <|
    (std.functions ++ main.functions).map (·.1) ++
      (std.methodFunctions ++ main.methodFunctions).map (·.1)
  let loaded : Std.HashSet String := Std.HashSet.ofArray <|
    (std.definitions ++ main.definitions).map (·.1) ++ (std.methods ++ main.methods).map (·.1)
  let waiting : Std.HashSet String := Std.HashSet.ofArray <|
    (std.waitsForAssembly ++ main.waitsForAssembly).map (·.name)
  let count (test : String → Bool) : Nat := (reached.filter test).size
  if count (·.startsWith "std:") > 0 && count signed.contains == reached.size &&
      count loaded.contains == reached.size then
    IO.println "the three methods reach std, and every function they reach has a signature and \
      a loaded body"
    return
  IO.println s!"reached: {reached.size} functions, {count (·.startsWith "std:")} of std"
  IO.println s!"with a signature: {count signed.contains}"
  IO.println s!"bodies loaded: {count loaded.contains}"
  IO.println s!"bodies that wait for assembly: {count waiting.contains}"
  IO.println s!"bodies left out for another reason: \
    {count fun name => !loaded.contains name && !waiting.contains name}"
  for entry in std.leftOut ++ main.leftOut do
    if reached.contains entry.name && !waiting.contains entry.name then
      IO.println s!"  {entry.what} {entry.name}: {entry.reason}"

end Solcore.Prove.Load.Test
