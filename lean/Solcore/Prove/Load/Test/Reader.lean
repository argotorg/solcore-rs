import Solcore.Prove.Load

/-!
# The reader, run on the two documents

`readLibrary` is a plain function, so these checks run it by `#eval` on the fixtures: the
three structural checks of the inference pass on every loaded body, each one alone, and the
functions that ERC20's `mint`, `transferFrom` and `approve` reach all have signatures, with
the bodies that load counted.

A function reaches the functions its body names, and every method of each impl its evidence
names (a callee that is given the impl may call any of them).
-/

namespace Solcore.Prove.Load.Test

open Lean (Json)
open Solcore.Frontend.SourceInference
open Solcore.SourceSemantics

open Lean Elab Term in
/-- The directory of the fixtures, beside this file. -/
elab "fixtures%" : term => do
  let directory := (System.FilePath.mk (← getFileName)).parent.getD "."
  return mkStrLit (directory / "fixtures").toString

def fixture (name : String) : IO Json := do
  IO.ofExcept (Json.parse (← IO.FS.readFile (System.FilePath.mk fixtures% / name)))

def readFixtures : IO (Json × Library × Json × Library) := do
  let stdJson ← fixture "std.k.json"
  let mainJson ← fixture "erc20.k.json"
  let read (base : Option Library) (json : Json) : IO Library :=
    match readLibrary base json with
    | .ok library => pure library
    | .error (.bad message) => throw (.userError message)
    | .error (.form form) => throw (.userError form)
  let std ← read none stdJson
  let main ← read (some std) mainJson
  pure (stdJson, std, mainJson, main)

/-! ## The structural checks -/

def bodies (library : Library) : Array BodyDefinition :=
  library.definitions.map (·.2.body) ++ library.methods.map (·.2.body)

def passes (library : Library) : Nat × Nat × Nat × Nat :=
  let all := bodies library
  let count (check : BodyDefinition → Bool) : Nat := (all.filter check).size
  (all.size,
    count fun body => (Detail.validateSourceGraph body.source).isOk,
    count fun body => (Detail.validateSourceLocalIdentities body.source).isOk,
    count fun body =>
      (Detail.validateSourceRequirementOwnership body.source
        (body.solvedRequirements.map fun row => { id := row.id, predicate := row.predicate })).isOk)

/--
info: std: 363 bodies; validateSourceGraph 363, validateSourceLocalIdentities 363,
validateSourceRequirementOwnership 363
main: 14 bodies; validateSourceGraph 14, validateSourceLocalIdentities 14,
validateSourceRequirementOwnership 14
-/
#guard_msgs in
#eval show IO Unit from do
  let (_, std, _, main) ← readFixtures
  for (name, library) in [("std", std), ("main", main)] do
    let (all, graph, identities, ownership) := passes library
    IO.println s!"{name}: {all} bodies; validateSourceGraph {graph}, \
      validateSourceLocalIdentities {identities}, validateSourceRequirementOwnership {ownership}"

/-! ## What the three methods reach -/

/-- Every object under a value. -/
def objects : Nat → Json → Array Json → Array Json
  | 0, _, found => found
  | fuel + 1, json, found =>
      match json with
      | .arr items => items.foldl (fun found item => objects fuel item found) found
      | .obj fields =>
          fields.foldl (fun found _ value => objects fuel value found) (found.push json)
      | _ => found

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
info: reached: 76 functions, 66 of std
with a signature: 76
bodies loaded: 62
bodies that wait for assembly: 14
bodies left out for another reason: 0
-/
#guard_msgs in
#eval show IO Unit from do
  let (stdJson, std, mainJson, main) ← readFixtures
  let (functions, methodsOf) := tables [stdJson, mainJson]
  let roots := ["main:main.MiniERC20.mint", "main:main.MiniERC20.transferFrom",
    "main:main.MiniERC20.approve"]
  let reached := (reach functions methodsOf 100000 roots {}).toArray
  let signed : Std.HashSet String := Std.HashSet.ofArray <|
    (std.functions ++ main.functions).map (·.1) ++
      (std.methodFunctions ++ main.methodFunctions).map (·.1)
  let loaded : Std.HashSet String := Std.HashSet.ofArray <|
    (std.definitions ++ main.definitions).map (·.1) ++ (std.methods ++ main.methods).map (·.1)
  let waiting : Std.HashSet String := Std.HashSet.ofArray <|
    (std.waitsForAssembly ++ main.waitsForAssembly).map (·.name)
  let count (test : String → Bool) : Nat := (reached.filter test).size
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
