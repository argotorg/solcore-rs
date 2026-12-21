import Lean
import Solcore.Frontend.SourceTypeIdentity.Functions
import Solcore.Frontend.StandardReach
import Solcore.Frontend.ProgramChecking

namespace Solcore.Test.SourceTypeIdentity

open Frontend Frontend.SourceInference TypeSystem

private def standardRoot := include_str "../../../Tests/SourceTypeIdentity/std.sol"
private def client := include_str "../../../Tests/SourceTypeIdentity/client.sol"
private def facade := include_str "../../../Tests/SourceTypeIdentity/facade.sol"
private def shadow := include_str "../../../Tests/SourceTypeIdentity/shadow.sol"

private def refusals := include_str "../../../Tests/SourceTypeIdentity/refusals.sol"
private def shifts := include_str "../../../Tests/SourceTypeIdentity/shifts.sol"
private def locations := include_str "../../../Tests/SourceTypeIdentity/locations.sol"

private abbrev Check := Except String

private def ensure (ok : Bool) (message : String) : Check Unit :=
  unless ok do throw message

private def load (files standard : List Workspace.RawSourceFile) (profile : SourceProfile) :
    Check LoadedProgram := do
  let workspace ← (Workspace.validate ⟨"main.sol", files, []⟩).mapError reprStr
  let own ← workspace.files.mapM fun f => (StandardReach.parseWithin f).mapError reprStr
  let std ← standard.mapM fun f => (StandardReach.parseStandard f).mapError reprStr
  let sum ← (StandardReach.parseStandard ⟨builtinSumPath ++ ".solc", builtinSumSource⟩).mapError reprStr
  let sources := own ++ std ++ [sum]
  let env ← (buildProgramEnvironment sources).mapError reprStr
  let p := (LoadedProgram.mk workspace sources env).withSourceProfile profile
  ensure (programImportErrors p.environment workspace.entry.toModuleId).isEmpty
    (reprStr (programImportErrors p.environment workspace.entry.toModuleId))
  return p

private def fixedModule (types : List FixedInteger) : String :=
  let declarations := types.map fun t =>
    "struct " ++ t.name ++ " { value: word; }\ntype Alias_" ++ t.name ++ " = " ++ t.name ++
    ";\nfunction make_" ++ t.name ++ "(w: word) returns (Alias_" ++ t.name ++ ") { return " ++ t.name ++ "(w); }"
  "pragma solcore;\n" ++ "\n".intercalate declarations ++
    "\nexport {" ++ ", ".intercalate (types.map (·.name)) ++ "};"

private def standard : List Workspace.RawSourceFile :=
  [⟨"std.sol", standardRoot⟩,
   ⟨"signed.sol", fixedModule (FixedInteger.all.filter (·.signed))⟩,
   ⟨"unsigned.sol", fixedModule (FixedInteger.all.filter fun t => !t.signed && t.width != .w256) ++
     "\nimpl Int<uint8> { function fromInteger(comptime x: integer) returns (uint8) " ++
     "{ return uint8(wordFromInteger(x)); } } function literalByte() returns (uint8) { return 7; }"⟩]

private def get (description : String) (x : Option α) : Check α :=
  x.elim (.error ("missing " ++ description)) .ok

private def functionAt (sigs : ProgramSignatures) (path name : String) : Check ProgramFunctionSignature :=
  get (path ++ "." ++ name) <| sigs.functions.find? fun f =>
    f.id.moduleId.path.render == path && f.name == name

private def nominal (env : ProgramEnvironment) (item : SourceTypeItem) (args : List Ty := []) : Check Ty := do
  let row ← get item.name (item.declaration? env)
  return Ty.nominal row.id args

private def nodesFor (sigs : ProgramSignatures) (bodies : List CheckedFunction)
    (path name : String) : Check (List ExpressionNode) := do
  let f ← functionAt sigs path name
  let body ← get name (bodies.find? (·.declaration == f.id))
  return body.typedBody.nodes.filterMap fun | .expression e => some e | _ => none

private def expectConstructor (sigs : ProgramSignatures) (bodies : List CheckedFunction)
    (path name : String) (type : Ty) (index : Nat := 0) : Check Unit := do
  let es ← nodesFor sigs bodies path name
  let some (id, _) := Detail.nominalTypeParts? type | throw ("expected ADT in " ++ name)
  ensure (es.any fun e => match e.form with
    | .constructor inst _ => inst.resultType == type && e.type == type &&
        inst.constructor.dataType == id && inst.constructor.constructorIndex == index
    | _ => false) ("wrong constructor in " ++ path ++ "." ++ name)

private def expectFunction (sigs : ProgramSignatures) (bodies : List CheckedFunction)
    (path name targetPath targetName : String) : Check Unit := do
  let target ← functionAt sigs targetPath targetName
  let nodes ← nodesFor sigs bodies path name
  ensure (nodes.any fun e => match e.form with
    | .call _ _ (.declaration i) | .reference _ (.declaration i) => i.declaration == target.id
    | _ => false) ("wrong target in " ++ path ++ "." ++ name)

private def positive : Check Unit := do
  let p ← load [⟨"main.sol", client⟩, ⟨"facade.sol", facade⟩, ⟨"shadow.sol", shadow⟩,
    ⟨"locations.sol", locations⟩, ⟨"widths.sol", fixedModule FixedInteger.all⟩] standard .fullSource
  let env := p.environment
  let checked ← (Frontend.checkLoadedProgram p).mapError reprStr
  let sigs := checked.signatures
  let bodies := checked.functions
  for t in FixedInteger.all do
    let item := SourceTypeItem.fixed t
    let resolved ← nominal env item
    ensure (resolved != .fixed t) t.name
    let owner := item.modulePath.head!
    let make := if t == .uint256 then "make256" else "make_" ++ t.name
    expectConstructor sigs bodies owner make resolved
    let copy := "make_" ++ t.name
    let localId := (← functionAt sigs "widths" copy).id.moduleId
    let row ← get t.name (env.localTypesNamed localId t.name).head?
    ensure (!item.isDeclaration row && Ty.nominal row.id [] != resolved) ("homonym " ++ t.name)
    expectConstructor sigs bodies "widths" copy (Ty.nominal row.id [])
  let wide ← nominal env (.fixed .uint256)
  let narrow ← nominal env (.fixed ⟨false, .w8⟩)
  ensure ((← functionAt sigs "main" "narrow").returnTypes == [narrow]) "re-exported Byte"
  expectConstructor sigs bodies "main" "wide" wide
  expectConstructor sigs bodies "main" "witness" (← nominal env .proxy [.integer])
  expectConstructor sigs bodies "main" "table" (← nominal env .mapping [.bool, .word])
  expectConstructor sigs bodies "main" "slot" (← nominal env .storage [wide])
  expectConstructor sigs bodies "main" "region" (← nominal env .memory [.string])
  ensure ((← functionAt sigs "main" "text").parameterTypes == [.string]) "opaque string alias"
  ensure ((← functionAt sigs "main" "tupled").returnTypes == [.product .word .bool]) "product"
  let sum ← get "builtin sum" (env.builtinTypesNamed "sum").head?
  ensure ((← functionAt sigs "main" "choice").returnTypes == [Ty.nominal sum.id [.word, .bool]]) "sum"
  for (name, impl) in [("number", BuiltinImplId.intWord), ("stagedNumber", .intInteger)] do
    let f ← functionAt sigs "main" name
    let body ← get name (bodies.find? (·.declaration == f.id))
    ensure (body.solvedRequirements.any fun req => match req.evidence with
      | .implementation (.byImpl _ (.builtin id) []) => id == impl
      | _ => false) (name ++ " Int evidence")
  let selected ← functionAt sigs "unsigned" "literalByte"
  let literalBody ← get "literalByte" (bodies.find? (·.declaration == selected.id))
  ensure (literalBody.solvedRequirements.any fun req => match req.evidence with
    | .implementation (.byImpl goal (.declaration id) []) =>
        goal == ProgramSignatures.builtinIntPredicate narrow &&
          (sigs.implementation? id).any (·.head == goal)
    | _ => false) "declared Int<uint8> evidence"
  for name in ["panic", "bshlWord", "bshrWord"] do
    let item ← get name (env.standardFunction? ["std"] name)
    ensure (item.id == (← functionAt sigs "std" name).id && item.id != (← functionAt sigs "shadow" name).id) name
  expectFunction sigs bodies "main" "failAt" "std" "panic"
  expectFunction sigs bodies "main" "failure" "std" "panic"
  for shift in ["bshlWord", "bshrWord"] do
    let f ← functionAt sigs "std" shift
    ensure (f.parameterTypes == [.word, .word] && f.returnTypes == [.word]) shift
    expectFunction sigs bodies "main" "shift" "std" shift
    expectFunction sigs bodies "shadow" "shift" "shadow" shift
  expectFunction sigs bodies "shadow" "failAt" "shadow" "panic"
  for (name, constructor, args) in [
      ("narrow", "uint8", []), ("wide", "uint256", []), ("witness", "Proxy", [.integer]),
      ("inferred", "Proxy", [.word]), ("table", "mapping", [.bool, .word]),
      ("slot", "storage", [.bool]), ("region", "memory", [.word]), ("text", "string", [])] do
    let owner := (← functionAt sigs "shadow" name).id.moduleId
    let decl ← get constructor (env.localTypesNamed owner constructor).head?
    expectConstructor sigs bodies "shadow" name (Ty.nominal decl.id args)
      (if constructor == "Proxy" then 1 else 0)
  expectConstructor sigs bodies "shadow" "fromStd" (← nominal env .proxy [.word])

  for (item, suffix) in [(SourceTypeItem.array, "Array"), (.arraySlice, "Slice"), (.memref, "Ref"),
      (.calldata, "Calldata"), (.returndata, "Returndata"), (.dynArray, "Dynamic")] do
    let localFn ← functionAt sigs "locations" ("local" ++ suffix)
    let localType ← get item.name (env.localTypesNamed localFn.id.moduleId item.name).head?
    ensure (!item.isDeclaration localType &&
      localFn.parameterTypes == [Ty.nominal localType.id [.word]]) ("local " ++ item.name)
    let stdFn ← functionAt sigs "locations" ("std" ++ suffix)
    ensure (stdFn.parameterTypes == [← nominal env item [.word]]) ("std " ++ item.name)

private def expectBodyError (p : LoadedProgram) (sigs : ProgramSignatures) (name : String)
    (accepts : Error → Bool) : Check Unit := do
  let f ← functionAt sigs "main" name
  match checkFunctionBody p.environment sigs f with
  | .ok _ => throw (name ++ " unexpectedly checked")
  | .error e => ensure (accepts e) (name ++ ": " ++ reprStr e)

private def negatives : Check Unit := do
  let hidden := "pragma solcore; enum Proxy<t> { Proxy } export {Proxy};"
  let p ← load [⟨"main.sol", refusals⟩, ⟨"hidden.sol", hidden⟩] standard .fullSource
  let sigs ← (buildProgramSignatures p.environment).mapError reprStr
  expectBodyError p sigs "privateFixed" fun
    | .unknownVariable "uint8" | .unknownConstructor _ "uint8" | .noMatchingOverload "uint8" [] => true
    | _ => false
  let owner := p.workspace.entry.toModuleId
  let coerce ← get "Coerce" (p.environment.localTraitsNamed owner "Coerce").head?
  let string ← get "local string" (p.environment.localTypesNamed owner "string").head?
  let narrow ← nominal p.environment (.fixed ⟨false, .w8⟩)
  for (name, fromType, toType) in [("wordIsDistinct", narrow, Ty.word),
      ("otherText", Ty.nominal string.id [], Ty.string)] do
    expectBodyError p sigs name fun
      | .noTraitImplementation goal =>
          goal.trait == .declaration coerce.id && goal.subject == fromType && goal.arguments == [toType]
      | _ => false
  expectBodyError p sigs "wrongInner" fun | .unification (.mismatch ..) => true | _ => false
  expectBodyError p sigs "payload" fun | .constructorArityMismatch _ 1 0 => true | _ => false
  expectBodyError p sigs "privateProxy" fun | .unknownConstructor [] "Proxy" => true | _ => false
  -- A standard module can be present in the workspace and outside the entry's import graph.
  let noImport := "pragma solcore; function loose() { let p = @word; }"
  let p ← load [⟨"main.sol", noImport⟩] [⟨"std.sol", standardRoot⟩] .fullSource
  let sigs ← (buildProgramSignatures p.environment).mapError reprStr
  expectBodyError p sigs "loose" fun | .typeResolution (.unknownTypeName ["Proxy"]) => true | _ => false
  let badArity := "pragma solcore; enum Proxy<t, u> { Proxy } function loose() { let p = @word; }"
  let p ← load [⟨"main.sol", badArity⟩] [] .fullSource
  let sigs ← (buildProgramSignatures p.environment).mapError reprStr
  expectBodyError p sigs "loose" fun | .typeResolution (.typeArityMismatch ["Proxy"] 2 1) => true | _ => false
  let absent := FixedInteger.all.map (fun t => (t.name, t.name)) ++
    [("Proxy", "@word"), ("mapping", "mapping(word => bool)"), ("memory", "memory<word>"),
     ("storage", "storage<word>"), ("string", "string"), ("arraySlice", "arraySlice<word>"),
     ("memref", "memref<word>")]
  let functions := absent.map fun (name, type) =>
    "function test_" ++ name ++ "(x: " ++ type ++ ") { }"
  let p ← load [⟨"main.sol", "pragma solcore; " ++ " ".intercalate functions⟩] standard .fullSource
  let .error errors := buildProgramSignatures p.environment | throw "unimported types accepted"
  let missing := errors.filterMap fun
    | .typeResolution _ (.unknownTypeName [name]) => some name
    | _ => none
  ensure (absent.all (fun entry => missing.contains entry.1)) (reprStr errors)
  let p ← load [⟨"main.sol", shifts⟩] [] .fullSource
  let .error errors := buildProgramSignatures p.environment | throw "word shifts unexpectedly admitted"
  ensure (errors.length == 2 && errors.all (fun | .shiftImplementationAtBuiltinType _ => true | _ => false))
    (reprStr errors)
  let root := "pragma solcore; enum Proxy<t> { Proxy } enum string { S(word) } export {Proxy, string};"
  let sibling := "pragma solcore; function get() { let p = @integer; }"
  let app := "pragma solcore; import sibling; import {Proxy as P, string} from std; " ++
    "function byType() returns (P<word>) { return @word; } function text(x: string) returns (string) { return x; }"
  let p ← load [⟨"main.sol", app⟩, ⟨"sibling.sol", sibling⟩] [⟨"std.sol", root⟩] .fullSource
  let sigs ← (buildProgramSignatures p.environment).mapError reprStr
  let bodies ← (SourceInference.checkLoadedProgram p).mapError reprStr
  expectConstructor sigs bodies "main" "byType" (← nominal p.environment .proxy [.word])
  expectConstructor sigs bodies "sibling" "get" (← nominal p.environment .proxy [.integer])
  ensure ((← functionAt sigs "main" "text").parameterTypes != [.string]) "inhabited string"
  let primitives := "pragma solcore; enum word { W } enum bool { B } enum integer { I } " ++
    "type Wd = word; type Bl = bool; type In = integer; " ++
    "function w(x: Wd) returns (word) { return x; } function b(x: Bl) returns (bool) { return x; } " ++
    "function i(x: In) returns (integer) { return x; }"
  let p ← load [⟨"main.sol", primitives⟩] [] .fullSource
  let sigs ← (buildProgramSignatures p.environment).mapError reprStr
  for (fn, name) in [("w", "word"), ("b", "bool"), ("i", "integer")] do
    let f ← functionAt sigs "main" fn
    let row ← get name (p.environment.localTypesNamed f.id.moduleId name).head?
    ensure (f.parameterTypes == [Ty.nominal row.id []]) ("shadowed primitive " ++ name)
  let synthetic := "pragma solcore; import {panic} from std; function f() {}"
  match load [⟨"main.sol", synthetic⟩] [] .fullSource with
  | .ok _ => throw "unloaded std import succeeded"
  | .error msg => ensure (msg.contains "unknownModule") msg
  let _ ← load [⟨"main.sol", synthetic⟩] [] .compiler
  let builtin := "pragma solcore; function mk(w: word) returns (uint8) { return uint8(w); } " ++
    "function witness() returns (@word) { return @word; }"
  let p ← load [⟨"main.sol", builtin⟩] [] .compiler
  let sigs ← (buildProgramSignatures p.environment).mapError reprStr
  let bodies ← (SourceInference.checkLoadedProgram p).mapError reprStr
  ensure ((← functionAt sigs "main" "mk").returnTypes == [.fixed ⟨false, .w8⟩]) "compiler uint8"
  ensure ((← nodesFor sigs bodies "main" "witness").any (·.form == .proxy .word)) "compiler proxy"

run_cmd
  if let .error message := positive *> negatives then throwError "{message}"

end Solcore.Test.SourceTypeIdentity
