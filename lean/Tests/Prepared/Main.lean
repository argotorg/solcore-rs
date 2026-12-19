import Solcore.Frontend.Prepared
import Solcore.Frontend.Prepared.Checking
import Lean

/-! Native preparation observations for the SAIL comparison in compare.py. -/

open Solcore Solcore.Syntax Solcore.Frontend Solcore.Frontend.Prepared
open TypeSystem
open Lean (Json toJson)

private def preparedDir : System.FilePath :=
  let file := System.FilePath.mk (by_elab return Lean.mkStrLit (← Lean.getFileName))
  file.parent.getD "."

namespace PreparedTest

def get {ε α : Type} [Repr ε] : Except ε α → IO α
  | .ok x => pure x
  | .error e => throw (IO.userError (reprStr e))

def check (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

def parsed (text : String) (origin : SourceOrigin := .main) (path := "main.sol") :
    IO ParsedFile := do
  let out ← get (Parser.parse ⟨⟨origin, path⟩, text⟩)
  check out.isDiagnosticFree s!"{path}: {repr out.parseDiagnostics}"
  return out.parsed

def sourceModule (file : ParsedFile) : IO ProgramModule := do
  let some id := workspaceModuleOfSyntaxSource? file.source | throw (IO.userError "module id")
  return ⟨id, file⟩

def nameOf (id : Workspace.ModuleId) (parts : List String) : String :=
  let lib := match id.library with
    | .main => "main" | .standard => "std" | .external n => n.render
  lib ++ ":" ++ String.intercalate "." (id.path.segments.map (·.text) ++ parts)

def origin (m : Prepared.Module) (d : Declaration) : Json := Id.run do
  let obj := Json.mkObj
  match m.publishedOrigin d with
  | none => return .null
  | some .source => return obj [("source", obj [("module", toJson (m.written.id.path.segments.map (·.text)))])]
  | some (.generated kind path) =>
    return obj [("generated", obj [("kind", kind), ("from", nameOf m.written.id path)])]

def simpleType : TypeExpr → String
  | ⟨_, .named n _⟩ => String.intercalate "." (n.value.components.toList.map (·.value))
  | ⟨_, .mapping ..⟩ => "mapping"
  | _ => "?"

def fieldType (t : TypeExpr) : Json := match t with
  | ⟨_, .named n none⟩ =>
    toJson [toJson (String.intercalate "." (n.value.components.toList.map (·.value))), Json.arr #[]]
  | ⟨_, .mapping _ _ k v⟩ => toJson [toJson "mapping", toJson [fieldType k, fieldType v]]
  | _ => .null

def observeContract (label : String) (path : System.FilePath) : IO Unit := do
  let m ← get (prepareModule (← sourceModule (← parsed (← IO.FS.readFile path))))
  let names (p : List String) := nameOf m.written.id p
  let mut rows := #[]
  let mut fields := #[]
  let mut dispatch := #[]
  let mut signatures := #[]
  let mut effectiveRuntime := ""
  let mut entries : List (String × Json) := []
  let mut ids := #[]
  for d in m.declarations do
    let some id := m.declarationId? d.origin.key | throw (IO.userError "missing key")
    check (!ids.contains id) "duplicate declaration ID"
    ids := ids.push id
    let category :=  match d.head with
      | .function .. => some "functions"
      | .nameType | .source { value := .enum _, .. } => some "adts"
      | .sigStringImpl .. => some "impls"
      | .contract .. => some "contracts"
      | _ => none
    if let some s := category then
      rows := rows.push (toJson [toJson s, toJson (names d.path), origin m d])
    match d.head with
    | .contract _ runtime =>
      let some entry := m.find? runtime | throw (IO.userError "missing effective runtime")
      effectiveRuntime := names entry.path
    | .function _ (.fieldRef f) =>
      if f.preceding.isEmpty then
        let t ← get (f.offsetType (fun _ => Except.error "unexpected preceding field"))
        check (t == Ty.unit) "first field must ask for StorageSize<()>"
      fields := fields.push (toJson [toJson (names d.path), fieldType f.field.value.type,
        toJson (f.preceding.map fieldType)])
    | .sigStringImpl subject method =>
      let some adt := m.find? subject | throw (IO.userError "missing phantom type")
      let some head := m.dataHead? adt | throw (IO.userError "missing data head")
      check (some head.id == m.declarationId? subject) "phantom identity"
      let some named := m.find? method | throw (IO.userError "missing sigStr")
      let .function _ (.sigString text) := named.head | throw (IO.userError "sigStr body")
      signatures := signatures.push (toJson [names d.path, names adt.path, names named.path, text])
    | .function _ (.initializer _) => entries := ("constructor", names d.path) :: entries
    | .function _ (.deployment init copy _) =>
      let some initRow := m.find? init | throw (IO.userError "missing initializer")
      let some copyRow := m.find? copy | throw (IO.userError "missing argument copier")
      check (initRow.origin.key.generated == some .constructorInit &&
        copyRow.origin.key.generated == some .copyArguments) "deployment references"
      entries := ("deploy", names d.path) :: entries
    | .function _ (.runtime plan) =>
      entries := ("runtime", names d.path) :: entries
      if let some (anchor, f) := plan.fallback then
        let some fallback := m.find? ⟨anchor, none⟩ | throw (IO.userError "missing fallback")
        entries := ("fallback", Json.mkObj [("function", names fallback.path),
          ("payable", toJson f.value.payableMarker.isSome)]) :: entries
      for r in plan.methods do
        let some method := m.find? ⟨r.member, none⟩ | throw (IO.userError "missing method")
        let some ghost := m.find? r.nameType | throw (IO.userError "missing name type")
        dispatch := dispatch.push (toJson [toJson (names method.path), toJson (names ghost.path),
          toJson r.signature.modifiers.payableMarker.isSome])
    | _ => pure ()
  IO.println (Json.mkObj [("case", label), ("declarations", .arr rows), ("fields", .arr fields),
    ("methods", .arr dispatch), ("entries", Json.mkObj entries), ("effectiveRuntime", effectiveRuntime),
    ("sigStrings", .arr signatures)]).compress

def declName (env : ProgramEnvironment) (id : Resolved.DeclarationId) : String :=
  nameOf id.moduleId [((env.declaration? id).bind (·.name)).getD "?"]

def tyJson (env : ProgramEnvironment) : Ty → Json
  | .parameter p => Json.mkObj [("var", toJson p.index)]
  | .constructor (.declaration id) => Json.mkObj [("adt", declName env id), ("args", .arr #[])]
  | .application f t =>
    let head := tyJson env f
    let args := (head.getObjValAs? (Array Json) "args").toOption.getD #[]
    head.setObjVal! "args" (.arr (args.push (tyJson env t)))
  | .product a b => Json.mkObj [("pair", toJson [tyJson env a, tyJson env b])]
  | .constructor (.builtin .unit) => Json.mkObj [("builtin", "unit")]
  | .constructor (.builtin .word) => Json.mkObj [("builtin", "word")]
  | _ => .null

/-- Observe type and binding identity at each constructor and leaf, regardless
of whether the writer uses a pattern or a constructor application. -/
def termJson (env : ProgramEnvironment) (t : Generic.Term) : Json :=
  let wrap (tag : Json) (args : List Json) := toJson [tag, tyJson env t.type, toJson args]
  match t with
  | .field _ i => wrap (toJson i) []
  | .ctor _ id fs => wrap (toJson [toJson (declName env id.dataType), toJson id.constructorIndex])
      (fs.map (termJson env))
  | .unit => wrap "unit" []
  | .pair a b => wrap "pair" [termJson env a, termJson env b]
  | .inl _ v => wrap "inl" [termJson env v]
  | .inr _ v => wrap "inr" [termJson env v]

def genericEnv (module generic proxy sum : ParsedFile) :
    IO (Prepared.Module × ProgramSignatures × ProgramEnvironment × Resolved.DeclarationId) := do
  let env ← get (buildProgramEnvironment [module, generic, proxy, sum])
  let sigs ← get (buildProgramSignatures env)
  let m ← get (prepareModule (← sourceModule module))
  let some id := (env.typesNamed "sum").head? | throw (IO.userError "no prelude sum")
  return (m, sigs, env, id.id)

def emitGeneric (m : Prepared.Module) (env : ProgramEnvironment) : IO Unit := do
  for d in m.declarations do
    let obj := Json.mkObj
    let name := nameOf m.written.id d.path
    let row (xs : List (String × Json)) :=
      (obj (([("case", "dispatch"), ("name", name), ("origin", origin m d)] : List (String × Json)) ++ xs)).compress
    match d.head with
    | .genericImpl p =>
      IO.println (row [("trait", declName env p.generic), ("typeParams",
        toJson (p.dataType.source.value.parameters.map (fun ps => ps.elements.toList.map (·.value)) |>.getD [])),
        ("main", tyJson env p.nominal), ("rep", tyJson env p.representation)])
    | .genericMethod p direction =>
      let (arg, ret, arms) := p.method direction
      let body := arms.map fun arm => toJson [termJson env arm.pattern, termJson env arm.result]
      IO.println (row [("param", tyJson env arg), ("ret", tyJson env ret), ("arms", toJson body)])
    | _ => pure ()

def fixture (name : String) : IO String :=
  IO.FS.readFile (preparedDir / "fixtures" / (name ++ ".sol"))

def testMembers : IO Unit := do
  for (name, member) in [("invalid-member", "f"), ("forward-member", "first")] do
    let file ← parsed (← fixture name)
    let env ← get (buildProgramEnvironment [file])
    let m ← get (prepareModule (← sourceModule file))
    let some d := m.declarations.find? (·.path == ["C", member]) | throw (IO.userError member)
    match m.checkWritten env d.origin.key with
    | .error (.inference (.noMatchingOverload "missing" [])) => check (name == "invalid-member") name
    | .ok _ => check (name == "forward-member") name
    | .error e => throw (IO.userError (reprStr e))
  let file ← parsed ("pragma solcore; contract C { function ping() public {} " ++
    "function keep(x:DispatchNameTy_C_ping) returns (DispatchNameTy_C_ping) { return x; } }")
  let env ← get (buildProgramEnvironment [file])
  let m ← get (prepareModule (← sourceModule file))
  let some d := m.declarations.find? (·.path == ["C", "keep"]) | throw (IO.userError "keep")
  let _ ← get (m.checkWritten env d.origin.key)
  let file ← parsed "pragma solcore; contract C { constructor(a:word, b:bool, c:word) payable {} }"
  let m ← get (prepareModule (← sourceModule file))
  let some deploy := m.declarations.find? (·.origin.key.generated == some .deployment)
    | throw (IO.userError "deploy")
  let .function _ (.deployment init copy true) := deploy.head | throw (IO.userError "payable deploy")
  let some initializer := m.find? init | throw (IO.userError "init")
  let some copier := m.find? copy | throw (IO.userError "copy")
  let .function sig (.initializer ⟨[], some _⟩) := initializer.head | throw (IO.userError "explicit init")
  check (sig.parameters.elements.length == 3) "constructor parameters"
  let .function sig (.copyArguments _) := copier.head | throw (IO.userError "copy arguments")
  let some ret := sig.returnsClause | throw (IO.userError "copy result")
  match ret.types.elements with
  | [⟨_, .tuple [a, ⟨_, .tuple [b, c]⟩]⟩] =>
    check ([a, b, c].map simpleType == ["word", "bool", "word"]) "argument product order"
  | _ => throw (IO.userError "copier must return the packed argument product")
  let file ← parsed (← fixture "name-collision")
  match prepareModule (← sourceModule file) with
  | .error (.duplicateGeneratedType "DispatchNameTy_C_ping" _ _) => pure ()
  | _ => throw (IO.userError "dispatch name captured a written type")
  check (dispatchName "A" "B_C" == "DispatchNameTy_A_B_C__1_3" &&
    dispatchName "A_B" "C" == "DispatchNameTy_A_B_C__3_1") "underscore name disambiguation"
  let text := "pragma solcore; function f() {} contract A { function f(x:word) public {} function f(x:bool) public {} } " ++
    "contract B { function f() public {} }"
  let multi ← get (prepareModule (← sourceModule (← parsed text)))
  let phases := multi.declarations.map fun d => match d.origin.key.generated with
    | some .dispatchName | some .sigStringImpl | some .sigStringMethod => true | _ => false
  check (phases.takeWhile id == List.replicate 6 true && (phases.drop 6).all (!·)) "preamble order"
  let some d := multi.declarations.find? (·.path == ["A", "$solcore$dispatch$main"]) | throw (IO.userError "A")
  let .function _ (.runtime plan) := d.head | throw (IO.userError "runtime")
  let [left, right] := plan.methods | throw (IO.userError "overloads")
  check (left.member != right.member && left.nameType == right.nameType &&
    (multi.functionsNamed d.origin.key "f").length == 2) "overload identities or member scope"
  let m ← get (prepareModule (← sourceModule (← parsed (← fixture "layout"))))
  let some d := m.declarations.find? (·.path == ["Layout", "tail", "ref"]) | throw (IO.userError "tail")
  let .function _ (.fieldRef place) := d.head | throw (IO.userError "field")
  let some wideDecl := m.declarations.find? (·.path == ["Wide"]) | throw (IO.userError "Wide")
  let some head := m.dataHead? wideDecl | throw (IO.userError "missing Wide head")
  let wide := Ty.nominal head.id
  let t ← get (place.offsetType (fun x => if simpleType x == "Wide" then .ok wide else .error "type"))
  check (t == Ty.product wide Ty.unit) "two-slot predecessor"

def spanText (text : String) (s : SourceSpan) : String :=
  String.fromUTF8! (text.toUTF8.extract s.startByte s.endByte)

def initializerOf (m : Prepared.Module) : IO (Declaration × InitializerPlan) := do
  let some d := m.declarations.find? (·.path == ["C", "constructor"]) | throw (IO.userError "constructor")
  let .function _ (.initializer p) := d.head | throw (IO.userError "initializer recipe")
  return (d, p)

def testInitializers : IO Unit := do
  for (name, expected) in [("field-initializer", [("x", "17")]),
      ("initializer-scope", [("first", "later"), ("later", "17"), ("last", "later")])] do
    let text ← fixture name
    let file ← parsed text
    let m ← get (prepareModule (← sourceModule file))
    let (d, plan) ← initializerOf m
    let some start := m.declarations.find? (·.path == ["C", "$solcore$constructor$start"])
      | throw (IO.userError "deployment")
    let .function _ (.deployment init _ _) := start.head | throw (IO.userError "deployment recipe")
    check (init == d.origin.key) "deployment must call the initializer that holds the stores"
    let mut observed := []
    for a in plan.assignments do
      let generated ← get (a.assignment Ty.word none)
      let some target := m.find? generated.target | throw (IO.userError "field place")
      let some scope := m.find? generated.scope | throw (IO.userError "initializer scope")
      check (scope.path == ["C"] && scope.origin.key != d.origin.key) "constructor parameter capture"
      check (!generated.originName.isEmpty &&
        generated.field == target.origin.key.anchor) "statement provenance"
      let .assignValue ⟨_, .identifier lhs⟩ ⟨_, .equal⟩ rhs := generated.statement.value
        | throw (IO.userError "expected ordinary assignment")
      check (target.path == ["C", lhs.value, "ref"] && rhs == a.value) "assignment place or RHS changed"
      observed := (lhs.value, spanText text rhs.span) :: observed
      if let .identifier id := rhs.value then
        let some read := m.fieldNamed? generated.scope id.value | throw (IO.userError "field read")
        check (read.path == ["C", "later", "ref"]) "shadowed or cross-contract read"
        if lhs.value == "first" then
          let some i := a.field.member | throw (IO.userError "field anchor")
          let some j := read.origin.key.anchor.member | throw (IO.userError "read anchor")
          check (i < j) "forward storage read"
    check (observed.reverse == expected) "field assignments in declaration order"
    match plan.constructor with
    | none => check (name == "field-initializer") "lost constructor body"
    | some ctor =>
      check (name == "initializer-scope" && spanText text ctor.value.body.span == "{ first = later; }" &&
        spanText text ctor.value.parameters.span == "(later:word)") "written tail or parameters changed"
    let env ← get (buildProgramEnvironment [file])
    match m.checkWritten env d.origin.key with
    | .error (.requiresFieldAssignments k) => check (k == d.origin.key) "constructor key"
    | _ => throw (IO.userError "checked constructor without its initializer prefix")
  let file ← parsed (← fixture "initializer-mapping")
  match prepareModule (← sourceModule file) with
  | .error (.mappingInitializer _) => pure ()
  | _ => throw (IO.userError "mapping initializer")
  -- An alias is resolved after preparation. Check the same boundary on the
  -- native mapping and on the full-source nominal std mapping identity.
  let file ← parsed "pragma solcore; type Table = mapping(word => word); contract C { x:Table = x; }"
  let env ← get (buildProgramEnvironment [file])
  let m ← get (prepareModule (← sourceModule file))
  let (_, plan) ← initializerOf m
  let [a] := plan.assignments | throw (IO.userError "alias initializer")
  let some d := m.find? a.target | throw (IO.userError "target")
  let .function _ (.fieldRef place) := d.head | throw (IO.userError "place")
  let some scope := m.declarationId? a.scope | throw (IO.userError "type scope")
  let resolved ← get (resolveProgramTypeExpr env ⟨m.written.id, scope, []⟩ place.field.value.type)
  let nominal := Ty.application (.application (.nominal scope) .word) .word
  for (ty, id) in [(resolved, none), (nominal, some scope)] do
    match a.assignment ty id with
    | .error (.mappingInitializer s) => check (s == a.value.span) "mapping diagnostic"
    | _ => throw (IO.userError "resolved mapping initializer")
  let some otherId := m.declarationId? d.origin.key | throw (IO.userError "field reference identity")
  let _ ← get (a.assignment nominal (some otherId))

def testRuntimeMain : IO Unit := do
  for text in [← fixture "runtime-main", "pragma solcore; contract C { constructor() {} " ++
      "function helper() {} function main() { helper(); } }"] do
    let file ← parsed text
    let m ← get (prepareModule (← sourceModule file))
    let some d := m.declarations.find? (·.path == ["C"]) | throw (IO.userError "contract")
    let .contract _ runtime := d.head | throw (IO.userError "contract runtime")
    let some entry := m.find? runtime | throw (IO.userError "runtime key")
    check (entry.path == ["C", "main"] && runtime.generated.isNone &&
      !m.declarations.any (·.origin.key.generated == some .runtime)) "written runtime"
    let _ ← get (m.checkWritten (← get (buildProgramEnvironment [file])) runtime)
  let conflicts ← fixture "runtime-conflicts"
  for src in [conflicts, conflicts.replace "main()" "main() public"] do
    match prepareModule (← sourceModule (← parsed src)) with
    | .error (.runtimeMain errors) =>
      check (errors.map (fun e => spanText src e.memberSpan) == ["first", "fallback() {}", "last"] &&
        errors.all (fun e => spanText src e.mainSpan == "main")) "runtime conflict labels or order"
    | _ => throw (IO.userError "missing runtime conflicts")
  let text := "pragma solcore; contract A { function main() {} fallback() {} } " ++
    "contract B { function f() public {} function main() {} }"
  match prepareModule (← sourceModule (← parsed text)) with
  | .error (.runtimeMain [a, b]) =>
    check (spanText text a.memberSpan == "fallback() {}" && spanText text b.memberSpan == "f" &&
      spanText text a.mainSpan == "main" && spanText text b.mainSpan == "main" &&
      a.mainSpan.endByte < b.mainSpan.startByte) "conflicts must name their own contract's main"
  | _ => throw (IO.userError "missing single-member conflicts across contracts")
  for src in [← fixture "public-runtime-main",
      "pragma solcore; contract C { constructor() {} function main() public {} function helper() {} }"] do
    let m ← get (prepareModule (← sourceModule (← parsed src)))
    let some d := m.declarations.find? (·.path == ["C"]) | throw (IO.userError "contract")
    let .contract _ runtime := d.head | throw (IO.userError "contract runtime")
    check (((m.find? runtime).map (·.path)) == some ["C", "main"] && runtime.generated.isNone &&
      (m.publicMembers d.origin.key).map (·.2.name.value) == ["main"] &&
      (m.fallbackMember? d.origin.key).isNone &&
      !m.declarations.any (·.origin.key.generated == some .dispatchName)) "public main surface"
  match prepareModule (← sourceModule (← parsed "pragma solcore; contract C { function main(x:word) {} }")) with
  | .error (.mainParameters _) => pure ()
  | _ => throw (IO.userError "runtime main arity")
  match prepareModule (← sourceModule (← parsed "pragma solcore; contract C { function main() {} function main() {} }")) with
  | .error (.multipleRuntimeMains first second) => check (first.endByte < second.startByte) "duplicate labels"
  | _ => throw (IO.userError "ambiguous runtime key")

inductive Sample where
  | value (n : Nat)
  | node (tag : Generic.Constructor) (children : List Sample)
  deriving Repr, BEq

def sampleOps : Generic.Constructors Sample where
  construct := Sample.node
  unpack kind v := match v with
    | .node tag children => if tag == kind then some children else none
    | _ => none

def testRoundTrip (p : Generic.Plan) : IO Unit := do
  let [z, one, many] := p.dataType.constructors | throw (IO.userError "variant constructors")
  let v := Sample.value
  let pair a b := Sample.node .pair [a, b]
  let inl a := Sample.node .inl [a]
  let inr a := Sample.node .inr [a]
  let payload := pair (v 7) (v 11)
  let cases := [
    (Sample.node (.nominal z.id) [], inl (.node .unit [])),
    (.node (.nominal one.id) [payload], inr (inl payload)),
    (.node (.nominal many.id) [v 1, v 2, v 3], inr (inr (pair (v 1) (pair (v 2) (v 3)))))]
  for (value, rep) in cases do
    check (p.apply? .fromAdt sampleOps value == some rep) "from match"
    check (p.apply? .toAdt sampleOps rep == some value) "to match"
  check ((p.apply? .toAdt sampleOps (inl (v 0))).isNone) "malformed representation"
  check ((p.apply? .fromAdt sampleOps (.node (.nominal one.id) [v 1, v 2])).isNone) "wrong arity"

def testGeneric (stdRoot : System.FilePath) : IO Unit := do
  let generic ← parsed (← IO.FS.readFile (stdRoot / "Generic.sol")) .standard "Generic.sol"
  let sum ← parsed builtinSumSource .standard "builtinsum.sol"
  let std ← parsed (← IO.FS.readFile (stdRoot / "std.sol")) .standard "std.sol"
  let dispatch ← parsed (← IO.FS.readFile (stdRoot / "dispatch.sol")) .standard "dispatch.sol"
  -- Resolve the original declaration heads in a cut. The rest of std needs the
  -- full-source type and evidence lanes, independent of declaration preparation.
  let proxyExport ← parsed "export { Proxy(*) };" .standard "std.sol"
  let proxy := { std with items := (std.items.filter fun i => match i.value with
    | .enum e => e.value.name.value == "Proxy" | _ => false) ++ proxyExport.items }
  let cut := { dispatch with items := dispatch.items.filter fun i => match i.value with
    | .enum _ | .importDecl _ | .pragmaDecl _ => true | _ => false }
  let (m, sigs, env, id) ← genericEnv cut generic proxy sum
  let complete ← get (m.withGenerics env sigs id)
  emitGeneric complete env
  for importText in ["import { Generic as G } from std.Generic;", "import std.Generic;"] do
    let file ← parsed ("pragma solcore; " ++ importText ++ " enum E { K(word) }")
    let (m, sigs, env, id) ← genericEnv file generic proxy sum
    let result ← get (m.withGenerics env sigs id)
    check (result.declarations.any (·.path == ["E", "impl#Generic"])) "visible standard Generic"
  let hidden ← parsed "pragma solcore; import * from std.Generic hiding { Generic }; enum E { E }"
  let (m, sigs, env, id) ← genericEnv hidden generic proxy sum
  check ((← get (m.withGenerics env sigs id)).declarations.length == m.declarations.length)
    "hidden Generic derived an instance"
  let localFile ← parsed "pragma solcore; import * from std.Generic; contract C<a> { enum Inner { K(a) } }"
  let (m, sigs, env, id) ← genericEnv localFile generic proxy sum
  check ((← get (m.withGenerics env sigs id)).declarations.length == m.declarations.length)
    "captured contract parameter"
  let defn ← parsed "pragma solcore; import manual; import * from std.Generic; export { E(*) }; enum E { E(word) }"
    .main "defs.sol"
  let manual ← parsed ("pragma solcore; import * from defs; import * from std.Generic; " ++
    "impl Generic<E,word> { function from(x:E) returns (word) { return 0; } " ++
    "function to(x:word) returns (E) { return E(x); } }") .main "manual.sol"
  let env ← get (buildProgramEnvironment [defn, manual, generic, proxy, sum])
  let sigs ← get (buildProgramSignatures env)
  let m ← get (prepareModule (← sourceModule defn))
  match m.withGenerics env sigs id with
  | .error (.derive (.manualConflict _)) => pure ()
  | _ => throw (IO.userError "visible manual impl across import cycle")
  for name in ["variants", "excluded", "manual"] do
    let file ← parsed (← fixture name)
    let (m, sigs, env, id) ← genericEnv file generic proxy sum
    let prepared ← get (m.withGenerics env sigs id)
    let plans : List Generic.Plan := prepared.declarations.filterMap fun d => match d.head with
      | .genericImpl p => some p | _ => none
    if name == "variants" then
      let [p] := plans | throw (IO.userError "missing variant plan")
      testRoundTrip p
      match p.fromArms.map (fun a : Generic.Arm => a.result) with
      | [.inl _ .unit, .inr _ (.inl _ (.field (.product _ _) 0)),
         .inr _ (.inr _ (.pair (.field _ 1) (.pair (.field _ 2) (.field _ 3))))] => pure ()
      | _ => throw (IO.userError "sum paths, unary tuple field or field indices")
    else check plans.isEmpty name
    if name == "manual" then
      let file := { file with items := file.items.filter fun i => match i.value with
        | .pragmaDecl p => p.value.name.value != "no-generic-instance-for" | _ => true }
      let (m, sigs, env, id) ← genericEnv file generic proxy sum
      match m.withGenerics env sigs id with
      | .error (.derive (.manualConflict _)) => pure ()
      | _ => throw (IO.userError "missing manual Generic conflict")

end PreparedTest

def main : IO Unit := do
  let pkg := preparedDir / "../.."
  let repo := pkg / ".."
  PreparedTest.testMembers
  PreparedTest.testInitializers
  PreparedTest.testRuntimeMain
  PreparedTest.testGeneric (repo / "std")
  for (name, path) in [("ownable", repo / "tests/e2e/ownable/main.sol"),
      -- Copies of examples that solcore-rs keeps (`Tests/Fixtures/MiniERC20/README.md`).
      ("erc20", pkg / "Tests/Fixtures/MiniERC20/erc20/main.sol"),
      ("public", pkg / "Tests/Fixtures/MiniERC20/erc20-public/main.sol"),
      ("returning", pkg / "Solcore/Prove/Load/Test/fixtures/returning/main.sol")] do
    PreparedTest.observeContract name path
  for name in ["asm-scope", "asm-string-escapes", "ignored-call-effects", "proxy-variant"] do
    PreparedTest.observeContract name (repo / "tests/e2e" / name / "main.sol")
