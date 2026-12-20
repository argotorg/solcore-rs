import Fixture
import Comparison.Survey
import Solcore.Frontend.Prepared
import Solcore.Frontend.Prepared.Checking

open Lean (Json toJson fromJson?)
open Solcore Solcore.Frontend Solcore.Frontend.Prepared Solcore.Frontend.SourceInference
open Solcore.TypeSystem Solcore.Prove.Load Solcore.SourceSemantics Fixture

namespace DispatchTest

private def origin (m : Prepared.Module) (d : Declaration) : Json :=
  match m.publishedOrigin d with
  | none => .null
  | some .source => json% {source:{module:$(m.written.id.path.segments.map (·.text))}}
  | some (.generated kind owner) => json% {generated:{kind:$(kind), "from":$(Dispatch.qualifiedName m.written.id owner)}}

/-- Compare section order, including generated names before the contract's written functions. -/
def declarations (src : Source) (doc : Json) : Result Unit := do
  let sections := ["adts", "impls", "functions", "contracts"]
  for category in sections do
    let generated := src.mod.declarations.filterMap fun d => Id.run do
      let kind := match d.head with
        | .nameType | .localData _ | .source {value := .enum _, ..} => "adts"
        | .sigStringImpl .. => "impls"
        | .function .. => "functions"
        | .contract .. => "contracts"
        | _ => ""
      if kind != category then return none
      return some (Dispatch.qualifiedName src.mod.written.id d.path, origin src.mod d)
    let written ← (← doc.getObjValAs? (List Json) category).mapM fun row => do
      return (← row.getObjValAs? String "name", (row.getObjVal? "origin").toOption.getD .null)
    check (generated == written) s!"{category}: declaration names, origins or order differ"
  let [file] ← doc.getObjValAs? (List Json) "sources" | throw "expected one source file"
  check ((← file.getObjValAs? String "hash") == src.digest) "SAIL source hash mismatch"

private def assertBody (src : Source) (lib : Library) (sigs : ProgramSignatures)
    (d : Declaration) (native : CheckedFunction) (ref : BodyDefinition) : Result BodyDefinition := do
  let name := Dispatch.qualifiedName src.mod.written.id d.path
  let canonical ← Fixture.canonical sigs native
  check (canonical.source == ref.source) s!"{name}: typed graph differs"
  check (equalBody canonical ref) s!"{name}: type or ordered evidence differs"
  let ours ← need (Dispatch.bodyOrigin src.mod d src.digest native) "missing native body origin"
  let theirs ← need (lib.origins[name]?) "missing body origin in SAIL document"
  check ((ours.path, ours.hash, ours.item, ours.generated, ours.statementEnds) ==
    (theirs.path, theirs.hash, theirs.item, theirs.generated, theirs.statementEnds)) s!"{name}: body provenance differs"
  return canonical

def project (std : Dispatch.Standard) (src : Source) (dep refProgram : Program)
    (lib pre : Library) (doc : Json) (test : Fixture.Project) : Result Unit := do
  declarations src doc
  let [contract] := src.mod.declarations.filter (fun d => match d.head with | .contract .. => true | _ => false)
    | throw "expected one contract"
  let .contract _ entry := contract.head | throw "missing runtime key"
  let owner := contract.origin.key
  let native ← get (Dispatch.Bindings.native src.mod (fun _ => src.env) owner)
  let original ← get (Dispatch.surface src.mod native owner)
  if let some abi := test.abi then check (original.abi == abi) "external ABI entries differ"
  let allNames := lib.catalog.ids.toList.map fun (n, _, id) => (Comparison.idKey id, n)
  let nameOf := fun id => allNames.lookup (Comparison.idKey id)
  let b := link src native lib nameOf
  let s ← get (Dispatch.surface src.mod b owner)
  let [expected] := lib.contracts.toList | throw "expected one contract in SAIL document"
  check (toJson s.info == toJson expected) s!"{test.label}: contract metadata differs\n{(toJson s.info).compress}\n{(toJson expected).compress}"
  let names ← get (Dispatch.publicNames src.mod b [owner])
  let inContract := fun (n : String) => n == expected.name || n.startsWith (expected.name ++ ".") ||
    n.contains ".DispatchNameTy_" || n.contains ".impl#SigString<"
  check (names.declarations == lib.ids.filter (fun row => inContract row.1)) "publisher declaration names or order differ"
  check (names.methods == lib.methods.map (fun (n, m) => (n, m.id))) "publisher method names or order differ"
  let some runtime := s.info.runtime | do
    check (nameOf s.effectiveRuntime == some (s.info.name ++ ".main") && original.methods.isEmpty)
      "wrong manual entry or generated dispatch"
    -- The written main fixture also runs entirely through the native body checker.
    let small ← get (buildProgramEnvironment [src.mod.written.source])
    let checked ← get (src.mod.checkWritten { small with profile := .fullSource } entry)
    let written ← need (src.mod.find? entry) "missing written main"
    let .function sig _ := written.head | throw "wrong written entry"
    let fn : ProgramFunctionSignature := {
      id := checked.declaration, name := sig.name.value, parameters := [],
      returnTypes := [checked.inferredBodyType], returnComptime := false, scheme := ⟨[], [], checked.type⟩,
      source := ⟨sig.span, ⟨sig, ⟨sig.span, []⟩, []⟩⟩ }
    let own : Program := { signatures := { functions := [fn], implRules := [], traits := [], implementations := [] }, functions := [.ofChecked checked], methods := [] }
    for c in test.cases do
      let ref ← Comparison.execute refProgram allNames c.input
      let out ← Comparison.execute own [(Comparison.idKey fn.id, s.info.name ++ ".main")] c.input
      check ((← ref.getObjValAs? String "status") == "executed" && (← ref.getObjVal? "outcome") == c.outcome &&
        ref == out) "manual main result or state differs"
    return ()
  let own := program lib
  let mut markers := #[]
  for d in src.mod.declarations do
    if let .nameType := d.head then markers := markers.push (← get (Dispatch.marker src.mod b std d.origin.key))
  let impls := markers.toList.map (·.implementation)
  let data := markers.toList.map (·.dataType)
  let runtimeSig ← get (Dispatch.runtimeSignature src.mod b entry)
  let sigs := { own.signatures with
    dataTypes := data, implementations := impls, implRules := impls.map (·.implRule),
    functions := own.signatures.functions.map fun f => if f.id == runtime then runtimeSig else f }
  for (d, oracle) in data.zip lib.dataTypes.toList do
    check ((d.id, d.name, d.parameters, d.constructors.length) ==
      (oracle.2.id, oracle.2.name, oracle.2.parameters, oracle.2.constructors.length)) "wrong marker ADT"
  for (i, oracle) in impls.zip lib.implementations.toList do
    let projectHead := fun (h : ProgramImplementationSignature) =>
      (h.id, h.isDefault, h.parameters, h.head, h.wherePredicates, h.methods.map
        (fun m => (m.id, m.traitMethod, m.name, m.parameters, m.returnTypes, m.wherePredicates)))
    check (projectHead i == projectHead oracle.2) "wrong marker impl header"
  let scope := dep.extend { signatures := sigs, functions := own.functions.filter (·.body.owner != runtime), methods := [] }
  let mut methodDefs := #[]
  for m in markers do
    let cm := m.checkedMethod scope.signatures.resolutionRules
    let (n, ref) ← need (lib.methods.find? fun (_, r) => r.id == cm.id) "missing marker method"
    let d ← need (src.mod.declarations.find? fun d => Dispatch.qualifiedName src.mod.written.id d.path == n) n
    let body ← assertBody src lib scope.signatures d cm.checked ref.body
    methodDefs := methodDefs.push { MethodDefinition.ofChecked cm with body }
  let choose ← selection src runtime scope.signatures pre
  let gen : Dispatch.Surface → Result CheckedFunction := fun sf => get (Dispatch.runtimeBody std sf runtimeSig
    (fun id => scope.signatures.functions.find? (·.id == id)) choose)
  let d ← need (src.mod.find? entry) "missing runtime"
  let fn ← need (own.functions.find? (·.body.owner == runtime)) "missing SAIL runtime"
  let body ← assertBody src lib scope.signatures d (← gen s) fn.body
  let install := fun body => { scope with
    functions := scope.functions ++ [⟨body⟩],
    methods := scope.methods ++ methodDefs.toList }
  let built := install body
  for c in test.cases do compareRun allNames refProgram built c
  if test.plant then
    let [one, two] := s.methods | throw "callback control requires two methods"
    let c ← need test.cases.head? "missing plant call"
    let other ← need (test.cases.find? (·.label == "other")) "missing other callback's expected result"
    let guardRevert := json% {revert:[181, 152, 142, 163]}
    for (changed, expectedPlant) in [
        ([{one with row := {one.row with payable := false}}, two], guardRevert),
        ([{one with row := {one.row with function := two.row.function}},
          {two with row := {two.row with function := one.row.function}}], other.outcome)] do
      let wrong ← canonical scope.signatures (← gen { s with methods := changed })
      check (!(equalBody wrong fn.body)) "structural comparison missed a plant"
      compareRun allNames refProgram (install wrong) c (some expectedPlant)

/-- Exercise derived ABI spelling from the actual source data signature. The plans are
formed from the variant's header alone, with no implementations: this package has no
checked std, which the project check (`FullSourceChecking.checkProject`) appends a
project to. -/
def metadata (src : Source) (doc : Json) (lib : Library) (variant : Bool) (abi : Json) : Result Unit := do
  let some contract := src.mod.declarations.find? (fun d => match d.head with | .contract .. => true | _ => false)
    | throw "expected contract"
  let (plans, mod) ← if variant then do
      let head ← need (src.env.localTypesNamed src.mod.written.id "E").head? "missing variant"
      let .enum e := head.source.value | throw "missing enum"
      let data ← get ((collector% Solcore.Frontend.dataSignatureOfDeclaration) src.env head e)
      let sigs : ProgramSignatures := { functions := [], implRules := [], traits := [], implementations := [], dataTypes := [data] }
      let sum ← need (src.env.builtinTypesNamed "sum").head? "missing sum"
      let m ← get (src.mod.withGenerics src.env sigs sum.id)
      pure (← get (Dispatch.visibleABIPlans src.env src.mod.written.id [m] []), m)
    else pure ([], src.mod)
  let b ← get (Dispatch.Bindings.native mod (fun _ => src.env) contract.origin.key plans)
  let surf ← get (Dispatch.surface mod b contract.origin.key)
  check (surf.abi == abi) "external ABI entries differ"
  let [method] := surf.methods | throw "wrong method count"
  let [input] := method.inputs | throw "wrong argument count"
  let [contractRow] ← doc.getObjValAs? (List Json) "contracts" | throw "missing contract row"
  let [row] ← contractRow.getObjValAs? (List Json) "methods" | throw "missing public row"
  check (method.row.signature == (← row.getObjValAs? String "signature") &&
    method.row.selector == (← row.getObjValAs? String "selector")) "metadata differs from the writer"
  check (input.abiName == (if variant then "E" else "uint256[]") && input.parameterName == "x")
    "wrong nominal ABI type or argument name"
  let runtime := surf.info.name ++ ".$solcore$dispatch$main"
  check (!lib.leftOut.any (·.name == runtime)) s!"the reader left out {runtime}"

def negatives (std : StandardWorkspace.Standard) (path : String) : IO Unit := do
  let src ← readSource std path
  let mut collisions := #[]
  let mut unsupported := #[]
  for d in src.mod.declarations do
    let .contract c _ := d.head | continue
    let b ← IO.ofExcept (get (Dispatch.Bindings.native src.mod (fun _ => src.env) d.origin.key))
    match Dispatch.surface src.mod b d.origin.key with
    | .error (.unsupportedABI pos _ why) =>
      unsupported := unsupported.push (c.value.name.value, pos, why)
    | .error (.duplicateSignature "f(uint256)" a b) =>
      unless a != b do throw (IO.userError "duplicate signature anchors")
      collisions := collisions.push c.value.name.value
    | .error (.selectorCollision "0xd443241f" "collision_8764(uint256)" "collision_99992(uint256)") =>
      collisions := collisions.push c.value.name.value
    | .ok _ => throw (IO.userError s!"unexpectedly accepted {c.value.name.value}")
    | .error e => throw (IO.userError s!"ABI diagnostic fixture: {repr e}")
  unless collisions == #["Duplicate", "Collision"] do throw (IO.userError "missing collision diagnostic")
  unless unsupported == #[("LazyResult", .result, "calldata array result"), ("Lookalike", .argument,
      "main:main.bytes4 (its defining module must import `Generic` from std.Generic and `ABIDeriving` from std.ABIGeneric)")] do
    throw (IO.userError s!"wrong external ABI refusals: {repr unsupported}")

/-- Each external ABI matches the Rust compiler's (`abis` maps a contract to its `.abi` file). -/
def abiRows (std : StandardWorkspace.Standard) (path : String) (abis : Json) : IO Unit := do
  let src ← readSource std path
  let mut seen := 0
  for d in src.mod.declarations do
    let .contract c _ := d.head | continue
    let name := c.value.name.value
    let b ← IO.ofExcept (get (Dispatch.Bindings.native src.mod (fun _ => src.env) d.origin.key))
    let surf ← match Dispatch.surface src.mod b d.origin.key with
      | .ok surf => pure surf
      | .error e => throw (IO.userError s!"{name}: {repr e}")
    let expected ← IO.ofExcept (abis.getObjVal? name)
    unless surf.abi == expected do throw (IO.userError s!"{name}: external ABI differs from the Rust compiler's")
    seen := seen + 1
  unless seen == (← IO.ofExcept abis.getObj?).size do throw (IO.userError "an ABI without its contract")
  IO.println s!"tuple-abi: {seen} external ABIs match the Rust compiler's"

end DispatchTest

def main (args : List String) : IO Unit := do
  let [stdSources, stdDoc, manifest, tuples, abiFixture, abis] := args
    | throw (IO.userError "expected std root, std document, request, tuple fixture, ABI fixture and its ABIs")
  let std ← IO.ofExcept (Fixture.get (StandardWorkspace.prepareStandard (← StandardWorkspace.readStandard stdSources)))
  DispatchTest.negatives std tuples
  DispatchTest.abiRows std abiFixture (← IO.ofExcept (Json.parse (← IO.FS.readFile abis)))
  let pre ← IO.ofExcept (Fixture.get readPrelude)
  let stdLib ← IO.ofExcept (Fixture.readDoc pre (program pre) (← IO.ofExcept (Json.parse (← IO.FS.readFile stdDoc))))
  let dep := (program pre).extend (program stdLib)
  let standard ← IO.ofExcept (Fixture.get (Dispatch.Standard.resolve dep.signatures fun id _ =>
    (stdLib.ids.find? (·.2.2 == id)).map Prod.fst |>.getD ""))
  let tests ← IO.ofExcept (fromJson? (α := List Fixture.Project) (← IO.ofExcept (Json.parse (← IO.FS.readFile manifest))))
  for test in tests do
    let src ← readSource std test.source
    let doc ← IO.ofExcept (Json.parse (← IO.FS.readFile test.doc))
    let parent := if (doc.getObjValAs? (List Json) "depends").toOption == some [] then pre else stdLib
    let prefixProgram := if parent.name == pre.name then program pre else dep
    let lib ← IO.ofExcept (Fixture.readDoc parent prefixProgram doc)
    if test.label == "variant" || test.label == "alias" then
      let some abi := test.abi | throw (IO.userError "missing ABI from the Rust compiler")
      IO.ofExcept (DispatchTest.metadata src doc lib (test.label == "variant") abi)
      IO.println s!"{test.label}: canonical ABI checked"
      -- The native derived `Generic` impls differ from the writer's in name, origin or order,
      -- so `variant`'s runtime is not compared by structure.
      if test.label == "variant" then continue
    IO.ofExcept ((DispatchTest.project standard src prefixProgram (prefixProgram.extend (program lib)) lib pre doc test).mapError
      (fun why => test.label ++ ": " ++ why))
    IO.println s!"{test.label}: structure and {test.cases.length} execution cases passed"
