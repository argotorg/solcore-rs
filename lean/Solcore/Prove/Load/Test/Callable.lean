import Solcore.Prove.Load.SourcePrelude
import Solcore.Prove.Load.SourcePrelude.Native
import Solcore.Prove.Load.Test.Refused
import Solcore.Frontend.SourcePrelude.Check
import Solcore.Frontend.SourcePrelude.Environment

namespace Solcore.Prove.Load.Test.Callable

open Frontend SourceInference SourceSemantics

solcore_load_source_prelude NativePrelude

example : Determinism.FaultCatalog NativePrelude.program := NativePrelude.faultCatalog
example : NativePrelude.names.map (·.1) = Sol.Prelude.names.map (·.1) := rfl
example : NativePrelude.program.methods.length = 9 := rfl
example : NativePrelude.program.signatures.implementations.map (·.parameters.length) =
    [1, 2, 3, 4, 5, 6, 7, 8, 9] := rfl
open Lean in
private def rejectWrongArity (prelude : Library) (doc : Json) (n : Nat) : IO Unit := do
  let word := json% {builtin:"word"}
  let packed := (List.range (n-1)).foldl (fun tail _ => json% {pair:[$word,$tail]}) word
  let fn := json% {fn:{params:$(List.replicate n word),ret:$word}}
  let evidence := json% {builtin:{trait:{builtin:"invokable"},main:$fn,args:[$packed,$word]}}
  let callee := json% {k:"param",index:0,name:"f",ty:$fn}
  let lit := json% {k:"lit",int:"1",ty:$word}
  let call := json% {k:"call",callee:$callee,args:$(List.replicate (n-1) lit),invoke:$evidence,ty:$word}
  let f := json% {name:"lib:t.bad",typeParams:[],preds:[],params:[{name:"f",ty:$fn,comptime:false}],
    ret:$word,body:[{k:"return",value:$call}]}
  let .error (.bad why) := readLibrary (some prelude) (doc.setObjVal! "functions" (.arr #[f]))
    | throw (IO.userError "accepted inconsistent callable arity")
  unless why.contains s!"invokable expects {n} arguments, got {n-1}" do throw (IO.userError why)

/-- Reading the upper layer selects exactly the dictionary supplied by the lower one. -/
private def layerCheck : IO Unit := do
  let supplied := SourcePrelude.supply [12,9,12] SourcePrelude.fragment.names.declarations.toList
  unless supplied.map (·.1) == ["prelude:invokable9","prelude:invokable12"] do
    throw (IO.userError "unexpected source invocation dictionaries")
  let path := (← IO.currentDir) / "Solcore/Prove/Load/Test/fixtures/planted-invokable.sail.json"
  let doc ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile path))
  let read := fun (r : D Library) => IO.ofExcept (r.mapError reprStr)
  let prelude ← read readPrelude
  for n in [9,12] do rejectWrongArity prelude doc n
  let some (_, trait) := prelude.catalog.ids[invokableName]? | throw (IO.userError "missing trait")
  for (name, original) in prelude.methods do
    let expected := original.body.source
    let n := original.id.implementation.declarationIndex - ((prelude.implementations[0]?.map (·.2.id.declarationIndex)).getD 0)
    let generated := (Load.Callable.dictionary trait original.id.implementation n).method.body
    unless generated.source.inputs == expected.inputs && generated.source.nodes == expected.nodes &&
        generated.source.roots == expected.roots && generated.resultType == original.body.resultType do
      throw (IO.userError s!"typed dictionary differs from the prefix at {name}")
  let lower ← read (readLibrary (some prelude) doc)
  let functions ← IO.ofExcept (doc.getObjValAs? (Array Lean.Json) "functions")
  let some g := functions.find? (fun f => (f.getObjValAs? String "name").toOption == some "lib:t.g9")
    | throw (IO.userError "missing callable witness")
  let upperDoc := (((doc.setObjVal! "library" "upper").setObjVal! "depends"
    (Lean.toJson [Lean.Json.mkObj [("library", "lib"), ("hash", "planted-invokable")]])).setObjVal! "functions"
    (Lean.Json.arr #[g.setObjVal! "name" "upper:t.g9"]))
  let upper ← read (readLibrary (some lower) upperDoc)
  unless upper.leftOut.isEmpty && upper.implementations.isEmpty && upper.methods.isEmpty &&
      lower.implementations.size == 1 && lower.methods.size == 1 &&
      (upper.definitions[0]?.map (·.2.body.solvedRequirements.map (·.evidence))) ==
        (lower.definitions.toList.find? (·.1 == "lib:t.g9")).map (·.2.body.solvedRequirements.map (·.evidence)) do
    throw (IO.userError "the upper layer did not reuse the lower dictionary")
#eval layerCheck

private def nativeEnvironment (path : String) : Except String ProgramEnvironment := do
  let text := "pragma solcore;
    function ninth(a:word,b:word,c:word,d:word,e:word,f:word,g:word,h:word,i:word) returns(word) {return i;}
    function twelfth(a:word,b:word,c:word,d:word,e:word,f:word,g:word,h:word,i:word,j:word,k:word,l:word)
      returns(word) {return l;}
    function use9() returns(word) {let f=ninth; return f(1,2,3,4,5,6,7,8,9);}
    function use12() returns(word) {let f=twelfth; return f(1,2,3,4,5,6,7,8,9,10,11,12);}"
  let ws ← (Workspace.validate ⟨path,[⟨path,text⟩],[]⟩).mapError reprStr
  let some main := ws.files.head? | throw "missing callable fixture"
  let main ← (StandardReach.parseWithin main).mapError reprStr
  let standard := "pragma solcore; export { string }; enum string {}
    function concatLit(comptime x:string, comptime y:string) returns(string) {return x;}
    function strlenLit(comptime x:string) returns(word) {return 0;}
    function keccakLit(comptime x:string) returns(word) {return 0;}
    function keccakWordLit(comptime x:word) returns(word) {return x;}
    function revertLit(comptime x:string) returns(()) {return;}"
  let std ← (StandardReach.parseStandard ⟨"std.sol",standard⟩).mapError reprStr
  let env ← (buildProgramEnvironment [main,std]).mapError reprStr
  Frontend.SourcePrelude.prepareEnvironment {env with profile := .fullSource}

open Lean Elab Command in
private def publishLayer (ns parent : Name) (path : String) : CommandElabM Unit := do
  let entries := libraries.getState (← getEnv)
  let current ← getCurrNamespace
  let some base := entries.find? (·.namespaceName == current ++ parent)
    | throwError "missing callable prefix"
  let env ← ofExcept (nativeEnvironment path)
  let heads ← ofExcept ((buildProgramSignatures env).mapError reprStr)
  let sig ← SourcePrelude.prepareSignatures base heads
  let bodies ← ofExcept (sig.functions.mapM fun f => (Frontend.SourcePrelude.checkFunctionBody env sig f).mapError reprStr)
  let c : CheckedProgram := ⟨env,sig,bodies,[]⟩
  let some f := c.functions.find? (·.declaration.moduleId.library == .main) | throwError "missing fixture function"
  let imports := (← prefixEntries (some base)).flatMap (·.ids)
  let qualify := fun (id : Resolved.DeclarationId) (name : String) =>
    libraryKey id.moduleId.library ++ ":" ++ id.moduleId.path.render ++ "." ++ name
  let fs := c.signatures.functions.filterMap fun s =>
    if imports.any (·.2.2 == s.id) then none else some (qualify s.id s.name, Kind.function, s.id)
  let ds := c.signatures.dataTypes.filterMap fun d =>
    if imports.any (·.2.2 == d.id) then none else some (qualify d.id d.name, Kind.data, d.id)
  let info : FragmentInfo := {
    identity := ⟨f.declaration.moduleId.path.render, path⟩
    dependency := some base.library.identity
    module := f.declaration.moduleId
    names := ⟨(fs ++ ds).toArray, #[]⟩ }
  SourcePrelude.publishChecked (mkIdent ns) info c base

run_cmd publishLayer `High `NativePrelude "first.sol"
run_cmd publishLayer `Higher `High "second.sol"

example : Determinism.FaultCatalog High.program := High.faultCatalog
example : Determinism.FaultCatalog Higher.program := Higher.faultCatalog
example : High.own.signatures.implementations.length = 2 := rfl
example : Higher.own.signatures.implementations.length = 0 := rfl
example : High.program.Extends Higher.program := Higher.extends
example : Numbered High.std.concatLit.requirements High.std.concatLit.source := High.std.concatLit.numbered
example : Numbered High.std.strlenLit.requirements High.std.strlenLit.source := High.std.strlenLit.numbered
example : Numbered High.std.keccakLit.requirements High.std.keccakLit.source := High.std.keccakLit.numbered
example : Numbered High.std.keccakWordLit.requirements High.std.keccakWordLit.source := High.std.keccakWordLit.numbered
example : Numbered High.std.revertLit.requirements High.std.revertLit.source := High.std.revertLit.numbered

end Solcore.Prove.Load.Test.Callable
