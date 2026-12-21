import Solcore.Frontend.SourcePrelude.Check
import Solcore.Frontend.SourcePrelude.Environment
import Solcore.Prove.Load.SourcePrelude.Data

namespace Solcore.Prove.Load.Test.SourceCallable
open Frontend SourceInference TypeSystem SourceSemantics

private def project : String := Id.run do
  let mut source := "pragma solcore;
pragma no-patterson-condition Composite;
enum CallableTag { Tag }
enum Callback<F> { Callback(F) }
enum Twin<F> { Twin(F,F) }
struct Reverse<A,B> { second: B; first: A; }
trait Composite<T> { function observe(x:T) returns(word); }
impl<F> Composite<Callback<F>> where F: invokable<(word,word),word> {
  function observe(x:Callback<F>) returns(word) { match(x) {case Callback.Callback(f) {return f(1,2);} } }
}
function composite() returns(word) { return Composite.observe(Callback.Callback(two)); }
impl invokable<CallableTag, word, word> {
  function invoke(self: CallableTag, arg: word) returns (word) { return arg; }
}
function callTag(f: CallableTag, x: word) returns (word) { return f(x); }
function localTag(x: word) returns (word) { let f = CallableTag.Tag; return f(x); }
function invokeGiven<F>(f: F, x: word) returns (word) where F: invokable<word, word> { return f(x); }
function invokeField<F>(box: Callback<F>, x: word) returns (word) where F: invokable<word, word> {
  match (box) { case Callback(f) { return f(x); } }
}
function both<F,G>(f:F, g:G, x:(word,word)) returns (word)
  where F: invokable<(word,word), word>, G: invokable<(word,word), word> { let alias = f; return alias(x); }
function mixed() returns (word) { return both(pair, two, (1,2)); }
function pair(x: (word, word)) returns (word) { return 7; }
function onlyFullSource() returns(word) { assembly {} return 0; }
function two(x: word, y: word) returns (word) { return x; }
function same<F>(f:F, g:F) returns (F) { return g; }
function sameGood() returns(word) { let f = same(two,two); return f(1,2); }
function sameBad() returns(word) { let f = same(pair,two); return f((1,2)); }
function twinBad() returns(word) { let twin = Twin.Twin(pair,two); return 0; }
function keep<F>(value: F) returns (F) { return value; }
function returnedGood() returns (word) { let f = keep(two); return f(1,2); }
function returnedBad() returns (word) { let f = keep(two); return f((1,2)); }
function factory() returns (word) {
  let make = lam() -> function(word,word) returns (word) { return two; };
  let f = make(); return f(1,2);
}
function nestedBad(x: word) returns (word) {
  let use = lam(f: function(word,word) returns (word)) -> word { return f((x,x)); };
  return use(two);
}
function patternGood() returns(word) {
  match ((two, true)) { case (f,_) { return f(1,2); } }
}
function declaredPattern(x: Callback<function(word,word) returns (word)>) returns(word) {
  match (x) { case Callback(f) { return f(1,2); } }
}
function projected(x: Reverse<word,function(word,word) returns(word)>) returns(word) {
  let f = x.second; return f(1,2);
}
function projectedBad(x: Reverse<word,function(word,word) returns(word)>) returns(word) {
  let f = x.second; return f((1,2));
}
function patternBad() returns(word) {
  match ((two, true)) { case (f,_) { return f((1,2)); } }
}
function pairGood() returns (word) { let f = pair; return f((1, 2)); }
function twoGood() returns (word) { let f = two; return f(1, 2); }
function annotatedBad() returns (word) { let f: function((word,word)) returns (word) = two; return 0; }
function resultBad() returns (function((word,word)) returns (word)) { return two; }
function pairBad() returns (word) { let f = pair; return f(1, 2); }
function twoBad() returns (word) { let f = two; return f((1, 2)); }
"
  for n in [9,12] do
    let names := (List.range n).map fun i => s!"x{i}"
    let ps := ", ".intercalate (names.map (· ++ ": word"))
    let types := ", ".intercalate (names.map fun _ => "word")
    let args := ", ".intercalate ((List.range n).map (fun i => toString (i+1)))
    let grouped := ", ".intercalate (((List.range (n-2)).map (fun i => toString (i+1))) ++
      ["(" ++ toString (n-1) ++ ", " ++ toString n ++ ")"])
    source := source ++ "function f" ++ toString n ++ "(" ++ ps ++ ") returns (word) { return x0; }\n" ++
      "function value" ++ toString n ++ "() returns (word) { let f = f" ++ toString n ++ "; return f(" ++ args ++ "); }\n" ++
      "function grouped" ++ toString n ++ "() returns (word) { let f = f" ++ toString n ++ "; return f(" ++ grouped ++ "); }\n" ++
      "function closure" ++ toString n ++ "(z: word) returns (word) { let f: function(" ++ types ++
      ") returns (word) = lam(" ++ ps ++ ") -> word { return z; }; return f(" ++ args ++ "); }\n"
  return source

private def check : Except String Unit := do
  let ws ← (Workspace.validate ⟨"main.sol", [⟨"main.sol", project⟩], []⟩).mapError reprStr
  let some main := ws.files.head? | throw "missing main"
  let main ← (StandardReach.parseWithin main).mapError reprStr
  let std ← (StandardReach.parseStandard ⟨"std.sol", "pragma solcore; export { string }; enum string {}"⟩).mapError reprStr
  let env ← (buildProgramEnvironment [main, std]).mapError reprStr
  let env ← Frontend.SourcePrelude.prepareEnvironment {env with profile := .fullSource}
  let raw ← (buildProgramSignatures env).mapError reprStr
  let sig := SourcePrelude.withInheritedImplementations SourcePrelude.fragment.program.signatures.implementations raw
  let signature (name : String) : Except String ProgramFunctionSignature := do
    let some fn := sig.functions.find? (·.name == name) | throw s!"missing {name}"
    return fn
  let asmFn ← signature "onlyFullSource"
  let .error (.unsupportedStatement "assembly") :=
    Frontend.SourcePrelude.checkFunctionBody {env with profile := .compiler} sig asmFn
    | throw "the compiler profile accepted full-source assembly"
  discard <| (Frontend.SourcePrelude.checkFunctionBody env sig asmFn).mapError reprStr
  let some tag := raw.implementations.find? (·.head.trait == .declaration SourcePrelude.invokeId)
    | throw "missing declared callable"
  for name in ["callTag", "localTag"] do
    let body ← (Frontend.SourcePrelude.checkFunctionBody env sig (← signature name)).mapError reprStr
    unless body.solvedRequirements.any (fun row => match row.evidence with
      | .implementation (.byImpl _ (.declaration owner) []) => owner == tag.id
      | _ => false) do throw s!"{name}: missing declared invocation evidence"
  for name in ["invokeGiven", "invokeField", "both"] do
    let f ← signature name
    let body ← (Frontend.SourcePrelude.checkFunctionBody env sig f).mapError (fun e => s!"{name}: {repr e}")
    let some node := body.typedBody.nodes.findSome? (fun
      | .expression e@{form := .methodCall t "invoke" [] [_,_], ..} => if t == SourcePrelude.invokeId then some e else none
      | _ => none) | throw s!"{name}: missing generic method"
    let some row := body.solvedRequirements.find? (node.requirements.contains ·.id) | throw "missing invoke evidence"
    unless row.evidence == .assumption row.predicate && f.scheme.predicates.contains row.predicate do
      throw s!"{name}: invocation did not select the caller's given evidence"
  let mixed ← (Frontend.SourcePrelude.checkFunctionBody env sig (← signature "mixed")).mapError reprStr
  let selections := mixed.solvedRequirements.filterMap fun r => match r.evidence with
    | .implementation (.byImpl g (.declaration id) []) =>
      if g.trait == .declaration SourcePrelude.invokeId then some id else none
    | _ => none
  unless selections == [1,2].map (Frontend.SourcePrelude.Callable.dictionaryId SourcePrelude.invokeId) do
    throw "two equal packed goals lost their separate declaration arities"
  let composite ← (Frontend.SourcePrelude.checkFunctionBody env sig (← signature "composite")).mapError reprStr
  unless composite.solvedRequirements.any (fun row => match row.evidence with
      | .implementation (.byImpl _ _ [.byImpl _ (.declaration owner) []]) =>
        owner == Frontend.SourcePrelude.Callable.dictionaryId SourcePrelude.invokeId 2
      | _ => false) do throw "a nested invocation selected the wrong dictionary"
  let pair ← signature "pair"
  let two ← signature "two"
  unless pair.scheme.body == two.scheme.body && pair.parameters.length == 1 && two.parameters.length == 2 do
    throw "lost declaration arity"
  let mut defs := []
  for (name,n) in [("projected",2), ("patternGood",2), ("declaredPattern",2), ("pairGood",1), ("twoGood",2), ("sameGood",2), ("returnedGood",2), ("factory",2),
      ("value9",9), ("value12",12), ("closure9",9), ("closure12",12)] do
    let f ← signature name
    let fn ← (Frontend.SourcePrelude.checkFunctionBody env sig f).mapError (fun e => s!"{name}: {repr e}")
    let id := Frontend.SourcePrelude.Callable.dictionaryId SourcePrelude.invokeId n
    unless fn.solvedRequirements.any (fun r => match r.evidence with
      | .implementation (.byImpl _ (.declaration which) []) => which == id
      | _ => false) do throw s!"{name}: missing dictionary {n}"
    if name.startsWith "closure" then
      let capture := fn.typedBody.inputs.head?.map (·.id)
      let captured := fn.typedBody.nodes.any fun node => Id.run do
        let .expression {form := .lambda ps _ [stmt], ..} := node | return false
        let some {form := .returnStmt (some value), ..} := fn.typedBody.lookupStatement? stmt | return false
        let some {form := .reference _ (.local binder), ..} := fn.typedBody.lookupExpression? value | return false
        return ps.length == n && capture == some binder && !ps.any (·.id == binder)
      unless captured do throw s!"{name}: lost the captured outer parameter"
    defs := defs ++ [FunctionDefinition.mk (.ofChecked fn)]
  for name in ["projectedBad", "patternBad", "pairBad", "twoBad", "sameBad", "twinBad", "annotatedBad", "resultBad", "returnedBad", "nestedBad", "grouped9", "grouped12"] do
    let f ← signature name
    let .error (.unsupportedExpression why) := Frontend.SourcePrelude.checkFunctionBody env sig f | throw s!"accepted {name}"
    unless why.startsWith "SC0203" do throw why
  let base := SourcePrelude.fragment
  let blank := {base with program := {base.program with functions := defs, methods := []}, names := ⟨#[], #[]⟩}
  let layer := SourcePrelude.extendFragment blank base.names.declarations.toList
  unless layer.names.declarations.toList.map (·.1) == ["prelude:invokable9","prelude:invokable12"] do
    throw "wrong generated dictionaries"
  let second := SourcePrelude.extendFragment blank (base.names.declarations ++ layer.names.declarations).toList
  unless second.names.declarations.isEmpty do throw "repeated inherited dictionary"

#eval IO.ofExcept check

end Solcore.Prove.Load.Test.SourceCallable
