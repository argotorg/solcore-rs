import Solcore.Frontend.FullSourceChecking
import Solcore.Frontend.StandardWorkspace
import Lean.Elab.Command

/-!
# Contract members in their contract's scope

In a contract's scope a local type or alias is found before a type of the enclosing module of the
same name, the contract itself included, as the compiler looks in the contract's scope first.

A public method's adapter converts a `()` inside a tuple position, or inside a written
`TupleValue<t>`, to `TupleValue<()>` and back, under an alias too.

The std here is the dispatch module's shape, as in the dispatcher's test.
-/

open Lean Elab Command Solcore Solcore.Frontend

namespace Solcore.Test.Frontend.Prepared.ContractScope

private def standard := "pragma solcore;
 export { Proxy(*), string };
 enum Proxy<t> { Proxy }
 enum string {}"

private def dispatch := "pragma solcore;
 import * from std;
 export { Contract(*), Method(*), Fallback(*), TupleValue(*), Payable, NonPayable, SigString,
   RunContract, Exec, Arg, fallback_default_implementation };
 enum Contract<ms, fb> { Contract(ms, fb) }
 enum Method<name, payability, args, rets, fn> {
   Method(Proxy<name>, Proxy<payability>, Proxy<args>, Proxy<rets>, fn) }
 enum Fallback<payability, args, rets, fn> {
   Fallback(Proxy<payability>, Proxy<args>, Proxy<rets>, fn) }
 enum TupleValue<t> { TupleValue(t) }
 enum Payable {}
 enum NonPayable {}
 trait SigString<t> { function sigStr(p: Proxy<t>) returns (word); }
 trait Arg<t> { function arg(x: t) returns (()); }
 impl Arg<bool> { function arg(x: bool) returns (()) { return (); } }
 trait Exec<t> { function run(v: t) returns (()); }
 impl<name, p, args, rets, fn> Exec<Method<name, p, args, rets, fn>>
     where name: SigString, args: Arg, fn: invokable<args, rets> {
   function run(v: Method<name, p, args, rets, fn>) returns (()) { return (); } }
 impl<p, fn> Exec<Fallback<p, (), (), fn>> where fn: invokable<(), ()> {
   function run(v: Fallback<p, (), (), fn>) returns (()) { return (); } }
 trait RunContract<c> { function exec(v: c) returns (()); }
 impl<ms, fb> RunContract<Contract<ms, fb>> where ms: Exec, fb: Exec {
   function exec(v: Contract<ms, fb>) returns (()) { return (); } }
 function fallback_default_implementation() returns (()) { return (); }"

/-- The member `name` of the one contract of `source`, checked in the contract's scope as the
contract checks check it. -/
private def member (source name : String) :
    Except String (Except Frontend.Prepared.Contract.Error Unit) := do
  let lib ← (StandardWorkspace.prepareStandard [⟨"std.sol", standard⟩, ⟨"dispatch.sol", dispatch⟩]).mapError
    reprStr
  let (std, _) ← lib.environment
  let (workspace, own) ← (StandardWorkspace.loadOwn ⟨"main.sol", [⟨"main.sol", source⟩], []⟩).mapError
    reprStr
  let entry := workspace.entry.toModuleId
  let env0 ← (SourcePrelude.prepareEnvironment { std with
    modules := std.modules ++ own.modules
    declarations := std.declarations ++ own.declarations
    sourceEntry? := some entry, profile := .fullSource }).mapError reprStr
  let sigs0 ← (FullSourceChecking.headers env0 entry).mapError reprStr
  let (env, sigs, _) ← (FullSourceChecking.withDerived env0 sigs0 own.modules).mapError reprStr
  let some module := own.modules.find? (·.id == entry) | throw "no entry module"
  let m ← (Frontend.Prepared.prepareModule module).mapError reprStr
  let m ← (Frontend.Prepared.Dispatch.withAdapters m env).mapError reprStr
  let some d := m.declarations.find? (fun d => match d.head with | .contract .. => true | _ => false)
    | throw "no contract"
  let c ← (Frontend.Prepared.Contract.surface m env d.origin.key).mapError reprStr
  let catalog ← (c.catalog sigs).mapError reprStr
  let some member := c.members.find? (·.path.getLast? == some name) | throw s!"no member {name}"
  return (c.checkMember catalog member).map fun _ => ()

private def accepted (label source name : String) : Except String Unit := do
  match ← member source name with
  | .ok () => pure ()
  | .error e => throw s!"{label}: {reprStr e}"

private def check : Except String Unit := do
  -- A local enum of the contract's own name.
  accepted "contract's name" ("pragma solcore; import * from std; import * from std.dispatch; " ++
    "contract Option { enum Option<a> { None, Some(a) } " ++
    "function just(x: word) returns (Option<word>) { return Option.Some(x); } }") "just"
  -- A local enum of a module enum's name, in another local type's field and in a signature.
  accepted "module type" ("pragma solcore; import * from std; import * from std.dispatch; " ++
    "enum E { End } contract C { enum E { Next(word) } enum F { Use(E) } " ++
    "function g(x: word) returns (F) { return F.Use(E.Next(x)); } }") "g"
  -- A local alias of a module enum's name.
  accepted "alias" ("pragma solcore; import * from std; import * from std.dispatch; " ++
    "enum W { Wrap(word) } contract C { type W = word; " ++
    "function g(x: W) returns (word) { return x; } }") "g"

/-- The conversions of the adapter of the one contract's method `name`. -/
private def adapter (source name : String) :
    Except String (List Frontend.Prepared.UnitConversion × List Frontend.Prepared.UnitConversion) := do
  let lib ← (StandardWorkspace.prepareStandard [⟨"std.sol", standard⟩, ⟨"dispatch.sol", dispatch⟩]).mapError
    reprStr
  let (std, _) ← lib.environment
  let (workspace, own) ← (StandardWorkspace.loadOwn ⟨"main.sol", [⟨"main.sol", source⟩], []⟩).mapError
    reprStr
  let entry := workspace.entry.toModuleId
  let env ← (SourcePrelude.prepareEnvironment { std with
    modules := std.modules ++ own.modules
    declarations := std.declarations ++ own.declarations
    sourceEntry? := some entry, profile := .fullSource }).mapError reprStr
  let some module := own.modules.find? (·.id == entry) | throw "no entry module"
  let m ← (Frontend.Prepared.prepareModule module).mapError reprStr
  let m ← (Frontend.Prepared.Dispatch.withAdapters m env).mapError reprStr
  let some plan := m.declarations.findSome? (fun d => match d.head with
      | .function _ (.adapter plan) =>
        if d.path.getLast? == some ("$solcore$dispatch$adapter$" ++ name) then some plan else none
      | _ => none)
    | throw s!"no adapter for {name}"
  return (plan.arguments, plan.results)

private def adapters : Except String Unit := do
  let header := "pragma solcore; import * from std; import * from std.dispatch; "
  let unitInPair := Frontend.Prepared.UnitConversion.wrap (.product .identity (.wrap .identity))
  -- A `()` in a tuple argument, written and through an alias, and in a written `TupleValue`.
  for (label, source) in [
      ("tuple", header ++ "contract C { function take(x: (bool, ())) public {} }"),
      ("alias", header ++ "type Pair = (bool, ()); contract C { function take(x: Pair) public {} }"),
      ("local alias", header ++ "contract C { type Pair = (bool, ()); function take(x: Pair) public {} }")] do
    let (args, results) ← adapter source "take"
    unless args == [unitInPair] && results == [] do throw s!"{label}: {reprStr (args, results)}"
  let (args, _) ← adapter (header ++
    "contract C { function take(x: TupleValue<(bool, ())>) public {} }") "take"
  unless args == [.rewrap (.product .identity (.wrap .identity))] do throw s!"written: {reprStr args}"
  -- A result converts back; a sole `()` result does not travel as `TupleValue`.
  let (_, results) ← adapter (header ++
    "contract C { function give() public returns ((bool, ())) { return (true, ()); } }") "give"
  unless results == [unitInPair] do throw s!"result: {reprStr results}"
  -- The adapters are checked as members.
  accepted "argument adapter" (header ++ "type Pair = (bool, ()); contract C { function take(x: Pair) public {} }")
    "$solcore$dispatch$adapter$take"
  accepted "result adapter" (header ++
    "contract C { function give() public returns ((bool, ())) { return (true, ()); } }")
    "$solcore$dispatch$adapter$give"

run_cmd do
  if let .error e := adapters then throwError e
  if let .error e := check then throwError e

end Solcore.Test.Frontend.Prepared.ContractScope
