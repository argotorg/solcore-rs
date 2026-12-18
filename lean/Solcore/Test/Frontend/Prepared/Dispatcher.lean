import Solcore.Frontend.FullSourceChecking
import Solcore.Frontend.StandardWorkspace
import Lean.Elab.Command

/-!
# A contract's generated dispatcher, checked with its members

A contract without a written `main` has a generated runtime, a member of its scope whose body is
the dispatcher: every public method, as a descriptor, passed to `RunContract.exec`. It is checked
as the compiler checks it. A public position that cannot cross the external ABI (a function
value) refuses the contract, and so does a parameter type the selected `RunContract`
implementation does not admit.

The std here is the dispatch module's shape, with one condition on a method's arguments (`Arg`)
in place of std's ABI traits.
-/

open Lean Elab Command Solcore Solcore.Frontend

namespace Solcore.Test.Frontend.Prepared.Dispatcher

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

/-- The dispatcher member of the one contract of `source`, checked in the contract's scope as the
contract checks check it. -/
private def dispatcher (source : String) :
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
  let some member := c.members.find? (·.dispatcher) | throw "no dispatcher member"
  return (c.checkMember catalog member).map fun _ => ()

private def contract (parameter : String) :=
  "pragma solcore; import * from std; import * from std.dispatch; " ++
  "contract C { function f(x: " ++ parameter ++ ") public {} }"

private def check : Except String Unit := do
  match ← dispatcher ("pragma solcore; import * from std; import * from std.dispatch; " ++
      "enum E { K(bool) } contract C { function f(x: E) public {} }") with
  | .error (.dispatch _ (.unsupportedABI .argument _ why)) =>
    unless why.endsWith "must import `Generic` from std.Generic and `ABIDeriving` from std.ABIGeneric)" do
      throw s!"missing switches: {why}"
  | other => throw s!"unsupported data type: {reprStr other}"
  match ← dispatcher (contract "bool") with
  | .ok () => pure ()
  | .error e => throw s!"bool: {reprStr e}"
  match ← dispatcher (contract "word") with
  | .error (.dispatch _ (.unresolved _)) => pure ()
  | other => throw s!"word: {reprStr other}"
  match ← dispatcher (contract "function(word) returns (word)") with
  | .error (.dispatch _ (.unsupportedABI .argument _ _)) => pure ()
  | other => throw s!"function value: {reprStr other}"

run_cmd do
  if let .error e := check then throwError e

end Solcore.Test.Frontend.Prepared.Dispatcher
