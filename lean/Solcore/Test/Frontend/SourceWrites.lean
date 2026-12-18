import Solcore.Frontend.SourceChecks
import Solcore.Frontend.StandardWorkspace
import Lean.Elab.Command

/-!
# Writes in full-source bodies

A storage element is written through std's `CanWrite.write`, and a write that would replace a
mapping is refused because no `CanWrite` instance writes one: through an index, `Assign.assign`
(whose one instance asks `CanWrite`) or `CanStore.store` (whose method asks it). A written
premise claiming such a writer does not supply it outside std's module, and does inside it. A
member of mapping type in a value is refused after inference; a local of mapping type is rebound.
-/

open Solcore Solcore.Frontend Solcore.TypeSystem Solcore.Frontend.SourceInference

namespace Solcore.Test.SourceWrites

private def standard := "pragma solcore;
 pragma no-patterson-condition Assign;
 pragma no-coverage-condition Assign;
 enum storage<t> { storage(word) }
 enum mapping<member, index> { mapping(word) }
 trait RValueIdxAccess<t, r> { function lookup(x: t) returns (r); }
 trait LValueIdxAccess<t, r> { function lookup(x: t) returns (r); }
 trait CanWrite<a, b> { function write(r: a, v: b) returns (()); }
 trait CanStore<a, b> {
   function store(r: a, v: b) returns (()) where a: CanWrite<b>;
   function load(r: a) returns (b); }
 trait Assign<l, r> { function assign(l: l, r: r) returns (()); }
 impl<a, b> Assign<a, b> where a: CanWrite<b> {
   function assign(l: a, r: b) returns (()) { CanWrite.write(l, r); } }
 impl CanWrite<storage<word>, word> { function write(r: storage<word>, v: word) returns (()) {} }
 impl CanStore<storage<word>, word> {
   function store(r: storage<word>, v: word) returns (()) where storage<word>: CanWrite<word> {
     CanWrite.write(r, v); }
   function load(r: storage<word>) returns (word) { return 0; } }
 impl<k, v> CanStore<storage<mapping(k => v)>, storage<mapping(k => v)>> {
   function store(l: storage<mapping(k => v)>, r: storage<mapping(k => v)>) returns (())
       where storage<mapping(k => v)>: CanWrite<storage<mapping(k => v)>> { CanWrite.write(l, r); }
   function load(l: storage<mapping(k => v)>) returns (storage<mapping(k => v)>) { return l; } }
 impl<i, a> LValueIdxAccess<(storage<mapping(i => a)>, i), storage<a>> {
   function lookup(xi: (storage<mapping(i => a)>, i)) returns (storage<a>) { return storage(0); } }
 function lidx<col, idx, ref>(c: col, i: idx) returns (ref) where (col, idx): LValueIdxAccess<ref> {
   return LValueIdxAccess.lookup((c, i)); }
 function own(m: storage<mapping(word => word)>, n: storage<mapping(word => word)>)
     where storage<mapping(word => word)>: CanWrite<storage<mapping(word => word)>> {
   CanWrite.write(m, n); }
 export { storage, mapping, LValueIdxAccess, CanWrite, CanStore, Assign, lidx };"

private def project := "pragma solcore;
 import * from std;
 type M = mapping(word => word);
 struct Record { entries: M; count: word; }
 function element(m: storage<M>, k: word, v: word) { m[k] = v; }
 function nested(m: storage<mapping(word => M)>, k: word, n: storage<M>) { m[k] = n; }
 function viaAssign(m: storage<M>, n: storage<M>) { Assign.assign(m, n); }
 function viaStore(m: storage<M>, n: storage<M>) { CanStore.store(m, n); }
 function claimed(m: storage<M>, n: storage<M>) where storage<M>: CanWrite<storage<M>> {
   Assign.assign(m, n); }
 function claimedIndex(m: storage<mapping(word => M)>, k: word, n: storage<M>)
     where storage<M>: CanWrite<storage<M>> { m[k] = n; }
 function generic<a, b>(p: a, v: b) where a: CanWrite<b> { CanWrite.write(p, v); }
 function member(r: Record, n: M) { let x: Record = r; x.entries = n; }
 function count(r: Record) { let x: Record = r; x.count = 1; }
 function rebind(m: M, n: M) { let x: M = m; x = n; }"

private def need {α} (message : String) : Option α → Except String α
  | some x => .ok x
  | none => .error message

/-- Whether a requirement of a checked body is solved by an instance with no premises. -/
private def byInstance (checked : CheckedFunction) (requirement : RequirementId) : Bool :=
  checked.solvedRequirements.any fun row => row.id == requirement && match row.evidence with
    | .implementation (.byImpl _ (.declaration _) []) => true
    | _ => false

private def check : Except String Unit := do
  let lib ← (StandardWorkspace.prepareStandard [⟨"std.sol", standard⟩]).mapError reprStr
  let p ← (StandardWorkspace.load ⟨"main.sol", [⟨"main.sol", project⟩], []⟩ lib).mapError reprStr
  let env := (p.withSourceProfile .fullSource).environment
  let sigs ← (buildProgramSignatures env).mapError reprStr
  let trait := fun (name : String) => need ("missing " ++ name) (sigs.traits.find? (·.name == name))
  let canWrite ← trait "CanWrite"
  let canStore ← trait "CanStore"
  let assign ← trait "Assign"
  let f := fun (name : String) => need ("missing " ++ name) (sigs.functions.find? (·.name == name))
  let diagnostics := fun (name : String) => do
    let sig ← f name
    let some d := env.declaration? sig.id | throw s!"no declaration for {name}"
    let ctx := SourceChecks.contextFor env sigs sig d
    let tree := SourceChecks.actions sig.source
    let body ← (checkFullSourceFunctionBody env sigs sig).mapError reprStr
    return (SourceChecks.beforeInference ctx sig.source tree ++
      SourceChecks.afterInference ctx sig.source tree body.typedBody, body)
  let (found, element) ← diagnostics "element"
  unless found.isEmpty do throw s!"element: {reprStr (found.map (·.code))}"
  unless element.typedBody.nodes.any (fun
    | .expression {form := .methodCall id "write" .., requirements := [r], ..} =>
      id == canWrite.id && byInstance element r
    | _ => false) do throw "element: not written through a CanWrite instance"
  if element.typedBody.nodes.any (fun
    | .expression {form := .methodCall id .., ..} => id == canStore.id
    | _ => false) then throw "element: written through CanStore"
  -- `Assign`'s goal fails as a whole, since its one instance's premise does.
  for (name, refused) in [("nested", canWrite), ("viaAssign", assign), ("viaStore", canWrite),
      ("claimed", assign), ("claimedIndex", canWrite)] do
    let sig ← f name
    match checkFullSourceFunctionBody env sigs sig with
    | .error (.noTraitImplementation predicate) =>
      unless predicate.trait == .declaration refused.id do throw s!"{name}: refused for {reprStr predicate}"
    | .error e => throw s!"{name}: {reprStr e}"
    | .ok _ => throw s!"{name}: replaced a mapping"
  let (found, _) ← diagnostics "member"
  unless found.map (·.code) == ["SC0207"] do throw s!"member: {reprStr (found.map (·.code))}"
  for name in ["count", "rebind", "generic", "own"] do
    let (found, _) ← diagnostics name
    unless found.isEmpty do throw s!"{name}: {reprStr (found.map (·.code))}"

private def foreignIndices : Except String Unit := do
  let source := "pragma solcore;
 import { storage } from std;
 enum mapping<k,v> { Mk(word) }
 type M = mapping(word => word);
 function get(m:M, k:word) returns(word) { return m[k]; }
 function set(m:storage<M>, k:word) { m[k] = 2; }
 function update(m:M, k:word) { m[k] += 1; }
 function copy(m:M) returns(M) { return m; }
 function inferred(m:M, k:word) returns(word) { let n = m; return n[k]; }"
  let lib ← (StandardWorkspace.prepareStandard [⟨"std.sol", standard⟩]).mapError reprStr
  let p ← (StandardWorkspace.load ⟨"main.sol", [⟨"main.sol", source⟩], []⟩ lib).mapError reprStr
  let env := (p.withSourceProfile .fullSource).environment
  let sigs ← (buildProgramSignatures env).mapError reprStr
  for name in ["get", "set", "update", "copy", "inferred"] do
    let f ← need name (sigs.functions.find? (·.name == name))
    let d ← need name (env.declaration? f.id)
    let ctx := SourceChecks.contextFor env sigs f d
    let ds := SourceChecks.beforeInference ctx f.source (SourceChecks.actions f.source)
    if name == "copy" || name == "inferred" then
      unless ds.isEmpty do throw (reprStr ds)
    else
      unless ds.map (·.code) == ["SC0201"] && ds.all (·.span.length == 1) do throw (reprStr ds)
    if name == "inferred" then
      match checkFullSourceFunctionBody env sigs f with
      | .error (.nonStandardMapping span) => unless span.length == 1 do throw "wrong index site"
      | _ => throw "the inferred mapping reached collection lookup"

run_cmd if let .error e := foreignIndices then throwError "{e}"

run_cmd if let .error e := check then throwError "{e}"

end Solcore.Test.SourceWrites
