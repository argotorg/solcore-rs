import Solcore.Frontend.SourceInference.Program
import Solcore.Frontend.StandardWorkspace
import Lean.Elab.Command

open Solcore Solcore.Frontend Solcore.TypeSystem Solcore.Frontend.SourceInference

namespace Solcore.Test.SourceOperatorPlaces

private def standard := "pragma solcore;
 pragma no-coverage-condition Shl;
 enum memory<t> { Mem(word) } enum DynArray<t> {} enum array<t> {}
 enum storage<t> { Slot(word) } enum calldata<t> {}
 trait Eq<t> { function eq(x:t,y:t) returns(bool); }
 trait LValueIdxAccess<t,r> { function lookup(x:t) returns(r); }
 trait Add<t> { function add(x:t,y:t) returns(t); }
 trait UncheckedAdd<t> { function add(x:t,y:t) returns(t); }
 trait ShiftAmount<n> { function amount(x:n) returns(word); }
 trait Shl<t,n> { function bshl(x:t,y:n) returns(t); }
 impl Add<word> { function add(x:word,y:word) returns(word) { return x; } }
 impl UncheckedAdd<word> { function add(x:word,y:word) returns(word) { return y; } }
 impl ShiftAmount<bool> { function amount(x:bool) returns(word) { return 1; } }
 impl<n> Shl<word,n> where n:ShiftAmount {
   function bshl(x:word,y:n) returns(word) { return ShiftAmount.amount(y); } }
 export {memory,DynArray,array,storage,calldata,Eq,LValueIdxAccess,Add,UncheckedAdd,ShiftAmount,Shl};"

private def project := "pragma solcore;
 import {storage as S, memory as M, calldata as C, Eq} from std;
 enum Box<t> { Wrap(t) }
 struct Narrow { value: integer; }
 impl Int<Narrow> {
   function fromInteger(comptime n:integer) returns(Narrow) { return Narrow(n); } }
 trait Ord<t> { function gt(x:t,y:t) returns(word); }
 impl Ord<word> { function gt(x:word,y:word) returns(word) { return x; } }
 type V = word[];
 function locations(a:word[][], b:S<word[][]>, c:M<word[]>, d:C<word[]>, e:Box<word[]>, f:S<V>) {}
 function ne<t>(x:t,y:t) returns(bool) where t:Eq { return Eq.eq(x,y); }
 function test<t>(x:t,y:t) returns(bool) where t:Eq { return x!=y; }
 function checkedAdd(x:word,y:word) returns(word) { return x+y; }
 function wrappedAdd(x:word,y:word) returns(word) { unchecked { return x+y; } }
 function shifted(x:word,yes:bool) returns(word) { return x<<yes; }
 function minimum() returns(Narrow) { return -128; }
 function missing(w:word) returns(word) { return Typedef.rep(w); }
 function badComparison(w:word) returns(word) { let x = w > w; return x; }
 function unresolved(a:word[], i:word) { a[i] += 1; }"

private def need {α} (message : String) : Option α → Except String α
  | some x => .ok x
  | none => .error message

private def check : Except String Unit := do
  let lib ← (StandardWorkspace.prepareStandard [⟨"std.sol", standard⟩]).mapError reprStr
  let p ← (StandardWorkspace.load ⟨"main.sol", [⟨"main.sol", project⟩], []⟩ lib).mapError reprStr
  let env := (p.withSourceProfile .fullSource).environment
  let sigs ← (buildProgramSignatures env).mapError reprStr
  let f := fun (name : String) => need ("missing " ++ name) (sigs.functions.find? (fun f => f.name == name))
  let wrap := fun (item : SourceTypeItem) => do
    let d ← need ("missing " ++ item.name) (item.declaration? env)
    return fun t => Ty.nominal d.id [t]
  let mem ← wrap .memory
  let dyn ← wrap .dynArray
  let arr ← wrap .array
  let slot ← wrap .storage
  let cd ← wrap .calldata
  let vec := fun t => mem (dyn t)
  let location ← f "locations"
  let box ← need "missing Box" (env.localTypesNamed location.id.moduleId "Box").head?
  let expected := [vec (vec .word), slot (arr (arr .word)), mem (dyn .word), cd (arr .word),
    Ty.nominal box.id [vec .word], slot (vec .word)]
  unless location.parameterTypes == expected do throw s!"location types: {repr location.parameterTypes}"
  let checked := fun name => do
    let sig ← f name
    (checkFullSourceFunctionBody env sigs sig).mapError reprStr
  let body ← checked "test"
  let ne ← f "ne"
  unless body.typedBody.nodes.any (fun
    | .expression {form := .call _ _ (.declaration i), requirements := [r], ..} =>
      i.declaration == ne.id && body.solvedRequirements.any fun row =>
        row.id == r && match row.evidence with | .assumption p => p == row.predicate | _ => false
    | _ => false) do throw "!= lost its direct call or its Eq given"
  for (function, traitName, method) in [("checkedAdd", "Add", "add"),
      ("wrappedAdd", "UncheckedAdd", "add"), ("shifted", "Shl", "bshl")] do
    let fn ← checked function
    let tr ← need traitName (sigs.traits.find? (·.name == traitName))
    unless fn.typedBody.nodes.any (fun
      | .expression {form := .methodCall id name .., requirements := [r], ..} =>
        id == tr.id && name == method && fn.solvedRequirements.any fun row =>
          row.id == r && match row.evidence with
            | .implementation (.byImpl _ (.declaration _) premises) =>
              if traitName == "Shl" then premises.length == 1 else premises.isEmpty
            | _ => false
      | _ => false) do throw s!"{function} lost its source method or dictionary"
  let minimum ← checked "minimum"
  let narrow ← need "missing Narrow" (env.localTypesNamed ne.id.moduleId "Narrow").head?
  let target := Ty.nominal narrow.id []
  let impl ← need "missing Int<Narrow>" (sigs.implementations.find? (fun i =>
    i.head == ProgramSignatures.builtinIntPredicate target))
  unless minimum.typedBody.nodes.any (fun
    | .expression {form := .fromIntegerLiteral (.decimal "-128") r, ..} =>
      r.rawValue == 128 && r.targetType == target && minimum.solvedRequirements.any fun row =>
        row.id == r.requirement && match row.evidence with
          | .implementation (.byImpl _ (.declaration d) []) => d == impl.id
          | _ => false
    | _ => false) do throw "signed literal lost its spelling, magnitude or Int dictionary"
  if (checked "missing").isOk then throw "missing Typedef selected a builtin"
  if (checked "badComparison").isOk then throw "a comparison selected a method returning word"
  match checked "unresolved" with
  | .error e => unless e.contains "compound assignment to a memory array" do throw e
  | .ok _ => throw "assigned a compound memory-array place"

run_cmd if let .error e := check then throwError "{e}"

end Solcore.Test.SourceOperatorPlaces
