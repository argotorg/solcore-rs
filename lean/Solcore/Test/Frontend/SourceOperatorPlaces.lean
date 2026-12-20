import Solcore.Frontend.SourceInference.Program
import Solcore.Frontend.StandardWorkspace
import Lean.Elab.Command

open Solcore Solcore.Frontend Solcore.TypeSystem Solcore.Frontend.SourceInference

namespace Solcore.Test.SourceOperatorPlaces

private def standard := "pragma solcore;
 pragma no-coverage-condition Shl, Assign;
 pragma no-patterson-condition Assign;
 enum uint256 { uint256(word) }
 impl Int<uint256> {
   function fromInteger(comptime n:integer) returns(uint256) { return uint256(0); } }
 enum memory<t> { Mem(word) } enum DynArray<t> {} enum array<t> {}
 enum storage<t> { Slot(word) } enum calldata<t> {} enum memref<t> { Ref(word) }
 trait Eq<t> { function eq(x:t,y:t) returns(bool); }
 trait LValueIdxAccess<t,r> { function lookup(x:t) returns(r); }
 trait CanWrite<a,b> { function write(r:a,v:b) returns(()); }
 trait CanStore<a,b> { function load(r:a) returns(b); }
 trait Assign<l,r> { function assign(l:l,r:r) returns(()); }
 impl<a,b> Assign<a,b> where a:CanWrite<b> { function assign(l:a,r:b) returns(()) { CanWrite.write(l,r); } }
 impl<t,i> LValueIdxAccess<(memory<DynArray<t>>,i),memref<t>> {
   function lookup(x:(memory<DynArray<t>>,i)) returns(memref<t>) { return Ref(0); } }
 impl CanStore<memref<word>,word> { function load(r:memref<word>) returns(word) { return 0; } }
 impl<t> CanWrite<memref<t>,t> { function write(r:memref<t>,v:t) returns(()) {} }
 function lidx<c,i,r>(x:c,y:i) returns(r) where (c,i):LValueIdxAccess<r> {
   return LValueIdxAccess.lookup((x,y)); }
 function assignRef<r,v>(x:r,y:v) returns(()) where r:Assign<v> { Assign.assign(x,y); }
 function arrayLitNew<t>(n:word) returns(memory<DynArray<t>>) { return Mem(n); }
 function arrayLitInit<t>(a:memory<DynArray<t>>,i:word,v:t) returns(memory<DynArray<t>>) {
   return a; }
 function newArray<t>(n:uint256) returns(memory<DynArray<t>>) { return Mem(0); }
 function newNestedArray<t>(n:uint256) returns(memory<DynArray<memory<t>>>) { return Mem(0); }
 trait Add<t> { function add(x:t,y:t) returns(t); }
 trait UncheckedAdd<t> { function add(x:t,y:t) returns(t); }
 trait ShiftAmount<n> { function amount(x:n) returns(word); }
 trait Shl<t,n> { function bshl(x:t,y:n) returns(t); }
 impl Add<word> { function add(x:word,y:word) returns(word) { return x; } }
 impl UncheckedAdd<word> { function add(x:word,y:word) returns(word) { return y; } }
 impl ShiftAmount<bool> { function amount(x:bool) returns(word) { return 1; } }
 impl<n> Shl<word,n> where n:ShiftAmount {
   function bshl(x:word,y:n) returns(word) { return ShiftAmount.amount(y); } }
 export {uint256,memory,DynArray,array,storage,calldata,memref,Eq,LValueIdxAccess,CanWrite,CanStore,Assign,
   Add,UncheckedAdd,ShiftAmount,Shl,lidx,assignRef,arrayLitNew,arrayLitInit,
   newArray,newNestedArray};"

private def project := "pragma solcore;
 import {uint256, storage as S, memory as M, calldata as C, Eq, memref, assignRef as put, lidx as cell} from std;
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
 function compound(a:word[], i:word) { a[i] += 1; }
 function plain(a:word[]) { a[1] = 5; }
 function increment(a:word[]) { a[1] += 5; }
 function contextual(a:Box<word>[], i:word) { a[i] = .Wrap(5); }
 function narrowWrite(a:Narrow[], i:word) { a[i] = 5; }
 function wrong(a:word[], i:word, x:bool) { a[i] = x; }
 function direct(r:memref<word>) { put(r, 5); }
 function delayed(a:word[]) { put(cell(a, 1), 5); }
 function viewed(i:word) { let a = [i, i]; a[i] += 1; }
 function andGroup(b:bool) returns(bool) { let v = b && (.false); return v; }
 function orCall(b:bool) returns(bool) { let v = b || (.false()); return v; }
 function andConditional(b:bool) returns(bool) { let v = b && (b ? .true : .false); return v; }
 function fresh(n:uint256, i:word) { let m: word[] = new word[](n); m[i] = i; }
 function nested(n:uint256) { let m = new V[](n); }"

private def need {α} (message : String) : Option α → Except String α
  | some x => .ok x
  | none => .error message

-- The bracket result needs std's types and the inserted count and indices need its Int instance.
private def literalWithoutImport : Except String Unit := do
  let std := "pragma solcore;
   enum memory<t> { Mem(word) } enum DynArray<t> {}
   enum uint256 { uint256(word) }
   impl Int<uint256> {
     function fromInteger(comptime n:integer) returns(uint256) { return uint256(0); } }
   function arrayLitNew<t>(n:uint256) returns(memory<DynArray<t>>) { return Mem(0); }
   function arrayLitInit<t>(a:memory<DynArray<t>>,i:uint256,v:t) returns(memory<DynArray<t>>) {
     return a; }
   export {memory,DynArray,arrayLitNew,arrayLitInit};"
  let lib ← (StandardWorkspace.prepareStandard [⟨"std.sol", std⟩]).mapError reprStr
  let plain := "pragma solcore; function makePair(x:word) returns(word[]) { return [x, x]; }"
  let raw : Workspace.RawWorkspace := ⟨"main.sol", [⟨"main.sol", plain⟩], []⟩
  let isolated ← (StandardWorkspace.load raw lib).mapError reprStr
  let scope := (isolated.withSourceProfile .fullSource).environment
  let catalog ← (buildProgramSignatures scope).mapError reprStr
  let pair ← need "missing makePair" (catalog.functions.find? (·.name == "makePair"))
  let body ← (checkFullSourceFunctionBody scope catalog pair).mapError reprStr
  let count ← need "missing uint256" ((SourceTypeItem.fixed .uint256).declaration? scope)
  let goal := ProgramSignatures.builtinIntPredicate (Ty.nominal count.id [])
  let impl ← need "missing Int<uint256>" (catalog.implementations.find? (·.head == goal))
  unless body.solvedRequirements.any (fun row =>
      row.predicate == goal && match row.evidence with
        | .implementation (.byImpl _ (.declaration d) []) => d == impl.id
        | _ => false) do
    throw "the array literal lost std's Int<uint256> dictionary"
  let imports ← (buildProgramImports scope pair.id.moduleId).mapError reprStr
  unless (imports.typesNamed "memory").isEmpty && (imports.valuesNamed "arrayLitNew").isEmpty do
    throw "an array literal opened std names"

private def check : Except String Unit := do
  literalWithoutImport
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
  -- A memory array's compound place loads through `CanStore` at the reference `lidx` saved and
  -- stores through `assignRef`, as the Rust compiler lowers `a[i] op= v`.
  let compound ← checked "compound"
  let canStore ← need "missing CanStore" (sigs.traits.find? (·.name == "CanStore"))
  let lidx ← f "lidx"
  let assignRef ← f "assignRef"
  unless compound.typedBody.nodes.any (fun
    | .expression {form := .call _ _ (.declaration i), ..} => i.declaration == lidx.id
    | _ => false) do throw "a memory array's compound place lost its lidx"
  unless compound.typedBody.nodes.any (fun
    | .expression {form := .methodCall id name .., ..} => id == canStore.id && name == "load"
    | _ => false) do throw "a memory array's compound place lost its CanStore.load"
  unless compound.typedBody.nodes.any (fun
    | .expression {form := .call _ _ (.declaration i), ..} => i.declaration == assignRef.id
    | _ => false) do throw "a memory array's compound place lost its assignRef"
  -- The index defaults independently. A known reference also determines the value
  -- through Assign's CanWrite premise, even at an ordinary call under an alias.
  let uint ← need "missing uint256" ((SourceTypeItem.fixed .uint256).declaration? env)
  let indexType := Ty.nominal uint.id []
  let assign ← need "missing Assign" (sigs.traits.find? (·.name == "Assign"))
  let writer ← need "missing CanWrite" (sigs.traits.find? (·.name == "CanWrite"))
  for name in ["plain", "increment", "direct"] do
    let body ← checked name
    unless body.typedBody.nodes.any (fun
      | .expression {form := .integerLiteral (.decimal "5") r, ..} => r.targetType == .word
      | _ => false) do throw s!"{name} lost its word value"
    unless name == "direct" || body.typedBody.nodes.any (fun
      | .expression {form := .fromIntegerLiteral (.decimal "1") r, ..} => r.targetType == indexType
      | _ => false) do throw s!"{name} lost its uint256 index"
    unless body.solvedRequirements.any (fun row => match row.evidence with
      | .implementation (.byImpl g _ [.byImpl p _ []]) =>
        g.trait == .declaration assign.id && g.arguments == [.word] &&
          p.trait == .declaration writer.id && p.arguments == [.word]
      | _ => false) do throw s!"{name} lost its writer evidence"
  let _ ← checked "contextual"
  let narrowBody ← checked "narrowWrite"
  unless narrowBody.typedBody.nodes.any (fun
    | .expression {form := .fromIntegerLiteral (.decimal "5") r, ..} => r.targetType == target
    | _ => false) do throw "the element lost its own Int target"
  if (checked "wrong").isOk then throw "a word array accepted a boolean"
  -- An explicit lidx with an open index cannot determine the reference before defaulting.
  let delayed ← f "delayed"
  match checkFullSourceFunctionBody env sigs delayed with
  | .error (.noTraitImplementation g) =>
    unless g.trait == .declaration assign.id && g.arguments == [indexType] do
      throw s!"unexpected delayed write goal {reprStr g}"
  | .error e => throw (reprStr e)
  | .ok _ => throw "an explicit call received a place's element type"
  -- An array literal is std's memory array, built by `arrayLitNew` and `arrayLitInit` as the Rust
  -- compiler lowers it, so its compound place is a memory array's.
  let viewed ← checked "viewed"
  for (name, what) in [("arrayLitNew", "allocation"), ("arrayLitInit", "element store"),
      ("lidx", "lidx"), ("assignRef", "assignRef")] do
    let callee ← f name
    unless viewed.typedBody.nodes.any (fun
      | .expression {form := .call _ _ (.declaration i), ..} => i.declaration == callee.id
      | _ => false) do throw s!"an array literal's compound place lost its {what}"
  -- Each operand of `&&` and `||` is inferred at `bool`, whatever the context and grouping, as the
  -- Rust compiler types it: a grouped leading-dot boolean, or a conditional of them, in an
  -- unannotated initializer.
  for function in ["andGroup", "orCall", "andConditional"] do
    if let .error e := checked function then throw s!"{function}: {e}"
  -- `new T[](n)` is std's allocation, as the Rust compiler lowers it: `newNestedArray` when the
  -- element is itself in memory, an alias's included, else `newArray`.
  for (function, helper) in [("fresh", "newArray"), ("nested", "newNestedArray")] do
    let body ← checked function
    let callee ← f helper
    unless body.typedBody.nodes.any (fun
      | .expression {form := .call _ _ (.declaration i), ..} => i.declaration == callee.id
      | _ => false) do throw s!"{function}: `new` lost its {helper}"

run_cmd if let .error e := check then throwError "{e}"

end Solcore.Test.SourceOperatorPlaces
