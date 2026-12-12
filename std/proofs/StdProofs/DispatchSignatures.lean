import StdProofs.Signatures
import StdProofs.EntryWire
import StdProofs.Layout
import StdProofs.Generic
import StdProofs.DispatchGeneric

/-! The spellings of std's dispatch at every shape: `SigString` at std's own types, tuples, sums,
arrays and methods, `ABITypeString`, `MethodFields` and `MethodElement`. Each command proves a
body's law at the types its packages name, so a method's signature has a law at any argument type
built from these shapes. A package `N` holds `N.bytes`, its spelling, and `N.member`, its trait
evidence; `N.law` is its body's law, and a `SigString` package also has `N.Call.law` for std's
`sigStr` at its type. `solcore_generic` gives registered `Generic` laws at a type's arguments;
`tupleFrom_law`, `contractFrom_law`, `methodFrom_law`, `fallbackFrom_law` and their `To` laws
(`DispatchGeneric`) hold at every type argument. -/
namespace Solcore.Prove.StdLaws
open Lean Meta Elab Command
open Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word)
open Tactic (implEvidence evidenceDictionary)

private def part (label : Ident) (suffix : Name) := mkIdentFrom label (label.getId ++ suffix)

/-- Register a spelling body of `impl` (its method `method`) at these types and members: the body
returns the string `bytes` for any proxy. With `call`, also std's `sigStr` at the package's type. -/
private def spelling (impl : Ident) (method : Name) (name base : Ident) (types members bytes : Term)
    (call : Bool := false) : CommandElabM Unit := do
  let member := part name `member
  elabCommand (← `(def $(part name `bytes) : Evm.Bytes := $bytes))
  elabCommand (← `(solcore_data $member : TraitEvidence := implEvidence $(part impl `signature) $types $members))
  elabCommand (← `(solcore_derive $(mkIdent (impl.getId ++ method ++ `definition)) as $name in $base
      at $types with evidenceDictionary $members
    | (proxy : Value) => [proxy] yields (.ok (.string $(part name `bytes))) leaving id))
  if call then
    elabCommand (← `(solcore_derive Sol.Std.dispatch.sigStr.definition as $(part name `Call) in $base
        at [($member).goal.subject] with evidenceDictionary [$member]
      | (proxy : Value) => [proxy] yields (.ok (.string $(part name `bytes))) leaving id))

private def dispatchImpl (s : String) : Ident := mkIdent (`Sol.Std.dispatch ++ Name.mkSimple s!"impl#{s}")
private def utf8 (s : String) : CommandElabM Term := `(($(Syntax.mkStrLit s)).toUTF8.data.toList)
private def baseOf (base : Option Ident) : Ident := base.getD (mkIdent ``Sol.Std.program)

/-- `SigString` of a `TupleValue`: the inner spelling in parentheses. -/
syntax "solcore_sig_tuple " ident " as " ident (" in " ident)? : command
/-- `SigString` of a `sum`: `sum(` the two spellings joined by a comma `)`. -/
syntax "solcore_sig_sum " ident ident " as " ident (" in " ident)? : command
/-- `SigString` of a calldata array or a memory `DynArray`, from the element's `ABITypeString`
package: the element's spelling and `[]`. -/
syntax "solcore_sig_calldata_array " ident " as " ident (" in " ident)? : command
syntax "solcore_sig_memory_array " ident " as " ident (" in " ident)? : command
/-- `SigString` of a type through its `Generic` representation (the default implementation):
the `Generic` impl at its type arguments, and the representation's `SigString` package. -/
syntax "solcore_sig_generic " ident " at " term " using " ident " as " ident (" in " ident)? : command

elab_rules : command
  | `(solcore_sig_tuple $inner as $name $[in $base]?) => do
    let a := part inner `member
    spelling (dispatchImpl "SigString<TupleValue($0)>") `sigStr name (baseOf base)
      (← `([($a).goal.subject])) (← `([$a])) (← `([40] ++ $(part inner `bytes) ++ [41])) true
  | `(solcore_sig_sum $left $right as $name $[in $base]?) => do
    let a := part left `member
    let b := part right `member
    spelling (dispatchImpl "SigString<sum($0,$1)>") `sigStr name (baseOf base)
      (← `([($a).goal.subject, ($b).goal.subject])) (← `([$a, $b]))
      (← `($(← utf8 "sum(") ++ $(part left `bytes) ++ [44] ++ $(part right `bytes) ++ [41])) true
  | `(solcore_sig_calldata_array $elem as $name $[in $base]?) => do
    let a := part elem `member
    spelling (dispatchImpl "SigString<calldata(array($0))>") `sigStr name (baseOf base)
      (← `([($a).goal.subject])) (← `([$a])) (← `($(part elem `bytes) ++ [91, 93])) true
  | `(solcore_sig_memory_array $elem as $name $[in $base]?) => do
    let a := part elem `member
    spelling (dispatchImpl "SigString<memory(DynArray($0))>") `sigStr name (baseOf base)
      (← `([($a).goal.subject])) (← `([$a])) (← `($(part elem `bytes) ++ [91, 93])) true
  | `(solcore_sig_generic $generic at $types using $rep as $name $[in $base]?) => do
    let g := part name `generic
    elabCommand (← `(solcore_data $g : TraitEvidence := implEvidence $(part generic `signature) $types []))
    let r := part rep `member
    spelling (dispatchImpl "SigString<$0>") `sigStr name (baseOf base)
      (← `([($g).goal.subject, ($r).goal.subject])) (← `([$g, $r])) (part rep `bytes) true

/-- `ABITypeString` of a type through its `SigString` package (the default implementation). -/
syntax "solcore_type_leaf " ident " as " ident (" in " ident)? : command
/-- `ABITypeString` of the unit, `()`. -/
syntax "solcore_type_unit " " as " ident (" in " ident)? : command
/-- `ABITypeString` of a pair, from the components' `SigString` packages: the pair's spelling in
parentheses. The pair's `SigString` law is `N.Pair`. -/
syntax "solcore_type_pair " ident ident " as " ident (" in " ident)? : command

elab_rules : command
  | `(solcore_type_leaf $sig as $name $[in $base]?) => do
    let a := part sig `member
    spelling (dispatchImpl "ABITypeString<$0>") `typeStr name (baseOf base)
      (← `([($a).goal.subject])) (← `([$a])) (part sig `bytes)
  | `(solcore_type_unit as $name $[in $base]?) => do
    spelling (dispatchImpl "ABITypeString<()>") `typeStr name (baseOf base) (← `([])) (← `([])) (← utf8 "()")
  | `(solcore_type_pair $left $right as $name $[in $base]?) => do
    let pair := part name `Pair
    elabCommand (← `(solcore_sig_pair $left $right as $pair $[in $base]?))
    let a := part left `member
    let b := part right `member
    spelling (dispatchImpl "ABITypeString<($0,$1)>") `typeStr name (baseOf base)
      (← `([($a).goal.subject, ($b).goal.subject])) (← `([$a, $b])) (← `([40] ++ $(part pair `bytes) ++ [41]))

/-- `MethodFields` of a `sum`, from the alternatives' `MethodFields` packages. -/
syntax "solcore_fields_sum " ident ident " as " ident (" in " ident)? : command
/-- `MethodFields` of a calldata array or a memory `DynArray`, from the element's `MethodElement`
package: the element's spelling and `[]`. -/
syntax "solcore_fields_calldata_array " ident " as " ident (" in " ident)? : command
syntax "solcore_fields_memory_array " ident " as " ident (" in " ident)? : command
/-- `MethodElement` of a type through its `MethodFields` package (the default implementation). -/
syntax "solcore_element_leaf " ident " as " ident (" in " ident)? : command
/-- `MethodElement` of the unit, `()`. -/
syntax "solcore_element_unit " " as " ident (" in " ident)? : command
/-- `MethodElement` of a pair, from the components' `MethodFields` packages: the pair's
`MethodFields` spelling in parentheses. The pair's `MethodFields` law is `N.Pair`. -/
syntax "solcore_element_pair " ident ident " as " ident (" in " ident)? : command

elab_rules : command
  | `(solcore_fields_sum $left $right as $name $[in $base]?) => do
    let a := part left `member
    let b := part right `member
    spelling (dispatchImpl "MethodFields<sum($0,$1)>") `methodFields name (baseOf base)
      (← `([($a).goal.subject, ($b).goal.subject])) (← `([$a, $b]))
      (← `($(← utf8 "sum(") ++ $(part left `bytes) ++ [44] ++ $(part right `bytes) ++ [41]))
  | `(solcore_fields_calldata_array $elem as $name $[in $base]?) => do
    let a := part elem `member
    spelling (dispatchImpl "MethodFields<calldata(array($0))>") `methodFields name (baseOf base)
      (← `([($a).goal.subject])) (← `([$a])) (← `($(part elem `bytes) ++ [91, 93]))
  | `(solcore_fields_memory_array $elem as $name $[in $base]?) => do
    let a := part elem `member
    spelling (dispatchImpl "MethodFields<memory(DynArray($0))>") `methodFields name (baseOf base)
      (← `([($a).goal.subject])) (← `([$a])) (← `($(part elem `bytes) ++ [91, 93]))
  | `(solcore_element_leaf $fields as $name $[in $base]?) => do
    let a := part fields `member
    spelling (dispatchImpl "MethodElement<$0>") `methodElement name (baseOf base)
      (← `([($a).goal.subject])) (← `([$a])) (part fields `bytes)
  | `(solcore_element_unit as $name $[in $base]?) => do
    spelling (dispatchImpl "MethodElement<()>") `methodElement name (baseOf base) (← `([])) (← `([]))
      (← utf8 "()")
  | `(solcore_element_pair $left $right as $name $[in $base]?) => do
    let pair := part name `Pair
    elabCommand (← `(solcore_fields_pair $left $right as $pair $[in $base]?))
    let a := part left `member
    let b := part right `member
    spelling (dispatchImpl "MethodElement<($0,$1)>") `methodElement name (baseOf base)
      (← `([($a).goal.subject, ($b).goal.subject])) (← `([$a, $b])) (← `([40] ++ $(part pair `bytes) ++ [41]))

/-- `SigString` of a method: its name's spelling, then its arguments' `MethodFields` spelling in
parentheses. The packages are the name's `SigString`, the arguments' `MethodFields` and the
results' `SigString`; then the payability and the function's type. The function's `invokable`
evidence is `with`'s, by default the one of a function from the arguments to the results. -/
syntax "solcore_sig_method " ident ident ident " as " ident (" in " ident)? " at " "[" term ", " term "]"
  (" with " term)? : command

elab_rules : command
  | `(solcore_sig_method $n $args $rets as $name $[in $base]? at [$pay, $fn] $[with $ev]?) => do
    let a := part n `member
    let b := part args `member
    let c := part rets `member
    let call ← match ev with
      | some ev => pure ev
      | none => `(implEvidence Sol.Prelude.invokable1.signature [($b).goal.subject, ($c).goal.subject] [])
    spelling (dispatchImpl "SigString<Method($0,$4,$2,$3,$1)>") `sigStr name (baseOf base)
      (← `([($a).goal.subject, $fn, ($b).goal.subject, ($c).goal.subject, $pay])) (← `([$call, $a, $b, $c]))
      (← `($(part n `bytes) ++ [40] ++ $(part args `bytes) ++ [41])) true

private def termOf (e : Expr) : CommandElabM Term := liftTermElabM do
  withOptions (fun o => (o.setBool `pp.fullNames true).setBool `pp.notation false) (PrettyPrinter.delab e)

/-- Laws of the `Generic` impl the compiler derives for a one-constructor data type `X` at type
arguments: `N.From.law`, `from` of the constructor's value is its fields nested in pairs to the
right (one field alone), and `N.To.law`, `to` of that is the constructor's value, for any field
values. `N.C` is the constructor's value from its fields. -/
syntax "solcore_generic " ident " at " term " as " ident (" in " ident)? : command

elab_rules : command
  | `(solcore_generic $x at $types as $name $[in $base]?) => do
    let base := baseOf base
    let sig := mkIdent (x.getId ++ `signature)
    let params ← loadedList (← `(($sig).parameters))
    let args ← loadedList (← `(($types : List TypeSystem.Ty)))
    unless params.size == args.size do
      throwErrorAt types "{x} has {params.size} type parameters, and {args.size} type arguments are given"
    let rows ← loadedList (← `(($sig).constructors.map fun c => c.payloadTypes))
    let #[row] := rows | throwErrorAt x "{x} has {rows.size} constructors, and the command takes one"
    let some tys ← liftTermElabM (getListLit? row) | throwErrorAt x "expected the fields of {x}"
    let tys := tys.map (substituteParameters params args)
    let id := mkIdent (x.getId ++ `id)
    let head := mkApp (mkConst ``TypeSystem.Ty.constructor)
      (mkApp (mkConst ``TypeSystem.TypeConstructorId.declaration) (mkConst (x.getId ++ `id)))
    let T ← termOf (args.foldl (mkApp2 (mkConst ``TypeSystem.Ty.application)) head)
    let substitution ← (params.zip args).mapM fun (p, a) => do `(($(← termOf p), $(← termOf a)))
    let fs := (List.range tys.size).toArray.map fun j => mkIdent (Name.mkSimple s!"f{j}")
    let value ← `(Value.constructed ⟨⟨$id, 0⟩, [$substitution,*], [$(← tys.mapM termOf),*], $T⟩ [$fs,*])
    let some last := fs.back? | throwErrorAt x "{x}'s constructor has no fields"
    let rep ← fs.pop.foldrM (fun f acc => `(Value.product $f $acc)) (← `($last:ident))
    let type ← fs.foldrM (fun _ acc => `(Value → $acc)) (← `(Value))
    elabCommand (← `(solcore_data $(part name `C) : $type := fun $fs* => $value))
    let typesArg := if args.isEmpty then none else some types
    let to := part name `To
    let «from» := part name `From
    let impl (m : Name) := mkIdent (x.getId ++ `«impl#Generic» ++ m ++ `definition)
    elabCommand (← `(solcore_prepare $(impl `to):ident as $to in $base $[at $typesArg]?))
    elabCommand (← `(solcore_prepare $(impl `from):ident as $«from» in $base $[at $typesArg]?))
    let binders ← fs.mapM fun f => `(bracketedBinder| ($f : Value))
    elabCommand (← `(@[solcore_law] theorem $(part «from» `law) {p : Program} (ext : Program.Extends $base p)
        $binders* (h : Heap) : CallOutcome (invokeBody p ($(part «from» `body) p) $(part «from» `evidence)
          [$value]) h (.ok $rep) h.evm := by solcore_run $«from»:ident))
    elabCommand (← `(@[solcore_law] theorem $(part to `law) {p : Program} (ext : Program.Extends $base p)
        $binders* (h : Heap) : CallOutcome (invokeBody p ($(part to `body) p) $(part to `evidence)
          [$rep]) h (.ok $value) h.evm := by solcore_run $to:ident))

/-! std's own scalar types: `SigString`, and the defaults `ABITypeString`, `MethodFields` and
`MethodElement` through it. `uint256`'s, `address`'s, `bool`'s and the unit's `SigString` are
`SigUint`, `SigAddress`, `SigBool` and `SigUnit`, and their `MethodFields` are
`FieldsUint`, `FieldsAddress`, `FieldsBool` and `FieldsUnit`. -/

solcore_sig_leaf Sol.Std.dispatch.«impl#SigString<uint256>» as SigUint := "uint256"
solcore_sig_leaf Sol.Std.dispatch.«impl#SigString<bytes32>» as SigBytes32 := "bytes32"
solcore_sig_leaf Sol.Std.dispatch.«impl#SigString<bytes4>» as SigBytes4 := "bytes4"
solcore_sig_leaf Sol.Std.dispatch.«impl#SigString<memory(string)>» as SigMemString := "string"
solcore_sig_leaf Sol.Std.dispatch.«impl#SigString<memory(bytes)>» as SigMemBytes := "bytes"

solcore_fields_leaf SigUint as FieldsUint
solcore_fields_leaf SigBytes32 as FieldsBytes32
solcore_fields_leaf SigBytes4 as FieldsBytes4
solcore_fields_leaf SigMemString as FieldsMemString
solcore_fields_leaf SigMemBytes as FieldsMemBytes

section
open Entry
solcore_type_leaf SigUint as TypeStrUint
solcore_type_leaf SigBytes32 as TypeStrBytes32
solcore_type_leaf SigBytes4 as TypeStrBytes4
solcore_type_leaf SigAddress as TypeStrAddress
solcore_type_leaf SigBool as TypeStrBool
solcore_type_leaf SigMemString as TypeStrMemString
solcore_type_leaf SigMemBytes as TypeStrMemBytes
solcore_type_unit as TypeStrUnit

solcore_element_leaf FieldsUint as ElementUint
solcore_element_leaf FieldsBytes32 as ElementBytes32
solcore_element_leaf FieldsBytes4 as ElementBytes4
solcore_element_leaf FieldsAddress as ElementAddress
solcore_element_leaf FieldsBool as ElementBool
solcore_element_leaf FieldsMemString as ElementMemString
solcore_element_leaf FieldsMemBytes as ElementMemBytes
solcore_element_unit as ElementUnit

/-! One instance of each composite shape at std's own types; a project runs the commands at its
own. -/

solcore_sig_pair SigUint SigBytes32 as SigUintBytes32
solcore_sig_tuple SigUintBytes32 as SigTupleUintBytes32
solcore_sig_sum SigUint SigBool as SigSumUintBool
solcore_type_pair SigAddress SigUint as TypeStrAddressUint
solcore_sig_calldata_array TypeStrUint as SigUintCalldataArray
solcore_sig_memory_array TypeStrAddressUint as SigPairMemoryArray
solcore_fields_sum FieldsUint FieldsBool as FieldsSumUintBool
solcore_element_pair FieldsUint FieldsBool as ElementUintBool
solcore_fields_calldata_array ElementUintBool as FieldsPairCalldataArray
solcore_fields_memory_array ElementUint as FieldsUintMemoryArray
solcore_sig_method SigBool FieldsAddressBool SigBool as SigMethodBool
  at [TypeSystem.Ty.nominal Sol.Std.dispatch.NonPayable.id [], .function (.product addressTy .bool) .bool]
end

/-- A tuple's elements are spelled in parentheses after an array's `[]`. -/
example : SigPairMemoryArray.bytes = "(address,uint256)[]".toUTF8.data.toList := by decide +kernel
example : FieldsPairCalldataArray.bytes = "(uint256,bool)[]".toUTF8.data.toList := by decide +kernel
example : SigSumUintBool.bytes = "sum(uint256,bool)".toUTF8.data.toList := by decide +kernel
example : SigMethodBool.bytes = "bool(address,bool)".toUTF8.data.toList := by decide +kernel

/-! `Generic` of dispatch's data types, and `SigString` through it at `Contract`, the one of them
without its own `SigString`. -/

solcore_generic Sol.Std.dispatch.TupleValue at [uintTy] as GenericTupleValue
solcore_generic Sol.Std.dispatch.Contract at [TypeSystem.Ty.unit, uintTy] as GenericContract
solcore_generic Sol.Std.dispatch.Method at [.bool, TypeSystem.Ty.nominal Sol.Std.dispatch.NonPayable.id [],
  uintTy, .bool, .function uintTy .bool] as GenericMethod
solcore_generic Sol.Std.dispatch.Fallback at [TypeSystem.Ty.nominal Sol.Std.dispatch.NonPayable.id [],
  .unit, .unit, .function .unit .unit] as GenericFallback

section
open Entry
solcore_sig_pair SigUint SigBool as SigUintBool
solcore_sig_generic Sol.Std.dispatch.Contract.«impl#Generic» at [uintTy, .bool] using SigUintBool as SigContract
end

example : SigContract.bytes = "uint256,bool".toUTF8.data.toList := by decide +kernel

end Solcore.Prove.StdLaws
