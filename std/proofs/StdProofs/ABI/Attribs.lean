import StdProofs.ABI.Heads
import StdProofs.ABI.Reader
import StdProofs.ABI
import StdProofs.Comparison
import StdProofs.Conversion
import StdProofs.StorageGeneric
import Solcore.Prove.Project.Entry.Prepare

/-! `ABIAttribs` (head width and staticness) at std's types and composed at `ABITuple`, `memory`,
`calldata`, `sum`, `TupleValue`, `DynArray`, `array` and `ABIElement`.

The nodes are `ABI/Heads`' `abiAttribsNode`: a node `L` names `L.type`, `L.member`, `L.width` and
`L.static`, and `L.Head.law` and `L.Static.law` give `headSize` and `isStatic`. Each command here
takes its children's nodes and prepares its impl at their types and dictionaries, so a caller runs
a node's laws without opening a body. `ABI/Heads` holds the nodes of `()`, `uint256`, `address` and
`bool` and the pair command. An `ABIElement` node has no `static` and no `isStatic` law. -/

namespace Solcore.Prove.StdLaws
open Lean Elab Command
open Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word)
open Tactic (implEvidence evidenceDictionary)
open Solcore.Prove.Project.Entry (field)

/-- `ABIAttribs<DynArray<t>>`: one offset word, never static. -/
elab "solcore_abi_attribs_dynarray " t:term " as " label:ident : command => do
  abiAttribsNode label (mkIdent `Sol.Std.std.«impl#ABIAttribs<DynArray($0)>»)
    (← `(TypeSystem.Ty.nominal Sol.Std.std.DynArray.id [$t])) (← `([$t])) (← `([]))
    (← `(Word.ofNatModulo 32)) (← `(false))

/-- `ABIAttribs<array<t>>`: one offset word, never static. -/
elab "solcore_abi_attribs_array " t:term " as " label:ident : command => do
  abiAttribsNode label (mkIdent `Sol.Std.std.«impl#ABIAttribs<array($0)>»)
    (← `(TypeSystem.Ty.nominal Sol.Std.std.array.id [$t])) (← `([$t])) (← `([]))
    (← `(Word.ofNatModulo 32)) (← `(false))

/-- std's default `ABIAttribs<t>` for `t: Typedef<word>`: one word, static. `typedef` is `t`'s
`Typedef<t, word>` evidence. -/
elab "solcore_abi_attribs_word " t:term " using " typedef:term " as " label:ident : command => do
  abiAttribsNode label (mkIdent `Sol.Std.std.«impl#ABIAttribs<$0>»)
    t (← `([$t])) (← `([$typedef])) (← `(Word.ofNatModulo 32)) (← `(true))

/-- `ABITuple<t>`: inline when `t` is static, else one offset word. -/
elab "solcore_abi_attribs_tuple " a:ident " as " label:ident : command => do
  abiAttribsNode label (mkIdent `Sol.Std.std.«impl#ABIAttribs<ABITuple($0)>»)
    (← `(TypeSystem.Ty.nominal Sol.Std.std.ABITuple.id [$(field a `type)]))
    (← `([$(field a `type)])) (← `([$(field a `member)]))
    (← `(if $(field a `static) then $(field a `width) else Word.ofNatModulo 32)) (← `($(field a `static)))

/-- `memory<t>`: `t`'s attributes. -/
elab "solcore_abi_attribs_memory " a:ident " as " label:ident : command => do
  abiAttribsNode label (mkIdent `Sol.Std.std.«impl#ABIAttribs<memory($0)>»)
    (← `(TypeSystem.Ty.nominal Sol.Std.std.memory.id [$(field a `type)]))
    (← `([$(field a `type)])) (← `([$(field a `member)])) (← `($(field a `width))) (← `($(field a `static)))

/-- `calldata<t>`: `t`'s attributes. -/
elab "solcore_abi_attribs_calldata " a:ident " as " label:ident : command => do
  abiAttribsNode label (mkIdent `Sol.Std.std.«impl#ABIAttribs<calldata($0)>»)
    (← `(TypeSystem.Ty.nominal Sol.Std.std.calldata.id [$(field a `type)]))
    (← `([$(field a `type)])) (← `([$(field a `member)])) (← `($(field a `width))) (← `($(field a `static)))

/-- ABIGeneric's `sum<f, g>`: inline tag and wider branch when both are static, else one offset
word. -/
elab "solcore_abi_attribs_sum " f:ident g:ident " as " label:ident : command => do
  abiAttribsNode label (mkIdent `Sol.Std.ABIGeneric.«impl#ABIAttribs<sum($0,$1)>»)
    (← `(sumType $(field f `type) $(field g `type)))
    (← `([$(field f `type), $(field g `type)])) (← `([$(field f `member), $(field g `member)]))
    (← `(if $(field f `static) && $(field g `static)
          then (Word.ofNatModulo 32).add (if $(field f `width) > $(field g `width) then $(field f `width) else $(field g `width)) else Word.ofNatModulo 32))
    (← `($(field f `static) && $(field g `static)))

/-- dispatch's `TupleValue<t>`: `ABITuple<t>`'s head width (from `t`'s tuple node `tuple`) and
`t`'s staticness. -/
elab "solcore_abi_attribs_tuple_value " a:ident " using " tuple:ident " as " label:ident : command => do
  abiAttribsNode label (mkIdent `Sol.Std.dispatch.«impl#ABIAttribs<TupleValue($0)>»)
    (← `(TypeSystem.Ty.nominal Sol.Std.dispatch.TupleValue.id [$(field a `type)]))
    (← `([$(field a `type)])) (← `([$(field a `member)])) (← `($(field tuple `width))) (← `($(field a `static)))

/-- An `ABIElementAttribs` node: `L.type` is `ABIElement<t>`, `L.member` its evidence, `L.width` its
head width; `L.Head.law` gives `headSize`, prepared in `base` when it is given. -/
private def elementNode (label impl : Ident) (type types children width : Term) (base : Option Ident) :
    CommandElabM Unit := do
  elabCommand (← `(solcore_data $(field label `type) : TypeSystem.Ty := $type))
  elabCommand (← `(solcore_data $(field label `member) : TraitEvidence := implEvidence $(field impl `signature) $types $children))
  elabCommand (← `(abbrev $(field label `width) : Word := $width))
  elabCommand (← `(solcore_derive $(field impl `headSize.definition) as $(field label `Head) $[in $base]? at $types
    with evidenceDictionary $children
    | (proxy : Value) => [proxy] yields (.ok (.word $(field label `width))) leaving id))

/-- `ABIElement<t>`: an array element takes `t`'s head width. `in base` prepares the head size in
`base`, for an element type whose attributes are a project's. -/
syntax "solcore_abi_element " ident " as " ident (" in " ident)? : command

elab_rules : command
  | `(solcore_abi_element $a:ident as $label:ident $[in $base]?) => do
    elementNode label (mkIdent `Sol.Std.std.«impl#ABIElementAttribs<ABIElement($0)>»)
      (← `(TypeSystem.Ty.nominal Sol.Std.std.ABIElement.id [$(field a `type)]))
      (← `([$(field a `type)])) (← `([$(field a `member)])) (← `($(field a `width))) base

/-- `ABIElement<(a, b)>`: a pair element is laid out as `ABITuple<(a, b)>` (its tuple node `tuple`);
`in base` as for `solcore_abi_element`. -/
syntax "solcore_abi_element_pair " ident ident " using " ident " as " ident (" in " ident)? : command

elab_rules : command
  | `(solcore_abi_element_pair $a:ident $b:ident using $tuple:ident as $label:ident $[in $base]?) => do
    elementNode label (mkIdent `Sol.Std.std.«impl#ABIElementAttribs<ABIElement(($0,$1))>»)
      (← `(TypeSystem.Ty.nominal Sol.Std.std.ABIElement.id [TypeSystem.Ty.product $(field a `type) $(field b `type)]))
      (← `([$(field a `type), $(field b `type)])) (← `([$(field a `member), $(field b `member)])) (← `($(field tuple `width)))
      base

/-! `string` and `bytes`. -/

run_cmd do
  abiAttribsNode (mkIdent `StringAttribs) (mkIdent `Sol.Std.std.«impl#ABIAttribs<string>») (← `(TypeSystem.Ty.string))
    (← `([])) (← `([])) (← `(Word.ofNatModulo 32)) (← `(false)) (leaf := true)
  abiAttribsNode (mkIdent `BytesAttribs) (mkIdent `Sol.Std.std.«impl#ABIAttribs<bytes>») (← `(abiBytesTy))
    (← `([])) (← `([])) (← `(Word.ofNatModulo 32)) (← `(false)) (leaf := true)


/-! `DynArray<t>` and `array<t>` at each of std's types. -/

solcore_abi_attribs_dynarray (.word) as WordDynArrayAttribs
solcore_abi_attribs_dynarray (.bool) as BoolDynArrayAttribs
solcore_abi_attribs_dynarray (.nominal Sol.Std.std.byte.id []) as ByteDynArrayAttribs
solcore_abi_attribs_dynarray (addressTy) as AddressDynArrayAttribs
solcore_abi_attribs_dynarray (.nominal Sol.Std.std.bytes4.id []) as Bytes4DynArrayAttribs
solcore_abi_attribs_dynarray (.nominal Sol.Std.std.bytes32.id []) as Bytes32DynArrayAttribs
solcore_abi_attribs_dynarray (.nominal Sol.Std.unsigned.uint8.id []) as Uint8DynArrayAttribs
solcore_abi_attribs_dynarray (.nominal Sol.Std.unsigned.uint16.id []) as Uint16DynArrayAttribs
solcore_abi_attribs_dynarray (.nominal Sol.Std.unsigned.uint32.id []) as Uint32DynArrayAttribs
solcore_abi_attribs_dynarray (.nominal Sol.Std.unsigned.uint64.id []) as Uint64DynArrayAttribs
solcore_abi_attribs_dynarray (.nominal Sol.Std.unsigned.uint128.id []) as Uint128DynArrayAttribs
solcore_abi_attribs_dynarray (uintTy) as UintDynArrayAttribs
solcore_abi_attribs_dynarray (.nominal Sol.Std.signed.int8.id []) as Int8DynArrayAttribs
solcore_abi_attribs_dynarray (.nominal Sol.Std.signed.int16.id []) as Int16DynArrayAttribs
solcore_abi_attribs_dynarray (.nominal Sol.Std.signed.int32.id []) as Int32DynArrayAttribs
solcore_abi_attribs_dynarray (.nominal Sol.Std.signed.int64.id []) as Int64DynArrayAttribs
solcore_abi_attribs_dynarray (.nominal Sol.Std.signed.int128.id []) as Int128DynArrayAttribs
solcore_abi_attribs_dynarray (.nominal Sol.Std.signed.int256.id []) as Int256DynArrayAttribs
solcore_abi_attribs_dynarray (.string) as StringDynArrayAttribs
solcore_abi_attribs_dynarray (abiBytesTy) as BytesDynArrayAttribs
solcore_abi_attribs_array (.word) as WordArrayAttribs
solcore_abi_attribs_array (.bool) as BoolArrayAttribs
solcore_abi_attribs_array (.nominal Sol.Std.std.byte.id []) as ByteArrayAttribs
solcore_abi_attribs_array (addressTy) as AddressArrayAttribs
solcore_abi_attribs_array (.nominal Sol.Std.std.bytes4.id []) as Bytes4ArrayAttribs
solcore_abi_attribs_array (.nominal Sol.Std.std.bytes32.id []) as Bytes32ArrayAttribs
solcore_abi_attribs_array (.nominal Sol.Std.unsigned.uint8.id []) as Uint8ArrayAttribs
solcore_abi_attribs_array (.nominal Sol.Std.unsigned.uint16.id []) as Uint16ArrayAttribs
solcore_abi_attribs_array (.nominal Sol.Std.unsigned.uint32.id []) as Uint32ArrayAttribs
solcore_abi_attribs_array (.nominal Sol.Std.unsigned.uint64.id []) as Uint64ArrayAttribs
solcore_abi_attribs_array (.nominal Sol.Std.unsigned.uint128.id []) as Uint128ArrayAttribs
solcore_abi_attribs_array (uintTy) as UintArrayAttribs
solcore_abi_attribs_array (.nominal Sol.Std.signed.int8.id []) as Int8ArrayAttribs
solcore_abi_attribs_array (.nominal Sol.Std.signed.int16.id []) as Int16ArrayAttribs
solcore_abi_attribs_array (.nominal Sol.Std.signed.int32.id []) as Int32ArrayAttribs
solcore_abi_attribs_array (.nominal Sol.Std.signed.int64.id []) as Int64ArrayAttribs
solcore_abi_attribs_array (.nominal Sol.Std.signed.int128.id []) as Int128ArrayAttribs
solcore_abi_attribs_array (.nominal Sol.Std.signed.int256.id []) as Int256ArrayAttribs
solcore_abi_attribs_array (.string) as StringArrayAttribs
solcore_abi_attribs_array (abiBytesTy) as BytesArrayAttribs

/-! std's default `ABIAttribs<t>` at the types that take it: `word`, `byte`, `bytes4`, `bytes32`. -/

solcore_abi_attribs_word .word using implEvidence Sol.Std.std.«impl#Typedef<$0,$0>».signature [.word] [] as WordAttribs
solcore_abi_attribs_word (.nominal Sol.Std.std.byte.id []) using implEvidence Sol.Std.std.«impl#Typedef<byte,word>».signature [] [] as ByteAttribs
solcore_abi_attribs_word (.nominal Sol.Std.std.bytes4.id []) using implEvidence Sol.Std.std.«impl#Typedef<bytes4,word>».signature [] [] as Bytes4Attribs
solcore_abi_attribs_word (.nominal Sol.Std.std.bytes32.id []) using implEvidence Sol.Std.std.«impl#Typedef<bytes32,word>».signature [] [] as Bytes32Attribs

/-! Composites at std's types, static and dynamic. -/

solcore_abi_attribs_pair UintAttribs BoolAttribs as UintBoolAttribs
solcore_abi_attribs_pair UintAttribs StringAttribs as UintStringAttribs
solcore_abi_attribs_tuple UintBoolAttribs as UintBoolTuple
solcore_abi_attribs_tuple UintStringAttribs as UintStringTuple
solcore_abi_attribs_memory StringAttribs as MemoryStringAttribs
solcore_abi_attribs_memory BytesAttribs as MemoryBytesAttribs
solcore_abi_attribs_memory UintDynArrayAttribs as MemoryUintDynArrayAttribs
solcore_abi_attribs_memory UintStringTuple as MemoryUintStringTuple
solcore_abi_attribs_calldata StringAttribs as CalldataStringAttribs
solcore_abi_attribs_calldata BytesAttribs as CalldataBytesAttribs
solcore_abi_attribs_calldata UintDynArrayAttribs as CalldataUintDynArrayAttribs
solcore_abi_attribs_calldata UintArrayAttribs as CalldataUintArrayAttribs
solcore_abi_attribs_sum UintAttribs BoolAttribs as UintBoolSum
solcore_abi_attribs_sum UintAttribs StringAttribs as UintStringSum
solcore_abi_attribs_tuple_value UintBoolAttribs using UintBoolTuple as UintBoolValue
solcore_abi_attribs_tuple_value UintStringAttribs using UintStringTuple as UintStringValue
solcore_abi_attribs_pair UintAttribs MemoryStringAttribs as UintMemoryStringAttribs
solcore_abi_attribs_tuple UintMemoryStringAttribs as UintMemoryStringTuple
solcore_abi_attribs_tuple_value UintMemoryStringAttribs using UintMemoryStringTuple as UintMemoryStringValue
solcore_abi_attribs_tuple AddressUintAttribs as AddressUintTuple
solcore_abi_element UintAttribs as UintElement
solcore_abi_element AddressAttribs as AddressElement
solcore_abi_element BoolAttribs as BoolElement
solcore_abi_element StringAttribs as StringElement
solcore_abi_element_pair UintAttribs BoolAttribs using UintBoolTuple as UintBoolElement
solcore_abi_element_pair UintAttribs StringAttribs using UintStringTuple as UintStringElement

end Solcore.Prove.StdLaws
