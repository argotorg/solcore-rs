import StdProofs.ABI.Heads
import StdProofs.ABI.Reader
import StdProofs.ABI
import StdProofs.Comparison
import StdProofs.Conversion
import StdProofs.StorageGeneric

/-! `ABIAttribs` (head width and staticness) at std's types and composed at pairs, `ABITuple`,
`memory`, `calldata`, `sum`, `TupleValue` and `ABIElement`.

A node `L` names its source type `L.type`, its evidence `L.member`, its head width `L.width` and its
staticness `L.static`; `L.Head.law` and `L.Static.law` give `headSize` and `isStatic`. A parent
command prepares its impl at its children's types and dictionaries, children first, so a caller
runs a node's laws without opening a body. `uint256`'s, `address`'s and `bool`'s `headSize` are
`Heads`' `UintHead.law`, `AddressHead.law` and `BoolHead.law` (`Sol.Std.std.«impl#ABIAttribs<uint256>».headSize`,
`Sol.Std.std.«impl#ABIAttribs<address>».headSize`, `Sol.Std.std.«impl#ABIAttribs<bool>».headSize`);
`bool`'s `isStatic` is `ABI`'s `bool_static_law`; `()`'s `headSize` is `Dispatch`'s `unitHead_law`. -/

namespace Solcore.Prove.StdLaws
open Lean Elab Command
open Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word)
open Tactic (discharge evidenceDictionary)

private def part (x : Ident) (n : Name) := mkIdentFrom x (x.getId ++ n)

/-- The node's data and both laws, at an impl prepared at `types` with the dictionary `children`. -/
private def attribsNode (label : Ident) (sig headDef staticDef : Ident) (type types children width static : Term) :
    CommandElabM Unit := do
  elabCommand (← `(solcore_data $(part label `type) : TypeSystem.Ty := $type))
  elabCommand (← `(solcore_data $(part label `member) : TraitEvidence := discharge $sig $types $children))
  elabCommand (← `(abbrev $(part label `width) : Word := $width))
  elabCommand (← `(abbrev $(part label `static) : Bool := $static))
  elabCommand (← `(solcore_derive $headDef as $(part label `Head) at $types with evidenceDictionary $children
    | (proxy : Value) => [proxy] yields (.ok (.word $(part label `width))) leaving id))
  elabCommand (← `(solcore_derive $staticDef as $(part label `Static) at $types with evidenceDictionary $children
    | (proxy : Value) => [proxy] yields (.ok (.bool $(part label `static))) leaving id))

/-- A node whose laws are already registered: its data only. -/
private def attribsData (label : Ident) (sig : Ident) (type width static : Term) : CommandElabM Unit := do
  elabCommand (← `(solcore_data $(part label `type) : TypeSystem.Ty := $type))
  elabCommand (← `(solcore_data $(part label `member) : TraitEvidence := discharge $sig [] []))
  elabCommand (← `(abbrev $(part label `width) : Word := $width))
  elabCommand (← `(abbrev $(part label `static) : Bool := $static))

local notation "w32" => Word.ofNatModulo 32

/-- `ABIAttribs<DynArray<t>>`: one offset word, never static. -/
elab "solcore_abi_attribs_dynarray " t:term " as " label:ident : command => do
  attribsNode label (mkIdent ``Sol.Std.std.«impl#ABIAttribs<DynArray($0)>».signature)
    (mkIdent ``Sol.Std.std.«impl#ABIAttribs<DynArray($0)>».headSize.definition)
    (mkIdent ``Sol.Std.std.«impl#ABIAttribs<DynArray($0)>».isStatic.definition)
    (← `(TypeSystem.Ty.nominal Sol.Std.std.DynArray.id [$t])) (← `([$t])) (← `([]))
    (← `(Word.ofNatModulo 32)) (← `(false))

/-- `ABIAttribs<array<t>>`: one offset word, never static. -/
elab "solcore_abi_attribs_array " t:term " as " label:ident : command => do
  attribsNode label (mkIdent ``Sol.Std.std.«impl#ABIAttribs<array($0)>».signature)
    (mkIdent ``Sol.Std.std.«impl#ABIAttribs<array($0)>».headSize.definition)
    (mkIdent ``Sol.Std.std.«impl#ABIAttribs<array($0)>».isStatic.definition)
    (← `(TypeSystem.Ty.nominal Sol.Std.std.array.id [$t])) (← `([$t])) (← `([]))
    (← `(Word.ofNatModulo 32)) (← `(false))

/-- std's default `ABIAttribs<t>` for `t: Typedef<word>`: one word, static. `typedef` is `t`'s
`Typedef<t, word>` evidence. -/
elab "solcore_abi_attribs_word " t:term " using " typedef:term " as " label:ident : command => do
  attribsNode label (mkIdent ``Sol.Std.std.«impl#ABIAttribs<$0>».signature)
    (mkIdent ``Sol.Std.std.«impl#ABIAttribs<$0>».headSize.definition)
    (mkIdent ``Sol.Std.std.«impl#ABIAttribs<$0>».isStatic.definition)
    t (← `([$t])) (← `([$typedef])) (← `(Word.ofNatModulo 32)) (← `(true))

/-- A pair: the heads side by side, static when both are. -/
elab "solcore_abi_attribs_pair " a:ident b:ident " as " label:ident : command => do
  attribsNode label (mkIdent ``Sol.Std.std.«impl#ABIAttribs<($0,$1)>».signature)
    (mkIdent ``Sol.Std.std.«impl#ABIAttribs<($0,$1)>».headSize.definition)
    (mkIdent ``Sol.Std.std.«impl#ABIAttribs<($0,$1)>».isStatic.definition)
    (← `(TypeSystem.Ty.product $(part a `type) $(part b `type)))
    (← `([$(part a `type), $(part b `type)])) (← `([$(part a `member), $(part b `member)]))
    (← `(($(part a `width)).add $(part b `width))) (← `($(part a `static) && $(part b `static)))

/-- `ABITuple<t>`: inline when `t` is static, else one offset word. -/
elab "solcore_abi_attribs_tuple " a:ident " as " label:ident : command => do
  attribsNode label (mkIdent ``Sol.Std.std.«impl#ABIAttribs<ABITuple($0)>».signature)
    (mkIdent ``Sol.Std.std.«impl#ABIAttribs<ABITuple($0)>».headSize.definition)
    (mkIdent ``Sol.Std.std.«impl#ABIAttribs<ABITuple($0)>».isStatic.definition)
    (← `(TypeSystem.Ty.nominal Sol.Std.std.ABITuple.id [$(part a `type)]))
    (← `([$(part a `type)])) (← `([$(part a `member)]))
    (← `(if $(part a `static) then $(part a `width) else Word.ofNatModulo 32)) (← `($(part a `static)))

/-- `memory<t>`: `t`'s attributes. -/
elab "solcore_abi_attribs_memory " a:ident " as " label:ident : command => do
  attribsNode label (mkIdent ``Sol.Std.std.«impl#ABIAttribs<memory($0)>».signature)
    (mkIdent ``Sol.Std.std.«impl#ABIAttribs<memory($0)>».headSize.definition)
    (mkIdent ``Sol.Std.std.«impl#ABIAttribs<memory($0)>».isStatic.definition)
    (← `(TypeSystem.Ty.nominal Sol.Std.std.memory.id [$(part a `type)]))
    (← `([$(part a `type)])) (← `([$(part a `member)])) (← `($(part a `width))) (← `($(part a `static)))

/-- `calldata<t>`: `t`'s attributes. -/
elab "solcore_abi_attribs_calldata " a:ident " as " label:ident : command => do
  attribsNode label (mkIdent ``Sol.Std.std.«impl#ABIAttribs<calldata($0)>».signature)
    (mkIdent ``Sol.Std.std.«impl#ABIAttribs<calldata($0)>».headSize.definition)
    (mkIdent ``Sol.Std.std.«impl#ABIAttribs<calldata($0)>».isStatic.definition)
    (← `(TypeSystem.Ty.nominal Sol.Std.std.calldata.id [$(part a `type)]))
    (← `([$(part a `type)])) (← `([$(part a `member)])) (← `($(part a `width))) (← `($(part a `static)))

/-- ABIGeneric's `sum<f, g>`: inline tag and wider branch when both are static, else one offset
word. -/
elab "solcore_abi_attribs_sum " f:ident g:ident " as " label:ident : command => do
  attribsNode label (mkIdent ``Sol.Std.ABIGeneric.«impl#ABIAttribs<sum($0,$1)>».signature)
    (mkIdent ``Sol.Std.ABIGeneric.«impl#ABIAttribs<sum($0,$1)>».headSize.definition)
    (mkIdent ``Sol.Std.ABIGeneric.«impl#ABIAttribs<sum($0,$1)>».isStatic.definition)
    (← `(sumType $(part f `type) $(part g `type)))
    (← `([$(part f `type), $(part g `type)])) (← `([$(part f `member), $(part g `member)]))
    (← `(if $(part f `static) && $(part g `static)
          then (Word.ofNatModulo 32).add (if $(part f `width) > $(part g `width) then $(part f `width) else $(part g `width)) else Word.ofNatModulo 32))
    (← `($(part f `static) && $(part g `static)))

/-- dispatch's `TupleValue<t>`: `ABITuple<t>`'s head width (from `t`'s tuple node `tuple`) and
`t`'s staticness. -/
elab "solcore_abi_attribs_tuple_value " a:ident " using " tuple:ident " as " label:ident : command => do
  attribsNode label (mkIdent ``Sol.Std.dispatch.«impl#ABIAttribs<TupleValue($0)>».signature)
    (mkIdent ``Sol.Std.dispatch.«impl#ABIAttribs<TupleValue($0)>».headSize.definition)
    (mkIdent ``Sol.Std.dispatch.«impl#ABIAttribs<TupleValue($0)>».isStatic.definition)
    (← `(TypeSystem.Ty.nominal Sol.Std.dispatch.TupleValue.id [$(part a `type)]))
    (← `([$(part a `type)])) (← `([$(part a `member)])) (← `($(part tuple `width))) (← `($(part a `static)))

/-- An `ABIElementAttribs` node: `L.type` is `ABIElement<t>`, `L.member` its evidence, `L.width` its
head width; `L.Head.law` gives `headSize`. -/
private def elementNode (label : Ident) (sig headDef : Ident) (type types children width : Term) :
    CommandElabM Unit := do
  elabCommand (← `(solcore_data $(part label `type) : TypeSystem.Ty := $type))
  elabCommand (← `(solcore_data $(part label `member) : TraitEvidence := discharge $sig $types $children))
  elabCommand (← `(abbrev $(part label `width) : Word := $width))
  elabCommand (← `(solcore_derive $headDef as $(part label `Head) at $types with evidenceDictionary $children
    | (proxy : Value) => [proxy] yields (.ok (.word $(part label `width))) leaving id))

/-- `ABIElement<t>`: an array element takes `t`'s head width. -/
elab "solcore_abi_element " a:ident " as " label:ident : command => do
  elementNode label (mkIdent ``Sol.Std.std.«impl#ABIElementAttribs<ABIElement($0)>».signature)
    (mkIdent ``Sol.Std.std.«impl#ABIElementAttribs<ABIElement($0)>».headSize.definition)
    (← `(TypeSystem.Ty.nominal Sol.Std.std.ABIElement.id [$(part a `type)]))
    (← `([$(part a `type)])) (← `([$(part a `member)])) (← `($(part a `width)))

/-- `ABIElement<(a, b)>`: a pair element is laid out as `ABITuple<(a, b)>` (its tuple node `tuple`). -/
elab "solcore_abi_element_pair " a:ident b:ident " using " tuple:ident " as " label:ident : command => do
  elementNode label (mkIdent ``Sol.Std.std.«impl#ABIElementAttribs<ABIElement(($0,$1))>».signature)
    (mkIdent ``Sol.Std.std.«impl#ABIElementAttribs<ABIElement(($0,$1))>».headSize.definition)
    (← `(TypeSystem.Ty.nominal Sol.Std.std.ABIElement.id [TypeSystem.Ty.product $(part a `type) $(part b `type)]))
    (← `([$(part a `type), $(part b `type)])) (← `([$(part a `member), $(part b `member)])) (← `($(part tuple `width)))

/-! The leaves. -/

solcore_derive Sol.Std.std.«impl#ABIAttribs<()>».isStatic.definition as UnitAttribs.Static
  | (proxy : Value) => [proxy] yields (.ok (.bool true)) leaving id
solcore_derive Sol.Std.std.«impl#ABIAttribs<uint256>».isStatic.definition as UintAttribs.Static
  | (proxy : Value) => [proxy] yields (.ok (.bool true)) leaving id
solcore_derive Sol.Std.std.«impl#ABIAttribs<address>».isStatic.definition as AddressAttribs.Static
  | (proxy : Value) => [proxy] yields (.ok (.bool true)) leaving id
solcore_derive Sol.Std.std.«impl#ABIAttribs<string>».headSize.definition as StringAttribs.Head
  | (proxy : Value) => [proxy] yields (.ok (.word (Word.ofNatModulo 32))) leaving id
solcore_derive Sol.Std.std.«impl#ABIAttribs<string>».isStatic.definition as StringAttribs.Static
  | (proxy : Value) => [proxy] yields (.ok (.bool false)) leaving id
solcore_derive Sol.Std.std.«impl#ABIAttribs<bytes>».headSize.definition as BytesAttribs.Head
  | (proxy : Value) => [proxy] yields (.ok (.word (Word.ofNatModulo 32))) leaving id
solcore_derive Sol.Std.std.«impl#ABIAttribs<bytes>».isStatic.definition as BytesAttribs.Static
  | (proxy : Value) => [proxy] yields (.ok (.bool false)) leaving id

run_cmd do
  attribsData (mkIdent `UnitAttribs) (mkIdent ``Sol.Std.std.«impl#ABIAttribs<()>».signature) (← `(TypeSystem.Ty.unit)) (← `(Word.zero)) (← `(true))
  attribsData (mkIdent `BoolAttribs) (mkIdent ``Sol.Std.std.«impl#ABIAttribs<bool>».signature) (← `(TypeSystem.Ty.bool)) (← `(Word.ofNatModulo 32)) (← `(true))
  attribsData (mkIdent `UintAttribs) (mkIdent ``Sol.Std.std.«impl#ABIAttribs<uint256>».signature) (← `(uintTy)) (← `(Word.ofNatModulo 32)) (← `(true))
  attribsData (mkIdent `AddressAttribs) (mkIdent ``Sol.Std.std.«impl#ABIAttribs<address>».signature) (← `(addressTy)) (← `(Word.ofNatModulo 32)) (← `(true))
  attribsData (mkIdent `StringAttribs) (mkIdent ``Sol.Std.std.«impl#ABIAttribs<string>».signature) (← `(TypeSystem.Ty.string)) (← `(Word.ofNatModulo 32)) (← `(false))
  attribsData (mkIdent `BytesAttribs) (mkIdent ``Sol.Std.std.«impl#ABIAttribs<bytes>».signature) (← `(abiBytesTy)) (← `(Word.ofNatModulo 32)) (← `(false))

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

solcore_abi_attribs_word .word using discharge Sol.Std.std.«impl#Typedef<$0,$0>».signature [.word] [] as WordAttribs
solcore_abi_attribs_word (.nominal Sol.Std.std.byte.id []) using discharge Sol.Std.std.«impl#Typedef<byte,word>».signature [] [] as ByteAttribs
solcore_abi_attribs_word (.nominal Sol.Std.std.bytes4.id []) using discharge Sol.Std.std.«impl#Typedef<bytes4,word>».signature [] [] as Bytes4Attribs
solcore_abi_attribs_word (.nominal Sol.Std.std.bytes32.id []) using discharge Sol.Std.std.«impl#Typedef<bytes32,word>».signature [] [] as Bytes32Attribs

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
solcore_abi_element UintAttribs as UintElement
solcore_abi_element AddressAttribs as AddressElement
solcore_abi_element BoolAttribs as BoolElement
solcore_abi_element StringAttribs as StringElement
solcore_abi_element_pair UintAttribs BoolAttribs using UintBoolTuple as UintBoolElement
solcore_abi_element_pair UintAttribs StringAttribs using UintStringTuple as UintStringElement

end Solcore.Prove.StdLaws
