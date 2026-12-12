import StdProofs

/-! Plan T, lane P: ABIGeneric's bodies and dispatch's `TupleValue` ABI impls, their laws'
premises discharged by the leaf laws: `Generic`'s `from` and `to`, and `uint256`'s, `bool`'s and
`address`'s encoders and decoders. The commands also run at `TupleValue<address>`. -/

namespace Solcore.Prove.StdProofsTest.TABIGeneric
open StdLaws Frontend SourceInference SourceSemantics Dynamic Eval UnitABI
open Core (Word wordModulus)
open Tactic (implEvidence evidenceDictionary)

local notation "w32" => Word.ofNatModulo 32

-- `TupleValue<address>` through `Generic`, and its `TupleValue` impls.
solcore_generic Sol.Std.dispatch.TupleValue at [addressTy] as AddressTupleValue
solcore_data AddressTupleValue.type : TypeSystem.Ty := .nominal Sol.Std.dispatch.TupleValue.id [addressTy]
solcore_data AddressTupleValue.member : TraitEvidence :=
  implEvidence Sol.Std.dispatch.TupleValue.«impl#Generic».signature [addressTy] []
solcore_abi_attribs_generic AddressTupleValue AddressAttribs as AddressRepAttribs
solcore_abi_encode_generic AddressTupleValue AddressAttribs AddressInto as AddressRepInto
solcore_abi_decode_generic AddressTupleValue AddressDecode as AddressRepDecode
solcore_abi_tuple_value_encode AddressAttribs AddressInto as TupleValueAddressInto
solcore_abi_tuple_value_decode AddressAttribs AddressDecode as TupleValueAddressDecode

-- A dynamic `sum<uint256, memory<string>>`, its `memory<string>` codec bodies named for the premises.
solcore_prepare Sol.Std.std.«impl#ABIEncode<memory(string)>».encodeInto.definition as SumMemoryStringInto
solcore_data SumMemoryStringInto.member : TraitEvidence :=
  implEvidence Sol.Std.std.«impl#ABIEncode<memory(string)>».signature [] []
solcore_prepare Sol.Std.std.«impl#ABIDecode<ABIDecoder(memory(string),$0),memory(string)>».decode.definition
  as SumMemoryStringDecode at [calldataReaderTy] with evidenceDictionary [readerMember]
solcore_data SumMemoryStringDecode.member : TraitEvidence :=
  implEvidence Sol.Std.std.«impl#ABIDecode<ABIDecoder(memory(string),$0),memory(string)>».signature [calldataReaderTy] [readerMember]

solcore_abi_attribs_sum UintAttribs MemoryStringAttribs as UintMemoryStringSum
solcore_abi_encode_sum_dynamic UintAttribs UintInto MemoryStringAttribs SumMemoryStringInto as UintMemoryStringSumInto
solcore_abi_decode_sum_dynamic UintAttribs UintDecode MemoryStringAttribs SumMemoryStringDecode as UintMemoryStringSumDecode

variable {p : Program} (ext : Sol.Std.program.Extends p)
include ext

-- The default attributes through `Generic` are the representation's: one static word.
example (proxy : Value) (h : Heap) :
    CallOutcome (invokeBody p (AddressRepAttribs.Head.body p) AddressRepAttribs.Head.evidence [proxy]) h
      (.ok (.word w32)) h.evm ∧
    CallOutcome (invokeBody p (TupleValueRepAttribs.Static.body p) TupleValueRepAttribs.Static.evidence [proxy]) h
      (.ok (.bool true)) h.evm :=
  ⟨AddressRepAttribs.Head.law ext proxy h, TupleValueRepAttribs.Static.law ext proxy h⟩

-- `encode` and the default `encodeInto` through `Generic` write the representation's word.
example (w base off : Word) (tail : Value) (h : Heap) (fits : (base.add off).val + 32 ≤ wordModulus) :
    CallOutcome (invokeBody p (TupleValueRepInto.Encode.body p) TupleValueRepInto.Encode.evidence
        [GenericTupleValue.C (uintValue w), .word base, .word off, tail]) h
      (.ok tail) (storeAt h.evm (base.add off).val w) :=
  TupleValueRepInto.Encode.law ext _ _ _ _ base off h (storeAt h.evm (base.add off).val w)
    (fun cells => GenericTupleValue.From.law ext _ ⟨cells, h.evm⟩)
    (fun cells => uintEncodeInto_law ext w base off tail ⟨cells, h.evm⟩ fits)

example (w base off : Word) (tail : Value) (h : Heap) (fits : (base.add off).val + 32 ≤ wordModulus) :
    CallOutcome (invokeBody p (AddressRepInto.body p) AddressRepInto.evidence
        [AddressTupleValue.C (addressValue w), .word base, .word off, tail]) h
      (.ok tail) (storeAt h.evm (base.add off).val w) :=
  AddressRepInto.law ext _ _ _ _ base off h (storeAt h.evm (base.add off).val w)
    (fun cells => AddressTupleValue.From.law ext _ ⟨cells, h.evm⟩)
    (fun cells => addressEncodeInto_law ext w base off tail ⟨cells, h.evm⟩ fits)

-- `decode` through `Generic` reads the representation's word and wraps it.
example (ptr off : Word) (h : Heap) (bound : ptr.val + off.val + 32 ≤ (Evm.calldatasize h.evm).val) :
    CallOutcome (invokeBody p (TupleValueRepDecode.body p) TupleValueRepDecode.evidence
        [decoderValue GenericTupleValue.type ptr, .word off]) h
      (.ok (GenericTupleValue.C (uintValue (wordAt h.evm (ptr.val + off.val))))) h.evm :=
  TupleValueRepDecode.law ext ptr off _ _ h h.evm
    (fun cells => UintDecode.law ext ptr off ⟨cells, h.evm⟩ bound)
    (fun cells => GenericTupleValue.To.law ext _ ⟨cells, h.evm⟩)

-- A static `sum<uint256, bool>`: the tag, the zeroed rest of the head, then the branch's word.
example (w base off : Word) (tail : Value) (h : Heap)
    (short : h.evm.call.calldata.length < wordModulus)
    (fits : (base.add off).val + 32 ≤ wordModulus)
    (clear : ((base.add off).add (usedHead UintAttribs.width)).val +
      (UintBoolSum.width.sub (usedHead UintAttribs.width)).val ≤ wordModulus)
    (field : (base.add (off.add w32)).val + 32 ≤ wordModulus) :
    CallOutcome (invokeBody p (UintBoolSumInto.body p) UintBoolSumInto.evidence
        [inlValue uintTy .bool (uintValue w), .word base, .word off, tail]) h
      (.ok tail) (storeAt (staticSumState h.evm base off Word.zero UintAttribs.width UintBoolSum.width)
        (base.add (off.add w32)).val w) :=
  UintBoolSumInto.inl ext _ _ _ base off h _ short fits clear
    (fun cells => uintEncodeInto_law ext w base (off.add w32) tail ⟨cells, _⟩ field)

example (b : Bool) (base off : Word) (tail : Value) (h : Heap)
    (short : h.evm.call.calldata.length < wordModulus)
    (fits : (base.add off).val + 32 ≤ wordModulus)
    (clear : ((base.add off).add (usedHead BoolAttribs.width)).val +
      (UintBoolSum.width.sub (usedHead BoolAttribs.width)).val ≤ wordModulus)
    (field : (base.add (off.add w32)).val + 32 ≤ wordModulus) :
    CallOutcome (invokeBody p (UintBoolSumInto.body p) UintBoolSumInto.evidence
        [inrValue uintTy .bool (.bool b), .word base, .word off, tail]) h
      (.ok tail) (storeAt (staticSumState h.evm base off (Word.ofNatModulo 1) BoolAttribs.width UintBoolSum.width)
        (base.add (off.add w32)).val (flagWord b)) :=
  UintBoolSumInto.inr ext _ _ _ base off h _ short fits clear
    (fun cells => boolEncodeInto_law ext b base (off.add w32) tail ⟨cells, _⟩ field)

-- A dynamic `sum<uint256, memory<string>>`: the offset at the head, then `[tag][word]` at `tail`.
example (w base off tail : Word) (h : Heap)
    (short : h.evm.call.calldata.length < wordModulus)
    (fits : (base.add off).val + 32 ≤ wordModulus)
    (tagFits : tail.val + 32 ≤ wordModulus)
    (clear : (tail.add (usedHead UintAttribs.width)).val +
      ((innerHead UintAttribs.width MemoryStringAttribs.width).sub (usedHead UintAttribs.width)).val ≤ wordModulus)
    (field : (tail.add w32).val + 32 ≤ wordModulus) :
    let inner := innerHead UintAttribs.width MemoryStringAttribs.width
    CallOutcome (invokeBody p (UintMemoryStringSumInto.body p) UintMemoryStringSumInto.evidence
        [inlValue uintTy MemoryStringAttribs.type (uintValue w), .word base, .word off, .word tail]) h
      (.ok (.word (tail.add inner)))
      (storeAt (dynamicSumState h.evm base off tail Word.zero UintAttribs.width inner) (tail.add w32).val w) :=
  UintMemoryStringSumInto.inl ext _ _ base off tail h _ short fits tagFits clear
    (fun cells => uintEncodeInto_law ext w tail w32 _ ⟨cells, _⟩ field)

-- `encodeVariant<uint256>` with a keccak tag, in a dynamic sum.
example (tag inner w base off tail : Word) (h : Heap)
    (short : h.evm.call.calldata.length < wordModulus)
    (fits : (base.add off).val + 32 ≤ wordModulus)
    (tagFits : tail.val + 32 ≤ wordModulus)
    (clear : (tail.add (usedHead UintAttribs.width)).val + (inner.sub (usedHead UintAttribs.width)).val ≤ wordModulus)
    (field : (tail.add w32).val + 32 ≤ wordModulus) :
    CallOutcome (invokeBody p (UintVariant.body p) UintVariant.evidence
        [.word tag, uintValue w, .bool false, .word inner, .word base, .word off, .word tail]) h
      (.ok (.word (tail.add inner)))
      (storeAt (dynamicSumState h.evm base off tail tag UintAttribs.width inner) (tail.add w32).val w) :=
  UintVariant.dynamic ext tag inner _ _ base off tail h _ short fits tagFits clear
    (fun cells => uintEncodeInto_law ext w tail w32 _ ⟨cells, _⟩ field)

-- A static `sum<uint256, address>` decoded: a nonzero tag and a clean address give `inr`.
example (ptr off : Word) (h : Heap)
    (adv : ptr.val + off.val ≤ (Evm.calldatasize h.evm).val)
    (tagHead : (ptr.add off).val + 32 ≤ (Evm.calldatasize h.evm).val)
    (tag : Evm.calldataload (ptr.add off) h.evm ≠ Word.zero)
    (bound : (ptr.add off).val + (Word.ofNatModulo 32).val + 32 ≤ (Evm.calldatasize h.evm).val)
    (clean : cleanAddress (wordAt h.evm ((ptr.add off).val + (Word.ofNatModulo 32).val))) :
    CallOutcome (invokeBody p (UintAddressSumDecode.body p) UintAddressSumDecode.evidence
        [decoderValue (sumType uintTy addressTy) ptr, .word off]) h
      (.ok (inrValue uintTy addressTy (addressValue (wordAt h.evm ((ptr.add off).val + (Word.ofNatModulo 32).val))))) h.evm :=
  UintAddressSumDecode.inr ext ptr off _ h h.evm adv tagHead tag
    (fun cells => AddressDecode.clean ext (ptr.add off) w32 ⟨cells, h.evm⟩ bound clean)

-- A dynamic `sum<uint256, memory<string>>` decoded: a zero tag where the head word points gives `inl`.
example (ptr off : Word) (h : Heap)
    (adv : ptr.val + off.val ≤ (Evm.calldatasize h.evm).val)
    (head : (ptr.add off).val + 32 ≤ (Evm.calldatasize h.evm).val)
    (body : ptr.val + (Evm.calldataload (ptr.add off) h.evm).val ≤ (Evm.calldatasize h.evm).val)
    (tagHead : (ptr.add (Evm.calldataload (ptr.add off) h.evm)).val + 32 ≤ (Evm.calldatasize h.evm).val)
    (tag : Evm.calldataload (ptr.add (Evm.calldataload (ptr.add off) h.evm)) h.evm = Word.zero)
    (bound : (ptr.add (Evm.calldataload (ptr.add off) h.evm)).val + (Word.ofNatModulo 32).val + 32 ≤ (Evm.calldatasize h.evm).val) :
    let start := ptr.add (Evm.calldataload (ptr.add off) h.evm)
    CallOutcome (invokeBody p (UintMemoryStringSumDecode.body p) UintMemoryStringSumDecode.evidence
        [decoderValue (sumType uintTy MemoryStringAttribs.type) ptr, .word off]) h
      (.ok (inlValue uintTy MemoryStringAttribs.type (uintValue (wordAt h.evm (start.val + (Word.ofNatModulo 32).val))))) h.evm :=
  UintMemoryStringSumDecode.inl ext ptr off _ h h.evm adv head body tagHead tag
    (fun cells => UintDecode.law ext _ w32 ⟨cells, h.evm⟩ bound)

-- `abiSumReader` follows a dynamic sum's head word.
example (ptr off : Word) (h : Heap)
    (bound : ptr.val + off.val ≤ (Evm.calldatasize h.evm).val)
    (head : (ptr.add off).val + 32 ≤ (Evm.calldatasize h.evm).val)
    (body : ptr.val + (Evm.calldataload (ptr.add off) h.evm).val ≤ (Evm.calldatasize h.evm).val) :
    CallOutcome (invokeBody p (SumReader.body p) SumReader.evidence [calldataReader ptr, .word off, .bool false]) h
      (.ok (calldataReader (ptr.add (Evm.calldataload (ptr.add off) h.evm)))) h.evm :=
  SumReader.dynamic ext ptr off h bound head body

#print axioms TupleValueAddressInto.law
#print axioms TupleValueAddressDecode.law
#print axioms AddressRepDecode.law
#print axioms UintMemoryStringSumInto.inr
#print axioms UintMemoryStringSumDecode.inr
#print axioms UintVariant.static

end Solcore.Prove.StdProofsTest.TABIGeneric
