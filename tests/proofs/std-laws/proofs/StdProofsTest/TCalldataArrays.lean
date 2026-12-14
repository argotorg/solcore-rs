import StdProofs

/-! Plan T, lane Q: calldata arrays at a project's element type, their decode from a head, and reads
by index inside and past the length. -/

namespace Solcore.Prove.StdProofsTest.TCalldataArrays
open StdLaws Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word wordModulus)
open Tactic (evidenceDictionary)

-- The commands run at another element type: `bool`, as an `array` and as a `DynArray`.
solcore_calldata_array boolTy => boolTy attribs BoolElement length BoolCalldataArray decoder BoolDecode.member as BoolCalldata
solcore_calldata_dynarray boolTy => boolTy attribs BoolAttribs decoder BoolDecode.member as BoolCalldataDyn

-- The commands at a type spelled `Ty.nominal id []`, as a body's own data writes it: they state their
-- laws at the body's spelling (`bodyTy`), so the laws' runs and a caller's run find them.
local notation "addressNominal" => TypeSystem.Ty.nominal Sol.Std.std.address.id []
solcore_abi_calldata_array addressNominal as AddressNominalCalldataArray
solcore_calldata_array addressNominal => addressNominal attribs AddressElement
  length AddressNominalCalldataArray decoder AddressDecode.member as AddressNominalCalldata
solcore_calldata_dynarray addressNominal => addressNominal attribs AddressAttribs decoder AddressDecode.member
  as AddressNominalCalldataDyn

-- A calldata array's length at `(uint256, ())` spelled with `Ty.unit`, and the element decode at
-- that type by the pair decode of `UintDecode` and `UnitDecode`: both state `()` as a body spells it.
local notation "uintUnit" => TypeSystem.Ty.product uintTy TypeSystem.Ty.unit
solcore_abi_calldata_array uintUnit as UintUnitCalldataArray
solcore_abi_decode_pair UintDecode UnitDecode using UintAttribs as UintUnitDecode
solcore_prepare Sol.Std.std.«impl#ABIDecode<ABIDecoder(ABIElement($0),$1),$2>».decode.definition
  as UintUnitElem at [uintUnit, calldataReaderTy, uintUnit] with evidenceDictionary [UintUnitDecode.member]
solcore_abi_get_reader ((TypeSystem.Ty.constructor (.declaration Sol.Std.std.ABIElement.id)).application
  (.product uintTy (.constructor (.builtin .unit)))) as UintUnitElemReader

variable {p : Program} (ext : Sol.Std.program.Extends p)
include ext

-- A `uint256[]` whose head at offset 0 points at word 32, holding two elements, decodes to the handle at 32.
example (h : Heap) (cds : (Evm.calldatasize h.evm).val = 128)
    (head : Evm.calldataload (Word.ofNatModulo 0) h.evm = Word.ofNatModulo 32)
    (two : Evm.calldataload (Word.ofNatModulo 32) h.evm = Word.ofNatModulo 2) :
    CallOutcome (invokeBody p (UintCalldata.Decode.body p) UintCalldata.Decode.evidence
      [decoderValue UintCalldata.decoderType (Word.ofNatModulo 0), .word (Word.ofNatModulo 0)]) h
      (.ok (calldataArray uintTy (Word.ofNatModulo 32))) h.evm := by
  have law := UintCalldata.Decode.law ext (Word.ofNatModulo 0) (Word.ofNatModulo 0) h
  have zero : (Word.ofNatModulo 0).add (Word.ofNatModulo 0) = Word.ofNatModulo 0 := by decide
  have at32 : (Word.ofNatModulo 0).add (Word.ofNatModulo 32) = Word.ofNatModulo 32 := by decide
  simp only [zero, head, at32, two] at law
  exact law (by rw [cds]; decide) (by rw [cds]; decide) (Or.inr (by decide)) (by rw [cds]; decide)

-- A `DynArray` of `bool` decodes as its handle, whatever the elements hold.
example (p0 head : Word) (h : Heap) (headIn : p0.val + head.val + 32 ≤ (Evm.calldatasize h.evm).val)
    (dataIn : p0.val + (Evm.calldataload (p0.add head) h.evm).val + 32 ≤ (Evm.calldatasize h.evm).val)
    (fits : HeadFits (Evm.calldataload (p0.add (Evm.calldataload (p0.add head) h.evm)) h.evm) (Word.ofNatModulo 32))
    (elems : ((p0.add (Evm.calldataload (p0.add head) h.evm)).add (Word.ofNatModulo 32)).val
      + ((Evm.calldataload (p0.add (Evm.calldataload (p0.add head) h.evm)) h.evm).mul (Word.ofNatModulo 32)).val
      ≤ (Evm.calldatasize h.evm).val) :
    CallOutcome (invokeBody p (BoolCalldataDyn.Decode.body p) BoolCalldataDyn.Decode.evidence
      [decoderValue BoolCalldataDyn.decoderType p0, .word head]) h
      (.ok (calldataDynArray boolTy (p0.add (Evm.calldataload (p0.add head) h.evm)))) h.evm :=
  BoolCalldataDyn.Decode.law ext p0 head h headIn dataIn fits elems

-- `a[i]` returns what the element decoder returns for element `i`.
example (ptr i : Word) (h : Heap) (v : Value) (s : Evm.State)
    (lenIn : ptr.val + 32 ≤ (Evm.calldatasize h.evm).val) (inside : i < Evm.calldataload ptr h.evm)
    (fits : HeadFits (Evm.calldataload ptr h.evm) (Word.ofNatModulo 32))
    (elems : (ptr.add (Word.ofNatModulo 32)).val + ((Evm.calldataload ptr h.evm).mul (Word.ofNatModulo 32)).val
      ≤ (Evm.calldatasize h.evm).val)
    (elem : ∀ cells : List Cell, CallOutcome (invokeBody p (AddressCalldata.Elem.body p) AddressCalldata.Elem.evidence
      [decoderValue AddressCalldata.elemType (ptr.add (Word.ofNatModulo 32)), .word (i.mul (Word.ofNatModulo 32))])
      ⟨cells, h.evm⟩ (.ok v) s) :
    CallOutcome (invokeBody p (AddressCalldata.Lookup.body p) AddressCalldata.Lookup.evidence
      [.product (calldataArray addressTy ptr) (uintValue i)]) h (.ok v) s :=
  AddressCalldata.Lookup.law ext ptr i h v s lenIn inside fits elems elem

-- `a[a.length]` panics with `0x32`.
example (ptr : Word) (h : Heap) (lenIn : ptr.val + 32 ≤ (Evm.calldatasize h.evm).val) :
    CallOutcome (invokeBody p (BoolCalldata.Lookup.body p) BoolCalldata.Lookup.evidence
      [.product (calldataArray boolTy ptr) (uintValue (Evm.calldataload ptr h.evm))]) h
      (.error (.fault (.halted (.revert (panicBytes boundsCode))))) (panicState boundsCode h.evm) :=
  BoolCalldata.Lookup.outside ext ptr _ h lenIn (Fin.le_refl _)

-- The length at the `Ty.nominal` spelling: its law states the body's spelling.
example (ptr : Word) (h : Heap) (lenIn : ptr.val + 32 ≤ (Evm.calldatasize h.evm).val) :
    CallOutcome (invokeBody p (AddressNominalCalldataArray.Length.body p) []
      [calldataArray addressTy ptr]) h (.ok (uintValue (Evm.calldataload ptr h.evm))) h.evm :=
  AddressNominalCalldataArray.Length.law ext ptr h lenIn

-- An element at `(uint256, ())` decodes by the pair's law: its word, and `()`.
example (ptr off : Word) (h : Heap) (bound : ptr.val + off.val + 32 ≤ (Evm.calldatasize h.evm).val) :
    CallOutcome (invokeBody p (UintUnitElem.body p) UintUnitElem.evidence
      [decoderValue ((TypeSystem.Ty.constructor (.declaration Sol.Std.std.ABIElement.id)).application uintUnit) ptr,
        .word off]) h
      (.ok (.product (uintValue (wordAt h.evm (ptr.val + off.val))) .unit)) h.evm := by
  have pair (cells : List Cell) : CallOutcome (invokeBody p (UintUnitDecode.body p) UintUnitDecode.evidence
      [decoderValue UintUnitDecode.type ptr, .word off]) ⟨cells, h.evm⟩
      (.ok (.product (uintValue (wordAt h.evm (ptr.val + off.val))) .unit)) h.evm :=
    UintUnitDecode.model ext ptr off ⟨cells, h.evm⟩ bound
  solcore_run UintUnitElem [decoder_constructed]

-- The length at the `Ty.unit` spelling.
example (ptr : Word) (h : Heap) (lenIn : ptr.val + 32 ≤ (Evm.calldatasize h.evm).val) :
    CallOutcome (invokeBody p (UintUnitCalldataArray.Length.body p) []
      [calldataArray uintUnit ptr]) h (.ok (uintValue (Evm.calldataload ptr h.evm))) h.evm :=
  UintUnitCalldataArray.Length.law ext ptr h lenIn

end Solcore.Prove.StdProofsTest.TCalldataArrays
