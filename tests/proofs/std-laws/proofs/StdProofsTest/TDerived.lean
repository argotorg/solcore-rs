import StdProofs
import Sol.Main

/-! A one-constructor type's derived codecs, `Pt(uint256, uint256)` of `src/derived.sol`: an ABI
tuple of its fields. Its `ABIAttribs`, `ABIEncode` and `ABIDecode` are `ABITuple<(uint256,
uint256)>`'s, through ABIGeneric's `solcore_abi_attribs_derived`, `solcore_abi_encode_derived` and
`solcore_abi_decode_derived`; their premises are discharged by `Generic`'s laws (`solcore_generic`)
and the tuple's nodes. A static tuple is inline: two head words. -/

namespace Solcore.Prove.StdProofsTest.TDerived
open StdLaws SourceSemantics Dynamic Eval UnitABI
open Core (Word)

local notation "ptTy" => TypeSystem.Ty.constructor
  (TypeSystem.TypeConstructorId.declaration Sol.Main.derived.Pt.id)

solcore_abi_attribs_pair UintAttribs UintAttribs as UintUintAttribs
solcore_abi_attribs_tuple UintUintAttribs as UintUintTuple
solcore_abi_encode_pair UintEnc UintEnc from UintUintAttribs as UintUintEnc
solcore_abi_encode_tuple UintUintEnc from UintUintTuple as UintUintTupleEnc
solcore_abi_decode_pair UintDecode UintDecode using UintAttribs as UintUintDecode
solcore_abi_decode_tuple UintUintDecode from UintUintAttribs as UintUintTupleDecode

solcore_generic Sol.Main.derived.Pt at [] as PtGeneric in Sol.Main.program
solcore_abi_attribs_derived Sol.Main.derived.Pt using UintUintTuple as PtAttribs in Sol.Main.program
solcore_abi_encode_derived Sol.Main.derived.Pt from PtGeneric using UintUintEnc UintUintTupleEnc as PtEncode
  in Sol.Main.program
solcore_abi_decode_derived Sol.Main.derived.Pt from PtGeneric using UintUintTupleDecode as PtDecode
  in Sol.Main.program

/-- Two head words, static: Solidity's struct of two `uint256`. -/
example : PtAttribs.width = Word.ofNatModulo 64 ∧ PtAttribs.static = true := by decide

variable {p : Program} (ext : Sol.Main.program.Extends p)
include ext

/-- `Pt(a, b)` encodes as its tuple `(a, b)` does. -/
example (a b : Word) (base off tail : Word) (h : Heap)
    (fits : UintUintTupleEnc.fits (a, b) base off tail h.evm) :
    CallOutcome (invokeBody p (PtEncode.body p) PtEncode.evidence
      [PtGeneric.C (uintValue a) (uintValue b), .word base, .word off, .word tail]) h
      (.ok (.word (UintUintTupleEnc.run (a, b) base off tail h.evm).1))
      (UintUintTupleEnc.run (a, b) base off tail h.evm).2 :=
  PtEncode.law ext _ (a, b) base off tail h fits fun cells =>
    PtGeneric.From.law ext (uintValue a) (uintValue b) ⟨cells, h.evm⟩

/-- `Pt` decodes from its two head words. -/
example (ptr off : Word) (h : Heap) (bound : ptr.val + off.val + 64 ≤ (Evm.calldatasize h.evm).val) :
    CallOutcome (invokeBody p (PtDecode.body p) PtDecode.evidence [decoderValue ptTy ptr, .word off]) h
      (.ok (PtGeneric.C (uintValue (wordAt h.evm (ptr.val + off.val)))
        (uintValue (wordAt h.evm (ptr.val + off.val + 32))))) h.evm := by
  have tuple (cells : List Cell) : CallOutcome (invokeBody p (UintUintTupleDecode.body p)
      UintUintTupleDecode.evidence [decoderValue UintUintTupleDecode.type ptr, .word off]) ⟨cells, h.evm⟩
      (.ok (.product (uintValue (wordAt h.evm (ptr.val + off.val)))
        (uintValue (wordAt h.evm (ptr.val + off.val + 32))))) h.evm :=
    UintUintTupleDecode.model (by solcore_extension) ptr off ⟨cells, h.evm⟩ bound
  exact PtDecode.law ext ptr off _ _ h h.evm tuple fun cells =>
    PtGeneric.To.law ext _ _ ⟨cells, h.evm⟩

end Solcore.Prove.StdProofsTest.TDerived
