import StdProofs
import Sol.Main

/-! `tests/e2e/abi-dyn-sum`, the module `abi_dyn_sum` of `Sol.Main`: the enum `DynSum`, whose
`Blob(memory<bytes>)` makes it dynamic. `solcore_abi_decode_variant` gives the SAIL writer's
generated decode one law per variant; `decode_small` and `decode_blob` apply them with the
payloads' decoders. `DynSumArr`'s `smallOf` and `blobOf` read element `i` of a calldata
`array<DynSum>` through the array laws of `solcore_calldata_array … in Sol.Main.program`, each
from its element's decode. -/
namespace Solcore.Prove.E2ETest.AbiDynSum
open StdLaws SourceSemantics Dynamic Eval
open Core (Word wordModulus)
open Tactic (implEvidence storageRef)

local notation "dynTy" => TypeSystem.Ty.nominal Sol.Main.abi_dyn_sum.DynSum.id []
local notation "dynCon" => TypeSystem.Ty.constructor
  (TypeSystem.TypeConstructorId.declaration Sol.Main.abi_dyn_sum.DynSum.id)
local notation "memBytesTy" =>
  TypeSystem.Ty.application (TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Std.std.memory.id))
    (TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Std.std.bytes.id))

solcore_abi_decode_variant Sol.Main.abi_dyn_sum.DynSum as DynDecode in Sol.Main.program
  | Small "Small(uint256)" : uintTy by UintDecode
  | Blob "Blob(bytes)" : memBytesTy by MemoryBytesDecode
  using [UintAttribs.static, MemoryBytesAttribs.static, BytesAttribs.static, SigUint.bytes, SigMemBytes.bytes]

/-- Where a `DynSum` value's tag word is: its head word's offset from `ptr`. -/
abbrev tagAt (ptr off : Word) (s : Evm.State) : Word := ptr.add (Evm.calldataload (ptr.add off) s)

section
variable {p : Program} (ext : Sol.Main.program.Extends p)
include ext

theorem decode_small (ptr off : Word) (h : Heap)
    (bound : ptr.val + off.val ≤ (Evm.calldatasize h.evm).val)
    (head : (ptr.add off).val + 32 ≤ (Evm.calldatasize h.evm).val)
    (body : ptr.val + (Evm.calldataload (ptr.add off) h.evm).val ≤ (Evm.calldatasize h.evm).val)
    (inner : (tagAt ptr off h.evm).val + 64 ≤ (Evm.calldatasize h.evm).val)
    (tag : Evm.calldataload (tagAt ptr off h.evm) h.evm = DynDecode.Small.tag) :
    CallOutcome (invokeBody p (DynDecode.body p) DynDecode.evidence [decoderValue dynTy ptr, .word off]) h
      (.ok (.constructed ⟨⟨Sol.Main.abi_dyn_sum.DynSum.id, 0⟩, [], [uintTy], dynTy⟩
        [uintValue (wordAt h.evm ((tagAt ptr off h.evm).val + 32))])) h.evm := by
  have v32 : (Word.ofNatModulo 32 : Word).val = 32 := rfl
  refine DynDecode.Small.law ext ptr off _ h _ bound head body (by unfold tagAt at inner; omega) tag fun cells => ?_
  have law := UintDecode.law (Sol.Main.extends.trans ext) (tagAt ptr off h.evm) (Word.ofNatModulo 32)
    ⟨cells, h.evm⟩ (by rw [v32]; omega)
  rw [v32] at law
  exact law

theorem decode_blob (ptr off : Word) (h : Heap)
    (bound : ptr.val + off.val ≤ (Evm.calldatasize h.evm).val)
    (head : (ptr.add off).val + 32 ≤ (Evm.calldatasize h.evm).val)
    (body : ptr.val + (Evm.calldataload (ptr.add off) h.evm).val ≤ (Evm.calldatasize h.evm).val)
    (inner : (tagAt ptr off h.evm).val + 32 ≤ (Evm.calldatasize h.evm).val)
    (tag : Evm.calldataload (tagAt ptr off h.evm) h.evm = DynDecode.Blob.tag)
    (ok : BytesLikeDecodes (tagAt ptr off h.evm) (Word.ofNatModulo 32) h.evm) :
    CallOutcome (invokeBody p (DynDecode.body p) DynDecode.evidence [decoderValue dynTy ptr, .word off]) h
      (.ok (.constructed ⟨⟨Sol.Main.abi_dyn_sum.DynSum.id, 1⟩, [], [memBytesTy], dynTy⟩
        [storageRef Sol.Std.std.memory.id
          (TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Std.std.bytes.id))
          (freePtr h.evm)]))
      (bytesLikeDecodeState (tagAt ptr off h.evm) (Word.ofNatModulo 32) h.evm) :=
  DynDecode.Blob.law ext ptr off _ h _ bound head body inner tag fun cells =>
    MemoryBytesDecode.law (Sol.Main.extends.trans ext) (tagAt ptr off h.evm) (Word.ofNatModulo 32) ⟨cells, h.evm⟩ ok

end

/-! `smallOf` and `blobOf`: a calldata `array<DynSum>` read by index. `DynAttribs` is `DynSum`'s
generated `ABIAttribs` as a node (one offset word, its `headSize` law `DynDecode.Head.law`) and
`DynDecoder` its generated decoder's evidence; the array's laws come from `solcore_calldata_array`
in `Sol.Main.program`, and an element's decode from `decode_small` and `decode_blob`. -/

attribute [solcore_law] DynDecode.Head.law

solcore_data DynAttribs.type : TypeSystem.Ty := dynCon
solcore_data DynAttribs.member : TraitEvidence :=
  implEvidence Sol.Main.abi_dyn_sum.DynSum.«impl#AbiAttribs».signature [] []
abbrev DynAttribs.width : Word := Word.ofNatModulo 32
solcore_data DynDecoder.member : TraitEvidence :=
  implEvidence Sol.Main.abi_dyn_sum.DynSum.«impl#AbiDecode».signature [calldataReaderTy] [readerMember]

solcore_abi_element DynAttribs as DynElement in Sol.Main.program
solcore_abi_calldata_array dynCon as DynCalldataArray in Sol.Main.program
solcore_calldata_array dynCon => dynCon attribs DynElement length DynCalldataArray decoder DynDecoder.member
  as DynCalldata in Sol.Main.program
solcore_abi_get_reader DynCalldata.elemType as DynElemReader in Sol.Main.program

solcore_prepare Sol.Main.abi_dyn_sum.DynSumArr.contract["smallOf"] as SmallOf
solcore_prepare Sol.Main.abi_dyn_sum.DynSumArr.contract["blobOf"] as BlobOf

/-- Element `i`'s place: the elements start one word past the length word at `ptr`. -/
abbrev elems (ptr : Word) : Word := ptr.add (Word.ofNatModulo 32)
abbrev slot (i : Word) : Word := i.mul (Word.ofNatModulo 32)

/-- `Blob(b)` of the bytes the decode copies to the free pointer of `s`. -/
noncomputable abbrev blobValue (s : Evm.State) : Value :=
  .constructed ⟨⟨Sol.Main.abi_dyn_sum.DynSum.id, 1⟩, [], [memBytesTy], dynTy⟩
    [storageRef Sol.Std.std.memory.id
      (TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Std.std.bytes.id)) (freePtr s)]

/-- `Small(x)`. -/
noncomputable abbrev smallValue (x : Word) : Value :=
  .constructed ⟨⟨Sol.Main.abi_dyn_sum.DynSum.id, 0⟩, [], [uintTy], dynTy⟩ [uintValue x]

section
variable {p : Program} (ext : Sol.Main.program.Extends p)
include ext

/-- An element's decode is `DynSum`'s decode at the element's reader. -/
theorem elem_decode (ptr off : Word) (v : Value) (h : Heap) (σ : Evm.State)
    (decode : ∀ cells : List Cell, CallOutcome (invokeBody p (DynDecode.body p) DynDecode.evidence
      [decoderValue dynCon ptr, .word off]) ⟨cells, h.evm⟩ (.ok v) σ) :
    CallOutcome (invokeBody p (DynCalldata.Elem.body p) DynCalldata.Elem.evidence
      [decoderValue DynCalldata.elemType ptr, .word off]) h (.ok v) σ := by
  solcore_run DynCalldata.Elem [decoder_constructed]

/-- `items[i]` of a `Small(x)` element is `x`. -/
theorem smallOf_small (ptr i : Word) (s : Evm.State)
    (lenIn : ptr.val + 32 ≤ (Evm.calldatasize s).val) (inside : i < Evm.calldataload ptr s)
    (fits : HeadFits (Evm.calldataload ptr s) DynElement.width)
    (elemsIn : (elems ptr).val + ((Evm.calldataload ptr s).mul DynElement.width).val ≤ (Evm.calldatasize s).val)
    (bound : (elems ptr).val + (slot i).val ≤ (Evm.calldatasize s).val)
    (head : ((elems ptr).add (slot i)).val + 32 ≤ (Evm.calldatasize s).val)
    (body : (elems ptr).val + (Evm.calldataload ((elems ptr).add (slot i)) s).val ≤ (Evm.calldatasize s).val)
    (inner : (tagAt (elems ptr) (slot i) s).val + 64 ≤ (Evm.calldatasize s).val)
    (tag : Evm.calldataload (tagAt (elems ptr) (slot i) s) s = DynDecode.Small.tag) :
    Returns p (SmallOf.body p) [] [calldataArray dynCon ptr, uintValue i] s
      (uintValue (wordAt s ((tagAt (elems ptr) (slot i) s).val + 32))) s := by
  apply returns_of_outcome
  intro h start
  subst s
  have look (cells : List Cell) := DynCalldata.Lookup.law ext ptr i ⟨cells, h.evm⟩
    (smallValue (wordAt h.evm ((tagAt (elems ptr) (slot i) h.evm).val + 32))) h.evm lenIn inside fits elemsIn
    fun cells => elem_decode ext _ _ _ ⟨cells, h.evm⟩ _ fun cells =>
      decode_small ext (elems ptr) (slot i) ⟨cells, h.evm⟩ bound head body inner tag
  solcore_run SmallOf [uint_constructed]

/-- `items[i]` of a `Blob` element is `0`, after the decode's copy of its bytes. -/
theorem smallOf_blob (ptr i : Word) (s : Evm.State)
    (lenIn : ptr.val + 32 ≤ (Evm.calldatasize s).val) (inside : i < Evm.calldataload ptr s)
    (fits : HeadFits (Evm.calldataload ptr s) DynElement.width)
    (elemsIn : (elems ptr).val + ((Evm.calldataload ptr s).mul DynElement.width).val ≤ (Evm.calldatasize s).val)
    (bound : (elems ptr).val + (slot i).val ≤ (Evm.calldatasize s).val)
    (head : ((elems ptr).add (slot i)).val + 32 ≤ (Evm.calldatasize s).val)
    (body : (elems ptr).val + (Evm.calldataload ((elems ptr).add (slot i)) s).val ≤ (Evm.calldatasize s).val)
    (inner : (tagAt (elems ptr) (slot i) s).val + 32 ≤ (Evm.calldatasize s).val)
    (tag : Evm.calldataload (tagAt (elems ptr) (slot i) s) s = DynDecode.Blob.tag)
    (ok : BytesLikeDecodes (tagAt (elems ptr) (slot i) s) (Word.ofNatModulo 32) s) :
    Returns p (SmallOf.body p) [] [calldataArray dynCon ptr, uintValue i] s (uintValue Word.zero)
      (bytesLikeDecodeState (tagAt (elems ptr) (slot i) s) (Word.ofNatModulo 32) s) := by
  apply returns_of_outcome
  intro h start
  subst s
  have look (cells : List Cell) := DynCalldata.Lookup.law ext ptr i ⟨cells, h.evm⟩ (blobValue h.evm)
    (bytesLikeDecodeState (tagAt (elems ptr) (slot i) h.evm) (Word.ofNatModulo 32) h.evm) lenIn inside fits elemsIn
    fun cells => elem_decode ext _ _ _ ⟨cells, h.evm⟩ _ fun cells =>
      decode_blob ext (elems ptr) (slot i) ⟨cells, h.evm⟩ bound head body inner tag ok
  solcore_run SmallOf [uint_constructed]

/-- `blobOf` of a `Blob` element returns its bytes, which the decode copied to the free pointer. -/
theorem blobOf_blob (ptr i : Word) (s : Evm.State)
    (lenIn : ptr.val + 32 ≤ (Evm.calldatasize s).val) (inside : i < Evm.calldataload ptr s)
    (fits : HeadFits (Evm.calldataload ptr s) DynElement.width)
    (elemsIn : (elems ptr).val + ((Evm.calldataload ptr s).mul DynElement.width).val ≤ (Evm.calldatasize s).val)
    (bound : (elems ptr).val + (slot i).val ≤ (Evm.calldatasize s).val)
    (head : ((elems ptr).add (slot i)).val + 32 ≤ (Evm.calldatasize s).val)
    (body : (elems ptr).val + (Evm.calldataload ((elems ptr).add (slot i)) s).val ≤ (Evm.calldatasize s).val)
    (inner : (tagAt (elems ptr) (slot i) s).val + 32 ≤ (Evm.calldatasize s).val)
    (tag : Evm.calldataload (tagAt (elems ptr) (slot i) s) s = DynDecode.Blob.tag)
    (ok : BytesLikeDecodes (tagAt (elems ptr) (slot i) s) (Word.ofNatModulo 32) s) :
    Returns p (BlobOf.body p) [] [calldataArray dynCon ptr, uintValue i] s
      (storageRef Sol.Std.std.memory.id
        (TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Std.std.bytes.id)) (freePtr s))
      (bytesLikeDecodeState (tagAt (elems ptr) (slot i) s) (Word.ofNatModulo 32) s) := by
  apply returns_of_outcome
  intro h start
  subst s
  have look (cells : List Cell) := DynCalldata.Lookup.law ext ptr i ⟨cells, h.evm⟩ (blobValue h.evm)
    (bytesLikeDecodeState (tagAt (elems ptr) (slot i) h.evm) (Word.ofNatModulo 32) h.evm) lenIn inside fits elemsIn
    fun cells => elem_decode ext _ _ _ ⟨cells, h.evm⟩ _ fun cells =>
      decode_blob ext (elems ptr) (slot i) ⟨cells, h.evm⟩ bound head body inner tag ok
  solcore_run BlobOf

/-- `blobOf` of a `Small` element reverts with empty data. -/
theorem blobOf_small (ptr i : Word) (s : Evm.State)
    (lenIn : ptr.val + 32 ≤ (Evm.calldatasize s).val) (inside : i < Evm.calldataload ptr s)
    (fits : HeadFits (Evm.calldataload ptr s) DynElement.width)
    (elemsIn : (elems ptr).val + ((Evm.calldataload ptr s).mul DynElement.width).val ≤ (Evm.calldatasize s).val)
    (bound : (elems ptr).val + (slot i).val ≤ (Evm.calldatasize s).val)
    (head : ((elems ptr).add (slot i)).val + 32 ≤ (Evm.calldatasize s).val)
    (body : (elems ptr).val + (Evm.calldataload ((elems ptr).add (slot i)) s).val ≤ (Evm.calldatasize s).val)
    (inner : (tagAt (elems ptr) (slot i) s).val + 64 ≤ (Evm.calldatasize s).val)
    (tag : Evm.calldataload (tagAt (elems ptr) (slot i) s) s = DynDecode.Small.tag) :
    Reverts p (BlobOf.body p) [] [calldataArray dynCon ptr, uintValue i] s [] := by
  apply reverts_of_found_fault
  intro h start
  subst s
  have look (cells : List Cell) := DynCalldata.Lookup.law ext ptr i ⟨cells, h.evm⟩
    (smallValue (wordAt h.evm ((tagAt (elems ptr) (slot i) h.evm).val + 32))) h.evm lenIn inside fits elemsIn
    fun cells => elem_decode ext _ _ _ ⟨cells, h.evm⟩ _ fun cells =>
      decode_small ext (elems ptr) (slot i) ⟨cells, h.evm⟩ bound head body inner tag
  solcore_run BlobOf

end

section Entry
open StdLaws.Entry

solcore_prepare_entry Sol.Main.abi_dyn_sum.DynSumArr.contract as DynEntry

local notation "main" => Sol.Main.program
local notation "AtRuntime" => EntryRevertsExact main (DynEntry.Runtime.body main) [] []

/-- A selector no row matches, without payment, reverts with the default fallback's selector. -/
theorem fallback_zero (s : Evm.State) (fits : s.call.calldata.length < wordModulus)
    (miss : Misses DynEntry.rows s) (zero : Evm.callvalue s = Word.zero) :
    AtRuntime s [0x49, 0x24, 0xae, 0xf0] :=
  DynEntry.certificate.revertsExact (.refl _) Sol.Main.faultCatalog (DynEntry.default_zero (.refl _) s fits miss zero)

/-- Every method and the default fallback reject payment, for every calldata prefix. -/
theorem nonpayable (s : Evm.State) (fits : s.call.calldata.length < wordModulus)
    (paid : Evm.callvalue s ≠ Word.zero) : AtRuntime s [0xb5, 0x98, 0x8e, 0xa3] := by
  apply DynEntry.certificate.allRevert (.refl _) Sol.Main.faultCatalog fits
    (DynEntry.Fallback.rejects_value (.refl _) (enter s) paid)
  intro row member
  change row ∈ DynEntry.rows at member
  simp only [DynEntry.rows, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact DynEntry.Methods.smallOf.rejects_value (.refl _) (enter s) paid
  · exact DynEntry.Methods.blobOf.rejects_value (.refl _) (enter s) paid

end Entry

end Solcore.Prove.E2ETest.AbiDynSum
