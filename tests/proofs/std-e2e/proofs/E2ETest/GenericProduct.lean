import StdProofs
import Sol.Main

/-! `tests/e2e/generic-product`, the module `generic_product` of `Sol.Main` (its contract
`GenericProduct`): `encodeX` and `encodeY` build `Point(a, b)`, encode it with ABIGeneric's `encode`
into 64 zeroed bytes, and read back `a` and `b`. The encode goes through the project's own
`Generic<Point, (uint256, uint256)>`: `solcore_abi_encode_generic … in Sol.Main.program` prepares
it there, with the pair's encoder (`solcore_abi_encode_pair`) as `rep`'s encoder and this module's
`PointGeneric.From.law` as `from`'s. `decodeX` decodes with the memory reader, at which
`solcore_abi_decode_generic` (calldata only) has no law. -/
namespace Solcore.Prove.E2ETest.GenericProduct
open StdLaws SourceSemantics Dynamic Eval UnitABI
open Core (Word wordModulus)
open Tactic (implEvidence)

solcore_prepare Sol.Main.generic_product.GenericProduct.contract["encodeX"] as EncodeX
solcore_prepare Sol.Main.generic_product.GenericProduct.contract["encodeY"] as EncodeY

solcore_data PointGeneric.type : TypeSystem.Ty := .constructor (.declaration Sol.Main.generic_product.Point.id)
solcore_data PointGeneric.member : TraitEvidence :=
  implEvidence Sol.Main.generic_product.«impl#Generic<Point,(uint256,uint256)>».signature [] []
solcore_prepare Sol.Main.generic_product.«impl#Generic<Point,(uint256,uint256)>».from.definition as PointGeneric.From

/-- `Point(a, b)`. -/
noncomputable abbrev point (a b : Word) : Value :=
  .constructed ⟨⟨Sol.Main.generic_product.Point.id, 0⟩, [], [uintTy, uintTy], PointGeneric.type⟩
    [uintValue a, uintValue b]

section
variable {p : Program} (ext : Sol.Main.program.Extends p)
include ext
theorem PointGeneric.From.law (a b : Word) (h : Heap) :
    CallOutcome (invokeBody p (PointGeneric.From.body p) PointGeneric.From.evidence [point a b]) h
      (.ok (.product (uintValue a) (uintValue b))) h.evm := by
  solcore_run PointGeneric.From
end

solcore_abi_attribs_pair UintAttribs UintAttribs as UintUintAttribs
solcore_abi_encode_pair UintEnc UintEnc from UintUintAttribs as UintUintEnc
solcore_abi_encode_generic PointGeneric UintUintAttribs UintUintEnc as PointInto in Sol.Main.program

abbrev w64 : Word := Word.ofNatModulo 64

/-- The state after `encode(Point(a, b), buf, 0, 64)` into the 64 zeroed bytes at the free pointer. -/
noncomputable def pointEncoded (s : Evm.State) (a b : Word) : Evm.State :=
  (UintUintEnc.run (a, b) (freePtr s) Word.zero w64 (zeroedState true w64 s)).2

theorem word_add_zero (w : Word) : w.add Word.zero = w := Fin.ext (by
  show (w.val + 0) % wordModulus = w.val
  rw [Nat.add_zero]; exact Nat.mod_eq_of_lt w.isLt)

/-- The buffer `allocate_zeroed_memory(64)` returns at the free pointer, when 64 bytes fit: its
first word at `buf + 0` and its second at `buf + 32`, neither wrapping. -/
theorem buffer64 (s : Evm.State) (room : AddFits (freePtr s) w64) :
    (freePtr s).val + 64 < wordModulus ∧ ((freePtr s).add Word.zero).val = (freePtr s).val ∧
      ((freePtr s).add (Word.ofNatModulo 32)).val = (freePtr s).val + 32 := by
  have fits := (addFits_iff _ _).mp room
  have v64 : (w64).val = 64 := rfl
  have v32 : (Word.ofNatModulo 32).val = 32 := rfl
  rw [v64] at fits
  exact ⟨fits, by rw [word_add_zero], cursor_add_val _ _ (by rw [v32]; omega)⟩

theorem zero_add32 : Word.zero.add (Word.ofNatModulo 32) = Word.ofNatModulo 32 := Fin.ext (by
  show (0 + (Word.ofNatModulo 32).val) % wordModulus = (Word.ofNatModulo 32).val
  rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (Word.ofNatModulo 32).isLt)

theorem pointFits (s : Evm.State) (a b : Word) (room : AddFits (freePtr s) w64) :
    UintUintEnc.fits (a, b) (freePtr s) Word.zero w64 (zeroedState true w64 s) := by
  obtain ⟨fits, zero, next⟩ := buffer64 s room
  refine ⟨?_, ?_⟩
  · show ((freePtr s).add Word.zero).val + 32 ≤ wordModulus
    omega
  · show ((freePtr s).add (Word.zero.add (Word.ofNatModulo 32))).val + 32 ≤ wordModulus
    rw [zero_add32]; omega

/-- The two words `encode` writes for `Point(a, b)` at the buffer, read back. -/
theorem pointEncoded_read (s : Evm.State) (a b : Word) (room : AddFits (freePtr s) w64) :
    Evm.readWord (pointEncoded s a b).memory (freePtr s).val = a ∧
      Evm.readWord (pointEncoded s a b).memory ((freePtr s).val + 32) = b := by
  obtain ⟨_, zero, next⟩ := buffer64 s room
  simp only [pointEncoded, UintUintEnc.run, UintEnc.run, storeAt, zero, zero_add32, next, id]
  refine ⟨?_, Evm.readWord_writeWord _ _ _⟩
  rw [Evm.readWord_writeWord_disjoint _ _ _ _ (.inl (Nat.le_refl _)), Evm.readWord_writeWord]

section
variable {p : Program} (ext : Sol.Main.program.Extends p)
include ext

theorem encodeX_returns (a b : Word) (s : Evm.State) (short : s.call.calldata.length < wordModulus)
    (room : AddFits (freePtr s) w64) :
    Returns p (EncodeX.body p) [] [uintValue a, uintValue b] s (uintValue a)
      (grow (pointEncoded s a b) ((freePtr s).val + 32)) := by
  apply returns_of_outcome
  intro h start
  subst s
  have fits := pointFits h.evm a b room
  have enc (cells : List Cell) := PointInto.Encode.call ext (point a b) (.product (uintValue a) (uintValue b))
    (.word w64) (.word (UintUintEnc.run (a, b) (freePtr h.evm) Word.zero w64 (zeroedState true w64 h.evm)).1)
    (freePtr h.evm) Word.zero ⟨cells, zeroedState true w64 h.evm⟩ (pointEncoded h.evm a b)
    (fun cells' => PointGeneric.From.law ext a b ⟨cells', zeroedState true w64 h.evm⟩)
    (fun cells' => @UintUintEnc.law p (by solcore_extension) (a, b) (freePtr h.evm) Word.zero w64
      ⟨cells', zeroedState true w64 h.evm⟩ fits)
  have alloc : decide (AddFits (freePtr h.evm) w64) = true := decide_eq_true room
  have word : (freePtr h.evm).val + 32 ≤ wordModulus := by have := (buffer64 h.evm room).1; omega
  have load (cells : List Cell) := @mload_law p (by solcore_extension) (freePtr h.evm) ⟨cells, pointEncoded h.evm a b⟩ word
  solcore_run EncodeX [point, alloc, allocResult, (pointEncoded_read h.evm a b room).1]
theorem encodeY_returns (a b : Word) (s : Evm.State) (short : s.call.calldata.length < wordModulus)
    (room : AddFits (freePtr s) w64) :
    Returns p (EncodeY.body p) [] [uintValue a, uintValue b] s (uintValue b)
      (grow (pointEncoded s a b) ((freePtr s).val + 64)) := by
  apply returns_of_outcome
  intro h start
  subst s
  have fits := pointFits h.evm a b room
  have enc (cells : List Cell) := PointInto.Encode.call ext (point a b) (.product (uintValue a) (uintValue b))
    (.word w64) (.word (UintUintEnc.run (a, b) (freePtr h.evm) Word.zero w64 (zeroedState true w64 h.evm)).1)
    (freePtr h.evm) Word.zero ⟨cells, zeroedState true w64 h.evm⟩ (pointEncoded h.evm a b)
    (fun cells' => PointGeneric.From.law ext a b ⟨cells', zeroedState true w64 h.evm⟩)
    (fun cells' => @UintUintEnc.law p (by solcore_extension) (a, b) (freePtr h.evm) Word.zero w64
      ⟨cells', zeroedState true w64 h.evm⟩ fits)
  have alloc : decide (AddFits (freePtr h.evm) w64) = true := decide_eq_true room
  have word : (freePtr h.evm).val + 32 ≤ wordModulus := by have := (buffer64 h.evm room).1; omega
  obtain ⟨_, _, next⟩ := buffer64 h.evm room
  have word2 : ((freePtr h.evm).add (Word.ofNatModulo 32)).val + 32 ≤ wordModulus := by
    rw [next]; have := (buffer64 h.evm room).1; omega
  have load (cells : List Cell) := @mload_law p (by solcore_extension) ((freePtr h.evm).add (Word.ofNatModulo 32))
    ⟨cells, pointEncoded h.evm a b⟩ word2
  solcore_run EncodeY [point, alloc, allocResult, (pointEncoded_read h.evm a b room).2, next]
end
end Solcore.Prove.E2ETest.GenericProduct
