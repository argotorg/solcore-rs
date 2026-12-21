import StdProofs
import Sol.Main

/-! `tests/e2e/generic-sum`, the module `generic_sum` of `Sol.Main` (its contract `GenericSum`):
`encodeNone`, `encodeSomeTag` and `encodePayload` encode an `Option<uint256>` with ABIGeneric's
`encode` into 64 zeroed bytes and read back the tag word (0 or 1) or the payload. The encode goes
through the project's own `Generic<Option<uint256>, sum<(), uint256>>`
(`solcore_abi_encode_generic … in Sol.Main.program`), then std's static `sum<(), uint256>` encoder
(`solcore_abi_encode_sum_static`), whose branches are `()`'s and `uint256`'s encoders.
`decodeAndGet` decodes with the memory reader, at which `solcore_abi_decode_generic` has no law. -/
namespace Solcore.Prove.E2ETest.GenericSum
open StdLaws SourceSemantics Dynamic Eval UnitABI
open Core (Word wordModulus)
open Tactic (implEvidence)

solcore_prepare Sol.Main.generic_sum.GenericSum.contract["encodeNone"] as EncodeNone
solcore_prepare Sol.Main.generic_sum.GenericSum.contract["encodeSomeTag"] as EncodeSomeTag
solcore_prepare Sol.Main.generic_sum.GenericSum.contract["encodePayload"] as EncodePayload

solcore_data OptionGeneric.type : TypeSystem.Ty :=
  (TypeSystem.Ty.constructor (.declaration Sol.Main.generic_sum.Option.id)).application uintTy
solcore_data OptionGeneric.member : TraitEvidence :=
  implEvidence Sol.Main.generic_sum.«impl#Generic<Option(uint256),sum((),uint256)>».signature [] []
solcore_prepare Sol.Main.generic_sum.«impl#Generic<Option(uint256),sum((),uint256)>».from.definition as OptionGeneric.From

/-- `Option.None` and `Option.Some(v)` at `uint256`. -/
noncomputable abbrev none : Value :=
  .constructed ⟨⟨Sol.Main.generic_sum.Option.id, 0⟩, [(⟨Sol.Main.generic_sum.Option.id, 0⟩, uintTy)], [],
    OptionGeneric.type⟩ []
noncomputable abbrev some (v : Word) : Value :=
  .constructed ⟨⟨Sol.Main.generic_sum.Option.id, 1⟩, [(⟨Sol.Main.generic_sum.Option.id, 0⟩, uintTy)], [uintTy],
    OptionGeneric.type⟩ [uintValue v]

section
variable {p : Program} (ext : Sol.Main.program.Extends p)
include ext
theorem OptionGeneric.From.none (h : Heap) :
    CallOutcome (invokeBody p (OptionGeneric.From.body p) OptionGeneric.From.evidence [none]) h
      (.ok (inlValue .unit uintTy .unit)) h.evm := by
  solcore_run OptionGeneric.From [inlValue]
theorem OptionGeneric.From.some (v : Word) (h : Heap) :
    CallOutcome (invokeBody p (OptionGeneric.From.body p) OptionGeneric.From.evidence [some v]) h
      (.ok (inrValue .unit uintTy (uintValue v))) h.evm := by
  solcore_run OptionGeneric.From [inrValue]
end

solcore_abi_attribs_sum UnitAttribs UintAttribs as UnitUintSum
solcore_abi_encode_sum_static UnitAttribs UnitEncodeInto UintAttribs UintInto using UnitUintSum as UnitUintSumInto
solcore_abi_encode_generic OptionGeneric UnitUintSum UnitUintSumInto as OptionInto in Sol.Main.program

abbrev w64 : Word := Word.ofNatModulo 64

theorem sumWidth : UnitUintSum.width = Word.ofNatModulo 64 := by rfl
theorem usedUnit : usedHead UnitAttribs.width = Word.ofNatModulo 32 := by rfl
theorem usedUint : usedHead UintAttribs.width = Word.ofNatModulo 64 := by rfl

theorem word_add_zero (w : Word) : w.add Word.zero = w := Fin.ext (by
  show (w.val + 0) % wordModulus = w.val
  rw [Nat.add_zero]; exact Nat.mod_eq_of_lt w.isLt)

/-- The buffer `allocate_zeroed_memory(64)` returns at the free pointer, when 64 bytes fit. -/
theorem buffer64 (s : Evm.State) (room : AddFits (freePtr s) w64) :
    (freePtr s).val + 64 < wordModulus ∧ (freePtr s).add Word.zero = freePtr s ∧
      ((freePtr s).add (Word.ofNatModulo 32)).val = (freePtr s).val + 32 := by
  have fits := (addFits_iff _ _).mp room
  have v64 : (w64).val = 64 := rfl
  have v32 : (Word.ofNatModulo 32).val = 32 := rfl
  rw [v64] at fits
  exact ⟨fits, word_add_zero _, cursor_add_val _ _ (by rw [v32]; omega)⟩

theorem zeroed_call (s : Evm.State) : (zeroedState true w64 s).call = s.call := by
  simp only [zeroedState, ite_true, zeroFill]; split <;> rfl

theorem sub64_32 : ((Word.ofNatModulo 64).sub (Word.ofNatModulo 32)).val = 32 := rfl
theorem sub64_64 : ((Word.ofNatModulo 64).sub (Word.ofNatModulo 64)).val = 0 := rfl

theorem zero_add32 : Word.zero.add (Word.ofNatModulo 32) = Word.ofNatModulo 32 := Fin.ext (by
  show (0 + (Word.ofNatModulo 32).val) % wordModulus = (Word.ofNatModulo 32).val
  rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (Word.ofNatModulo 32).isLt)

/-- The state after `encode(None, buf, 0, 64)`: tag 0 at the buffer, the next word cleared. -/
noncomputable def noneEncoded (s : Evm.State) : Evm.State :=
  staticSumState (zeroedState true w64 s) (freePtr s) Word.zero Word.zero UnitAttribs.width UnitUintSum.width

/-- The state after `encode(Some(n), buf, 0, 64)`: tag 1 at the buffer, `n` after it. -/
noncomputable def someEncoded (s : Evm.State) (n : Word) : Evm.State :=
  storeAt (staticSumState (zeroedState true w64 s) (freePtr s) Word.zero (Word.ofNatModulo 1) UintAttribs.width
    UnitUintSum.width) ((freePtr s).add (Word.zero.add (Word.ofNatModulo 32))).val n

theorem noneEncoded_tag (s : Evm.State) (room : AddFits (freePtr s) w64) :
    Evm.readWord (noneEncoded s).memory (freePtr s).val = Word.zero := by
  obtain ⟨_, zero, next⟩ := buffer64 s room
  simp only [noneEncoded, staticSumState, zeroFill, usedUnit, sumWidth, sub64_32, zero, next, storeAt]
  rw [ite_eq_right (by decide), Evm.readWord_writeBytes_disjoint _ _ _ _ (.inl (by omega)), Evm.readWord_writeWord]

theorem someEncoded_read (s : Evm.State) (n : Word) (room : AddFits (freePtr s) w64) :
    Evm.readWord (someEncoded s n).memory (freePtr s).val = Word.ofNatModulo 1 ∧
      Evm.readWord (someEncoded s n).memory ((freePtr s).val + 32) = n := by
  obtain ⟨_, zero, next⟩ := buffer64 s room
  simp only [someEncoded, staticSumState, zeroFill, usedUint, sumWidth, sub64_64, zero, zero_add32, next, storeAt,
    ite_true]
  refine ⟨?_, Evm.readWord_writeWord _ _ _⟩
  rw [Evm.readWord_writeWord_disjoint _ _ _ _ (.inl (Nat.le_refl _)), Evm.readWord_writeWord]

section
variable {p : Program} (ext : Sol.Main.program.Extends p)
include ext

theorem encodeNone_returns (s : Evm.State) (short : s.call.calldata.length < wordModulus)
    (room : AddFits (freePtr s) w64) :
    Returns p (EncodeNone.body p) [] [] s (uintValue Word.zero) (grow (noneEncoded s) ((freePtr s).val + 32)) := by
  apply returns_of_outcome
  intro h start
  subst s
  obtain ⟨fits, zero, next⟩ := buffer64 h.evm room
  have alloc : decide (AddFits (freePtr h.evm) w64) = true := decide_eq_true room
  have enc (cells : List Cell) := OptionInto.Encode.call ext none (inlValue .unit uintTy .unit) (.word w64) (.word w64)
    (freePtr h.evm) Word.zero ⟨cells, zeroedState true w64 h.evm⟩ (noneEncoded h.evm)
    (fun cells' => OptionGeneric.From.none ext ⟨cells', zeroedState true w64 h.evm⟩)
    (fun cells' => @UnitUintSumInto.inl p (by solcore_extension) .unit (.word w64) (.word w64) (freePtr h.evm) Word.zero
      ⟨cells', zeroedState true w64 h.evm⟩ (noneEncoded h.evm) (by show (zeroedState true w64 h.evm).call.calldata.length < wordModulus; rw [zeroed_call]; exact short)
      (by rw [zero]; omega) (by rw [usedUnit, sumWidth, zero, next, sub64_32]; omega)
      (fun cells'' => @unitEncodeInto_law p (by solcore_extension) _ _ _ _ ⟨cells'', _⟩))
  have word : (freePtr h.evm).val + 32 ≤ wordModulus := by omega
  have load (cells : List Cell) := @mload_law p (by solcore_extension) (freePtr h.evm) ⟨cells, noneEncoded h.evm⟩ word
  solcore_run EncodeNone [none, alloc, allocResult, noneEncoded_tag h.evm room]

theorem encodeSomeTag_returns (n : Word) (s : Evm.State) (short : s.call.calldata.length < wordModulus)
    (room : AddFits (freePtr s) w64) :
    Returns p (EncodeSomeTag.body p) [] [uintValue n] s (uintValue (Word.ofNatModulo 1))
      (grow (someEncoded s n) ((freePtr s).val + 32)) := by
  apply returns_of_outcome
  intro h start
  subst s
  obtain ⟨fits, zero, next⟩ := buffer64 h.evm room
  have alloc : decide (AddFits (freePtr h.evm) w64) = true := decide_eq_true room
  have enc (cells : List Cell) := OptionInto.Encode.call ext (some n) (inrValue .unit uintTy (uintValue n)) (.word w64)
    (.word w64) (freePtr h.evm) Word.zero ⟨cells, zeroedState true w64 h.evm⟩ (someEncoded h.evm n)
    (fun cells' => OptionGeneric.From.some ext n ⟨cells', zeroedState true w64 h.evm⟩)
    (fun cells' => @UnitUintSumInto.inr p (by solcore_extension) (uintValue n) (.word w64) (.word w64) (freePtr h.evm)
      Word.zero ⟨cells', zeroedState true w64 h.evm⟩ (someEncoded h.evm n)
      (by show (zeroedState true w64 h.evm).call.calldata.length < wordModulus; rw [zeroed_call]; exact short)
      (by rw [zero]; omega) (by rw [usedUint, sumWidth, zero, sub64_64]; have := (freePtr h.evm).add (Word.ofNatModulo 64) |>.isLt; omega)
      (fun cells'' => @uintEncodeInto_law p (by solcore_extension) n _ _ _ ⟨cells'', _⟩
        (by rw [zero_add32, next]; omega)))
  have word : (freePtr h.evm).val + 32 ≤ wordModulus := by omega
  have load (cells : List Cell) := @mload_law p (by solcore_extension) (freePtr h.evm) ⟨cells, someEncoded h.evm n⟩ word
  solcore_run EncodeSomeTag [some, alloc, allocResult, (someEncoded_read h.evm n room).1]
theorem encodePayload_returns (n : Word) (s : Evm.State) (short : s.call.calldata.length < wordModulus)
    (room : AddFits (freePtr s) w64) :
    Returns p (EncodePayload.body p) [] [uintValue n] s (uintValue n)
      (grow (someEncoded s n) ((freePtr s).val + 64)) := by
  apply returns_of_outcome
  intro h start
  subst s
  obtain ⟨fits, zero, next⟩ := buffer64 h.evm room
  have alloc : decide (AddFits (freePtr h.evm) w64) = true := decide_eq_true room
  have enc (cells : List Cell) := OptionInto.Encode.call ext (some n) (inrValue .unit uintTy (uintValue n)) (.word w64)
    (.word w64) (freePtr h.evm) Word.zero ⟨cells, zeroedState true w64 h.evm⟩ (someEncoded h.evm n)
    (fun cells' => OptionGeneric.From.some ext n ⟨cells', zeroedState true w64 h.evm⟩)
    (fun cells' => @UnitUintSumInto.inr p (by solcore_extension) (uintValue n) (.word w64) (.word w64) (freePtr h.evm)
      Word.zero ⟨cells', zeroedState true w64 h.evm⟩ (someEncoded h.evm n)
      (by show (zeroedState true w64 h.evm).call.calldata.length < wordModulus; rw [zeroed_call]; exact short)
      (by rw [zero]; omega) (by rw [usedUint, sumWidth, zero, sub64_64]; have := (freePtr h.evm).add (Word.ofNatModulo 64) |>.isLt; omega)
      (fun cells'' => @uintEncodeInto_law p (by solcore_extension) n _ _ _ ⟨cells'', _⟩
        (by rw [zero_add32, next]; omega)))
  have word : ((freePtr h.evm).add (Word.ofNatModulo 32)).val + 32 ≤ wordModulus := by rw [next]; omega
  have load (cells : List Cell) := @mload_law p (by solcore_extension) ((freePtr h.evm).add (Word.ofNatModulo 32))
    ⟨cells, someEncoded h.evm n⟩ word
  solcore_run EncodePayload [some, alloc, allocResult, (someEncoded_read h.evm n room).2, next]
end
end Solcore.Prove.E2ETest.GenericSum
