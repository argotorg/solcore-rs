import Main.Entry
import StdProofs.Entry.Observation
import StdProofs.ABI.DoExec

open Solcore Solcore.Prove

namespace MiniERC20
open StdLaws StdLaws.Entry

namespace ERC20
local notation "main" => Sol.Main.program
local notation "AtRuntime" => EntryRevertsExact main (Runtime.body main) [] []

theorem fallback_zero (s : Evm.State) (fits : s.call.calldata.length < Core.wordModulus)
    (miss : Misses rows s) (zero : Evm.callvalue s = Core.Word.zero) :
    AtRuntime s [0x49, 0x24, 0xae, 0xf0] :=
  certificate.revertsExact (.refl _) Sol.Main.faultCatalog (default_zero (.refl _) s fits miss zero)

/-- Every public method and the default fallback reject payment before decoding. -/
theorem nonpayable (s : Evm.State) (fits : s.call.calldata.length < Core.wordModulus)
    (paid : Evm.callvalue s ≠ Core.Word.zero) : AtRuntime s [0xb5, 0x98, 0x8e, 0xa3] := by
  apply certificate.allRevert (.refl _) Sol.Main.faultCatalog fits (Fallback.rejects_value (.refl _) (enter s) paid)
  intro row member
  change row ∈ rows at member
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact Methods.mint.rejects_value (.refl _) (enter s) paid
  · exact Methods.transferFrom.rejects_value (.refl _) (enter s) paid
  · exact Methods.approve.rejects_value (.refl _) (enter s) paid
  · exact Methods.run.rejects_value (.refl _) (enter s) paid

/-- The unit head is complete whenever the run selector is present. -/
theorem run_head_complete (s : Evm.State) (header : s.call.calldata.take 4 = Methods.run.wire) :
    4 ≤ s.call.calldata.length := by
  have width := congrArg List.length header
  rw [List.length_take, Methods.run.valid.width] at width
  omega

theorem mint_truncated (s : Evm.State) (header : s.call.calldata.take 4 = Methods.mint.wire)
    (zero : Evm.callvalue s = Core.Word.zero) (short : s.call.calldata.length < 36) :
    AtRuntime s [0x08, 0x63, 0x85, 0x56] := by
  rw [← truncatedSelector_bytes]
  have fits := Nat.lt_trans short (show 36 < Core.wordModulus by decide)
  apply certificate.revertsExact (.refl _) Sol.Main.faultCatalog (t := selectorState truncatedSelector (enter s))
  apply (Methods.mint.selected (.refl _) s fits header).2
  apply Methods.mint.from_doExec (.refl _) (enter s) zero
  intro cells
  exact Methods.mint.Codec.truncated Sol.Main.extends _ _ _ ⟨cells, enter s⟩ (Nat.lt_of_le_of_lt (Nat.mod_le _ _) short)

theorem approve_truncated (s : Evm.State) (header : s.call.calldata.take 4 = Methods.approve.wire)
    (zero : Evm.callvalue s = Core.Word.zero) (short : s.call.calldata.length < 68) :
    AtRuntime s [0x08, 0x63, 0x85, 0x56] := by
  rw [← truncatedSelector_bytes]
  have fits := Nat.lt_trans short (show 68 < Core.wordModulus by decide)
  apply certificate.revertsExact (.refl _) Sol.Main.faultCatalog (t := selectorState truncatedSelector (enter s))
  apply (Methods.approve.selected (.refl _) s fits header).2
  apply Methods.approve.from_doExec (.refl _) (enter s) zero
  intro cells
  exact Methods.approve.Codec.truncated Sol.Main.extends _ _ _ ⟨cells, enter s⟩ (Nat.lt_of_le_of_lt (Nat.mod_le _ _) short)

theorem transferFrom_truncated (s : Evm.State) (header : s.call.calldata.take 4 = Methods.transferFrom.wire)
    (zero : Evm.callvalue s = Core.Word.zero) (short : s.call.calldata.length < 100) :
    AtRuntime s [0x08, 0x63, 0x85, 0x56] := by
  rw [← truncatedSelector_bytes]
  have fits := Nat.lt_trans short (show 100 < Core.wordModulus by decide)
  apply certificate.revertsExact (.refl _) Sol.Main.faultCatalog (t := selectorState truncatedSelector (enter s))
  apply (Methods.transferFrom.selected (.refl _) s fits header).2
  apply Methods.transferFrom.from_doExec (.refl _) (enter s) zero
  intro cells
  exact Methods.transferFrom.Codec.truncated Sol.Main.extends _ _ _ ⟨cells, enter s⟩ (Nat.lt_of_le_of_lt (Nat.mod_le _ _) short)

theorem approve_dirty (s : Evm.State) (fits : s.call.calldata.length < Core.wordModulus)
    (header : s.call.calldata.take 4 = Methods.approve.wire) (zero : Evm.callvalue s = Core.Word.zero)
    (full : 68 ≤ s.call.calldata.length) (dirty : ¬ AddressClean (wordAt s 4)) :
    AtRuntime s [0x7c, 0xc0, 0x4f, 0xa7] := by
  rw [← dirtyAddressSelector_bytes]
  apply certificate.revertsExact (.refl _) Sol.Main.faultCatalog (t := selectorState dirtyAddressSelector (enter s))
  apply (Methods.approve.selected (.refl _) s fits header).2
  apply Methods.approve.from_doExec (.refl _) (enter s) zero
  intro cells
  refine Methods.approve.Codec.dirty Sol.Main.extends _ _ _ ⟨cells, enter s⟩ ?_ ?_
  · change 68 ≤ s.call.calldata.length % Core.wordModulus
    rwa [Nat.mod_eq_of_lt fits]
  · change AddressUintDecode.shape.read s 4 = none
    simp only [addressClean_iff] at dirty
    rw [FlatArgs.read_pair, FlatArgs.read_address, ite_eq_right dirty]
    rfl

theorem transferFrom_dirty (s : Evm.State) (fits : s.call.calldata.length < Core.wordModulus)
    (header : s.call.calldata.take 4 = Methods.transferFrom.wire) (zero : Evm.callvalue s = Core.Word.zero)
    (full : 100 ≤ s.call.calldata.length) (dirty : ¬ AddressClean (wordAt s 4) ∨ ¬ AddressClean (wordAt s 36)) :
    AtRuntime s [0x7c, 0xc0, 0x4f, 0xa7] := by
  rw [← dirtyAddressSelector_bytes]
  apply certificate.revertsExact (.refl _) Sol.Main.faultCatalog (t := selectorState dirtyAddressSelector (enter s))
  apply (Methods.transferFrom.selected (.refl _) s fits header).2
  apply Methods.transferFrom.from_doExec (.refl _) (enter s) zero
  intro cells
  refine Methods.transferFrom.Codec.dirty Sol.Main.extends _ _ _ ⟨cells, enter s⟩ ?_ ?_
  · change 100 ≤ s.call.calldata.length % Core.wordModulus
    rwa [Nat.mod_eq_of_lt fits]
  · change AddressAddressUintDecode.shape.read s 4 = none
    simp only [addressClean_iff] at dirty
    by_cases src : (wordAt s 4).val < 2^160
    · have dst := dirty.resolve_left (fun h => h src)
      rw [FlatArgs.read_pair, FlatArgs.read_address, ite_eq_left src]
      change (AddressUintDecode.shape.read s 36).map _ = none
      rw [FlatArgs.read_pair, FlatArgs.read_address, ite_eq_right dst]
      rfl
    · rw [FlatArgs.read_pair, FlatArgs.read_address, ite_eq_right src]
      rfl

end ERC20
end MiniERC20
