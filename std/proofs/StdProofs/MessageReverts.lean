import StdProofs.Strings
import StdProofs.UnitDispatch

/-! The reverts of a string message: `revertWithError(Error.Msg(ptr))` reverts with the raw bytes
of the string memory holds at `ptr` (not Solidity's `Error(string)` encoding), and so does
`require(false, Error.Msg(ptr))`; `revertWithError(Error.Empty)` reverts with no data. After
`Error` from a string, memory holds the message at the returned pointer under the bounds of
`holdsString_stringAllocation`. -/

namespace Solcore.Prove.StdLaws
open Tactic Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word wordModulus)
open Tactic (stringAllocation stringAllocation_reads)
open UnitABI (grow)

solcore_word_rep Sol.Std.std.«impl#Typedef<memory($0),word>» as RepMemoryString at [.string]
  using storageRef Sol.Std.std.memory.id (.constructor (.builtin .string))

/-- Memory holds the string `bs` at `ptr`: its length word at `ptr` and its bytes at `ptr + 32`,
below `2^256`. -/
structure HoldsString (mem : Nat → Evm.Byte) (ptr : Word) (bs : Evm.Bytes) : Prop where
  length : Evm.readWord mem ptr.val = Word.ofNatModulo bs.length
  bytes : Evm.readBytes mem (ptr.val + 32) bs.length = bs
  fits : ptr.val + 32 + bs.length < wordModulus

/-- The state a message's revert leaves: memory active up to the message's last byte. -/
def messageState (ptr : Word) (bs : Evm.Bytes) (s : Evm.State) : Evm.State :=
  { s with memorySize := Evm.expandedSize s.memorySize (ptr.val + 32 + bs.length) }

/-- The bytes of a message given as text, as `require(cond, "text")` and `revertWithError("text")`
revert with them: `messageBytes "no"` is `[110, 111]` by `rfl`. A statement can give a message
this way where a derived one lists its bytes. -/
def messageBytes (text : String) : Evm.Bytes := text.toUTF8.data.toList

/-- `Error.Empty`, with its types as a body builds them. -/
noncomputable abbrev errorEmpty : Value :=
  .constructed ⟨⟨Sol.Std.std.Error.id, 1⟩, [], [], .constructor (.declaration Sol.Std.std.Error.id)⟩ []

private theorem readBytes_prefix (m : Nat → Evm.Byte) (o n k : Nat) (le : n ≤ k) :
    Evm.readBytes m o n = (Evm.readBytes m o k).take n := by
  simp [Evm.readBytes, ← List.map_take, List.take_range, Nat.min_eq_left le]

/-- An allocation of `bs` at the free pointer leaves memory holding `bs` there. -/
theorem holdsString_stringAllocation (bs : Evm.Bytes) (s : Evm.State) (ptr : Word)
    (found : Evm.readWord s.memory 64 = ptr) (above : 96 ≤ ptr.val)
    (fits : ptr.val + 32 * (1 + Evm.StringMemory.slots bs) < wordModulus) :
    HoldsString (stringAllocation bs ptr s).memory ptr bs := by
  obtain ⟨length, payload, -⟩ := stringAllocation_reads bs s ptr found above fits
  have wide : bs.length ≤ 32 * Evm.StringMemory.slots bs := by
    unfold Evm.StringMemory.slots; omega
  refine ⟨length, ?_, by omega⟩
  rw [readBytes_prefix _ _ _ _ wide, payload]
  simp [List.rightpad]

/-- `revert_(ptr + 32, mload(ptr))` after the load. -/
private theorem revert_message (ptr : Word) (bs : Evm.Bytes) (s : Evm.State)
    (holds : HoldsString s.memory ptr bs) :
    Evm.revert (ptr.add (Word.ofNatModulo 32)) (Evm.readWord s.memory ptr.val) (grow s (ptr.val + 32)) =
      .halt (.revert bs) (messageState ptr bs s) := by
  have fits := holds.fits
  have off : (ptr.add (Word.ofNatModulo 32)).val = ptr.val + 32 := by
    simp [Word.add, Word.ofNatModulo, Fin.val_add]
    exact Nat.mod_eq_of_lt (by omega)
  have len : (Word.ofNatModulo bs.length).val = bs.length := Nat.mod_eq_of_lt (by omega)
  rw [holds.length]
  unfold Evm.revert Evm.withMemory
  simp only [off, len, grow, holds.bytes]
  by_cases empty : bs.length = 0
  · simp [messageState, List.eq_nil_of_length_eq_zero empty]
  · simp only [empty, ite_false, ite_eq_left (show ptr.val + 32 + bs.length ≤ wordModulus by omega)]
    have grows : (ptr.val + 32 + 31) / 32 * 32 ≤ (ptr.val + 32 + bs.length + 31) / 32 * 32 :=
      Nat.mul_le_mul_right _ (Nat.div_le_div_right (by omega))
    simp only [messageState, Evm.expandedSize, Nat.max_assoc, Nat.max_eq_right grows]

section
variable {p : Program} (ext : Sol.Std.program.Extends p)
include ext

/-- `revertWithError(Error.Msg(ptr))` reverts with the string memory holds at `ptr`. -/
@[solcore_law] theorem revertWithError_msg_law (ptr : Word) (bs : Evm.Bytes) (h : Heap)
    (holds : HoldsString h.evm.memory ptr bs) :
    CallOutcome (applyFunction p RevertWithError.instantiation [] [errorMsg ptr]) h
      (.error (.fault (.halted (.revert bs)))) (messageState ptr bs h.evm) := by
  have room : ptr.val + 32 ≤ wordModulus := by have := holds.fits; omega
  have step := revert_message ptr bs h.evm holds
  solcore_run RevertWithError [OpcodeLaw.revertOp ext]

/-- `require(false, Error.Msg(ptr))` reverts as `revertWithError` does. -/
@[solcore_law] theorem requireFalse_msg_law (ptr : Word) (bs : Evm.Bytes) (h : Heap)
    (holds : HoldsString h.evm.memory ptr bs) :
    CallOutcome (applyFunction p Require.instantiation [] [.bool false, errorMsg ptr]) h
      (.error (.fault (.halted (.revert bs)))) (messageState ptr bs h.evm) := by
  solcore_run Require

/-- `revertWithError(Error.Empty)` reverts with no data and leaves the state. -/
@[solcore_law] theorem revertWithError_empty_law (h : Heap) :
    CallOutcome (applyFunction p RevertWithError.instantiation [] [errorEmpty]) h
      (.error (.fault (.halted (.revert [])))) h.evm := by
  have step : Evm.revert Word.zero Word.zero h.evm = .halt (.revert []) h.evm := rfl
  solcore_run RevertWithError [OpcodeLaw.revertOp ext]

theorem revertWithError_msg_reverts (ptr : Word) (bs : Evm.Bytes) (s : Evm.State)
    (holds : HoldsString s.memory ptr bs) :
    Reverts p (RevertWithError.body p) [] [errorMsg ptr] s bs := by
  solcore_project RevertWithError

theorem requireFalse_msg_reverts (ptr : Word) (bs : Evm.Bytes) (s : Evm.State)
    (holds : HoldsString s.memory ptr bs) :
    Reverts p (Require.body p) [] [.bool false, errorMsg ptr] s bs := by
  solcore_project Require

theorem revertWithError_empty_reverts (s : Evm.State) :
    Reverts p (RevertWithError.body p) [] [errorEmpty] s [] := by
  solcore_project RevertWithError
end

open Determinism in
local instance messageAdmission : FormAdmission := .withFaults
open Determinism
local notation "std" => Sol.Std.program

/-- When memory holds `bs` at `ptr`, every run of `revertWithError(Error.Msg(ptr))` reverts with `bs`. -/
theorem revertWithError_msg_every (ptr : Word) (bs : Evm.Bytes) (s : Evm.State)
    (holds : HoldsString s.memory ptr bs) :
    EntryRevertsExact std (RevertWithError.body std) [] [errorMsg ptr] s bs :=
  Reverts.atEntryExact Sol.Std.faultCatalog (std_function_frame RevertWithError) rfl
    (revertWithError_msg_reverts (.refl _) ptr bs s holds)

/-- When memory holds `bs` at `ptr`, every run of `require(false, Error.Msg(ptr))` reverts with `bs`. -/
theorem requireFalse_msg_every (ptr : Word) (bs : Evm.Bytes) (s : Evm.State)
    (holds : HoldsString s.memory ptr bs) :
    EntryRevertsExact std (Require.body std) [] [.bool false, errorMsg ptr] s bs :=
  Reverts.atEntryExact Sol.Std.faultCatalog (std_function_frame Require) rfl
    (requireFalse_msg_reverts (.refl _) ptr bs s holds)

/-- Every run of `revertWithError(Error.Empty)` reverts with empty data. -/
theorem revertWithError_empty_every (s : Evm.State) :
    EntryRevertsExact std (RevertWithError.body std) [] [errorEmpty] s [] :=
  Reverts.atEntryExact Sol.Std.faultCatalog (std_function_frame RevertWithError) rfl
    (revertWithError_empty_reverts (.refl _) s)

end Solcore.Prove.StdLaws
