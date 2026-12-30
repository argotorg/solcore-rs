import StdProofsTest.Ownable

/-! Ownable's two methods lifted to the runtime entry with `solcore_entry`, and the same
statements closed by `solcore_entry_apply`. At this std `address(w)` checks its word: the owner slot must
hold a clean address. The model's caller always is one (`caller_clean`). -/

namespace Solcore.Prove.StdProofsTest.Ownable
open StdLaws SourceSemantics Dynamic Eval StdProofsTest.SecondContract
open Core (Word)
open Solcore.Prove.Tactic (nominalWord)

solcore_prepare Sol.Main.ownable.Ownable.contract["changeOwner"] as ChangeOwner
solcore_prepare Sol.Main.ownable.caller.definition as Caller

section
variable {p : Program} (ext : Sol.Main.program.Extends p)
include ext

/-- The contract's `caller()` returns `address(res)`, which checks its word; the model's caller
is always clean (`caller_clean`). -/
private theorem caller_law (h : Heap) : CallOutcome (applyFunction p Caller.instantiation [] []) h
    (.ok (addressValue (Evm.caller h.evm))) h.evm := by
  have clean := caller_clean h.evm
  solcore_opcode Caller fuel 0 [nominalWord, guardedResult, guardedState, AddressClean, clean]

theorem changeOwner_framed (next : Word) (h : Heap) (owner : Evm.caller h.evm = h.evm.storage ownerSlot) :
    CallOutcome (applyFunction p ChangeOwner.instantiation [] [addressValue next]) h (.ok .unit)
      (Evm.sstore ownerSlot next h.evm) := by
  have caller := caller_law ext
  have clean : AddressClean (h.evm.storage ownerSlot) := owner ▸ caller_clean h.evm
  solcore_run ChangeOwner [guardedResult, guardedState, AddressClean, clean, owner]

theorem changeOwner_returns (next : Word) (s : Evm.State) (owner : Evm.caller s = s.storage ownerSlot) :
    Returns p (ChangeOwner.body p) [] [addressValue next] s .unit (Evm.sstore ownerSlot next s) := by
  apply returns_of_outcome
  rintro ⟨cells,_⟩ rfl
  rw [← applyFunction_of_instance (ChangeOwner.instance_eq p ext)]
  exact ⟨_,changeOwner_framed ext next _ owner,rfl⟩

theorem getOwner_dirty_framed (h : Heap) (dirty : ¬ AddressClean (h.evm.storage ownerSlot)) :
    CallOutcome (applyFunction p GetOwner.instantiation [] []) h
      (.error (.fault (.halted (.revert (errorBytes dirtyAddress))))) (errorState dirtyAddress h.evm) := by
  solcore_run GetOwner [guardedResult, guardedState, AddressClean, dirty]

theorem getOwner_dirty (s : Evm.State) (dirty : ¬ AddressClean (s.storage ownerSlot)) :
    Reverts p (GetOwner.body p) [] [] s (errorBytes dirtyAddress) := by
  solcore_project GetOwner [getOwner_dirty_framed ext]

end

solcore_entry_frame getOwner_returns using getOwner_framed
solcore_entry_frame getOwner_dirty using getOwner_dirty_framed
solcore_entry_frame changeOwner_returns using changeOwner_framed

solcore_entry Token["getOwner"] using getOwner_returns as getOwner_entry
solcore_entry Token["getOwner"] using getOwner_dirty as getOwner_dirty_entry
solcore_entry Token["changeOwner"] using changeOwner_returns as changeOwner_entry

solcore_entry_rejects Token["changeOwner"] short as changeOwner_rejects_short

/-- error: getOwner takes no argument, so no calldata with its selector is shorter than its head -/
#guard_msgs in
solcore_entry_rejects Token["getOwner"] short as getOwner_rejects_short

local notation "AtRuntime" => EntryOutputs Sol.Main.program (Token.Runtime.body Sol.Main.program) [] []

example (s : Evm.State) (clean : AddressClean (s.storage ownerSlot))
    (wire : s.call.calldata = callBytes Token.Methods.getOwner.word [])
    (zero : Evm.callvalue s = Word.zero) :
    AtRuntime s (Evm.wordBytes (s.storage ownerSlot)) (wordEncoded (entryMemory s) (s.storage ownerSlot)) :=
  getOwner_entry s clean wire zero

example (next : Word) (s : Evm.State) (owner : Evm.caller s = s.storage ownerSlot)
    (wire : s.call.calldata = callBytes Token.Methods.changeOwner.word [next])
    (zero : Evm.callvalue s = Word.zero) (clean : AddressClean next) :
    AtRuntime s [] (unitEncoded (Evm.sstore ownerSlot next (entryMemory s))) :=
  changeOwner_entry next s owner wire zero clean

example (s : Evm.State) (fits : s.call.calldata.length < Core.wordModulus)
    (header : s.call.calldata.take 4 = Token.Methods.changeOwner.wire)
    (zero : Evm.callvalue s = Word.zero) (short : s.call.calldata.length < 36) :
    EntryRevertsExact Sol.Main.program (Token.Runtime.body Sol.Main.program) [] [] s (errorBytes truncatedSelector) :=
  changeOwner_rejects_short (s := s) (fits := fits) (header := header) (zero := zero) (short := short)

-- Both methods ignore the bytes past the head.
example (s : Evm.State) (fits : s.call.calldata.length < Core.wordModulus)
    (header : s.call.calldata.take 4 = Token.Methods.changeOwner.wire)
    (zero : Evm.callvalue s = Word.zero) (longer : 36 < s.call.calldata.length)
    (clean0 : AddressClean (wordAt s 4)) (owner : Evm.caller s = s.storage ownerSlot) :
    AtRuntime s [] (unitEncoded (Evm.sstore ownerSlot (wordAt s 4) (entryMemory s))) :=
  changeOwner_entry.reads s fits header zero (Nat.le_of_lt longer) clean0 owner

example (s : Evm.State) (fits : s.call.calldata.length < Core.wordModulus)
    (header : s.call.calldata.take 4 = Token.Methods.getOwner.wire)
    (zero : Evm.callvalue s = Word.zero) (dirty : ¬ AddressClean (s.storage ownerSlot)) :
    EntryRevertsExact Sol.Main.program (Token.Runtime.body Sol.Main.program) [] [] s (errorBytes dirtyAddress) :=
  getOwner_dirty_entry.reads s fits header zero dirty

-- `solcore_entry_apply` closes the same statements from the method theorems.
example (s : Evm.State) (clean : AddressClean (s.storage ownerSlot))
    (wire : s.call.calldata = callBytes Token.Methods.getOwner.word [])
    (zero : Evm.callvalue s = Word.zero) :
    AtRuntime s (Evm.wordBytes (s.storage ownerSlot)) (wordEncoded (entryMemory s) (s.storage ownerSlot)) := by
  solcore_entry_apply Token["getOwner"] using getOwner_returns

example (next : Word) (s : Evm.State) (owner : Evm.caller s = s.storage ownerSlot)
    (wire : s.call.calldata = callBytes Token.Methods.changeOwner.word [next])
    (zero : Evm.callvalue s = Word.zero) (arg : AddressClean next) :
    AtRuntime s [] (unitEncoded (Evm.sstore ownerSlot next (entryMemory s))) := by
  solcore_entry_apply Token["changeOwner"] using changeOwner_returns

/-- An unused `AddressClean` premise over another word, after the one the goal needs:
`solcore_entry_apply` matches each premise up to reducible unfolding first. A plain `assumption`
tries `_other` against `AddressClean (s.storage ownerSlot)` and reaches the recursion limit. -/
example (s : Evm.State) (w : Word) (clean : AddressClean (s.storage ownerSlot))
    (_other : AddressClean w)
    (wire : s.call.calldata = callBytes Token.Methods.getOwner.word [])
    (zero : Evm.callvalue s = Word.zero) :
    AtRuntime s (Evm.wordBytes (s.storage ownerSlot)) (wordEncoded (entryMemory s) (s.storage ownerSlot)) := by
  solcore_entry_apply Token["getOwner"] using getOwner_returns

end Solcore.Prove.StdProofsTest.Ownable
