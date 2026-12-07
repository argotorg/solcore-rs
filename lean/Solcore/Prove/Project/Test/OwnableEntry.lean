import Solcore.Prove.Project.Test.Ownable
import Solcore.Prove.Project.Entry.Command

namespace Solcore.Prove.Project.Test.Ownable
open StdLaws SourceSemantics Dynamic Eval Tactic.Test.SecondContract
open Core (Word)

solcore_prepare Sol.Ownable.main.Ownable.contract["changeOwner"] as ChangeOwner
solcore_prepare Sol.Ownable.main.caller.definition as Caller

section
variable {p : Program} (ext : Sol.Ownable.program.Extends p)
include ext

private theorem caller_law (h : Heap) : CallOutcome (applyFunction p Caller.instantiation [] []) h
    (.ok (addressValue (Evm.caller h.evm))) h.evm := by
  solcore_opcode Caller at 0 [wrapped]

theorem getOwner_framed (h : Heap) :
    CallOutcome (applyFunction p GetOwner.instantiation [] []) h (.ok (addressValue (h.evm.storage ownerSlot))) h.evm := by
  solcore_run GetOwner

theorem changeOwner_framed (next : Word) (h : Heap) (owner : Evm.caller h.evm = h.evm.storage ownerSlot) :
    CallOutcome (applyFunction p ChangeOwner.instantiation [] [addressValue next]) h (.ok .unit)
      (Evm.sstore ownerSlot next h.evm) := by
  have caller := caller_law ext
  solcore_run ChangeOwner [owner]

theorem changeOwner_returns (next : Word) (s : Evm.State) (owner : Evm.caller s = s.storage ownerSlot) :
    Returns p (ChangeOwner.body p) [] [addressValue next] s .unit (Evm.sstore ownerSlot next s) := by
  apply returns_of_outcome
  rintro ⟨cells,_⟩ rfl
  rw [← applyFunction_of_instance (ChangeOwner.instance_eq p ext)]
  exact ⟨_,changeOwner_framed ext next _ owner,rfl⟩

end

solcore_entry_frame getOwner_returns using getOwner_framed
solcore_entry_frame changeOwner_returns using changeOwner_framed

solcore_entry Token["getOwner"] using getOwner_returns as getOwner_entry
solcore_entry Token["changeOwner"] using changeOwner_returns as changeOwner_entry

local notation "AtRuntime" => EntryOutputs Sol.Ownable.program (Token.Runtime.body Sol.Ownable.program) [] []

example (s : Evm.State) (wire : s.call.calldata = callBytes Token.Methods.getOwner.word [])
    (zero : Evm.callvalue s = Word.zero) :
    AtRuntime s (Evm.wordBytes (s.storage ownerSlot)) (wordEncoded (entryMemory s) (s.storage ownerSlot)) :=
  getOwner_entry s wire zero

example (next : Word) (s : Evm.State) (owner : Evm.caller s = s.storage ownerSlot)
    (wire : s.call.calldata = callBytes Token.Methods.changeOwner.word [next])
    (zero : Evm.callvalue s = Word.zero) (clean : cleanAddress next) :
    AtRuntime s [] (unitEncoded (Evm.sstore ownerSlot next (entryMemory s))) :=
  changeOwner_entry next s owner wire zero clean

end Solcore.Prove.Project.Test.Ownable
