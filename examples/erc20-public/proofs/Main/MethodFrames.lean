import Main.Regression

/-! Cell-prefix versions used when an enclosing source function rereads its locals. -/
open Solcore Solcore.Prove
namespace MiniERC20
open StdLaws SourceSemantics Dynamic Eval
open Core (Word)

variable {p : Program} (ext : Sol.Main.program.Extends p)
include ext

theorem approve_framed (spender amount : Word) (h : Heap) :
    CallOutcome (applyFunction p Approve.instantiation [] [addressValue spender,uintValue amount]) h (.ok (.bool true))
      (afterApprove h.evm (Evm.caller h.evm) spender amount) := by
  solcore_run Approve [afterApprove, allowanceSlot]

theorem holder_framed (dst amount : Word) (h : Heap) (slots : balanceSlot (Evm.caller h.evm) ≠ balanceSlot dst)
    (bal : SubFits (balanceOf h.evm (Evm.caller h.evm)) amount) (room : AddFits (balanceOf h.evm dst) amount) :
    CallOutcome (applyFunction p Transfer.instantiation []
      [addressValue (Evm.caller h.evm),addressValue dst,uintValue amount]) h
      (.ok (.bool true)) (afterTransfer h.evm (Evm.caller h.evm) dst amount) := by
  have distinct := Ne.symm slots
  simp only [balanceOf, balanceSlot] at distinct bal room
  solcore_run Transfer [afterTransfer, balanceOf, balanceSlot, StdLaws.checkedResult, checkedState, bal, room]

theorem insufficient_framed (src dst amount : Word) (h : Heap) (low : balanceOf h.evm src < amount) :
    CallOutcome (applyFunction p Transfer.instantiation [] [addressValue src,addressValue dst,uintValue amount]) h
      (.error (.fault (.halted (.revert (Evm.wordBytes insufficientBalance)))))
      (messageState insufficientBalance (hashMemory balancesSlot src h.evm)) := by
  have lacks := Fin.not_le.mpr low
  simp only [balanceOf, balanceSlot] at lacks
  solcore_run Transfer [insufficientBalance, lacks]

theorem mint_framed (h : Heap) (amount : Word) (clean : AddressClean (owner h.evm))
    (slots : balanceSlot (owner h.evm) ≠ supplySlot)
    (bal : AddFits (balanceOf h.evm (owner h.evm)) amount) (supply : AddFits (totalSupply h.evm) amount) :
    CallOutcome (applyFunction p Mint.instantiation [] [uintValue amount]) h (.ok .unit) (afterMint h.evm amount) := by
  have distinct := Ne.symm slots
  simp only [balanceOf, balanceSlot, owner, totalSupply] at bal supply distinct clean
  solcore_run Mint [afterMint, balanceSlot, balanceOf, owner, totalSupply, StdLaws.checkedResult, checkedState,
    guardedResult, guardedState, AddressClean, clean, bal, supply]

theorem allowed_framed (src dst amount : Word) (h : Heap) (other : src ≠ Evm.caller h.evm)
    (slots : balanceSlot src ≠ balanceSlot dst) (sourceKey : allowanceSlot src (Evm.caller h.evm) ≠ balanceSlot src)
    (destKey : allowanceSlot src (Evm.caller h.evm) ≠ balanceSlot dst)
    (finite : allowanceOf h.evm src (Evm.caller h.evm) ≠ Word.maximum)
    (allowed : SubFits (allowanceOf h.evm src (Evm.caller h.evm)) amount) (bal : SubFits (balanceOf h.evm src) amount)
    (room : AddFits (balanceOf h.evm dst) amount) :
    CallOutcome (applyFunction p Transfer.instantiation [] [addressValue src,addressValue dst,uintValue amount]) h
      (.ok (.bool true)) (afterAllowed h.evm src dst (Evm.caller h.evm) amount) := by
  have sd := Ne.symm slots
  have sa := Ne.symm sourceKey
  have da := Ne.symm destKey
  simp only [balanceOf, balanceSlot, allowanceOf, allowanceSlot] at sd sa da bal room finite allowed
  solcore_run Transfer [afterAllowed, balanceOf, balanceSlot, allowanceOf, allowanceSlot, StdLaws.checkedResult,
    checkedState, other, finite, allowed, bal, room]

end MiniERC20
