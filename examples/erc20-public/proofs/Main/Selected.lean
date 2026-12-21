import Main.Run
import Main.Surface
import Main.Entry
import StdProofs.ABI.Selected

/-! The selected do_exec call, after the runtime has initialized its free pointer. -/
open Solcore Solcore.Prove
namespace MiniERC20
open StdLaws SourceSemantics Dynamic Eval
open Core (Word)

theorem approve_freePtr (s : Evm.State) (c a v : Word) : freePtr (afterApprove s c a v) = freePtr s := by
  simp only [afterApprove, freePtr_sstore, freePtr_hashMemory]

theorem mint_freePtr (s : Evm.State) (v : Word) : freePtr (afterMint s v) = freePtr s := by
  simp only [afterMint, freePtr_sstore, freePtr_hashMemory]

theorem transfer_freePtr (s : Evm.State) (src dst v : Word) : freePtr (afterTransfer s src dst v) = freePtr s := by
  simp only [afterTransfer, freePtr_sstore, freePtr_hashMemory]

theorem allowed_freePtr (s : Evm.State) (src dst c v : Word) : freePtr (afterAllowed s src dst c v) = freePtr s := by
  simp only [afterAllowed, freePtr_sstore, freePtr_hashMemory]

theorem run_freePtr (s : Evm.State) : freePtr (afterRun s) = freePtr s := by
  simp only [afterRun, freePtr_hashMemory, runMoved, allowed_freePtr, runFunded, approve_freePtr,
    runMinted, mint_freePtr, initialized, freePtr_sstore]

local notation "mintFn" => (GlobalFunction.mk Mint.instantiation [])
local notation "transferFn" => (GlobalFunction.mk Transfer.instantiation [])
local notation "approveFn" => (GlobalFunction.mk Approve.instantiation [])
local notation "runFn" => (GlobalFunction.mk Run.instantiation [])
local notation "one" => flagWord true

variable {p : Program} (ext : Sol.Main.program.Extends p) (args rets : Value) (s : Evm.State)
include ext

theorem mint_selected (v : Word) (wire : s.call.calldata = callBytes (Word.ofNatModulo 0xa0712d68) [v])
    (clean : AddressClean (owner s)) (slots : balanceSlot (owner s) ≠ supplySlot) (bal : AddFits (balanceOf s (owner s)) v)
    (supply : AddFits (totalSupply s) v) :
    SelectedOutput (invokeBody p (ERC20.Methods.mint.Codec.body p) ERC20.Methods.mint.Codec.evidence [args,rets,.global mintFn])
      (entryMemory s) [] (unitEncoded (afterMint (entryMemory s) v)) := by
  have std := Sol.Main.extends.trans ext
  apply (ERC20.Methods.mint.Codec.wire std mintFn args rets (entryMemory s) _ v wire).selectedOutput (Mint.instance_eq p ext)
    (mint_returns ext v (entryMemory s) clean slots bal supply)
    (fun cs => mint_framed ext ⟨cs,entryMemory s⟩ v clean slots bal supply)
  exact unitBuffer std (OutputSpace.of_guard (by rw [mint_freePtr, entryMemory_freePtr]) (.inl rfl))

theorem approve_selected (caller spender v : Word) (calledBy : Evm.caller s = caller)
    (wire : s.call.calldata = callBytes (Word.ofNatModulo 0x095ea7b3) [spender,v]) (clean : AddressClean spender) :
    SelectedOutput (invokeBody p (ERC20.Methods.approve.Codec.body p) ERC20.Methods.approve.Codec.evidence [args,rets,.global approveFn])
      (entryMemory s) (Evm.wordBytes one) (wordEncoded (afterApprove (entryMemory s) caller spender v) one) := by
  have std := Sol.Main.extends.trans ext
  apply (ERC20.Methods.approve.Codec.wire std approveFn args rets (entryMemory s) _ spender v wire clean).selectedOutput
    (Approve.instance_eq p ext) (approve_returns ext caller spender v (entryMemory s) calledBy)
  · subst caller
    exact fun cs => approve_framed ext spender v ⟨cs,entryMemory s⟩
  apply boolBuffer std true
  change OutputSpace 64 (afterApprove (entryMemory s) caller spender v)
  exact OutputSpace.of_guard (by rw [approve_freePtr, entryMemory_freePtr]) (.inr rfl)

theorem transferFrom_holder_selected (c dst v : Word) (calledBy : Evm.caller s = c)
    (wire : s.call.calldata = callBytes (Word.ofNatModulo 0x23b872dd) [c,dst,v])
    (cc : AddressClean c) (cd : AddressClean dst) (slots : balanceSlot c ≠ balanceSlot dst)
    (bal : SubFits (balanceOf s c) v) (room : AddFits (balanceOf s dst) v) :
    SelectedOutput (invokeBody p (ERC20.Methods.transferFrom.Codec.body p) ERC20.Methods.transferFrom.Codec.evidence [args,rets,.global transferFn])
      (entryMemory s) (Evm.wordBytes one) (wordEncoded (afterTransfer (entryMemory s) c dst v) one) := by
  have std := Sol.Main.extends.trans ext
  apply (ERC20.Methods.transferFrom.Codec.wire std transferFn args rets (entryMemory s) _ c dst v wire cc cd).selectedOutput
    (Transfer.instance_eq p ext) (transferFrom_holder ext c dst v (entryMemory s) calledBy slots bal room)
  · subst c
    exact fun cs => holder_framed ext dst v ⟨cs,entryMemory s⟩ slots bal room
  exact boolBuffer std true (OutputSpace.of_guard (by rw [transfer_freePtr, entryMemory_freePtr]) (.inr rfl))

theorem transferFrom_allowed_selected (src dst c v : Word) (calledBy : Evm.caller s = c)
    (wire : s.call.calldata = callBytes (Word.ofNatModulo 0x23b872dd) [src,dst,v])
    (cs : AddressClean src) (cd : AddressClean dst) (other : src ≠ c) (slots : balanceSlot src ≠ balanceSlot dst)
    (srcKey : allowanceSlot src c ≠ balanceSlot src) (dstKey : allowanceSlot src c ≠ balanceSlot dst)
    (finite : allowanceOf s src c ≠ Word.maximum) (allowed : SubFits (allowanceOf s src c) v)
    (bal : SubFits (balanceOf s src) v) (room : AddFits (balanceOf s dst) v) :
    SelectedOutput (invokeBody p (ERC20.Methods.transferFrom.Codec.body p) ERC20.Methods.transferFrom.Codec.evidence [args,rets,.global transferFn])
      (entryMemory s) (Evm.wordBytes one) (wordEncoded (afterAllowed (entryMemory s) src dst c v) one) := by
  have std := Sol.Main.extends.trans ext
  apply (ERC20.Methods.transferFrom.Codec.wire std transferFn args rets (entryMemory s) _ src dst v wire cs cd).selectedOutput
    (Transfer.instance_eq p ext) (transferFrom_allowed ext src dst c v (entryMemory s) calledBy
      other slots srcKey dstKey finite allowed bal room)
  · subst c
    exact fun cs => allowed_framed ext src dst v ⟨cs,entryMemory s⟩ other slots srcKey dstKey finite allowed bal room
  exact boolBuffer std true (OutputSpace.of_guard (by rw [allowed_freePtr, entryMemory_freePtr]) (.inr rfl))

theorem transferFrom_insufficient_selected (src dst v : Word)
    (wire : s.call.calldata = callBytes (Word.ofNatModulo 0x23b872dd) [src,dst,v])
    (cs : AddressClean src) (cd : AddressClean dst) (low : balanceOf s src < v) :
    SelectedRevert p (ERC20.Methods.transferFrom.Codec.body p) ERC20.Methods.transferFrom.Codec.evidence [args,rets,.global transferFn]
      (entryMemory s) (Evm.wordBytes insufficientBalance)
      (messageState insufficientBalance (hashMemory balancesSlot src (entryMemory s))) := by
  exact (ERC20.Methods.transferFrom.Codec.wire (Sol.Main.extends.trans ext) transferFn args rets (entryMemory s) _ src dst v wire cs cd).selectedRevert
    (Transfer.instance_eq p ext) (transferFrom_insufficient ext src dst v (entryMemory s) low)
    (fun cells => insufficient_framed ext src dst v ⟨cells,entryMemory s⟩ low)

omit ext in
/-- The entry's memory write does not reach the owner after the transfer. Unfolded, since `rfl` times out on
the nested states. -/
private theorem owner_runMoved_entry (s : Evm.State) : owner (runMoved (entryMemory s)) = owner (runMoved s) := by
  simp only [owner, runMoved, afterAllowed, runFunded, afterApprove, runMinted, afterMint, initialized,
    balanceOf, allowanceOf, totalSupply, Evm.sstore, hashMemory, entryMemory, UnitABI.storeAt, Evm.caller]

omit ext in
theorem RunConditions.enter {s : Evm.State} (c : RunConditions s) : RunConditions (entryMemory s) :=
  ⟨c.mintSlots, c.mintBalance, c.mintSupply, c.other, c.slots, c.sourceKey, c.destKey, c.finite, c.allowed,
    c.balance, c.room, c.mintedClean, c.fundedClean, by rw [owner_runMoved_entry]; exact c.movedClean⟩

theorem run_selected (wire : s.call.calldata = callBytes (Word.ofNatModulo 0xc0406226) [])
    (conditions : RunConditions s) :
    SelectedOutput (invokeBody p (ERC20.Methods.run.Codec.body p) ERC20.Methods.run.Codec.evidence [args,rets,.global runFn])
      (entryMemory s) (Evm.wordBytes (runResult (entryMemory s)))
      (wordEncoded (afterRun (entryMemory s)) (runResult (entryMemory s))) := by
  have std := Sol.Main.extends.trans ext
  apply (ERC20.Methods.run.Codec.wire std runFn args rets (entryMemory s) _ wire).selectedOutput (Run.instance_eq p ext)
    (run_returns ext (entryMemory s) conditions.enter) (run_framed ext (entryMemory s) conditions.enter)
  exact uintBuffer std _ (OutputSpace.of_guard (by rw [run_freePtr, entryMemory_freePtr]) (.inr rfl))

theorem run_selected_958 (wire : s.call.calldata = callBytes (Word.ofNatModulo 0xc0406226) [])
    (conditions : RunConditions s) (key : ownerSlot ≠ allowanceSlot (owner (runMinted s)) (Evm.caller s))
    (src : ownerSlot ≠ balanceSlot (owner (runFunded s))) (dst : ownerSlot ≠ balanceSlot (Evm.caller s)) :
    let result := Word.ofNatModulo 958
    SelectedOutput (invokeBody p (ERC20.Methods.run.Codec.body p) ERC20.Methods.run.Codec.evidence [args,rets,.global runFn])
      (entryMemory s) (Evm.wordBytes result) (wordEncoded (afterRun (entryMemory s)) result) := by
  simpa only [runResult_958 (entryMemory s) conditions.enter key src dst] using run_selected ext args rets s wire conditions

end MiniERC20

