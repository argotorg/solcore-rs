import StdProofs
import Sol.Main

/-! workshop-solution's token, the modules `Token`, `events` and `ownable` of `Sol.Main`, proved
with std's laws and the laws `solcore_storage_derived` gives for `Ownable`'s derived storage impls.
Every method calls `apply` with one `Change`. `apply`'s `Transfer` and `Burn` arms check the
balance with `require(cond, "insufficient balance")`, and each arm logs `Transfer` through
`logTransfer` and `events.emitTransfer`. `mint` and `transferOwnership` load the `ownable` field
by its derived `CanStore.load`, with `AddressClean` of its slot as the premise, and call
`requireOwner`, whose `require` writes "not the owner" on its success path too. Each law and method
theorem is one `solcore_run` with definitions and facts, and `FreeMemory s 64` is the only memory
premise. -/

namespace Solcore.Prove.DerivedTest.Token
open StdLaws SourceSemantics Dynamic Eval
open Core (Word)
open Tactic (stringAllocation nominalWord)

solcore_storage_derived Sol.Main.ownable.Ownable as Own

solcore_field Sol.Main.Token.Token.contract["ownable"] as OwnableField, ownableSlot
solcore_field Sol.Main.Token.Token.contract["balances"] as Balances, balancesSlot
solcore_field Sol.Main.Token.Token.contract["supply"] as Supply, supplySlot
solcore_prepare Sol.Main.Token.topic.definition as Topic
solcore_prepare Sol.Main.events.emitTransfer.definition as EmitTransfer
solcore_prepare Sol.Main.Token.logTransfer.definition as LogTransfer
solcore_prepare Sol.Main.ownable.requireOwner.definition as RequireOwner
solcore_prepare Sol.Main.ownable.transferred.definition as Transferred
solcore_prepare Sol.Main.Token.Token.contract["apply"] as Apply
solcore_prepare Sol.Main.Token.Token.contract["transfer"] as Transfer
solcore_prepare Sol.Main.Token.Token.contract["burn"] as Burn
solcore_prepare Sol.Main.Token.Token.contract["mint"] as Mint
solcore_prepare Sol.Main.Token.Token.contract["transferOwnership"] as TransferOwnership

/-- The owner word the `ownable` field holds. -/
def ownerOf (s : Evm.State) := s.storage ownableSlot
def balanceSlot (account : Word) := mapSlot balancesSlot account
def balanceOf (s : Evm.State) (account : Word) := s.storage (balanceSlot account)
def supplyOf (s : Evm.State) := s.storage supplySlot

/-- "insufficient balance". -/
def insufficient : Evm.Bytes :=
  [105, 110, 115, 117, 102, 102, 105, 99, 105, 101, 110, 116, 32, 98, 97, 108, 97, 110, 99, 101]

/-- "not the owner". -/
def notOwner : Evm.Bytes := [110, 111, 116, 32, 116, 104, 101, 32, 111, 119, 110, 101, 114]

/-- keccak256("Transfer(address,address,uint256)"), ERC-20's `Transfer` topic. The run computes
it from the bytes that `topic` hashes. -/
def transferTopic : Word :=
  Word.ofNatModulo 0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef

/-! The `Change` values the methods pass to `apply`. -/

noncomputable abbrev changeTy : TypeSystem.Ty := .constructor (.declaration Sol.Main.Token.Change.id)

/-- `Change.Mint(to)`. -/
noncomputable abbrev mintChange (to : Word) : Value :=
  .constructed ⟨⟨Sol.Main.Token.Change.id, 0⟩, [], [addressTy], changeTy⟩ [addressValue to]

/-- `Change.Transfer(from, to)`. -/
noncomputable abbrev transferChange (sender to : Word) : Value :=
  .constructed ⟨⟨Sol.Main.Token.Change.id, 1⟩, [], [addressTy, addressTy], changeTy⟩
    [addressValue sender, addressValue to]

/-- `Change.Burn(from)`. -/
noncomputable abbrev burnChange (sender : Word) : Value :=
  .constructed ⟨⟨Sol.Main.Token.Change.id, 2⟩, [], [addressTy], changeTy⟩ [addressValue sender]

/-! Final states. -/

/-- `emitTransfer`'s log: the amount at word 0, then `log3` of that word with the three topics. -/
def logged (s : Evm.State) (topic sender to amount : Word) : Evm.State :=
  { s with
    memory := Evm.writeWord s.memory 0 amount
    memorySize := max s.memorySize 32
    logs := s.logs ++ [⟨[topic, sender, to], Evm.wordBytes amount⟩] }

/-- The recipient's balance, then the supply, over the recipient's mapping hash, then the log
from address 0. No message. -/
def afterMint (s : Evm.State) (to amount : Word) : Evm.State :=
  logged (Evm.sstore supplySlot ((supplyOf s).add amount)
      (Evm.sstore (balanceSlot to) ((balanceOf s to).add amount) (hashMemory balancesSlot to s)))
    transferTopic Word.zero to amount

/-- "insufficient balance" at the free pointer, over the sender's and then the recipient's
balance write (the last mapping hash used the recipient), then the log. -/
def afterTransfer (s : Evm.State) (sender to amount : Word) : Evm.State :=
  logged (stringAllocation insufficient (freePtr s)
      (Evm.sstore (balanceSlot to) ((balanceOf s to).add amount)
        (Evm.sstore (balanceSlot sender) ((balanceOf s sender).sub amount)
          (hashMemory balancesSlot to s))))
    transferTopic sender to amount

/-- "insufficient balance" at the free pointer, over the sender's balance write and then the
supply's, then the log to address 0. -/
def afterBurn (s : Evm.State) (sender amount : Word) : Evm.State :=
  logged (stringAllocation insufficient (freePtr s)
      (Evm.sstore supplySlot ((supplyOf s).sub amount)
        (Evm.sstore (balanceSlot sender) ((balanceOf s sender).sub amount)
          (hashMemory balancesSlot sender s))))
    transferTopic sender Word.zero amount

/-- `mint` by the owner: "not the owner" at the free pointer from `requireOwner`'s success path,
over `apply`'s two writes, then the log from address 0. -/
def afterOwnerMint (s : Evm.State) (to amount : Word) : Evm.State :=
  logged (stringAllocation notOwner (freePtr s)
      (Evm.sstore supplySlot ((supplyOf s).add amount)
        (Evm.sstore (balanceSlot to) ((balanceOf s to).add amount) (hashMemory balancesSlot to s))))
    transferTopic Word.zero to amount

/-- The state a short balance's revert leaves: the message over the sender's mapping hash. -/
def lowState (s : Evm.State) (sender : Word) : Evm.State :=
  messageState (freePtr s) insufficient
    (stringAllocation insufficient (freePtr s) (hashMemory balancesSlot sender s))

/-- The state `requireOwner`'s revert leaves: "not the owner" at the free pointer. -/
def notOwnerState (s : Evm.State) : Evm.State :=
  messageState (freePtr s) notOwner (stringAllocation notOwner (freePtr s) s)

section
variable {p : Program} (ext : Sol.Main.program.Extends p)
include ext

/-! The contract's own functions, one law per outcome. A method's run uses them as callee laws. -/

/-- `topic` hashes its string with std's `keccakLit` and wraps the word. -/
@[solcore_law] theorem topic_law (bs : Evm.Bytes) (h : Heap) :
    CallOutcome (applyFunction p Topic.instantiation [] [.string bs]) h
      (.ok (RepBytes32.encode (Evm.hashBytes bs))) h.evm := by
  solcore_run Topic [RepBytes32.encode, nominalWord]

@[solcore_law] theorem emitTransfer_law (topic sender to amount : Word) (h : Heap) :
    CallOutcome (applyFunction p EmitTransfer.instantiation []
      [RepBytes32.encode topic, addressValue sender, addressValue to, uintValue amount]) h
      (.ok .unit) (logged h.evm topic sender to amount) := by
  solcore_run EmitTransfer [logged]

@[solcore_law] theorem logTransfer_law (sender to amount : Word) (h : Heap) :
    CallOutcome (applyFunction p LogTransfer.instantiation []
      [addressValue sender, addressValue to, uintValue amount]) h
      (.ok .unit) (logged h.evm transferTopic sender to amount) := by
  solcore_run LogTransfer [transferTopic]

/-- The owner passes `requireOwner`, which leaves "not the owner" allocated. -/
@[solcore_law] theorem requireOwner_owner (w : Word) (h : Heap) (owner : Evm.caller h.evm = w)
    [FreeMemory h.evm 64] :
    CallOutcome (applyFunction p RequireOwner.instantiation [] [Own.Ownable (addressValue w)]) h
      (.ok .unit) (stringAllocation notOwner (freePtr h.evm) h.evm) := by
  subst w
  solcore_run RequireOwner [notOwner]

@[solcore_law] theorem requireOwner_other (w : Word) (h : Heap) (other : Evm.caller h.evm ≠ w)
    [FreeMemory h.evm 64] :
    CallOutcome (applyFunction p RequireOwner.instantiation [] [Own.Ownable (addressValue w)]) h
      (.error (.fault (.halted (.revert notOwner)))) (notOwnerState h.evm) := by
  solcore_run RequireOwner [notOwnerState, notOwner, other]

@[solcore_law] theorem transferred_other (w to : Word) (h : Heap) (other : Evm.caller h.evm ≠ w)
    [FreeMemory h.evm 64] :
    CallOutcome (applyFunction p Transferred.instantiation [] [Own.Ownable (addressValue w), addressValue to]) h
      (.error (.fault (.halted (.revert notOwner)))) (notOwnerState h.evm) := by
  solcore_run Transferred [other]

@[solcore_law] theorem apply_mint (to amount : Word) (h : Heap) (apart : balanceSlot to ≠ supplySlot)
    (bal : AddFits (balanceOf h.evm to) amount) (supply : AddFits (supplyOf h.evm) amount) :
    CallOutcome (applyFunction p Apply.instantiation [] [mintChange to, uintValue amount]) h
      (.ok .unit) (afterMint h.evm to amount) := by
  have distinct := Ne.symm apart
  simp only [balanceOf, balanceSlot, supplyOf] at distinct bal supply
  have zero : AddressClean Word.zero := by decide
  solcore_run Apply [afterMint, balanceOf, balanceSlot, supplyOf, StdLaws.checkedResult, checkedState,
    guardedResult, guardedState, AddressClean, zero, bal, supply]

@[solcore_law] theorem apply_transfer (sender to amount : Word) (h : Heap)
    (apart : balanceSlot sender ≠ balanceSlot to) (bal : SubFits (balanceOf h.evm sender) amount)
    (room : AddFits (balanceOf h.evm to) amount) [FreeMemory h.evm 64] :
    CallOutcome (applyFunction p Apply.instantiation [] [transferChange sender to, uintValue amount]) h
      (.ok .unit) (afterTransfer h.evm sender to amount) := by
  have distinct := Ne.symm apart
  simp only [balanceOf, balanceSlot] at distinct bal room
  solcore_run Apply [afterTransfer, balanceOf, balanceSlot, insufficient, StdLaws.checkedResult, checkedState,
    bal, room]

@[solcore_law] theorem apply_transfer_low (sender to amount : Word) (h : Heap)
    (low : ¬ amount ≤ balanceOf h.evm sender) [FreeMemory h.evm 64] :
    CallOutcome (applyFunction p Apply.instantiation [] [transferChange sender to, uintValue amount]) h
      (.error (.fault (.halted (.revert insufficient)))) (lowState h.evm sender) := by
  simp only [balanceOf, balanceSlot] at low
  solcore_run Apply [lowState, insufficient, low]

@[solcore_law] theorem apply_burn (sender amount : Word) (h : Heap) (apart : balanceSlot sender ≠ supplySlot)
    (bal : SubFits (balanceOf h.evm sender) amount) (supply : SubFits (supplyOf h.evm) amount)
    [FreeMemory h.evm 64] :
    CallOutcome (applyFunction p Apply.instantiation [] [burnChange sender, uintValue amount]) h
      (.ok .unit) (afterBurn h.evm sender amount) := by
  have distinct := Ne.symm apart
  simp only [balanceOf, balanceSlot, supplyOf] at distinct bal supply
  have zero : AddressClean Word.zero := by decide
  solcore_run Apply [afterBurn, balanceOf, balanceSlot, supplyOf, insufficient, StdLaws.checkedResult,
    checkedState, guardedResult, guardedState, AddressClean, zero, bal, supply]

@[solcore_law] theorem apply_burn_low (sender amount : Word) (h : Heap)
    (low : ¬ amount ≤ balanceOf h.evm sender) [FreeMemory h.evm 64] :
    CallOutcome (applyFunction p Apply.instantiation [] [burnChange sender, uintValue amount]) h
      (.error (.fault (.halted (.revert insufficient)))) (lowState h.evm sender) := by
  simp only [balanceOf, balanceSlot] at low
  solcore_run Apply [lowState, insufficient, low]

/-! The methods. -/

/-- The sender's balance covers the amount and the recipient's has room for it: both balances
move and `Transfer` is logged, with "insufficient balance" allocated. -/
theorem transfer_returns (to amount : Word) (s : Evm.State)
    (apart : balanceSlot (Evm.caller s) ≠ balanceSlot to) (bal : SubFits (balanceOf s (Evm.caller s)) amount)
    (room : AddFits (balanceOf s to) amount) [FreeMemory s 64] :
    Returns p (Transfer.body p) [] [addressValue to, uintValue amount] s .unit
      (afterTransfer s (Evm.caller s) to amount) := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run Transfer [apart, bal, room]

/-- A sender's balance below the amount reverts with "insufficient balance"'s bytes. -/
theorem transfer_low (to amount : Word) (s : Evm.State) (low : balanceOf s (Evm.caller s) < amount)
    [FreeMemory s 64] :
    Reverts p (Transfer.body p) [] [addressValue to, uintValue amount] s insufficient := by
  apply reverts_of_found_fault
  intro h start
  subst s
  have lacks := Fin.not_le.mpr low
  solcore_run Transfer [lacks]

/-- The sender's balance and the supply both cover the amount: both are lowered and `Transfer`
to address 0 is logged, with "insufficient balance" allocated. -/
theorem burn_returns (amount : Word) (s : Evm.State) (apart : balanceSlot (Evm.caller s) ≠ supplySlot)
    (bal : SubFits (balanceOf s (Evm.caller s)) amount) (supply : SubFits (supplyOf s) amount)
    [FreeMemory s 64] :
    Returns p (Burn.body p) [] [uintValue amount] s .unit (afterBurn s (Evm.caller s) amount) := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run Burn [apart, bal, supply]

/-- A sender's balance below the amount reverts with "insufficient balance"'s bytes. -/
theorem burn_low (amount : Word) (s : Evm.State) (low : balanceOf s (Evm.caller s) < amount)
    [FreeMemory s 64] :
    Reverts p (Burn.body p) [] [uintValue amount] s insufficient := by
  apply reverts_of_found_fault
  intro h start
  subst s
  have lacks := Fin.not_le.mpr low
  solcore_run Burn [lacks]

/-- The owner mints when both additions fit: the recipient's balance and the supply rise and
`Transfer` from address 0 is logged, with "not the owner" allocated. -/
theorem mint_owner (to amount : Word) (s : Evm.State) (clean : AddressClean (ownerOf s))
    (owner : Evm.caller s = ownerOf s) (apart : balanceSlot to ≠ supplySlot)
    (bal : AddFits (balanceOf s to) amount) (supply : AddFits (supplyOf s) amount) [FreeMemory s 64] :
    Returns p (Mint.body p) [] [addressValue to, uintValue amount] s .unit (afterOwnerMint s to amount) := by
  -- solcore_run's discharger does not simp callee laws' premises: those after requireOwner's allocation are restated.
  have bal' : AddFits (balanceOf (stringAllocation notOwner (freePtr s) s) to) amount := bal
  have supply' : AddFits (supplyOf (stringAllocation notOwner (freePtr s) s)) amount := supply
  apply returns_of_outcome
  intro h start
  subst s
  simp only [ownerOf] at clean owner
  solcore_run Mint [afterOwnerMint, afterMint, balanceOf, supplyOf, guardedResult, guardedState, AddressClean,
    clean, owner, apart, bal', supply']

/-- Anyone but the owner reverts `mint` with "not the owner"'s bytes. -/
theorem mint_other (to amount : Word) (s : Evm.State) (clean : AddressClean (ownerOf s))
    (other : Evm.caller s ≠ ownerOf s) [FreeMemory s 64] :
    Reverts p (Mint.body p) [] [addressValue to, uintValue amount] s notOwner := by
  apply reverts_of_found_fault
  intro h start
  subst s
  simp only [ownerOf] at clean other
  solcore_run Mint [guardedResult, guardedState, AddressClean, clean, other]

/-- Anyone but the owner reverts `transferOwnership` with "not the owner"'s bytes. -/
theorem transferOwnership_other (to : Word) (s : Evm.State) (clean : AddressClean (ownerOf s))
    (other : Evm.caller s ≠ ownerOf s) [FreeMemory s 64] :
    Reverts p (TransferOwnership.body p) [] [addressValue to] s notOwner := by
  apply reverts_of_found_fault
  intro h start
  subst s
  simp only [ownerOf] at clean other
  solcore_run TransferOwnership [guardedResult, guardedState, AddressClean, clean, other]

end

#print axioms Own.Load.law
#print axioms Own.Write.law
#print axioms Own.Store.law
#print axioms Own.Assign.law
#print axioms Own.To.law
#print axioms Own.From.law
#print axioms Own.Size.law
#print axioms topic_law
#print axioms emitTransfer_law
#print axioms logTransfer_law
#print axioms requireOwner_owner
#print axioms requireOwner_other
#print axioms transferred_other
#print axioms apply_mint
#print axioms apply_transfer
#print axioms apply_transfer_low
#print axioms apply_burn
#print axioms apply_burn_low
#print axioms transfer_returns
#print axioms transfer_low
#print axioms burn_returns
#print axioms burn_low
#print axioms mint_owner
#print axioms mint_other
#print axioms transferOwnership_other

end Solcore.Prove.DerivedTest.Token
