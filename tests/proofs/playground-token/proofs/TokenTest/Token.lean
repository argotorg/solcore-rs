import StdProofs
import Sol.Main

/-! The playground's workshop token, the module `Token` of `Sol.Main`, proved with std's laws.
Every method calls the contract's `apply` with one `Change`, and `apply`'s `Transfer` and `Burn`
arms check the balance with `require(cond, "insufficient balance")`. The message is written to
memory before `require` runs, so a returning path's final state holds its allocation on top, and
a failing one reverts with the message's bytes. Each law of `apply` and each method theorem is one
`solcore_run` with definitions and facts, and `FreeMemory s 64` is the only memory premise: no
std body is opened by hand. -/

namespace Solcore.Prove.TokenTest
open StdLaws SourceSemantics Dynamic Eval
open Core (Word)
open Tactic (stringAllocation)

solcore_field Sol.Main.Token.Token.contract["balances"] as Balances, balancesSlot
solcore_field Sol.Main.Token.Token.contract["supply"] as Supply, supplySlot
solcore_prepare Sol.Main.Token.Token.contract["apply"] as Apply
solcore_prepare Sol.Main.Token.Token.contract["transfer"] as Transfer
solcore_prepare Sol.Main.Token.Token.contract["burn"] as Burn
solcore_prepare Sol.Main.Token.Token.contract["mint"] as Mint

def balanceSlot (account : Word) := mapSlot balancesSlot account
def balanceOf (s : Evm.State) (account : Word) := s.storage (balanceSlot account)
def supplyOf (s : Evm.State) := s.storage supplySlot

/-- "insufficient balance". -/
def insufficient : Evm.Bytes :=
  [105, 110, 115, 117, 102, 102, 105, 99, 105, 101, 110, 116, 32, 98, 97, 108, 97, 110, 99, 101]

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

/-- Write the recipient's balance, then the supply, over the last mapping hash. No message. -/
def afterMint (s : Evm.State) (to amount : Word) : Evm.State :=
  Evm.sstore supplySlot ((supplyOf s).add amount)
    (Evm.sstore (balanceSlot to) ((balanceOf s to).add amount) (hashMemory balancesSlot to s))

/-- The message at the free pointer, over the sender's and then the recipient's balance write
(the last mapping hash used the recipient). -/
def afterTransfer (s : Evm.State) (sender to amount : Word) : Evm.State :=
  stringAllocation insufficient (freePtr s)
    (Evm.sstore (balanceSlot to) ((balanceOf s to).add amount)
      (Evm.sstore (balanceSlot sender) ((balanceOf s sender).sub amount)
        (hashMemory balancesSlot to s)))

/-- The message at the free pointer, over the sender's balance write and then the supply's. -/
def afterBurn (s : Evm.State) (sender amount : Word) : Evm.State :=
  stringAllocation insufficient (freePtr s)
    (Evm.sstore supplySlot ((supplyOf s).sub amount)
      (Evm.sstore (balanceSlot sender) ((balanceOf s sender).sub amount)
        (hashMemory balancesSlot sender s)))

/-- The state a short balance's revert leaves: the message over the sender's mapping hash. -/
def lowState (s : Evm.State) (sender : Word) : Evm.State :=
  messageState (freePtr s) insufficient
    (stringAllocation insufficient (freePtr s) (hashMemory balancesSlot sender s))

section
variable {p : Program} (ext : Sol.Main.program.Extends p)
include ext

/-! `apply`, one law per outcome of each arm. A method's run uses them as callee laws. -/

@[solcore_law] theorem apply_mint (to amount : Word) (h : Heap) (apart : balanceSlot to ≠ supplySlot)
    (bal : AddFits (balanceOf h.evm to) amount) (supply : AddFits (supplyOf h.evm) amount) :
    CallOutcome (applyFunction p Apply.instantiation [] [mintChange to, uintValue amount]) h
      (.ok .unit) (afterMint h.evm to amount) := by
  have distinct := Ne.symm apart
  simp only [balanceOf, balanceSlot, supplyOf] at distinct bal supply
  solcore_run Apply [afterMint, balanceOf, balanceSlot, supplyOf, StdLaws.checkedResult, checkedState,
    bal, supply]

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
  solcore_run Apply [afterBurn, balanceOf, balanceSlot, supplyOf, insufficient, StdLaws.checkedResult,
    checkedState, bal, supply]

@[solcore_law] theorem apply_burn_low (sender amount : Word) (h : Heap)
    (low : ¬ amount ≤ balanceOf h.evm sender) [FreeMemory h.evm 64] :
    CallOutcome (applyFunction p Apply.instantiation [] [burnChange sender, uintValue amount]) h
      (.error (.fault (.halted (.revert insufficient)))) (lowState h.evm sender) := by
  simp only [balanceOf, balanceSlot] at low
  solcore_run Apply [lowState, insufficient, low]

/-! The methods. -/

/-- The sender's balance covers the amount and the recipient's has room for it: both balances
move, under the message's allocation. -/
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

/-- The sender's balance and the supply both cover the amount: both are lowered, under the
message's allocation. -/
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

/-- Both additions fit: the recipient's balance and the supply rise, with no allocation. -/
theorem mint_returns (to amount : Word) (s : Evm.State) (apart : balanceSlot to ≠ supplySlot)
    (bal : AddFits (balanceOf s to) amount) (supply : AddFits (supplyOf s) amount) :
    Returns p (Mint.body p) [] [addressValue to, uintValue amount] s .unit (afterMint s to amount) := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run Mint [apart, bal, supply]

end

#print axioms apply_mint
#print axioms apply_transfer
#print axioms apply_transfer_low
#print axioms apply_burn
#print axioms apply_burn_low
#print axioms transfer_returns
#print axioms transfer_low
#print axioms burn_returns
#print axioms burn_low
#print axioms mint_returns

end Solcore.Prove.TokenTest
