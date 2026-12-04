import Main.Fields

open Solcore Solcore.Prove

namespace MiniERC20
open StdLaws SourceSemantics Dynamic Eval
open Core (Word)

def allowanceSlot (owner spender : Word) : Word :=
  mapSlot (mapSlot allowancesSlot owner) spender

/-- The six field positions are determined by the loaded size methods. The allowance mapping
starts at slot five. Both mapping lookups use the first 64 bytes of scratch memory. -/
def afterApprove (s : Evm.State) (owner spender amount : Word) : Evm.State :=
  Evm.sstore (allowanceSlot owner spender) amount
    (hashMemory (mapSlot allowancesSlot owner) spender
      (hashMemory allowancesSlot owner s))

def balanceSlot (account : Word) := mapSlot balancesSlot account

def owner (s : Evm.State) := s.storage ownerSlot
def totalSupply (s : Evm.State) := s.storage supplySlot
def balanceOf (s : Evm.State) (account : Word) := s.storage (balanceSlot account)
def allowanceOf (s : Evm.State) (src caller : Word) := s.storage (allowanceSlot src caller)

def afterMint (s : Evm.State) (amount : Word) : Evm.State :=
  Evm.sstore supplySlot ((totalSupply s).add amount)
    (Evm.sstore (balanceSlot (owner s)) ((balanceOf s (owner s)).add amount)
      (hashMemory balancesSlot (owner s) s))

/-- Write the source balance, then the destination balance. The last hash used the destination. -/
def afterTransfer (s : Evm.State) (src dst amount : Word) : Evm.State :=
  Evm.sstore (balanceSlot dst) ((balanceOf s dst).add amount)
    (Evm.sstore (balanceSlot src) ((balanceOf s src).sub amount) (hashMemory balancesSlot dst s))

/-- A finite allowance is spent before moving the balances. -/
def afterAllowed (s : Evm.State) (src dst caller amount : Word) : Evm.State :=
  Evm.sstore (balanceSlot dst) ((balanceOf s dst).add amount)
    (Evm.sstore (balanceSlot src) ((balanceOf s src).sub amount)
      (Evm.sstore (allowanceSlot src caller) ((allowanceOf s src caller).sub amount)
        (hashMemory balancesSlot dst s)))

theorem balanceOf_mint (s : Evm.State) (amount : Word) (slots : balanceSlot (owner s) ≠ supplySlot) :
    balanceOf (afterMint s amount) (owner s) = (balanceOf s (owner s)).add amount := by
  simp [afterMint, balanceOf, storage_other, slots, storage_same]

theorem supply_mint (s : Evm.State) (amount : Word) :
    totalSupply (afterMint s amount) = (totalSupply s).add amount := by
  simp [afterMint, totalSupply, storage_same]

theorem balances_transfer (s : Evm.State) (src dst amount : Word) (slots : balanceSlot src ≠ balanceSlot dst) :
    balanceOf (afterTransfer s src dst amount) src = (balanceOf s src).sub amount ∧
    balanceOf (afterTransfer s src dst amount) dst = (balanceOf s dst).add amount := by
  simp [afterTransfer, balanceOf, storage_other, slots, storage_same]

theorem balances_allowed (s : Evm.State) (src dst caller amount : Word) (slots : balanceSlot src ≠ balanceSlot dst) :
    balanceOf (afterAllowed s src dst caller amount) src = (balanceOf s src).sub amount ∧
    balanceOf (afterAllowed s src dst caller amount) dst = (balanceOf s dst).add amount := by
  simp [afterAllowed, balanceOf, storage_other, slots, storage_same]

theorem allowance_allowed (s : Evm.State) (src dst caller amount : Word)
    (srcSlot : allowanceSlot src caller ≠ balanceSlot src)
    (dstSlot : allowanceSlot src caller ≠ balanceSlot dst) :
    allowanceOf (afterAllowed s src dst caller amount) src caller = (allowanceOf s src caller).sub amount := by
  simp [afterAllowed, allowanceOf, storage_other, srcSlot, dstSlot, storage_same]

end MiniERC20
