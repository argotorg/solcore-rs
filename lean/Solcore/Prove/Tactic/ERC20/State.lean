import Solcore.Prove.Tactic.ERC20.Model

namespace Solcore.Prove.Tactic.ERC20
open Core (Word)

def ownerSlot := Word.ofNatModulo 1
def supplySlot := Word.ofNatModulo 3
def balancesSlot := Word.ofNatModulo 4
def balanceSlot (account : Word) := mapSlot balancesSlot account

def owner (s : Evm.State) := s.storage ownerSlot
def totalSupply (s : Evm.State) := s.storage supplySlot
def balanceOf (s : Evm.State) (account : Word) := s.storage (balanceSlot account)
def allowanceOf (s : Evm.State) (src caller : Word) := s.storage (allowanceSlot src caller)

/-- The last mapping hash overwrites the same 64 bytes as all its predecessors. -/
@[solcore_eval] theorem hashMemory_last (a b c d : Word) (s : Evm.State) :
    hashMemory a b (hashMemory c d s) = hashMemory a b s := by
  have mem : Evm.writeWord (Evm.writeWord (hashMemory c d s).memory 0 a) 32 b =
      Evm.writeWord (Evm.writeWord s.memory 0 a) 32 b := by
    funext i
    by_cases lo : i < 32 <;> by_cases hi : i < 64 <;>
      simp [hashMemory, Evm.writeWord, Evm.writeBytes, Nat.le_of_not_gt, *]
  unfold hashMemory at mem ⊢
  simp only [mem, Nat.max_assoc, Nat.max_self]

@[solcore_eval] theorem hashMemory_sstore (a b k v : Word) (s : Evm.State) :
    hashMemory a b (Evm.sstore k v s) = Evm.sstore k v (hashMemory a b s) := rfl

@[solcore_eval] theorem storage_hashMemory (a b : Word) (s : Evm.State) :
    (hashMemory a b s).storage = s.storage := rfl

@[solcore_eval] theorem caller_hashMemory (a b : Word) (s : Evm.State) :
    Evm.caller (hashMemory a b s) = Evm.caller s := rfl

@[solcore_eval] theorem storage_same (k v : Word) (s : Evm.State) :
    (Evm.sstore k v s).storage k = v := Evm.sload_sstore_same k v s

@[solcore_eval] theorem storage_other (k other v : Word) (s : Evm.State) (diff : other ≠ k) :
    (Evm.sstore k v s).storage other = s.storage other :=
  Evm.sload_sstore_other k other v s diff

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

end Solcore.Prove.Tactic.ERC20
