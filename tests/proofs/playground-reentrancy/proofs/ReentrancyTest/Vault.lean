import StdProofs
import Sol.Main

/-! reentrancy's vault, the modules `Vault` and `reentrancy` of `Sol.Main`, proved with std's laws.
Every method passes a lambda to `withWriteLock` or `withReadLock`, which the prelude's `invoke`
applies (std's `invokeUnit_closure` and `invokeUint_closure`). A lock reads its own `slot` after the
closure returns, so each run opens the lock's body inline, as it does a method that a closure
calls; `totalOf`'s two nested reads go through `balanceOf_law` instead, because opening them twice
inline is deeper than a run may recurse. There is one lock, `balancesLock()`, at one transient slot,
`slotFor(balancesLock())`; its word is 0 when free, 1 during a write, and even while reads run.
`require` writes its message on the success path too, so a returning lock leaves its message
allocated. Each theorem is one `solcore_run` with definitions and facts, and `FreeMemory s n` is the
only memory premise, `n` the bytes the path's messages take. -/

namespace Solcore.Prove.ReentrancyTest.Vault
open StdLaws SourceSemantics Dynamic Eval
open Core (Word wordModulus)
open Tactic (stringAllocation)
open Evm.StringMemory (slots)

solcore_field Sol.Main.Vault.Vault.contract["balances"] as Balances, balancesSlot
solcore_prepare Sol.Main.Vault.balancesLock.definition as BalancesLock
solcore_prepare Sol.Main.reentrancy.slotFor.definition as SlotFor
solcore_prepare Sol.Main.reentrancy.withWriteLock.definition as WriteLockUnit at [.unit]
solcore_prepare Sol.Main.reentrancy.withWriteLock.definition as WriteLock at [uintTy]
solcore_prepare Sol.Main.reentrancy.withReadLock.definition as ReadLock at [uintTy]
solcore_prepare Sol.Main.Vault.Vault.contract["deposit"] as Deposit
solcore_prepare Sol.Main.Vault.Vault.contract["withdraw"] as Withdraw
solcore_prepare Sol.Main.Vault.Vault.contract["balanceOf"] as BalanceOf
solcore_prepare Sol.Main.Vault.Vault.contract["totalOf"] as TotalOf
solcore_prepare Sol.Main.Vault.Vault.contract["reenter"] as Reenter
solcore_prepare Sol.Main.Vault.Vault.contract["readDuringWrite"] as ReadDuringWrite

/-! ## The lock and the balances -/

/-- "vault.balancesLock". -/
def lockBytes : Evm.Bytes := [118, 97, 117, 108, 116, 46, 98, 97, 108, 97, 110, 99, 101, 115, 76, 111, 99, 107]
/-- "vault.reentrancy". -/
def namespaceBytes : Evm.Bytes := [118, 97, 117, 108, 116, 46, 114, 101, 101, 110, 116, 114, 97, 110, 99, 121]

/-- `balancesLock()`. -/
def lockId : Word := erc7201Slot lockBytes
def namespaceSlot : Word := erc7201Slot namespaceBytes
/-- The lock's transient slot, `slotFor(balancesLock())`, as `hash2` gives it. -/
abbrev lockSlot : Word := mapSlot namespaceSlot lockId
/-- The lock word. -/
def lockWord (s : Evm.State) : Word := s.transient lockSlot

/-- "already locked". -/
def alreadyLocked : Evm.Bytes := [97, 108, 114, 101, 97, 100, 121, 32, 108, 111, 99, 107, 101, 100]
/-- "write in progress". -/
def writeInProgress : Evm.Bytes :=
  [119, 114, 105, 116, 101, 32, 105, 110, 32, 112, 114, 111, 103, 114, 101, 115, 115]
/-- "insufficient balance". -/
def insufficient : Evm.Bytes :=
  [105, 110, 115, 117, 102, 102, 105, 99, 105, 101, 110, 116, 32, 98, 97, 108, 97, 110, 99, 101]

def balanceSlot (who : Word) : Word := mapSlot balancesSlot who
def balanceOf (s : Evm.State) (who : Word) : Word := s.storage (balanceSlot who)

/-! ## The lock word's arithmetic

`+` and `-` at `word` wrap, so a read lock gives its word back, and two more keep it even. -/

theorem add_two_sub_two (w : Word) : (w.add (Word.ofNatModulo 2)).sub (Word.ofNatModulo 2) = w := by
  unfold Word.add Word.sub
  rw [Fin.ext_iff, Fin.val_sub, Fin.val_add]
  simp only [Word.ofNatModulo, wordModulus]
  omega

theorem add_two_even (w : Word) (even : w.umod (Word.ofNatModulo 2) = Word.zero) :
    (w.add (Word.ofNatModulo 2)).umod (Word.ofNatModulo 2) = Word.zero := by
  have two : (Word.ofNatModulo 2).val = 2 := by decide
  have nz : (Word.ofNatModulo 2).val ≠ 0 := by rw [two]; decide
  revert even
  unfold Word.umod Word.add
  rw [ite_eq_right nz, ite_eq_right nz, Fin.ext_iff, Fin.ext_iff, Fin.val_mod, Fin.val_mod, Fin.val_add, two]
  simp only [Word.zero, wordModulus]
  omega

/-- A write in progress holds the lock. -/
theorem writing_held : Word.ofNatModulo 1 ≠ Word.zero := by decide
/-- A write in progress is odd. -/
theorem writing_odd : (Word.ofNatModulo 1).umod (Word.ofNatModulo 2) ≠ Word.zero := by decide

/-- A state's lock word `w`, which instance search finds through the writes a run makes, as
`Allocated` finds the free pointer: a law's premise on `w` is then one the run's facts state. -/
class LockAt (s : Evm.State) (w : outParam Word) : Prop where
  eq : s.transient lockSlot = w

instance (priority := low) LockAt.self (s : Evm.State) : LockAt s (s.transient lockSlot) := ⟨rfl⟩

instance LockAt.tstore (v : Word) (s : Evm.State) : LockAt (Evm.tstore lockSlot v s) v :=
  ⟨transient_same lockSlot v s⟩

instance LockAt.stringAllocation {s : Evm.State} {w : Word} [lock : LockAt s w] (bs : Evm.Bytes)
    (ptr : Word) : LockAt (stringAllocation bs ptr s) w :=
  ⟨(congrFun (transient_stringAllocation bs ptr s) lockSlot).trans lock.eq⟩

instance LockAt.hashMemory {s : Evm.State} {w : Word} [lock : LockAt s w] (a b : Word) :
    LockAt (hashMemory a b s) w :=
  ⟨(congrFun (transient_hashMemory a b s) lockSlot).trans lock.eq⟩

/-! ## The final states -/

/-- `deposit`: the caller's credit, the lock back at 0, and "already locked" allocated. -/
def afterDeposit (s : Evm.State) (amount : Word) : Evm.State :=
  stringAllocation alreadyLocked (freePtr s)
    (Evm.tstore lockSlot Word.zero
      (Evm.sstore (balanceSlot (Evm.caller s)) ((balanceOf s (Evm.caller s)).add amount)
        (hashMemory balancesSlot (Evm.caller s) s)))

/-- `withdraw`: the caller's debit, the lock back at 0, and both messages allocated. -/
def afterWithdraw (s : Evm.State) (amount : Word) : Evm.State :=
  stringAllocation insufficient (Word.ofNatModulo ((freePtr s).val + 64))
    (stringAllocation alreadyLocked (freePtr s)
      (Evm.tstore lockSlot Word.zero
        (Evm.sstore (balanceSlot (Evm.caller s)) ((balanceOf s (Evm.caller s)).sub amount)
          (hashMemory balancesSlot (Evm.caller s) s))))

/-- `balanceOf`: the lock word back at `w`, and "write in progress" allocated. -/
def afterBalanceOf (s : Evm.State) (who : Word) : Evm.State :=
  stringAllocation writeInProgress (freePtr s)
    (Evm.tstore lockSlot (lockWord s) (hashMemory balancesSlot who s))

/-- `totalOf`: the word back at `w`, and the three read locks' messages allocated. -/
def afterTotalOf (s : Evm.State) (b : Word) : Evm.State :=
  stringAllocation writeInProgress (Word.ofNatModulo ((freePtr s).val + 128))
    (stringAllocation writeInProgress (Word.ofNatModulo ((freePtr s).val + 64))
      (stringAllocation writeInProgress (freePtr s)
        (Evm.tstore lockSlot (lockWord s) (hashMemory balancesSlot b s))))

section
variable {p : Program} (ext : Sol.Main.program.Extends p)
include ext

/-! ## The laws -/

@[solcore_law] theorem balancesLock_law (h : Heap) :
    CallOutcome (applyFunction p BalancesLock.instantiation [] []) h (.ok (uintValue lockId)) h.evm := by
  solcore_run BalancesLock [lockId, lockBytes]

@[solcore_law] theorem slotFor_law (l : Word) (h : Heap) :
    CallOutcome (applyFunction p SlotFor.instantiation [] [uintValue l]) h
      (.ok (.word (mapSlot namespaceSlot l))) (hashMemory namespaceSlot l h.evm) := by
  solcore_run SlotFor [namespaceSlot, namespaceBytes]

/-- `balanceOf` called under a lock word `w` that is even, `c` bytes of messages above the method's
first free pointer: the stored balance, the word back at `w`, and the message allocated. The state
is as the run leaves it; a caller's run with `FreeMemory` on its own state folds it further. -/
@[solcore_law] theorem balanceOf_law (who : Word) (h : Heap) {w : Word} [lock : LockAt h.evm w]
    (even : w.umod (Word.ofNatModulo 2) = Word.zero)
    {t : Evm.State} {c n : Nat} [Allocated h.evm t c] [FreeMemory t n]
    (room : c + 32 * (1 + slots writeInProgress) ≤ n) :
    CallOutcome (applyFunction p BalanceOf.instantiation [] [addressValue who]) h
      (.ok (uintValue (h.evm.storage (balanceSlot who))))
      (Evm.tstore lockSlot w (hashMemory balancesSlot who
        (stringAllocation writeInProgress (freePtr h.evm)
          (Evm.tstore lockSlot (w.add (Word.ofNatModulo 2)) (hashMemory namespaceSlot lockId h.evm))))) := by
  have at_ := lock.eq
  have even2 := add_two_even _ even
  simp only [writeInProgress] at room
  solcore_run BalanceOf [ReadLock, at_, even, even2, add_two_sub_two, room, balanceSlot,
    writeInProgress]

/-! ## The methods -/

/-- The lock free and room for the credit: `deposit` credits the caller and releases the lock. -/
theorem deposit_returns (amount : Word) (s : Evm.State)
    (free : lockWord s = Word.zero)
    (room : AddFits (balanceOf s (Evm.caller s)) amount) [FreeMemory s 64] :
    Returns p (Deposit.body p) [] [uintValue amount] s .unit (afterDeposit s amount) := by
  apply returns_of_outcome
  intro h start
  subst s
  simp only [balanceOf, balanceSlot, lockWord] at room free
  solcore_run Deposit [WriteLockUnit, free, room, afterDeposit, balanceOf, balanceSlot,
    alreadyLocked, StdLaws.checkedResult, checkedState]

/-- The lock held: `deposit` reverts with "already locked". -/
theorem deposit_locked (amount : Word) (s : Evm.State)
    (held : lockWord s ≠ Word.zero) [FreeMemory s 64] :
    Reverts p (Deposit.body p) [] [uintValue amount] s alreadyLocked := by
  apply reverts_of_found_fault
  intro h start
  subst s
  simp only [lockWord] at held
  solcore_run Deposit [WriteLockUnit, held, alreadyLocked]

/-- The lock free and no room for the credit: the checked `+` reverts with the arithmetic panic. -/
theorem deposit_overflow (amount : Word) (s : Evm.State)
    (free : lockWord s = Word.zero)
    (over : ¬ AddFits (balanceOf s (Evm.caller s)) amount) [FreeMemory s 64] :
    Reverts p (Deposit.body p) [] [uintValue amount] s (panicBytes arithmeticCode) := by
  apply reverts_of_found_fault
  intro h start
  subst s
  simp only [balanceOf, balanceSlot, lockWord] at over free
  solcore_run Deposit [WriteLockUnit, free, over, alreadyLocked, StdLaws.checkedResult,
    checkedState]

/-- The lock free and the balance covering the amount: `withdraw` debits the caller, releases the
lock and returns the amount. -/
theorem withdraw_returns (amount : Word) (s : Evm.State)
    (free : lockWord s = Word.zero)
    (covers : amount ≤ balanceOf s (Evm.caller s)) [FreeMemory s 128] :
    Returns p (Withdraw.body p) [] [uintValue amount] s (uintValue amount) (afterWithdraw s amount) := by
  apply returns_of_outcome
  intro h start
  subst s
  simp only [balanceOf, balanceSlot, lockWord] at covers free
  solcore_run Withdraw [WriteLock, free, covers, afterWithdraw, balanceOf, balanceSlot,
    alreadyLocked, insufficient, StdLaws.checkedResult, checkedState]

/-- The lock free and the balance short: `withdraw` reverts with "insufficient balance". -/
theorem withdraw_short (amount : Word) (s : Evm.State)
    (free : lockWord s = Word.zero)
    (short : balanceOf s (Evm.caller s) < amount) [FreeMemory s 128] :
    Reverts p (Withdraw.body p) [] [uintValue amount] s insufficient := by
  apply reverts_of_found_fault
  intro h start
  subst s
  have lacks := Fin.not_le.mpr short
  simp only [balanceOf, balanceSlot, lockWord] at lacks free
  solcore_run Withdraw [WriteLock, free, lacks, alreadyLocked, insufficient]

/-- The lock held: `withdraw` reverts with "already locked". -/
theorem withdraw_locked (amount : Word) (s : Evm.State)
    (held : lockWord s ≠ Word.zero) [FreeMemory s 64] :
    Reverts p (Withdraw.body p) [] [uintValue amount] s alreadyLocked := by
  apply reverts_of_found_fault
  intro h start
  subst s
  simp only [lockWord] at held
  solcore_run Withdraw [WriteLock, held, alreadyLocked]

/-- The lock word even: `balanceOf` returns the stored balance and gives the word back. -/
theorem balanceOf_returns (who : Word) (s : Evm.State)
    (even : (lockWord s).umod (Word.ofNatModulo 2) = Word.zero) [FreeMemory s 64] :
    Returns p (BalanceOf.body p) [] [addressValue who] s (uintValue (balanceOf s who))
      (afterBalanceOf s who) := by
  apply returns_of_outcome
  intro h start
  subst s
  simp only [lockWord] at even
  solcore_run BalanceOf [ReadLock, even, add_two_sub_two, afterBalanceOf, lockWord, balanceOf,
    balanceSlot, writeInProgress]

/-- The lock word odd, a write in progress: `balanceOf` reverts with "write in progress". -/
theorem balanceOf_writing (who : Word) (s : Evm.State)
    (odd : (lockWord s).umod (Word.ofNatModulo 2) ≠ Word.zero) [FreeMemory s 64] :
    Reverts p (BalanceOf.body p) [] [addressValue who] s writeInProgress := by
  apply reverts_of_found_fault
  intro h start
  subst s
  simp only [lockWord] at odd
  solcore_run BalanceOf [ReadLock, odd, writeInProgress]

/-- The lock word even and the sum in range: `totalOf` returns the two balances' sum through the
nested read locks, and gives the word back. -/
theorem totalOf_returns (a b : Word) (s : Evm.State)
    (even : (lockWord s).umod (Word.ofNatModulo 2) = Word.zero)
    (room : AddFits (balanceOf s a) (balanceOf s b)) [FreeMemory s 192] :
    Returns p (TotalOf.body p) [] [addressValue a, addressValue b] s
      (uintValue ((balanceOf s a).add (balanceOf s b))) (afterTotalOf s b) := by
  apply returns_of_outcome
  intro h start
  subst s
  have even2 := add_two_even _ even
  simp only [balanceOf, balanceSlot, lockWord] at even even2 room
  solcore_run TotalOf [ReadLock, even, even2, room, add_two_sub_two, afterTotalOf, lockWord,
    balanceOf, balanceSlot, writeInProgress, StdLaws.checkedResult, checkedState]

/-- The lock free: `reenter`'s inner `withdraw` finds the write lock taken and reverts with
"already locked". -/
theorem reenter_reverts (s : Evm.State)
    (free : lockWord s = Word.zero) [FreeMemory s 128] :
    Reverts p (Reenter.body p) [] [] s alreadyLocked := by
  apply reverts_of_found_fault
  intro h start
  subst s
  simp only [lockWord] at free
  solcore_run Reenter [WriteLock, Withdraw, free, writing_held, alreadyLocked]

/-- The lock free: `readDuringWrite`'s inner `balanceOf` finds a write in progress and reverts with
"write in progress". -/
theorem readDuringWrite_reverts (s : Evm.State)
    (free : lockWord s = Word.zero) [FreeMemory s 128] :
    Reverts p (ReadDuringWrite.body p) [] [] s writeInProgress := by
  apply reverts_of_found_fault
  intro h start
  subst s
  simp only [lockWord] at free
  solcore_run ReadDuringWrite [WriteLock, BalanceOf, ReadLock, free, writing_odd, alreadyLocked,
    writeInProgress]

end

#print axioms add_two_sub_two
#print axioms add_two_even
#print axioms writing_held
#print axioms writing_odd
#print axioms balancesLock_law
#print axioms slotFor_law
#print axioms balanceOf_law
#print axioms deposit_returns
#print axioms deposit_locked
#print axioms deposit_overflow
#print axioms withdraw_returns
#print axioms withdraw_short
#print axioms withdraw_locked
#print axioms balanceOf_returns
#print axioms balanceOf_writing
#print axioms totalOf_returns
#print axioms reenter_reverts
#print axioms readDuringWrite_reverts

end Solcore.Prove.ReentrancyTest.Vault
