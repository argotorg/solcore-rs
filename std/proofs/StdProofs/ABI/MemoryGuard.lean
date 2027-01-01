import StdProofs.UnitDispatch

/-! The runtime's first write, `mstore(0x40, memoryguard(128))`, as `entryMemory`, and the free
pointer after it, after `hashMemory`, after `sstore` and after `grow`. -/

namespace Solcore.Prove.StdLaws
open Core (Word wordModulus)

/-- The backend's choice for the runtime's free pointer. -/
def entryPtr (s : Evm.State) : Word := Evm.memoryguard (Word.ofNatModulo 128) s

/-- The largest entry pointer, allowing 4 GiB of reserved memory. -/
def entryPtrMax : Nat := 128 + 2 ^ 32

theorem entryPtr_lower (s : Evm.State) : 128 ≤ (entryPtr s).val :=
  Evm.memoryguard_lower (Word.ofNatModulo 128) s

theorem entryPtr_upper (s : Evm.State) : (entryPtr s).val ≤ entryPtrMax :=
  Evm.memoryguard_upper (Word.ofNatModulo 128) s

theorem entryPtr_above (s : Evm.State) : 96 ≤ (entryPtr s).val :=
  Nat.le_trans (by decide) (entryPtr_lower s)

theorem entryPtr_room (s : Evm.State) {n : Nat} (room : entryPtrMax + n ≤ wordModulus) :
    (entryPtr s).val + n ≤ wordModulus :=
  Nat.le_trans (Nat.add_le_add_right (entryPtr_upper s) n) room

/-- State after the runtime's mstore(0x40, memoryguard(128)). -/
def entryMemory (s : Evm.State) : Evm.State := UnitABI.storeAt s 64 (entryPtr s)

/-- Setting the free pointer at entry leaves storage unchanged. -/
theorem storage_entryMemory (s : Evm.State) : (entryMemory s).storage = s.storage :=
  storage_storeAt s 64 (entryPtr s)

/-- Setting the free pointer at entry leaves the caller unchanged. -/
theorem caller_entryMemory (s : Evm.State) : Evm.caller (entryMemory s) = Evm.caller s := rfl

theorem entryMemory_step (s : Evm.State) :
    Evm.mstore (Word.ofNatModulo 64) (Evm.memoryguard (Word.ofNatModulo 128) s) s = .next none (entryMemory s) := rfl

@[simp] theorem entryMemory_freePtr (s : Evm.State) : freePtr (entryMemory s) = entryPtr s :=
  Evm.readWord_writeWord ..

theorem freePtr_hashMemory (a b : Word) (s : Evm.State) : freePtr (hashMemory a b s) = freePtr s := by
  unfold freePtr hashMemory
  rw [Evm.readWord_writeWord_disjoint _ 64 32 _ (.inr (by decide)),
      Evm.readWord_writeWord_disjoint _ 64 0 _ (.inr (by decide))]

theorem freePtr_sstore (a b : Word) (s : Evm.State) : freePtr (Evm.sstore a b s) = freePtr s := rfl

theorem freePtr_grow (s : Evm.State) (n : Nat) : freePtr (UnitABI.grow s n) = freePtr s := rfl

end Solcore.Prove.StdLaws

