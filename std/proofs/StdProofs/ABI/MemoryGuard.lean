import StdProofs.UnitDispatch

/-! The runtime's first write, `mstore(0x40, memoryguard(128))`, as `entryMemory`, and the free
pointer after it, after `hashMemory`, after `sstore` and after `grow`. -/

namespace Solcore.Prove.StdLaws
open Core (Word)

/-- State after the runtime's mstore(0x40, memoryguard(128)). -/
def entryMemory (s : Evm.State) : Evm.State := UnitABI.storeAt s 64 (Word.ofNatModulo 128)

theorem entryMemory_step (s : Evm.State) :
    Evm.mstore (Word.ofNatModulo 64) (Evm.memoryguard (Word.ofNatModulo 128) s) s = .next none (entryMemory s) := rfl

@[simp] theorem entryMemory_freePtr (s : Evm.State) : freePtr (entryMemory s) = Word.ofNatModulo 128 :=
  Evm.readWord_writeWord ..

theorem freePtr_hashMemory (a b : Word) (s : Evm.State) : freePtr (hashMemory a b s) = freePtr s := by
  unfold freePtr hashMemory
  rw [Evm.readWord_writeWord_disjoint _ 64 32 _ (.inr (by decide)),
      Evm.readWord_writeWord_disjoint _ 64 0 _ (.inr (by decide))]

theorem freePtr_sstore (a b : Word) (s : Evm.State) : freePtr (Evm.sstore a b s) = freePtr s := rfl

theorem freePtr_grow (s : Evm.State) (n : Nat) : freePtr (UnitABI.grow s n) = freePtr s := rfl

end Solcore.Prove.StdLaws

