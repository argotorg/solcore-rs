import Solcore.Prove.Determinism.Test.FiniteRun
import Solcore.Prove.Load.Test.Main
import Solcore.Prove.Tactic.Prepare
import Solcore.Prove.Tactic.Every
import Solcore.Prove.Tactic.Frame

/-! Terminal observations at the shipped ERC20 runtime with concrete calldata and zero call value. -/
namespace Solcore.Prove.Determinism.Test.TerminalDispatch
open SourceSemantics SourceSemantics.Dynamic Eval Determinism Tactic
private local instance : FormAdmission := .withFaults

solcore_prepare Sol.Main.main.MiniERC20.«$solcore$dispatch$main».definition as Runtime

def initial (calldata : Evm.Bytes) : Evm.State := { call := { calldata } }

-- MiniERC20's fields in declaration order from slot 0: `reserved`, `owner`, `decimals`,
-- `totalSupply`, then the mappings `balances` and `allowance`.
private def ownerSlot := Core.Word.ofNatModulo 1
private def decimalsSlot := Core.Word.ofNatModulo 2
private def supplySlot := Core.Word.ofNatModulo 3
private def balancesSlot := Core.Word.ofNatModulo 4
private def allowanceSlot := Core.Word.ofNatModulo 5

private def mappingKey (slot key : Core.Word) : Evm.Bytes := Evm.wordBytes slot ++ Evm.wordBytes key
private def owner := Core.Word.ofNatModulo 0x123456789abcdef
private def ownerBalance := Core.Word.ofNatModulo 0x55f295847fc33fdd01f46b30d4e77be3648cc28ef1a45b7957e07bed18ce9c62
private def ownerAllowances := Core.Word.ofNatModulo 0xe7f9d397124f5b2b20ad7ef2770459a10a8b6820506519d1594e843218186a8
private def callerAllowance := Core.Word.ofNatModulo 0x1dcf33c7ca4f84d615e46529017eada36a8fd83c48a1ab2f6dd1a1d4d1b15743
private def callerBalance := Core.Word.ofNatModulo 0x52d75039926638d3c558b2bdefb945d5be8dae29dedd1c313212a4d472d9fde5

/-- The storage slots used by run(). The kernel checks each digest against Keccak. -/
private def keys : List Determinism.Test.Replay.HashRow :=
  [⟨mappingKey balancesSlot owner, ownerBalance, by decide +kernel⟩,
   ⟨mappingKey allowanceSlot owner, ownerAllowances, by decide +kernel⟩,
   ⟨mappingKey ownerAllowances .zero, callerAllowance, by decide +kernel⟩,
   ⟨mappingKey balancesSlot .zero, callerBalance, by decide +kernel⟩]

/-- Owner, decimals, total supply, the two balances and the caller's allowance. -/
def storageWords (s : Evm.State) : List Nat :=
  ([ownerSlot, decimalsSlot, supplySlot, ownerBalance, callerBalance, callerAllowance] :
    List Core.Word).map fun slot => (s.storage slot).val

private abbrev Outcome := Option (Except Stop Value × Heap)

private def replay (p : Program) (b : BodyInstance) (cd : Evm.Bytes) : Outcome :=
  (Determinism.Test.FiniteRun.replay keys 160 0 p b [] []).outcome ⟨[], initial cd⟩

/-- The whole computed heap, including persistent storage and private cells. -/
def finalHeap (p : Program) (b : BodyInstance) (cd : Evm.Bytes) : Heap :=
  ((replay p b cd).map Prod.snd).getD ⟨[], initial cd⟩

private def observed : Outcome → Option (Evm.Halt × Nat × Nat × List Nat)
  | some (.error (.fault (.halted why)), k) =>
    some (why, k.evm.memorySize, (Evm.readWord k.evm.memory 64).val, storageWords k.evm)
  | _ => none

private theorem readback (checked : observed out = some (why, size, ptr, words)) :
    ∃ k, out = some (.error (.fault (.halted why)), k) ∧
      k.evm.memorySize = size ∧ (Evm.readWord k.evm.memory 64).val = ptr ∧ storageWords k.evm = words := by
  unfold observed at checked
  split at checked
  · cases checked; exact ⟨_, rfl, rfl, rfl, rfl⟩
  · cases checked

private theorem reported (checked : observed (replay p b cd) = some (why, size, ptr, words)) :
    (invokeBody p b [] []).Faults ⟨[], initial cd⟩ (.halted why) (finalHeap p b cd) ∧
    (finalHeap p b cd).evm.memorySize = size ∧ (Evm.readWord (finalHeap p b cd).evm.memory 64).val = ptr ∧
    storageWords (finalHeap p b cd).evm = words := by
  obtain ⟨k, run, extent, pointer, slots⟩ := readback checked
  have eq : finalHeap p b cd = k := by simp [finalHeap, run]
  rw [eq]
  exact ⟨Determinism.Test.FiniteRun.faults run, extent, pointer, slots⟩

local notation "p" => Sol.Main.program
local notation "runtime" => Runtime.body Sol.Main.program
private theorem frame : FrameAdmitted p (Runtime.body p).context (Runtime.body p).source :=
  solcore_function_frame Sol.Main Runtime

def missCalldata : Evm.Bytes := [1, 2, 3, 4]
def runCalldata : Evm.Bytes := [0xc0, 0x40, 0x62, 0x26]

private theorem fallback_checked :
    observed (replay p runtime missCalldata) = some (.revert [0x49, 0x24, 0xae, 0xf0], 96, 128, [0, 0, 0, 0, 0, 0]) := by
  decide +kernel

theorem fallback_reverts_exact :
    EntryRevertsExact p runtime [] [] (initial missCalldata) [0x49, 0x24, 0xae, 0xf0] :=
  TerminalWitness.atEntry Sol.Main.faultCatalog frame rfl ⟨_, _, (reported fallback_checked).1, rfl⟩

private theorem run_checked :
    observed (replay p runtime runCalldata) = some (.output (Evm.wordBytes (.ofNatModulo 958)), 192, 192,
      [owner.val, 18, 1000, 958, 42, 958]) := by
  decide +kernel

theorem run_outputs :
    EntryOutputs p runtime [] [] (initial runCalldata) (Evm.wordBytes (.ofNatModulo 958))
      (finalHeap p runtime runCalldata).evm :=
  TerminalWitness.atEntry Sol.Main.faultCatalog frame rfl ⟨_, _, (reported run_checked).1, rfl, rfl⟩

theorem run_memory : (finalHeap p runtime runCalldata).evm.memorySize = 192 ∧
    (Evm.readWord (finalHeap p runtime runCalldata).evm.memory 64).val = 192 :=
  ⟨(reported run_checked).2.1, (reported run_checked).2.2.1⟩

theorem run_storage : storageWords (finalHeap p runtime runCalldata).evm =
    [0x123456789abcdef, 18, 1000, 958, 42, 958] := (reported run_checked).2.2.2

end Solcore.Prove.Determinism.Test.TerminalDispatch
