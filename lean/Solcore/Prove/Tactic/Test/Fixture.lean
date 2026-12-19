import Solcore.Prove.Project.Load
import Solcore.Prove.Tactic
import Solcore.Prove.Tactic.Test.Axioms

/-! The tactic tests' own library, independent of the pinned std fixture.

`fixtures/base/std.sol` is a small std (library `std`, the only place the compiler admits its
five string intrinsics) and `fixtures/main.sol` a library on it. Each item exists because a
test in this directory needs its path. To regenerate, run the pinned compiler (solcore-rs at the commit
`scripts/std-proofs.commit` names) in `fixtures/`: `solcore --std-root base --emit-sail -o OUT main.sol`;
copy `OUT/std.sail.json` to `base.sail.json`, `OUT/main.sail.json` to `main.sail.json`, and
update both hashes below.

This file holds the loaded libraries, the prepared bodies, the memory `fail` writes, and the laws of
the bodies other bodies call: the assembly wrappers, `nonzero`, `check`
at `false` and `Same<word>`'s `same`. Each topic
file proves the laws of its own bodies. `scripts/check-kernel.mjs` checks every named test with
the proof policy (`Axioms`); an anonymous `example` adds no constant, so the kernel checks it when
it is elaborated and the policy's source scan refuses the forms that would let it rest on native
evaluation. -/

solcore_load Sol.TestStd from "fixtures/base.sail.json"
  hash "e6ae694d296787f1955de8d1c653eed2bf6acfbacfb64cd664aaa656ecce8543"
solcore_certify Sol.TestStd

solcore_load_project Sol.TestMain from "fixtures/main.sail.json"
  hash "af5f90d1076f325f3b27e47dc1fa6657733502428379cf04d3b9d635cf65dd10"

namespace Solcore.Prove.Tactic.Test.Fixture
open Tactic Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word)

set_option quotPrecheck false
scoped notation "slotValue" => nominalWord Sol.TestStd.std.slot.id
scoped notation "slotTy" => TypeSystem.Ty.nominal Sol.TestStd.std.slot.id []
local notation "sameWord" => implEvidence Sol.TestStd.std.«impl#Same<word>».signature [] []
local notation "putSlot" => implEvidence Sol.TestStd.std.«impl#Put<slot>».signature [] []

solcore_prepare Sol.TestStd.std.eqWord.definition as EqWord
solcore_prepare Sol.TestStd.std.ltWord.definition as LtWord
solcore_prepare Sol.TestStd.std.addWord.definition as AddWord
solcore_prepare Sol.TestStd.std.sload_.definition as Sload
solcore_prepare Sol.TestStd.std.sstore_.definition as Sstore
solcore_prepare Sol.TestStd.std.fail.definition as Fail
solcore_prepare Sol.TestStd.std.flip.definition as Flip
solcore_prepare Sol.TestStd.std.nonzero.definition as Nonzero
solcore_prepare Sol.TestStd.std.both.definition as Both
solcore_prepare Sol.TestStd.std.«impl#Same<word>».same.definition as SameWord
solcore_prepare Sol.TestStd.std.«impl#Same<box($0)>».same.definition as SameBox
  at [.word] with evidenceDictionary [sameWord]
solcore_prepare Sol.TestStd.std.differ.definition as Differ at [.word] with evidenceDictionary [sameWord]
solcore_prepare Sol.TestStd.std.«impl#Put<slot>».put.definition as PutSlot
solcore_prepare Sol.TestStd.std.putAt.definition as PutAt at [slotTy] with evidenceDictionary [putSlot]
solcore_prepare Sol.TestStd.std.clear.definition as Clear
solcore_prepare Sol.TestStd.std.check.definition as Check
solcore_prepare Sol.TestStd.std.checked.definition as Checked
solcore_prepare Sol.TestStd.std.«impl#Int<int8>».fromInteger.definition as Int8FromInteger
solcore_prepare Sol.TestStd.std.relay.definition as Relay at [.function .word .word]
  with evidenceDictionary [implEvidence Sol.Prelude.invokable1.signature [.word, .word] []]
solcore_prepare Sol.Prelude.invokable1.invoke.definition as Invoke in Sol.TestStd.program at [.word, .unit]
solcore_prepare Sol.Prelude.invokable1.invoke.definition as InvokeWord in Sol.TestStd.program at [.word, .word]
solcore_prepare Sol.TestStd.std.concatLit.definition as ConcatLit
solcore_prepare Sol.TestStd.std.strlenLit.definition as StrlenLit
solcore_prepare Sol.TestStd.std.keccakLit.definition as KeccakLit
solcore_prepare Sol.TestStd.std.keccakWordLit.definition as KeccakWordLit
solcore_prepare Sol.TestStd.std.revertLit.definition as RevertLit
solcore_prepare Sol.Prelude.invokable1.invoke.definition as InvokeKeccakLit in Sol.TestStd.program at [.string, .word]

/-- The message written at offset zero before `fail` reverts with those 32 bytes. -/
def messageState (msg : Word) (s : Evm.State) : Evm.State :=
  { s with memory := Evm.writeWord s.memory 0 msg, memorySize := max s.memorySize 32 }

theorem storeMessage (msg : Word) (s : Evm.State) :
    Evm.mstore Word.zero msg s = .next none (messageState msg s) := rfl

/-- The 32 bytes at offset zero after `messageState` wrote `msg` there. -/
theorem read_messageState (msg : Word) (s : Evm.State) :
    Evm.readBytes (Evm.writeWord s.memory 0 msg) 0 32 = Evm.wordBytes msg := by
  unfold Evm.writeWord
  rw [← Evm.wordBytes_length msg, Evm.readBytes_writeBytes]

theorem revertMessage (msg : Word) (s : Evm.State) :
    Evm.revert Word.zero (Word.ofNatModulo 32) (messageState msg s) =
      .halt (.revert (Evm.wordBytes msg)) (messageState msg s) := by
  change Evm.Result.halt (.revert (Evm.readBytes (Evm.writeWord s.memory 0 msg) 0 32))
      { messageState msg s with memorySize := max (max s.memorySize 32) 32 } = _
  rw [read_messageState, Nat.max_assoc, Nat.max_self]
  rfl

variable {p : Program} (ext : Sol.TestStd.program.Extends p)
include ext

@[solcore_law] theorem eqWord_law (a b : Word) (h : Heap) :
    CallOutcome (applyFunction p EqWord.instantiation [] [.word a, .word b]) h
      (.ok (.word (Evm.eq a b h.evm))) h.evm := by
  solcore_opcode EqWord fuel 0

@[solcore_law] theorem ltWord_law (a b : Word) (h : Heap) :
    CallOutcome (applyFunction p LtWord.instantiation [] [.word a, .word b]) h
      (.ok (.word (if a < b then Word.ofNatModulo 1 else Word.zero))) h.evm := by
  have lt : Evm.lt a b h.evm = if a < b then Word.ofNatModulo 1 else Word.zero := by
    unfold Evm.lt; by_cases c : a < b <;> simp [c] <;> rfl
  solcore_opcode LtWord fuel 0 [lt]

@[solcore_law] theorem addWord_law (a b : Word) (h : Heap) :
    CallOutcome (applyFunction p AddWord.instantiation [] [.word a, .word b]) h (.ok (.word (a.add b))) h.evm := by
  solcore_opcode AddWord fuel 0 [Evm.add]

@[solcore_law] theorem sload_law (k : Word) (h : Heap) :
    CallOutcome (applyFunction p Sload.instantiation [] [.word k]) h (.ok (.word (h.evm.storage k))) h.evm := by
  solcore_opcode Sload fuel 0 [Evm.sload]

@[solcore_law] theorem sstore_law (k v : Word) (h : Heap) :
    CallOutcome (applyFunction p Sstore.instantiation [] [.word k, .word v]) h (.ok .unit) (Evm.sstore k v h.evm) := by
  solcore_opcode (maxSteps := 100000) Sstore fuel 0

@[solcore_law] theorem fail_law (msg : Word) (h : Heap) :
    CallOutcome (applyFunction p Fail.instantiation [] [.word msg]) h
      (.error (.fault (.halted (.revert (Evm.wordBytes msg))))) (messageState msg h.evm) := by
  solcore_opcode Fail fuel 0 [storeMessage, revertMessage]

@[solcore_law] theorem check_false (msg : Word) (h : Heap) :
    CallOutcome (applyFunction p Check.instantiation [] [.bool false, .word msg]) h
      (.error (.fault (.halted (.revert (Evm.wordBytes msg))))) (messageState msg h.evm) := by
  solcore_run Check

@[solcore_law] theorem nonzero_law (w : Word) (h : Heap) :
    CallOutcome (applyFunction p Nonzero.instantiation [] [.word w]) h
      (.ok (.bool (decide (w ≠ Word.zero)))) h.evm := by
  by_cases zero : w = Word.zero <;> solcore_run Nonzero [zero]

@[solcore_law] theorem sameWord_law (a b : Word) (h : Heap) :
    CallOutcome (invokeBody p (SameWord.body p) [] [.word a, .word b]) h
      (.ok (.bool (decide (Evm.eq a b h.evm ≠ Word.zero)))) h.evm := by
  solcore_run SameWord

end Solcore.Prove.Tactic.Test.Fixture
