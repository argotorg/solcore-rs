import StdProofs
import Sol.Main

/-! `tests/e2e/hashes`, the module `hashes` of `Sol.Main`, proved with std's laws. `keccak` returns
the keccak256 of "abc", which `abcBytes` builds as a `memory<bytes>` at the free pointer, and that
word is the one the e2e test expects; `sha` and `ripemd` call the precompiles at 2 and 3 on the same
bytes, so each has two theorems, one per case of std's `hashResult`: the word the precompile
leaves when the call answers, or the revert when it fails. The four compile-time
methods return the constants the compiler folds, which are the contract's expected values. -/
namespace Solcore.Prove.E2ETest.Hashes
open StdLaws SourceSemantics Dynamic Eval UnitABI
open Solcore.Prove.Tactic (storageRef)
open Core (Word wordModulus)

solcore_prepare Sol.Main.hashes.C.contract["keccak"] as Keccak
solcore_prepare Sol.Main.hashes.C.contract["sha"] as Sha
solcore_prepare Sol.Main.hashes.C.contract["ripemd"] as Ripemd
solcore_prepare Sol.Main.hashes.C.contract["keccakWord"] as KeccakWord
solcore_prepare Sol.Main.hashes.C.contract["erc7201Example"] as Erc7201Example
solcore_prepare Sol.Main.hashes.C.contract["erc7201Ownable"] as Erc7201Ownable
solcore_prepare Sol.Main.hashes.C.contract["erc7201Empty"] as Erc7201Empty
solcore_prepare Sol.Main.hashes.abcBytes.definition as AbcBytes

/-- The word `abcBytes` stores after the length: "abc", then zeros. -/
def abcWord : Word := Word.ofNatModulo 0x6162630000000000000000000000000000000000000000000000000000000000

/-- The state after `abcBytes`: 64 bytes allocated at the free pointer, the length 3 and the word. -/
def abcState (s : Evm.State) : Evm.State :=
  storeAt (storeAt (storeAt (grow s 96) 64 ((freePtr s).add (Word.ofNatModulo 64))) (freePtr s).val
      (Word.ofNatModulo 3)) ((freePtr s).add (Word.ofNatModulo 32)).val abcWord

theorem abc_add (s : Evm.State) (k : Nat) (small : k ≤ 96) (room : (freePtr s).val + 96 < wordModulus) :
    ((freePtr s).add (Word.ofNatModulo k)).val = (freePtr s).val + k :=
  add_val _ k (by omega)

/-- The state `abcBytes` leaves, grown to the end of the length word, as the hashes read it. -/
def abcGrown (s : Evm.State) : Evm.State := grow (abcState s) ((freePtr s).val + 32)

/-- The call a precompile hash makes on "abc". -/
def abcCall (target : Word) (s : Evm.State) : Evm.CallArgs :=
  precompileCall target ((freePtr s).add (Word.ofNatModulo 32)) (Word.ofNatModulo 3) (abcGrown s)

/-- The word the precompile's call returns (zero when it fails). -/
def abcAnswer (target : Word) (s : Evm.State) : Word :=
  ((abcCall target s).reply (advanced (abcGrown s))).word

/-- The state after that call. -/
def abcCalled (target : Word) (s : Evm.State) : Evm.State :=
  hashCalled target ((freePtr s).add (Word.ofNatModulo 32)) (Word.ofNatModulo 3) (abcGrown s)

theorem abc_word_bytes (m : Nat → Evm.Byte) (o : Nat) :
    Evm.readBytes (Evm.writeWord m o abcWord) o 3 = [0x61, 0x62, 0x63] := by
  have b0 : (Evm.wordBytes abcWord)[0]'(by simp) = 97 := by decide +kernel
  have b1 : (Evm.wordBytes abcWord)[1]'(by simp) = 98 := by decide +kernel
  have b2 : (Evm.wordBytes abcWord)[2]'(by simp) = 99 := by decide +kernel
  simp [Evm.readBytes, Evm.writeWord, Evm.writeBytes, List.range_succ]
  exact ⟨b0, b1, b2⟩

theorem abc_length (s : Evm.State) (room : (freePtr s).val + 96 < wordModulus) :
    Evm.readWord (abcState s).memory (freePtr s).val = Word.ofNatModulo 3 := by
  simp only [abcState, storeAt]
  rw [abc_add s 32 (by omega) room, Evm.readWord_writeWord_disjoint _ _ _ _ (by omega), Evm.readWord_writeWord]

theorem abc_bytes (s : Evm.State) (room : (freePtr s).val + 96 < wordModulus) :
    Evm.readBytes (abcState s).memory ((freePtr s).val + 32) 3 = [0x61, 0x62, 0x63] := by
  simp only [abcState, storeAt]
  rw [abc_add s 32 (by omega) room, abc_word_bytes]

/-- keccak256("abc") is the word the e2e test expects. -/
theorem abc_keccak :
    Evm.hashBytes [0x61, 0x62, 0x63] =
      Word.ofNatModulo 0x4e03657aea45a94fc7d47ba826c8d667c0d1e6e33a64a036ec44f58fa12d6c45 := by
  rw [Tactic.Keccak.hashBytes_eq]
  decide +kernel

section
variable {p : Program} (ext : Sol.Main.program.Extends p)
include ext

/-- `abcBytes()` allocates 64 bytes and writes the length 3 and "abc" there. -/
theorem abcBytes_law (h : Heap) (room : (freePtr h.evm).val + 96 < wordModulus) :
    CallOutcome (applyFunction p AbcBytes.instantiation [] []) h
      (.ok (storageRef Sol.Std.std.memory.id
        (TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Std.std.bytes.id)) (freePtr h.evm)))
      (abcState h.evm) := by
  have ok : AddFits (freePtr h.evm) (Word.ofNatModulo 64) := by
    show (freePtr h.evm).val ≤ ((freePtr h.evm).add (Word.ofNatModulo 64)).val
    rw [abc_add h.evm 64 (by omega) room]
    omega
  have fp : freePtr (allocState true (Word.ofNatModulo 64) h.evm) = (freePtr h.evm).add (Word.ofNatModulo 64) := by
    simp [allocState, freePtr, storeAt, grow]
  have p0 (v : Word) (h' : Heap) := mstore_law (Sol.Main.extends.trans ext) (freePtr h.evm) v h' (by omega)
  have p32 (v : Word) (h' : Heap) := mstore_law (Sol.Main.extends.trans ext) ((freePtr h.evm).add (Word.ofNatModulo 32)) v h'
    (by rw [abc_add h.evm 32 (by omega) room]; omega)
  solcore_run AbcBytes [ok, fp, allocResult, allocState, abcState, memoryBytes_constructed]

theorem keccakWord_returns (s : Evm.State) :
    Returns p (KeccakWord.body p) [] [] s
      (bytes32Value (Word.ofNatModulo 0x290decd9548b62a8d60345a988386fc84ba6bc95484008f6362f93160ef3e563)) s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run KeccakWord [bytes32_constructed]

theorem erc7201Example_returns (s : Evm.State) :
    Returns p (Erc7201Example.body p) [] [] s
      (bytes32Value (Word.ofNatModulo 0x183a6125c38840424c4a85fa12bab2ab606c4b6d0e7cc73c0c06ba5300eab500)) s := by
  apply returns_of_outcome
  intro h start
  subst s
  have slot : erc7201Slot [101, 120, 97, 109, 112, 108, 101, 46, 109, 97, 105, 110] = Word.ofNatModulo 0x183a6125c38840424c4a85fa12bab2ab606c4b6d0e7cc73c0c06ba5300eab500 := by
    simp only [erc7201Slot, Tactic.Keccak.hashBytes_eq]
    decide +kernel
  solcore_run Erc7201Example [bytes32_constructed, slot]

theorem erc7201Ownable_returns (s : Evm.State) :
    Returns p (Erc7201Ownable.body p) [] [] s
      (bytes32Value (Word.ofNatModulo 0x9016d09d72d40fdae2fd8ceac6b6234c7706214fd39c1cd1e609a0528c199300)) s := by
  apply returns_of_outcome
  intro h start
  subst s
  have slot : erc7201Slot [111, 112, 101, 110, 122, 101, 112, 112, 101, 108, 105, 110, 46, 115, 116, 111, 114, 97, 103, 101, 46, 79, 119, 110, 97, 98, 108, 101] = Word.ofNatModulo 0x9016d09d72d40fdae2fd8ceac6b6234c7706214fd39c1cd1e609a0528c199300 := by
    simp only [erc7201Slot, Tactic.Keccak.hashBytes_eq]
    decide +kernel
  solcore_run Erc7201Ownable [bytes32_constructed, slot]

theorem erc7201Empty_returns (s : Evm.State) :
    Returns p (Erc7201Empty.body p) [] [] s
      (bytes32Value (Word.ofNatModulo 0x4318a0031e4d2f411be9017543511db04d79cf580aaff6bae7539a4a49eacc00)) s := by
  apply returns_of_outcome
  intro h start
  subst s
  have slot : erc7201Slot [] = Word.ofNatModulo 0x4318a0031e4d2f411be9017543511db04d79cf580aaff6bae7539a4a49eacc00 := by
    simp only [erc7201Slot, Tactic.Keccak.hashBytes_eq]
    decide +kernel
  solcore_run Erc7201Empty [bytes32_constructed, slot]

theorem keccak_returns (s : Evm.State) (room : (freePtr s).val + 96 < wordModulus) :
    Returns p (Keccak.body p) [] [] s (bytes32Value (Evm.hashBytes [0x61, 0x62, 0x63]))
      (grow (abcGrown s) (Evm.rangeEnd ((freePtr s).val + 32) 3)) := by
  apply returns_of_outcome
  intro h start
  subst s
  have abc := abcBytes_law ext
  have len := abc_length h.evm room
  have bytes := abc_bytes h.evm room
  have three : (Word.ofNatModulo 3 : Word).val = 3 := rfl
  have fits : (freePtr h.evm).val + 32 + (Evm.readWord (abcState h.evm).memory (freePtr h.evm).val).val <
      wordModulus := by rw [len, three]; omega
  solcore_run Keccak [room, len, bytes, fits, three, abcGrown]

theorem sha_returns (s : Evm.State) (room : (freePtr s).val + 96 < wordModulus)
    (called : abcAnswer (Word.ofNatModulo 2) s ≠ Word.zero) :
    Returns p (Sha.body p) [] [] s (bytes32Value (Evm.readWord (abcCalled (Word.ofNatModulo 2) s).memory 0))
      (grow (abcCalled (Word.ofNatModulo 2) s) 32) := by
  apply returns_of_outcome
  intro h start
  subst s
  have abc := abcBytes_law ext
  have len := abc_length h.evm room
  have three : (Word.ofNatModulo 3 : Word).val = 3 := rfl
  have fits : (freePtr h.evm).val + 32 + (Evm.readWord (abcState h.evm).memory (freePtr h.evm).val).val <
      wordModulus := by rw [len, three]; omega
  simp only [abcAnswer, abcCall, abcGrown] at called
  solcore_run Sha [room, len, fits, three, called, hashResult, hashState, abcCalled, abcGrown]

theorem sha_failed (s : Evm.State) (room : (freePtr s).val + 96 < wordModulus)
    (failed : abcAnswer (Word.ofNatModulo 2) s = Word.zero) :
    Reverts p (Sha.body p) [] [] s (errorBytes sha256CallFailed) := by
  apply reverts_of_found_fault
  intro h start
  subst s
  have abc := abcBytes_law ext
  have len := abc_length h.evm room
  have three : (Word.ofNatModulo 3 : Word).val = 3 := rfl
  have fits : (freePtr h.evm).val + 32 + (Evm.readWord (abcState h.evm).memory (freePtr h.evm).val).val <
      wordModulus := by rw [len, three]; omega
  simp only [abcAnswer, abcCall, abcGrown] at failed
  solcore_run Sha [room, len, fits, three, failed, hashResult, hashState, abcCalled, abcGrown]

theorem ripemd_returns (s : Evm.State) (room : (freePtr s).val + 96 < wordModulus)
    (called : abcAnswer (Word.ofNatModulo 3) s ≠ Word.zero) :
    Returns p (Ripemd.body p) [] [] s (bytes32Value (Evm.readWord (abcCalled (Word.ofNatModulo 3) s).memory 0))
      (grow (abcCalled (Word.ofNatModulo 3) s) 32) := by
  apply returns_of_outcome
  intro h start
  subst s
  have abc := abcBytes_law ext
  have len := abc_length h.evm room
  have three : (Word.ofNatModulo 3 : Word).val = 3 := rfl
  have fits : (freePtr h.evm).val + 32 + (Evm.readWord (abcState h.evm).memory (freePtr h.evm).val).val <
      wordModulus := by rw [len, three]; omega
  simp only [abcAnswer, abcCall, abcGrown] at called
  solcore_run Ripemd [room, len, fits, three, called, hashResult, hashState, abcCalled, abcGrown]

theorem ripemd_failed (s : Evm.State) (room : (freePtr s).val + 96 < wordModulus)
    (failed : abcAnswer (Word.ofNatModulo 3) s = Word.zero) :
    Reverts p (Ripemd.body p) [] [] s (errorBytes ripemd160CallFailed) := by
  apply reverts_of_found_fault
  intro h start
  subst s
  have abc := abcBytes_law ext
  have len := abc_length h.evm room
  have three : (Word.ofNatModulo 3 : Word).val = 3 := rfl
  have fits : (freePtr h.evm).val + 32 + (Evm.readWord (abcState h.evm).memory (freePtr h.evm).val).val <
      wordModulus := by rw [len, three]; omega
  simp only [abcAnswer, abcCall, abcGrown] at failed
  solcore_run Ripemd [room, len, fits, three, failed, hashResult, hashState, abcCalled, abcGrown]

end
end Solcore.Prove.E2ETest.Hashes
