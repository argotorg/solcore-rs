import Solcore.Prove.Tactic.ERC20.Comparison

namespace Solcore.Prove.Tactic.ERC20
open SourceSemantics Dynamic Eval
open Core (Word)

def panicSelector : Word := (Word.ofNatModulo 0x4e487b71).shiftLeft (Word.ofNatModulo 224)
def panicBytes (code : Word) : Evm.Bytes := [0x4e, 0x48, 0x7b, 0x71] ++ Evm.wordBytes code
def panicState (code : Word) (s : Evm.State) : Evm.State :=
  { s with memory := Evm.writeWord (Evm.writeWord s.memory 0 panicSelector) 4 code,
           memorySize := max s.memorySize 64 }

private theorem panic_read (mem : Nat → Evm.Byte) (code : Word) :
    Evm.readBytes (Evm.writeWord (Evm.writeWord mem 0 panicSelector) 4 code) 0 36 = panicBytes code := by
  have four : (Evm.wordBytes panicSelector).take 4 = [0x4e, 0x48, 0x7b, 0x71] := by decide +kernel
  unfold panicBytes
  rw [← four]
  apply List.ext_getElem
  · simp
  · intro i left _
    have inside : i < 36 := by simpa using left
    by_cases firstFour : i < 4
    · rw [List.getElem_append_left (by simpa using firstFour)]
      have first : i < 32 := by omega
      simp [Evm.readBytes, Evm.writeWord, Evm.writeBytes, Nat.not_le.mpr firstFour, first]
    · rw [List.getElem_append_right (by simpa using Nat.le_of_not_gt firstFour)]
      simp [Evm.readBytes, Evm.writeWord, Evm.writeBytes, Nat.le_of_not_gt firstFour, inside]

@[solcore_law] theorem mstore_four {p} (mem : MStoreLaw p) (v : Word) (h : Heap) :
    CallOutcome (applyFunction p Mstore.instantiation [] [.word (Word.ofNatModulo 4), .word v]) h
      (.ok .unit) { h.evm with memory := Evm.writeWord h.evm.memory 4 v, memorySize := max h.evm.memorySize 64 } := by
  apply mem
  rfl

@[solcore_law] theorem revert_36 {p} (rev : RevertLaw p) (h : Heap) :
    CallOutcome (applyFunction p RevertOp.instantiation [] [.word Word.zero, .word (Word.ofNatModulo 36)]) h
      (.error (.fault (.halted (.revert (Evm.readBytes h.evm.memory 0 36)))))
      {h.evm with memorySize := max h.evm.memorySize 64} := by
  apply rev
  rfl

@[solcore_law] theorem panic_law {p} (ext : Sol.Std.program.Extends p) (ops : WordOps p)
    (mem : MStoreLaw p) (rev : RevertLaw p) (code : Word) (h : Heap) :
    CallOutcome (applyFunction p Panic.instantiation [] [.word code]) h
      (.error (.fault (.halted (.revert (panicBytes code))))) (panicState code h.evm) := by
  solcore_run Panic [← panicSelector.eq_def, panic_read, panicState, Nat.max_assoc]

end Solcore.Prove.Tactic.ERC20
