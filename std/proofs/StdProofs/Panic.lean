import StdProofs.Comparison
import StdProofs.Base.AtEntry

/-! `std.panic`: Solidity's `Panic(code)` revert data and the memory it writes. -/

namespace Solcore.Prove.StdLaws
open Tactic Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word)

solcore_prepare Sol.Std.std.panic.definition as Panic

def panicSelector : Word := (Word.ofNatModulo 0x4e487b71).shiftLeft (Word.ofNatModulo 224)
/-- Solidity's `Panic(uint256)` revert data. -/
def panicBytes (code : Word) : Evm.Bytes := [0x4e, 0x48, 0x7b, 0x71] ++ Evm.wordBytes code
/-- Memory after `panic` wrote its selector and code. -/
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

@[solcore_law] theorem mstore_four {p} (ext : Sol.Std.program.Extends p) (v : Word) (h : Heap) :
    CallOutcome (applyFunction p OpMstore.instantiation [] [.word (Word.ofNatModulo 4), .word v]) h
      (.ok .unit) { h.evm with memory := Evm.writeWord h.evm.memory 4 v, memorySize := max h.evm.memorySize 64 } := by
  apply OpcodeLaw.mstore ext
  rfl

@[solcore_law] theorem revert_36 {p} (ext : Sol.Std.program.Extends p) (h : Heap) :
    CallOutcome (applyFunction p OpRevert.instantiation [] [.word Word.zero, .word (Word.ofNatModulo 36)]) h
      (.error (.fault (.halted (.revert (Evm.readBytes h.evm.memory 0 36)))))
      {h.evm with memorySize := max h.evm.memorySize 64} := by
  apply OpcodeLaw.revertOp ext
  rfl

@[solcore_law] theorem panic_law {p} (ext : Sol.Std.program.Extends p) (code : Word) (h : Heap) :
    CallOutcome (applyFunction p Panic.instantiation [] [.word code]) h
      (.error (.fault (.halted (.revert (panicBytes code))))) (panicState code h.evm) := by
  solcore_run Panic [← panicSelector.eq_def, panic_read, panicState, Nat.max_assoc]

theorem panic_reverts {p} (ext : Sol.Std.program.Extends p) (code : Word) (s : Evm.State) :
    Reverts p (Panic.body p) [] [.word code] s (panicBytes code) := by
  solcore_project Panic

open Determinism AtEntry

/-- Every run of `panic(code)` reverts with Solidity's `Panic(code)` data. -/
theorem panic_every (code : Word) (s : Evm.State) :
    EntryRevertsExact std (Panic.body std) [] [.word code] s (panicBytes code) :=
  Reverts.atEntryExact catalog (std_function_frame Panic) rfl (panic_reverts (.refl _) code s)

end Solcore.Prove.StdLaws
