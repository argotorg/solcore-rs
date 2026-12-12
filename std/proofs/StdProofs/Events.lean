import StdProofs.Scalar

/-! Events, which contracts write with the `log` opcodes while Core Solidity has none, by
`solcore_run` and `Opcodes/Memory`'s `log0_op` to `log4_op`: a log of the word at memory offset 0
(`log0_wordAtZero` to `log4_wordAtZero`), `log1<t>` at `uint256` and `address`, and `bytes32`'s
`Typedef` representation. -/

namespace Solcore.Prove.StdLaws
open Tactic Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word)

solcore_word_rep Sol.Std.std.«impl#Typedef<bytes32,word>» as RepBytes32 using (wrapped Sol.Std.std.bytes32.id)
solcore_prepare Sol.Std.std.«impl#Typedef<bytes32,word>».abs.definition as Bytes32Abs
solcore_prepare Sol.Std.std.log1.definition as Log1Uint at [uintTy]
  with evidenceDictionary [discharge Sol.Std.std.«impl#Typedef<uint256,word>».signature [] []]
solcore_prepare Sol.Std.std.log1.definition as Log1Address at [addressTy]
  with evidenceDictionary [discharge Sol.Std.std.«impl#Typedef<address,word>».signature [] []]

/-- The 32 bytes at a word just written are the word's encoding: a log after `mstore(0, w)`
carries `wordBytes w`. -/
@[solcore_eval] theorem readBytes_writeWord (mem : Nat → Evm.Byte) (o : Nat) (v : Word) :
    Evm.readBytes (Evm.writeWord mem o v) o 32 = Evm.wordBytes v := by
  unfold Evm.writeWord
  rw [← Evm.wordBytes_length v, Evm.readBytes_writeBytes]

section
variable {p : SourceSemantics.Program} (ext : Sol.Std.program.Extends p)
include ext

/-! A log of the 32 bytes at offset 0, the literal range a contract's event uses, has a closed
final state: memory grows to at least 32 bytes and one entry is appended. Other ranges use
`log0_op` to `log4_op` with the step. -/

@[solcore_law] theorem log0_wordAtZero (h : Heap) :
    CallOutcome (applyFunction p Log0.instantiation [] [.word Word.zero, .word (Word.ofNatModulo 32)]) h
      (.ok .unit)
      { h.evm with memorySize := max h.evm.memorySize 32,
                   logs := h.evm.logs ++ [⟨[], Evm.readBytes h.evm.memory 0 32⟩] } := by
  apply log0_op ext
  rfl

@[solcore_law] theorem log1_wordAtZero (t₁ : Word) (h : Heap) :
    CallOutcome (applyFunction p Log1.instantiation []
      [.word Word.zero, .word (Word.ofNatModulo 32), .word t₁]) h
      (.ok .unit)
      { h.evm with memorySize := max h.evm.memorySize 32,
                   logs := h.evm.logs ++ [⟨[t₁], Evm.readBytes h.evm.memory 0 32⟩] } := by
  apply log1_op ext
  rfl

@[solcore_law] theorem log2_wordAtZero (t₁ t₂ : Word) (h : Heap) :
    CallOutcome (applyFunction p Log2.instantiation []
      [.word Word.zero, .word (Word.ofNatModulo 32), .word t₁, .word t₂]) h
      (.ok .unit)
      { h.evm with memorySize := max h.evm.memorySize 32,
                   logs := h.evm.logs ++ [⟨[t₁, t₂], Evm.readBytes h.evm.memory 0 32⟩] } := by
  apply log2_op ext
  rfl

@[solcore_law] theorem log3_wordAtZero (t₁ t₂ t₃ : Word) (h : Heap) :
    CallOutcome (applyFunction p Log3.instantiation []
      [.word Word.zero, .word (Word.ofNatModulo 32), .word t₁, .word t₂, .word t₃]) h
      (.ok .unit)
      { h.evm with memorySize := max h.evm.memorySize 32,
                   logs := h.evm.logs ++ [⟨[t₁, t₂, t₃], Evm.readBytes h.evm.memory 0 32⟩] } := by
  apply log3_op ext
  rfl

@[solcore_law] theorem log4_wordAtZero (t₁ t₂ t₃ t₄ : Word) (h : Heap) :
    CallOutcome (applyFunction p Log4.instantiation []
      [.word Word.zero, .word (Word.ofNatModulo 32), .word t₁, .word t₂, .word t₃, .word t₄]) h
      (.ok .unit)
      { h.evm with memorySize := max h.evm.memorySize 32,
                   logs := h.evm.logs ++ [⟨[t₁, t₂, t₃, t₄], Evm.readBytes h.evm.memory 0 32⟩] } := by
  apply log4_op ext
  rfl

/-- `Typedef.abs` at `bytes32` wraps the word; `RepBytes32.law` unwraps it. -/
@[solcore_law] theorem bytes32Abs_law (x : Word) (h : Heap) :
    CallOutcome (invokeBody p (Bytes32Abs.body p) [] [.word x]) h (.ok (RepBytes32.encode x)) h.evm := by
  solcore_run Bytes32Abs [RepBytes32.encode, wrapped]

/-- `log1<uint256>(v, topic)` writes `v`'s word at offset 0 and logs those 32 bytes with the
one topic. -/
@[solcore_law] theorem log1Uint_law (w topic : Word) (h : Heap) :
    CallOutcome (applyFunction p Log1Uint.instantiation Log1Uint.evidence [uintValue w, .word topic]) h
      (.ok .unit)
      { h.evm with memory := Evm.writeWord h.evm.memory 0 w, memorySize := max h.evm.memorySize 32,
                   logs := h.evm.logs ++ [⟨[topic], Evm.wordBytes w⟩] } := by
  solcore_run Log1Uint

/-- `log1<address>(v, topic)`, as `log1Uint_law`. -/
@[solcore_law] theorem log1Address_law (w topic : Word) (h : Heap) :
    CallOutcome (applyFunction p Log1Address.instantiation Log1Address.evidence [addressValue w, .word topic]) h
      (.ok .unit)
      { h.evm with memory := Evm.writeWord h.evm.memory 0 w, memorySize := max h.evm.memorySize 32,
                   logs := h.evm.logs ++ [⟨[topic], Evm.wordBytes w⟩] } := by
  solcore_run Log1Address

end

@[deprecated log0_wordAtZero (since := "2026-12-12")] theorem log0_32 : type_of% @log0_wordAtZero := @log0_wordAtZero
@[deprecated log1_wordAtZero (since := "2026-12-12")] theorem log1_32 : type_of% @log1_wordAtZero := @log1_wordAtZero
@[deprecated log2_wordAtZero (since := "2026-12-12")] theorem log2_32 : type_of% @log2_wordAtZero := @log2_wordAtZero
@[deprecated log3_wordAtZero (since := "2026-12-12")] theorem log3_32 : type_of% @log3_wordAtZero := @log3_wordAtZero
@[deprecated log4_wordAtZero (since := "2026-12-12")] theorem log4_32 : type_of% @log4_wordAtZero := @log4_wordAtZero

end Solcore.Prove.StdLaws
