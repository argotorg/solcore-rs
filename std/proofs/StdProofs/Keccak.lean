import StdProofs.Messages
import StdProofs.Reps

/-! Keccak, and the word operators a lock contract uses, each law by `solcore_run`: `hash1`,
`erc7201` at a string, `bnotWord`, `BitNot` at `word` and `uint256`, and `%` at `word`. A hash keeps
its input's bytes, so it stays symbolic on a variable and the run's `concreteKeccak` computes it on
literal bytes. -/

namespace Solcore.Prove.StdLaws
open Tactic Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word)

solcore_prepare Sol.Std.std.hash1.definition as Hash1
solcore_prepare Sol.Std.std.bnotWord.definition as BnotWord
solcore_prepare Sol.Std.std.«impl#BitNot<word>».bnot.definition as WordBnot
solcore_prepare Sol.Std.std.«impl#BitNot<uint256>».bnot.definition as UintBnot
solcore_prepare Sol.Std.std.erc7201.definition as Erc7201
solcore_prepare Sol.Std.std.«impl#Mod<word>».mod.definition as WordMod

/-- Memory after `hash1` wrote its word at 0. -/
def hashWordMemory (x : Word) (s : Evm.State) : Evm.State :=
  { s with memory := Evm.writeWord s.memory 0 x, memorySize := max s.memorySize 32 }

@[solcore_eval] theorem storage_hashWordMemory (x : Word) (s : Evm.State) :
    (hashWordMemory x s).storage = s.storage := rfl

@[solcore_eval] theorem caller_hashWordMemory (x : Word) (s : Evm.State) :
    Evm.caller (hashWordMemory x s) = Evm.caller s := rfl

@[solcore_eval] theorem freePtr_hashWordMemory (x : Word) (s : Evm.State) :
    freePtr (hashWordMemory x s) = freePtr s :=
  Evm.readWord_writeWord_disjoint _ 64 0 x (Or.inr (by decide))

instance Allocated.hashWordMemory {s t : Evm.State} {c : Nat} [at_ : Allocated s t c] (x : Word) :
    Allocated (hashWordMemory x s) t c :=
  ⟨(freePtr_hashWordMemory x s).trans at_.ptr⟩

/-- The ERC-7201 slot of a namespace id's bytes:
`keccak256(abi.encode(uint256(keccak256(id)) - 1)) & ~bytes32(uint256(0xff))`. -/
def erc7201Slot (id : Evm.Bytes) : Word :=
  (Evm.hashBytes (Evm.wordBytes ((Evm.hashBytes id).sub (Word.ofNatModulo 1)))).bitAnd
    (Word.bitNot (Word.ofNatModulo 255))

section
variable {p : SourceSemantics.Program} (ext : Sol.Std.program.Extends p)
include ext

@[solcore_law] theorem hash1_law (x : Word) (h : Heap) :
    CallOutcome (applyFunction p Hash1.instantiation [] [.word x]) h
      (.ok (.word (Evm.hashBytes (Evm.wordBytes x)))) (hashWordMemory x h.evm) := by
  have keccak (h : Heap) : CallOutcome
      (applyFunction p OpKeccak256.instantiation [] [.word Word.zero, .word (Word.ofNatModulo 32)]) h
      (.ok (.word (Evm.hashBytes (Evm.readBytes h.evm.memory 0 32))))
      { h.evm with memorySize := max h.evm.memorySize 32 } :=
    OpcodeLaw.keccak256 ext _ _ h _ _ rfl
  solcore_run Hash1 [hashWordMemory, Nat.max_assoc]

@[solcore_law] theorem bnotWord_law (x : Word) (h : Heap) :
    CallOutcome (applyFunction p BnotWord.instantiation [] [.word x]) h
      (.ok (.word x.bitNot)) h.evm := by
  have not := OpcodeLaw.bitNot ext
  solcore_run BnotWord [Evm.not]

@[solcore_law] theorem wordBnot_law (x : Word) (h : Heap) :
    CallOutcome (invokeBody p (WordBnot.body p) [] [.word x]) h (.ok (.word x.bitNot)) h.evm := by
  solcore_run WordBnot

@[solcore_law] theorem uintBnot_law (x : Word) (h : Heap) :
    CallOutcome (invokeBody p (UintBnot.body p) [] [uintValue x]) h (.ok (uintValue x.bitNot)) h.evm := by
  solcore_run UintBnot

@[solcore_law] theorem wordMod_law (a b : Word) (h : Heap) :
    CallOutcome (invokeBody p (WordMod.body p) [] [.word a, .word b]) h (.ok (.word (a.umod b))) h.evm := by
  solcore_run WordMod

@[solcore_law] theorem erc7201_law (id : Evm.Bytes) (h : Heap) :
    CallOutcome (applyFunction p Erc7201.instantiation [] [.string id]) h
      (.ok (nominalWord Sol.Std.std.bytes32.id (erc7201Slot id))) h.evm := by
  solcore_run Erc7201 [erc7201Slot]
end

end Solcore.Prove.StdLaws
