import StdProofs.Derive

/-! The one-word types' basic laws, each by `solcore_run` or `solcore_word_rep`: their storage sizes
(`bool`'s is std's default `StorageSize<self>`), word addition, the one-word representations of
`address`, `uint256` and `word`, and `hash2`. -/

namespace Solcore.Prove.StdLaws
open Tactic Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word)

solcore_prepare Sol.Std.std.«impl#StorageSize<()>».size.definition as SizeUnit
solcore_prepare Sol.Std.std.«impl#StorageSize<word>».size.definition as SizeWord
solcore_prepare Sol.Std.std.«impl#StorageSize<address>».size.definition as SizeAddress
solcore_prepare Sol.Std.std.«impl#StorageSize<uint256>».size.definition as SizeUint
solcore_prepare Sol.Std.std.«impl#StorageSize<$0>».size.definition as SizeBool
  at [TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.builtin TypeSystem.BuiltinType.bool)]
solcore_prepare Sol.Std.std.addWord.definition as AddWord
solcore_prepare Sol.Std.std.«impl#Add<word>».add.definition as PlusWord
solcore_word_rep Sol.Std.std.«impl#Typedef<address,word>» as RepAddress using addressValue
solcore_word_rep Sol.Std.std.«impl#Typedef<uint256,word>» as RepUint using uintValue
solcore_word_rep Sol.Std.std.«impl#Typedef<$0,$0>» as RepWord at [.word] using Value.word
solcore_prepare Sol.Std.std.hash2.definition as Hash2

variable {p : SourceSemantics.Program} (ext : Sol.Std.program.Extends p)
include ext

@[solcore_law] theorem sizeWord_law (proxy : Value) (h : Heap) :
    CallOutcome (invokeBody p (SizeWord.body p) [] [proxy]) h
      (.ok (.word (Word.ofNatModulo 1))) h.evm := by
  solcore_run SizeWord

@[solcore_law] theorem sizeAddress_law (proxy : Value) (h : Heap) :
    CallOutcome (invokeBody p (SizeAddress.body p) [] [proxy]) h
      (.ok (.word (Word.ofNatModulo 1))) h.evm := by
  solcore_run SizeAddress

@[solcore_law] theorem sizeUint_law (proxy : Value) (h : Heap) :
    CallOutcome (invokeBody p (SizeUint.body p) [] [proxy]) h
      (.ok (.word (Word.ofNatModulo 1))) h.evm := by
  solcore_run SizeUint

@[solcore_law] theorem sizeBool_law (proxy : Value) (h : Heap) :
    CallOutcome (invokeBody p (SizeBool.body p) [] [proxy]) h
      (.ok (.word (Word.ofNatModulo 1))) h.evm := by
  solcore_run SizeBool

@[solcore_law] theorem sizeUnit_law (proxy : Value) (h : Heap) :
    CallOutcome (invokeBody p (SizeUnit.body p) [] [proxy]) h
      (.ok (.word (Word.ofNatModulo 0))) h.evm := by
  solcore_run SizeUnit

@[solcore_law] theorem addWord_law (x y : Word) (h : Heap) :
    CallOutcome (applyFunction p AddWord.instantiation [] [.word x, .word y]) h
      (.ok (.word (x.add y))) h.evm := by
  solcore_run AddWord

@[solcore_law] theorem plusWord_law (x y : Word) (h : Heap) :
    CallOutcome (invokeBody p (PlusWord.body p) [] [.word x, .word y]) h
      (.ok (.word (x.add y))) h.evm := by
  solcore_run PlusWord

@[solcore_law] theorem hash2_law (x y : Word) (h : Heap) :
    CallOutcome (applyFunction p Hash2.instantiation [] [.word x, .word y]) h
      (.ok (.word (mapSlot x y))) (hashMemory x y h.evm) := by
  solcore_run Hash2 [hash_input, mapSlot, hashMemory, Nat.max_assoc]

end Solcore.Prove.StdLaws
