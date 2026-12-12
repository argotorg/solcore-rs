import StdProofs.PairOrder
import StdProofs.Layout
import StdProofs.Storage

/-! std's storage sizes, a mapping, a derived law and a pair order at std's own types
(moved from solcore-lean's `Tactic/Test/Layout.lean`; unchanged). -/

namespace Solcore.Prove.StdProofsTest.Layout
open StdLaws SourceSemantics Dynamic Eval
open Core (Word)
open Solcore.Prove.Tactic (implEvidence evidenceDictionary)

solcore_size_leaf Sol.Std.signed.«impl#StorageSize<int8>» : 1 as SignedByteSize

-- A sum containing a two-word product, with a unit alternative.
solcore_size_pair SizeWord SizeWord as TwoWords
solcore_size_sum TwoWords SizeUnit as Tagged

example {p : Program} (ext : Sol.Std.program.Extends p) (proxy : Value) (h : Heap) :
    CallOutcome (invokeBody p (Tagged.body p) Tagged.evidence [proxy]) h
      (.ok (.word (Word.ofNatModulo 3))) h.evm := Tagged.law ext proxy h

solcore_mapping uintTy (.constructor (.builtin .word)) using RepUint.member RepUint.encode as WordMap

example {p : Program} (ext : Sol.Std.program.Extends p) (base key : Word) (h : Heap) :
    CallOutcome (applyFunction p WordMap.Index.instantiation WordMap.Index.evidence
      [storedAt (mapType uintTy .word) base, uintValue key]) h
      (.ok (storedAt .word (mapSlot base key))) (hashMemory base key h.evm) := WordMap.Index.law ext base key h

solcore_derive Sol.Std.std.ne.definition as NeWord at [.word]
  with evidenceDictionary [implEvidence Sol.Std.std.«impl#Eq<word>».signature [] []]
  | (a b : Word) => [.word a, .word b] yields (.ok (.bool (decide (a ≠ b)))) leaving id

solcore_pair_order wordOrder uintOrder as WordAndUint

#print axioms WordAndUint.law
#print axioms NeWord.law
#print axioms Tagged.law
#print axioms WordMap.Index.law
end Solcore.Prove.StdProofsTest.Layout
