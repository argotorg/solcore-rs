import StdProofs.StorageArrays
import StdProofs.StorageBytes
import StdProofs.StorageArrayLoops

/-! Plan T, lane K: storage arrays at a type the project names, the laws std's proofs give at
std's own element types, keys and values, and short storage strings. -/

namespace Solcore.Prove.StdProofsTest.TStorage
open StdLaws SourceSemantics Dynamic Eval
open Core (Word)

-- An array of `int8`, a one-slot element std's proofs do not name.
solcore_size_leaf Sol.Std.signed.«impl#StorageSize<int8>» : 1 as Int8Size
solcore_storage_array at TypeSystem.Ty.constructor (.declaration Sol.Std.signed.int8.id) as Int8Array with Int8Size

example {p : Program} (ext : Sol.Std.program.Extends p) (k i : Word) (h : Heap) (inside : i < h.evm.storage k) :
    CallOutcome (invokeBody p (Int8Array.Lvalue.body p) Int8Array.Lvalue.evidence
        [.product (storedAt (arrayType (.constructor (.declaration Sol.Std.signed.int8.id))) k) (uintValue i)]) h
      (.ok (storedAt (.constructor (.declaration Sol.Std.signed.int8.id)) ((arrayData k).add i)))
      (hashWordMemory k h.evm) := by
  simpa [panicUnless, panicStateUnless, inside] using Int8Array.Lvalue.law ext k i h

-- `pop` on an empty array panics with 0x31 and leaves storage alone.
example {p : Program} (ext : Sol.Std.program.Extends p) (k : Word) (h : Heap) (empty : h.evm.storage k = Word.zero) :
    CallOutcome (invokeBody p (ArrayUint.Pop.body p) ArrayUint.Pop.evidence [storedAt (arrayType uintTy) k]) h
      (.error (.fault (.halted (.revert (panicBytes (Word.ofNatModulo 0x31))))))
      (panicState (Word.ofNatModulo 0x31) h.evm) := by
  simpa [panicUnless, panicStateUnless, empty] using ArrayUint.Pop.law ext k h

-- `push` below the largest length writes the value's flag word for a `bool` element.
example {p : Program} (ext : Sol.Std.program.Extends p) (k : Word) (b : Bool) (h : Heap)
    (room : h.evm.storage k ≠ Word.maximum) :
    CallOutcome (invokeBody p (ArrayBool.Push.body p) ArrayBool.Push.evidence
        [storedAt (arrayType (.constructor (.builtin .bool))) k, .bool b]) h
      (.ok .unit) (pushState k (flagWord b) h.evm) := by
  simpa [panicUnless, panicStateUnless, room] using ArrayBool.Push.law ext k b h

-- A mapping read at a `uint256` key and a `bool` value.
example {p : Program} (ext : Sol.Std.program.Extends p) (m key : Word) (h : Heap) :
    CallOutcome (invokeBody p (MapUintBool.Rvalue.body p) MapUintBool.Rvalue.evidence
        [.product (storedAt (mapType uintTy (.constructor (.builtin .bool))) m) (uintValue key)]) h
      (.ok (.bool (decide (h.evm.storage (mapSlot m key) ≠ Word.zero)))) (hashMemory m key h.evm) :=
  MapUintBool.Rvalue.law ext m key h

-- `StorageType` at a `sum` of two words and `()`: a tag test, and a write per alternative.
solcore_storage_type_laws at (sumType (TypeSystem.Ty.product (.constructor (.builtin .word)) uintTy) TypeSystem.Ty.unit)
  as PairOrUnit

example {p : Program} (ext : Sol.Std.program.Extends p) (k : Word) (h : Heap) :
    CallOutcome (invokeBody p (PairOrUnit.TypeStore.body p) PairOrUnit.TypeStore.evidence
      [.word k, inrValue (TypeSystem.Ty.product (.constructor (.builtin .word)) uintTy) TypeSystem.Ty.unit .unit]) h
      (.ok .unit) (Evm.sstore k (Word.ofNatModulo 1) h.evm) :=
  PairOrUnit.TypeStore.law_inr ext k h

-- `StorageSize` at pairs, nested: `solcore_size_pair` proves the size from the components' laws.
solcore_size_pair SizeWord SizeUint as WordUintSize
solcore_size_pair WordUintSize SizeAddress as WordUintAddressSize

example {p : Program} (ext : Sol.Std.program.Extends p) (proxy : Value) (h : Heap) :
    CallOutcome (invokeBody p (WordUintAddressSize.body p) WordUintAddressSize.evidence [proxy]) h
      (.ok (.word (Word.ofNatModulo 3))) h.evm := WordUintAddressSize.law ext proxy h

#print axioms PairOrUnit.TypeLoad.law
#print axioms WordUintAddressSize.law

-- `a = b` for storage arrays of `uint256`: nothing at the same slot, else the copy.
example {p : Program} (ext : Sol.Std.program.Extends p) (d s : Word) (h : Heap) (ne : d ≠ s) :
    CallOutcome (invokeBody p (ArrayUint.Store.body p) ArrayUint.Store.evidence
      [storedAt (arrayType uintTy) d, storedAt (arrayType uintTy) s]) h (.ok .unit)
      (copyElems d s (h.evm.storage s).val Word.zero (resizeState d (h.evm.storage s) h.evm)) := by
  simpa [arrayCopyState, ne] using ArrayUint.Store.law ext d s h

#print axioms ArrayWord.WriteLoop.law
#print axioms ArrayUint.Write.law
#print axioms ArrayAddress.CopySlot.law
#print axioms ArrayBytes32.Store.law

-- `xs = ys` from a memory array of `uint256` at 128 (the free memory pointer's start): `xs`'s length
-- becomes `ys`'s length word, then the words.
example {p : Program} (ext : Sol.Std.program.Extends p) (d : Word) (h : Heap)
    (fits : 128 + 32 * (1 + (Evm.readWord h.evm.memory 128).val) ≤ Core.wordModulus) :
    CallOutcome (applyFunction p ArrayUint.Lit.instantiation ArrayUint.Lit.evidence
      [storedAt (arrayType uintTy) d, memArray uintTy (Word.ofNatModulo 128)]) h (.ok .unit)
      (arrayLitState d (Word.ofNatModulo 128) h.evm) :=
  ArrayUint.Lit.law ext d (Word.ofNatModulo 128) h (by decide) fits

#print axioms ArrayUint.LitLoop.law
#print axioms ArrayBytes32.Lit.law
#print axioms ArrayWord.Lit.law
#print axioms PairOrUnit.TypeStore.law_inl
#print axioms WordAndOption.TypeLoad.law
#print axioms Int8Array.SetLength.law
#print axioms Int8Array.Pop.law
#print axioms ArrayWord.Offset.law
#print axioms ArrayAddress.Rvalue.law
#print axioms ArrayBool.Push.law
#print axioms ArrayString.Element.law
#print axioms MapWordUint.Rvalue.law
#print axioms UnitType.Store.law
#print axioms UnitType.Load.law
#print axioms SizeMemoryBytes.law

-- Writing the empty string to a `storage(string)` zeroes its slot.
example {p : Program} (ext : Sol.Std.program.Extends p) (k src : Word) (h : Heap)
    (empty : Evm.readWord h.evm.memory src.val = Word.zero) (fits : src.val + 64 ≤ Core.wordModulus) :
    CallOutcome (invokeBody p (StoredString.Write.body p) StoredString.Write.evidence
        [storedAt (.constructor (.builtin .string)) k,
          Tactic.storageRef Sol.Std.std.memory.id (.constructor (.builtin .string)) src]) h
      (.ok .unit) (Evm.sstore k Word.zero (UnitABI.grow h.evm (src.val + 32))) := by
  simpa [shortStored, empty] using StoredString.Write.law ext k src h (by rw [empty]; decide) fits

#print axioms loadBytes_short
#print axioms storeBytes_short
#print axioms StoredBytes.Load.law
#print axioms StoredMemoryString.Store.law
#print axioms MemrefUint.Store.law
#print axioms MemrefBytes32.Load.law
#print axioms ArrayString.Rvalue.law
#print axioms ArrayBytes.Push.law
#print axioms MemoryBytes.Read.law
end Solcore.Prove.StdProofsTest.TStorage
