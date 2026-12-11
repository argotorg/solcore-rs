import StdProofs.StorageArrays

/-! Plan T, lane K: storage arrays at a type the project names, and the laws std's proofs give at
std's own element types, keys and values. -/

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

#print axioms Int8Array.SetLength.law
#print axioms Int8Array.Pop.law
#print axioms ArrayWord.Offset.law
#print axioms ArrayAddress.Rvalue.law
#print axioms ArrayBool.Push.law
#print axioms ArrayString.Element.law
#print axioms MapWordUint.Rvalue.law
#print axioms UnitType.Store.law
#print axioms SizeMemoryBytes.law
end Solcore.Prove.StdProofsTest.TStorage
