import StdProofs
import Sol.Main

/-! `tests/e2e/abi-tuple-wire`, the module `abi_tuple_wire` of `Sol.Main` (its contract `Wire`):
the methods that add the words of their arguments, tuples matched, with `strlen` of a
`memory<string>` component (returns, and `f`'s checked addition's revert); `staticResult`, which
returns `(7, 9)`, and `twoResults` and `oneResult`, which return `(7, "hi")` with the string built
from a literal (`staticResult` and `oneResult` in a `TupleValue`). `arr` indexes a calldata array of
`(uint256, memory<string>)`: an element decodes into memory (`arr_call`), an index past the end panics
with `0x32` (`arr_call_reverts`); `arrayNested` reads the first element of an array of
`((uint256, memory<string>), uint256)`, whose head is a nested tuple behind its own offset. Wire's entry: a miss reverts exactly, and every
method and the default fallback reject payment. The five rows with a string argument (`flat`, `g`,
`aliasArg`, `mid`, `nested`) return their sums from canonical calldata (`flat_entry` to
`nested_entry`), the string's bytes in memory where decoding puts them; `arr` returns from canonical
calldata holding the array (`arr_entry`) and reverts past its end (`arr_entry_bounds`). Seven of its rows reach their method through the
compiler's adapter, which the certificate names; `f`'s adapter returns and reverts as `f` does
(`solcore_dispatch_adapter`, from `f`'s outcome at every caller's cells), and a call to `f(x, y)`
returns the encoded sum through the adapter, or reverts with its panic (`f_entry`, `f_entry_reverts`).
`staticResult_entry` gives the bytes of 7 and 9 in order. `twoResults_entry` and `oneResult_entry`
give the buffer `abi_encode` builds for the result with a string. -/
namespace Solcore.Prove.E2ETest.AbiTupleWire
open StdLaws SourceSemantics Dynamic Eval UnitABI
open Core (Word wordModulus)
open Tactic (storageRef stringAllocation allocWord_eq_stringAllocation)

solcore_prepare Sol.Main.abi_tuple_wire.Wire.contract["f"] as F
solcore_prepare Sol.Main.abi_tuple_wire.Wire.contract["g"] as G
solcore_prepare Sol.Main.abi_tuple_wire.Wire.contract["flat"] as Flat
solcore_prepare Sol.Main.abi_tuple_wire.Wire.contract["aliasArg"] as AliasArg
solcore_prepare Sol.Main.abi_tuple_wire.Wire.contract["mid"] as Mid
solcore_prepare Sol.Main.abi_tuple_wire.Wire.contract["nested"] as Nested
solcore_prepare Sol.Main.abi_tuple_wire.Wire.contract["staticResult"] as StaticResult
solcore_prepare Sol.Main.abi_tuple_wire.Wire.contract["twoResults"] as TwoResults
solcore_prepare Sol.Main.abi_tuple_wire.Wire.contract["oneResult"] as OneResult
solcore_prepare Sol.Main.abi_tuple_wire.Wire.contract["arr"] as Arr
solcore_prepare Sol.Main.abi_tuple_wire.Wire.contract["arrayNested"] as ArrayNested
solcore_dispatch_adapter Sol.Main.abi_tuple_wire.Wire.contract "f" using F as FAdapter
solcore_dispatch_adapter Sol.Main.abi_tuple_wire.Wire.contract "staticResult" using StaticResult as StaticAdapter
solcore_dispatch_adapter Sol.Main.abi_tuple_wire.Wire.contract "oneResult" using OneResult as OneAdapter
solcore_dispatch_adapter Sol.Main.abi_tuple_wire.Wire.contract "g" using G as GAdapter
solcore_dispatch_adapter Sol.Main.abi_tuple_wire.Wire.contract "aliasArg" using AliasArg as AliasAdapter
solcore_dispatch_adapter Sol.Main.abi_tuple_wire.Wire.contract "mid" using Mid as MidAdapter
solcore_dispatch_adapter Sol.Main.abi_tuple_wire.Wire.contract "nested" using Nested as NestedAdapter

/-- `(uint256, uint256)` and `(uint256, memory<string>)`, the tuples `staticResult` and `oneResult`
return in a `TupleValue`. -/
noncomputable abbrev uintPairTy : TypeSystem.Ty := .product uintTy uintTy
noncomputable abbrev uintStringTy : TypeSystem.Ty :=
  .product uintTy (.application (.constructor (.declaration Sol.Std.std.memory.id)) (.constructor (.builtin .string)))

/-- `((uint256, memory<string>), uint256)`, `nested`'s parameter. -/
noncomputable abbrev nestedTy : TypeSystem.Ty := .product uintStringTy uintTy

/-- The literal `"hi"`. -/
abbrev hi : Evm.Bytes := [104, 105]

/-- `(7, "hi")`, the string at `ptr`. -/
noncomputable abbrev sevenHi (ptr : Word) : Value :=
  .product (uintValue (Word.ofNatModulo 7)) (storageRef Sol.Std.std.memory.id (.constructor (.builtin .string)) ptr)

/-- The length and padded bytes of `"hi"` fit at every entry pointer. -/
@[solcore_entry_premise] theorem entry_hi_space (s : Evm.State) : FreeMemory (entryMemory s) 64 := by
  refine ⟨entry_above s, ?_⟩
  rw [entryMemory_freePtr]
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (entryPtr_upper s) 64) (by decide)

/-- `arr`'s elements as `ABI/Canonical`'s arguments: each `(n, bs)` a dynamic tuple. -/
noncomputable abbrev arrElems (xs : List (Word × Evm.Bytes)) : List Arg :=
  xs.map fun x => .pair (.uint x.1) (.bytesLike (.constructor (.builtin .string)) x.2)

/-- `arrayNested`'s elements: each `((n, bs), z)` a dynamic tuple whose head `(n, bs)` is a nested
tuple behind its own offset. -/
noncomputable abbrev nestedElems (xs : List ((Word × Evm.Bytes) × Word)) : List Arg :=
  xs.map fun x => .pair (.tuple (.pair (.uint x.1.1) (.bytesLike (.constructor (.builtin .string)) x.1.2))) (.uint x.2)

/-- The length word of the string at `b`. -/
abbrev lenAt (s : Evm.State) (b : Word) : Word := Evm.readWord s.memory b.val

section
variable {p : Program} (ext : Sol.Main.program.Extends p)
include ext

theorem f_returns (x y : Word) (s : Evm.State) (ok : AddFits x y) :
    Returns p (F.body p) [] [.product (uintValue x) (uintValue y)] s (uintValue (x.add y)) s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run F [StdLaws.checkedResult, checkedState, ok]

theorem f_reverts (x y : Word) (s : Evm.State) (over : ¬ AddFits x y) :
    Reverts p (F.body p) [] [.product (uintValue x) (uintValue y)] s (panicBytes arithmeticCode) := by
  apply reverts_of_found_fault
  intro h start
  subst s
  solcore_run F [StdLaws.checkedResult, checkedState, over]

/-- `f`'s outcome at any heap, the form `FAdapter`'s law takes. -/
theorem f_call (x y : Word) (h : Heap) (ok : AddFits x y) :
    CallOutcome (invokeBody p (F.body p) [] [.product (uintValue x) (uintValue y)]) h
      (.ok (uintValue (x.add y))) h.evm := by
  solcore_run F [StdLaws.checkedResult, checkedState, ok]

theorem f_call_reverts (x y : Word) (h : Heap) (over : ¬ AddFits x y) :
    CallOutcome (invokeBody p (F.body p) [] [.product (uintValue x) (uintValue y)]) h
      (.error (.fault (.halted (.revert (panicBytes arithmeticCode))))) (panicState arithmeticCode h.evm) := by
  solcore_run F [StdLaws.checkedResult, checkedState, over]

/-- The adapter dispatch calls for `f` takes `TupleValue((x, y))` and returns `f`'s sum. -/
theorem fAdapter_returns (x y : Word) (s : Evm.State) (ok : AddFits x y) :
    Returns p (FAdapter.body p) FAdapter.evidence [uintPairValue x y] s (uintValue (x.add y)) s :=
  FAdapter.returns ext _ s _ s fun cells => f_call ext x y ⟨cells, s⟩ ok

/-- The same at the adapter's global function, where dispatch calls it. -/
theorem fAdapter_call (x y : Word) (h : Heap) (ok : AddFits x y) :
    CallOutcome (applyFunction p FAdapter.instantiation FAdapter.evidence [uintPairValue x y]) h
      (.ok (uintValue (x.add y))) h.evm :=
  FAdapter.call ext _ h _ _ fun cells => f_call ext x y ⟨cells, h.evm⟩ ok

/-- ... and reverts with `f`'s arithmetic panic when the sum overflows. -/
theorem fAdapter_reverts (x y : Word) (s : Evm.State) (over : ¬ AddFits x y) :
    Reverts p (FAdapter.body p) FAdapter.evidence [uintPairValue x y] s (panicBytes arithmeticCode) :=
  FAdapter.reverts ext _ s (.halted (.revert (panicBytes arithmeticCode))) _ (panicState arithmeticCode s) rfl
    fun cells => f_call_reverts ext x y ⟨cells, s⟩ over

theorem fAdapter_call_reverts (x y : Word) (h : Heap) (over : ¬ AddFits x y) :
    CallOutcome (applyFunction p FAdapter.instantiation FAdapter.evidence [uintPairValue x y]) h
      (.error (.fault (.halted (.revert (panicBytes arithmeticCode))))) (panicState arithmeticCode h.evm) :=
  FAdapter.call ext _ h _ _ fun cells => f_call_reverts ext x y ⟨cells, h.evm⟩ over

theorem g_returns (a b : Word) (s : Evm.State) (room : b.val + 32 ≤ wordModulus)
    (ok : AddFits a (lenAt s b)) :
    Returns p (G.body p) [] [.product (uintValue a) (RepMemoryString.encode b)] s
      (uintValue (a.add (lenAt s b))) (grow s (b.val + 32)) := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run G [StdLaws.checkedResult, checkedState, uint_constructed, room, ok]

theorem aliasArg_returns (a b : Word) (s : Evm.State) (room : b.val + 32 ≤ wordModulus)
    (ok : AddFits a (lenAt s b)) :
    Returns p (AliasArg.body p) [] [.product (uintValue a) (RepMemoryString.encode b)] s
      (uintValue (a.add (lenAt s b))) (grow s (b.val + 32)) := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run AliasArg [StdLaws.checkedResult, checkedState, uint_constructed, room, ok]

theorem flat_returns (a b : Word) (s : Evm.State) (room : b.val + 32 ≤ wordModulus)
    (ok : AddFits a (lenAt s b)) :
    Returns p (Flat.body p) [] [uintValue a, RepMemoryString.encode b] s
      (uintValue (a.add (lenAt s b))) (grow s (b.val + 32)) := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run Flat [StdLaws.checkedResult, checkedState, uint_constructed, room, ok]

theorem mid_returns (a n b z : Word) (s : Evm.State) (room : b.val + 32 ≤ wordModulus)
    (ok1 : AddFits a n) (ok2 : AddFits (a.add n) (lenAt s b)) (ok3 : AddFits ((a.add n).add (lenAt s b)) z) :
    Returns p (Mid.body p) [] [uintValue a, .product (uintValue n) (RepMemoryString.encode b), uintValue z] s
      (uintValue (((a.add n).add (lenAt s b)).add z)) (grow s (b.val + 32)) := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run Mid [StdLaws.checkedResult, checkedState, uint_constructed, room, ok1, ok2, ok3]

theorem nested_returns (n b z : Word) (s : Evm.State) (room : b.val + 32 ≤ wordModulus)
    (ok1 : AddFits n (lenAt s b)) (ok2 : AddFits (n.add (lenAt s b)) z) :
    Returns p (Nested.body p) [] [.product (.product (uintValue n) (RepMemoryString.encode b)) (uintValue z)] s
      (uintValue ((n.add (lenAt s b)).add z)) (grow s (b.val + 32)) := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run Nested [StdLaws.checkedResult, checkedState, uint_constructed, room, ok1, ok2]

/-- `flat` with the string's bytes `bs` at `b` (`HoldsBytes`): the form a dynamic row's entry
takes, the pointer and the bytes as decoding leaves them. -/
theorem flat_returns_bytes (a : Word) (bs : Evm.Bytes) (b : Word) (s : Evm.State)
    (holds : HoldsBytes s.memory b.val bs) (room : b.val + 32 ≤ wordModulus)
    (ok : AddFits a (Word.ofNatModulo bs.length)) :
    Returns p (Flat.body p) [] [uintValue a, RepMemoryString.encode b] s
      (uintValue (a.add (Word.ofNatModulo bs.length))) (grow s (b.val + 32)) := by
  have len : lenAt s b = Word.ofNatModulo bs.length := holds.1
  rw [← len] at ok ⊢
  exact flat_returns ext a b s room ok

theorem flat_call (a : Word) (bs : Evm.Bytes) (b : Word) (h : Heap)
    (holds : HoldsBytes h.evm.memory b.val bs) (room : b.val + 32 ≤ wordModulus)
    (ok : AddFits a (Word.ofNatModulo bs.length)) :
    CallOutcome (applyFunction p Flat.instantiation [] [uintValue a, RepMemoryString.encode b]) h
      (.ok (uintValue (a.add (Word.ofNatModulo bs.length)))) (grow h.evm (b.val + 32)) := by
  have len : lenAt h.evm b = Word.ofNatModulo bs.length := holds.1
  rw [← len] at ok ⊢
  solcore_run Flat [StdLaws.checkedResult, checkedState, uint_constructed, room, ok]

/-- `g` with the string's bytes `bs` at `b` (`HoldsBytes`), at any heap. -/
theorem g_call (a : Word) (bs : Evm.Bytes) (b : Word) (h : Heap)
    (holds : HoldsBytes h.evm.memory b.val bs) (room : b.val + 32 ≤ wordModulus)
    (ok : AddFits a (Word.ofNatModulo bs.length)) :
    CallOutcome (invokeBody p (G.body p) [] [.product (uintValue a) (RepMemoryString.encode b)]) h
      (.ok (uintValue (a.add (Word.ofNatModulo bs.length)))) (grow h.evm (b.val + 32)) := by
  have len : lenAt h.evm b = Word.ofNatModulo bs.length := holds.1
  rw [← len] at ok ⊢
  solcore_run G [StdLaws.checkedResult, checkedState, uint_constructed, room, ok]

/-- The adapter dispatch calls for `g` returns `g`'s sum. -/
theorem gAdapter_returns (a : Word) (bs : Evm.Bytes) (b : Word) (s : Evm.State)
    (holds : HoldsBytes s.memory b.val bs) (room : b.val + 32 ≤ wordModulus)
    (ok : AddFits a (Word.ofNatModulo bs.length)) :
    Returns p (GAdapter.body p) GAdapter.evidence [tupleValue uintStringTy (.product (uintValue a) (RepMemoryString.encode b))] s
      (uintValue (a.add (Word.ofNatModulo bs.length))) (grow s (b.val + 32)) :=
  GAdapter.returns ext _ s _ _ fun cells => g_call ext a bs b ⟨cells, s⟩ holds room ok

theorem gAdapter_call (a : Word) (bs : Evm.Bytes) (b : Word) (h : Heap)
    (holds : HoldsBytes h.evm.memory b.val bs) (room : b.val + 32 ≤ wordModulus)
    (ok : AddFits a (Word.ofNatModulo bs.length)) :
    CallOutcome (applyFunction p GAdapter.instantiation GAdapter.evidence [tupleValue uintStringTy (.product (uintValue a) (RepMemoryString.encode b))]) h
      (.ok (uintValue (a.add (Word.ofNatModulo bs.length)))) (grow h.evm (b.val + 32)) :=
  GAdapter.call ext _ h _ _ fun cells => g_call ext a bs b ⟨cells, h.evm⟩ holds room ok

/-- `aliasArg` with the string's bytes `bs` at `b` (`HoldsBytes`), at any heap. -/
theorem aliasArg_call (a : Word) (bs : Evm.Bytes) (b : Word) (h : Heap)
    (holds : HoldsBytes h.evm.memory b.val bs) (room : b.val + 32 ≤ wordModulus)
    (ok : AddFits a (Word.ofNatModulo bs.length)) :
    CallOutcome (invokeBody p (AliasArg.body p) [] [.product (uintValue a) (RepMemoryString.encode b)]) h
      (.ok (uintValue (a.add (Word.ofNatModulo bs.length)))) (grow h.evm (b.val + 32)) := by
  have len : lenAt h.evm b = Word.ofNatModulo bs.length := holds.1
  rw [← len] at ok ⊢
  solcore_run AliasArg [StdLaws.checkedResult, checkedState, uint_constructed, room, ok]

/-- The adapter dispatch calls for `aliasArg` returns `aliasArg`'s sum. -/
theorem aliasAdapter_returns (a : Word) (bs : Evm.Bytes) (b : Word) (s : Evm.State)
    (holds : HoldsBytes s.memory b.val bs) (room : b.val + 32 ≤ wordModulus)
    (ok : AddFits a (Word.ofNatModulo bs.length)) :
    Returns p (AliasAdapter.body p) AliasAdapter.evidence [tupleValue uintStringTy (.product (uintValue a) (RepMemoryString.encode b))] s
      (uintValue (a.add (Word.ofNatModulo bs.length))) (grow s (b.val + 32)) :=
  AliasAdapter.returns ext _ s _ _ fun cells => aliasArg_call ext a bs b ⟨cells, s⟩ holds room ok

theorem aliasAdapter_call (a : Word) (bs : Evm.Bytes) (b : Word) (h : Heap)
    (holds : HoldsBytes h.evm.memory b.val bs) (room : b.val + 32 ≤ wordModulus)
    (ok : AddFits a (Word.ofNatModulo bs.length)) :
    CallOutcome (applyFunction p AliasAdapter.instantiation AliasAdapter.evidence [tupleValue uintStringTy (.product (uintValue a) (RepMemoryString.encode b))]) h
      (.ok (uintValue (a.add (Word.ofNatModulo bs.length)))) (grow h.evm (b.val + 32)) :=
  AliasAdapter.call ext _ h _ _ fun cells => aliasArg_call ext a bs b ⟨cells, h.evm⟩ holds room ok

/-- `mid` with the string's bytes `bs` at `b` (`HoldsBytes`), at any heap. -/
theorem mid_call (a n : Word) (bs : Evm.Bytes) (b z : Word) (h : Heap)
    (holds : HoldsBytes h.evm.memory b.val bs) (room : b.val + 32 ≤ wordModulus)
    (ok1 : AddFits a n) (ok2 : AddFits (a.add n) (Word.ofNatModulo bs.length))
    (ok3 : AddFits ((a.add n).add (Word.ofNatModulo bs.length)) z) :
    CallOutcome (invokeBody p (Mid.body p) [] [uintValue a, .product (uintValue n) (RepMemoryString.encode b), uintValue z]) h
      (.ok (uintValue (((a.add n).add (Word.ofNatModulo bs.length)).add z))) (grow h.evm (b.val + 32)) := by
  have len : lenAt h.evm b = Word.ofNatModulo bs.length := holds.1
  rw [← len] at ok2 ok3 ⊢
  solcore_run Mid [StdLaws.checkedResult, checkedState, uint_constructed, room, ok1, ok2, ok3]

/-- The adapter dispatch calls for `mid` returns `mid`'s sum. -/
theorem midAdapter_returns (a n : Word) (bs : Evm.Bytes) (b z : Word) (s : Evm.State)
    (holds : HoldsBytes s.memory b.val bs) (room : b.val + 32 ≤ wordModulus)
    (ok1 : AddFits a n) (ok2 : AddFits (a.add n) (Word.ofNatModulo bs.length))
    (ok3 : AddFits ((a.add n).add (Word.ofNatModulo bs.length)) z) :
    Returns p (MidAdapter.body p) MidAdapter.evidence [uintValue a, tupleValue uintStringTy (.product (uintValue n) (RepMemoryString.encode b)), uintValue z] s
      (uintValue (((a.add n).add (Word.ofNatModulo bs.length)).add z)) (grow s (b.val + 32)) :=
  MidAdapter.returns ext _ _ _ s _ _ fun cells => mid_call ext a n bs b z ⟨cells, s⟩ holds room ok1 ok2 ok3

theorem midAdapter_call (a n : Word) (bs : Evm.Bytes) (b z : Word) (h : Heap)
    (holds : HoldsBytes h.evm.memory b.val bs) (room : b.val + 32 ≤ wordModulus)
    (ok1 : AddFits a n) (ok2 : AddFits (a.add n) (Word.ofNatModulo bs.length))
    (ok3 : AddFits ((a.add n).add (Word.ofNatModulo bs.length)) z) :
    CallOutcome (applyFunction p MidAdapter.instantiation MidAdapter.evidence [uintValue a, tupleValue uintStringTy (.product (uintValue n) (RepMemoryString.encode b)), uintValue z]) h
      (.ok (uintValue (((a.add n).add (Word.ofNatModulo bs.length)).add z))) (grow h.evm (b.val + 32)) :=
  MidAdapter.call ext _ _ _ h _ _ fun cells => mid_call ext a n bs b z ⟨cells, h.evm⟩ holds room ok1 ok2 ok3

/-- `nested` with the string's bytes `bs` at `b` (`HoldsBytes`), at any heap. -/
theorem nested_call (n : Word) (bs : Evm.Bytes) (b z : Word) (h : Heap)
    (holds : HoldsBytes h.evm.memory b.val bs) (room : b.val + 32 ≤ wordModulus)
    (ok1 : AddFits n (Word.ofNatModulo bs.length)) (ok2 : AddFits (n.add (Word.ofNatModulo bs.length)) z) :
    CallOutcome (invokeBody p (Nested.body p) [] [.product (.product (uintValue n) (RepMemoryString.encode b)) (uintValue z)]) h
      (.ok (uintValue ((n.add (Word.ofNatModulo bs.length)).add z))) (grow h.evm (b.val + 32)) := by
  have len : lenAt h.evm b = Word.ofNatModulo bs.length := holds.1
  rw [← len] at ok1 ok2 ⊢
  solcore_run Nested [StdLaws.checkedResult, checkedState, uint_constructed, room, ok1, ok2]

/-- The adapter dispatch calls for `nested` returns `nested`'s sum. -/
theorem nestedAdapter_returns (n : Word) (bs : Evm.Bytes) (b z : Word) (s : Evm.State)
    (holds : HoldsBytes s.memory b.val bs) (room : b.val + 32 ≤ wordModulus)
    (ok1 : AddFits n (Word.ofNatModulo bs.length)) (ok2 : AddFits (n.add (Word.ofNatModulo bs.length)) z) :
    Returns p (NestedAdapter.body p) NestedAdapter.evidence [tupleValue nestedTy (.product (.product (uintValue n) (RepMemoryString.encode b)) (uintValue z))] s
      (uintValue ((n.add (Word.ofNatModulo bs.length)).add z)) (grow s (b.val + 32)) :=
  NestedAdapter.returns ext _ s _ _ fun cells => nested_call ext n bs b z ⟨cells, s⟩ holds room ok1 ok2

theorem nestedAdapter_call (n : Word) (bs : Evm.Bytes) (b z : Word) (h : Heap)
    (holds : HoldsBytes h.evm.memory b.val bs) (room : b.val + 32 ≤ wordModulus)
    (ok1 : AddFits n (Word.ofNatModulo bs.length)) (ok2 : AddFits (n.add (Word.ofNatModulo bs.length)) z) :
    CallOutcome (applyFunction p NestedAdapter.instantiation NestedAdapter.evidence [tupleValue nestedTy (.product (.product (uintValue n) (RepMemoryString.encode b)) (uintValue z))]) h
      (.ok (uintValue ((n.add (Word.ofNatModulo bs.length)).add z))) (grow h.evm (b.val + 32)) :=
  NestedAdapter.call ext _ h _ _ fun cells => nested_call ext n bs b z ⟨cells, h.evm⟩ holds room ok1 ok2

theorem staticResult_returns (s : Evm.State) :
    Returns p (StaticResult.body p) [] [] s
      (.product (uintValue (Word.ofNatModulo 7)) (uintValue (Word.ofNatModulo 9))) s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run StaticResult [uint_constructed]

theorem staticResult_call (h : Heap) :
    CallOutcome (invokeBody p (StaticResult.body p) [] []) h
      (.ok (.product (uintValue (Word.ofNatModulo 7)) (uintValue (Word.ofNatModulo 9)))) h.evm := by
  solcore_run StaticResult [uint_constructed]

/-- `staticResult`'s adapter returns `TupleValue((7, 9))`. -/
theorem staticAdapter_returns (s : Evm.State) :
    Returns p (StaticAdapter.body p) StaticAdapter.evidence [] s
      (tupleValue uintPairTy (.product (uintValue (Word.ofNatModulo 7)) (uintValue (Word.ofNatModulo 9)))) s :=
  StaticAdapter.returns ext s _ s fun cells => staticResult_call ext ⟨cells, s⟩

theorem staticAdapter_call (h : Heap) :
    CallOutcome (applyFunction p StaticAdapter.instantiation StaticAdapter.evidence []) h
      (.ok (tupleValue uintPairTy (.product (uintValue (Word.ofNatModulo 7)) (uintValue (Word.ofNatModulo 9))))) h.evm :=
  StaticAdapter.call ext h (.ok (.product (uintValue (Word.ofNatModulo 7)) (uintValue (Word.ofNatModulo 9)))) _
    fun cells => staticResult_call ext ⟨cells, h.evm⟩

omit ext in
/-- Allocating `"hi"` takes two words at the free pointer. -/
theorem hi_alloc (s : Evm.State) (guard : FreeMemory s 64) :
    Evm.StringMemory.allocWord hi s = .next (some (freePtr s)) (stringAllocation hi (freePtr s) s) :=
  allocWord_eq_stringAllocation hi s (freePtr s) rfl guard.above guard.fits

/-- `twoResults` and `oneResult` allocate `"hi"` and return `(7, "hi")`, for any allocation. (Stated at
the allocator's step: the kernel, comparing `stringAllocation` at the literal, did not finish.) -/
theorem twoResults_of_alloc (h : Heap) (ptr : Word) (t : Evm.State)
    (alloc : Evm.StringMemory.allocWord hi h.evm = .next (some ptr) t) :
    CallOutcome (invokeBody p (TwoResults.body p) [] []) h (.ok (sevenHi ptr)) t := by
  solcore_run TwoResults [uint_constructed, storageRef]

theorem twoResults_global (h : Heap) (ptr : Word) (t : Evm.State)
    (alloc : Evm.StringMemory.allocWord hi h.evm = .next (some ptr) t) :
    CallOutcome (applyFunction p TwoResults.instantiation [] []) h (.ok (sevenHi ptr)) t := by
  solcore_run TwoResults [uint_constructed, storageRef]

theorem oneResult_of_alloc (h : Heap) (ptr : Word) (t : Evm.State)
    (alloc : Evm.StringMemory.allocWord hi h.evm = .next (some ptr) t) :
    CallOutcome (invokeBody p (OneResult.body p) [] []) h (.ok (sevenHi ptr)) t := by
  solcore_run OneResult [uint_constructed, storageRef]

theorem twoResults_returns (s : Evm.State) (guard : FreeMemory s 64) :
    Returns p (TwoResults.body p) [] [] s (sevenHi (freePtr s)) (stringAllocation hi (freePtr s) s) := by
  apply returns_of_outcome
  intro h start
  subst start
  exact ⟨_, twoResults_of_alloc ext h _ _ (hi_alloc h.evm guard), rfl⟩

theorem twoResults_frame (h : Heap) (guard : FreeMemory h.evm 64) :
    CallOutcome (applyFunction p TwoResults.instantiation [] []) h (.ok (sevenHi (freePtr h.evm)))
      (stringAllocation hi (freePtr h.evm) h.evm) :=
  twoResults_global ext h _ _ (hi_alloc h.evm guard)

/-- `oneResult`'s adapter returns `TupleValue((7, "hi"))`. -/
theorem oneAdapter_returns (s : Evm.State) (guard : FreeMemory s 64) :
    Returns p (OneAdapter.body p) OneAdapter.evidence [] s (tupleValue uintStringTy (sevenHi (freePtr s)))
      (stringAllocation hi (freePtr s) s) :=
  OneAdapter.returns ext s _ _ fun cells => oneResult_of_alloc ext ⟨cells, s⟩ _ _ (hi_alloc s guard)

theorem oneAdapter_call (h : Heap) (guard : FreeMemory h.evm 64) :
    CallOutcome (applyFunction p OneAdapter.instantiation OneAdapter.evidence []) h
      (.ok (tupleValue uintStringTy (sevenHi (freePtr h.evm)))) (stringAllocation hi (freePtr h.evm) h.evm) :=
  OneAdapter.call ext h (.ok (sevenHi (freePtr h.evm))) _
    fun cells => oneResult_of_alloc ext ⟨cells, h.evm⟩ _ _ (hi_alloc h.evm guard)

/-- `arr(x, i)` with `x` the calldata array of `xs` at `ptr` (`ArrayAt`) and `xs[i] = (n, bs)`: the
element's string is copied to the free pointer, and `arr` returns `n + len(bs)`. -/
theorem arr_call (xs : List (Word × Evm.Bytes)) (ptr i n : Word) (bs : Evm.Bytes) (h : Heap)
    (arr : ArrayAt h.evm.call.calldata ptr (Arg.offsets (arrElems xs)) (Arg.tails (arrElems xs)))
    (e : xs[i.val]? = some (n, bs)) (above : 96 ≤ (freePtr h.evm).val)
    (room : (freePtr h.evm).val + (32 + 32 * Evm.StringMemory.slots bs) < wordModulus)
    (ok : AddFits n (Word.ofNatModulo bs.length)) :
    CallOutcome (applyFunction p Arr.instantiation [] [calldataArray uintStringTy ptr, uintValue i]) h
      (.ok (uintValue (n.add (Word.ofNatModulo bs.length))))
      (grow (CdUintStringElement.read h.evm (ptr.add (Word.ofNatModulo 32)) (i.mul (Word.ofNatModulo 32))).2
        ((freePtr h.evm).val + 32)) := by
  have get : (arrElems xs)[i.val]? = some (.pair (.uint n) (.bytesLike (.constructor (.builtin .string)) bs)) := by
    simp [arrElems, e]
  obtain ⟨-, lenIn, fits, elems⟩ := arr.facts
  have inside := arr.inside get
  have c : Canon CdUintStringElement.read CdUintStringElement.fits
      (.tuple (.pair (.uint n) (.bytesLike (.constructor (.builtin .string)) bs))) :=
    canon_tuple (canon_pair (canon_uint n) (canon_bytesLike _ bs) (by first | rfl | decide))
  obtain ⟨efits, rd, holds⟩ := canon_element_uintBytes arr get c above room
  have look (cells : List Cell) := @UintStringCalldata.Lookup.reads p (by solcore_extension) ptr i
    ⟨cells, h.evm⟩ lenIn inside fits elems efits
  have w : CdUintStringElementAttribs.width = Word.ofNatModulo 32 := rfl
  simp only [w, rd] at look
  have len : lenAt (CdUintStringElement.read h.evm (ptr.add (Word.ofNatModulo 32)) (i.mul (Word.ofNatModulo 32))).2
      (freePtr h.evm) = Word.ofNatModulo bs.length := holds.1
  have room' : (freePtr h.evm).val + 32 ≤ wordModulus := by omega
  rw [← len] at ok ⊢
  solcore_run Arr [StdLaws.checkedResult, checkedState, uint_constructed, room', ok]

theorem arr_returns (xs : List (Word × Evm.Bytes)) (ptr i n : Word) (bs : Evm.Bytes) (s : Evm.State)
    (arr : ArrayAt s.call.calldata ptr (Arg.offsets (arrElems xs)) (Arg.tails (arrElems xs)))
    (e : xs[i.val]? = some (n, bs)) (above : 96 ≤ (freePtr s).val)
    (room : (freePtr s).val + (32 + 32 * Evm.StringMemory.slots bs) < wordModulus)
    (ok : AddFits n (Word.ofNatModulo bs.length)) :
    Returns p (Arr.body p) [] [calldataArray uintStringTy ptr, uintValue i] s
      (uintValue (n.add (Word.ofNatModulo bs.length)))
      (grow (CdUintStringElement.read s (ptr.add (Word.ofNatModulo 32)) (i.mul (Word.ofNatModulo 32))).2
        ((freePtr s).val + 32)) := by
  apply returns_of_outcome
  intro h start
  subst s
  have get : (arrElems xs)[i.val]? = some (.pair (.uint n) (.bytesLike (.constructor (.builtin .string)) bs)) := by
    simp [arrElems, e]
  obtain ⟨-, lenIn, fits, elems⟩ := arr.facts
  have inside := arr.inside get
  have c : Canon CdUintStringElement.read CdUintStringElement.fits
      (.tuple (.pair (.uint n) (.bytesLike (.constructor (.builtin .string)) bs))) :=
    canon_tuple (canon_pair (canon_uint n) (canon_bytesLike _ bs) (by first | rfl | decide))
  obtain ⟨efits, rd, holds⟩ := canon_element_uintBytes arr get c above room
  have look (cells : List Cell) := @UintStringCalldata.Lookup.reads p (by solcore_extension) ptr i
    ⟨cells, h.evm⟩ lenIn inside fits elems efits
  have w : CdUintStringElementAttribs.width = Word.ofNatModulo 32 := rfl
  simp only [w, rd] at look
  have len : lenAt (CdUintStringElement.read h.evm (ptr.add (Word.ofNatModulo 32)) (i.mul (Word.ofNatModulo 32))).2
      (freePtr h.evm) = Word.ofNatModulo bs.length := holds.1
  have room' : (freePtr h.evm).val + 32 ≤ wordModulus := by omega
  rw [← len] at ok ⊢
  solcore_run Arr [StdLaws.checkedResult, checkedState, uint_constructed, room', ok]

/-- ... and an index at or past the array's end panics with `0x32`, as std's `abiArrayGet` does. -/
theorem arr_call_reverts (xs : List (Word × Evm.Bytes)) (ptr i : Word) (h : Heap)
    (arr : ArrayAt h.evm.call.calldata ptr (Arg.offsets (arrElems xs)) (Arg.tails (arrElems xs)))
    (past : xs.length ≤ i.val) :
    CallOutcome (applyFunction p Arr.instantiation [] [calldataArray uintStringTy ptr, uintValue i]) h
      (.error (.fault (.halted (.revert (panicBytes boundsCode))))) (panicState boundsCode h.evm) := by
  obtain ⟨-, lenIn, -, -⟩ := arr.facts
  have outside := arr.outside (i := i) (by simpa only [arrElems, List.length_map] using past)
  have look (cells : List Cell) := @UintStringCalldata.Lookup.outside p (by solcore_extension) ptr i
    ⟨cells, h.evm⟩ lenIn outside
  solcore_run Arr [uint_constructed]

theorem arr_reverts (xs : List (Word × Evm.Bytes)) (ptr i : Word) (s : Evm.State)
    (arr : ArrayAt s.call.calldata ptr (Arg.offsets (arrElems xs)) (Arg.tails (arrElems xs)))
    (past : xs.length ≤ i.val) :
    Reverts p (Arr.body p) [] [calldataArray uintStringTy ptr, uintValue i] s (panicBytes boundsCode) := by
  apply reverts_of_found_fault
  intro h start
  subst s
  obtain ⟨-, lenIn, -, -⟩ := arr.facts
  have outside := arr.outside (i := i) (by simpa only [arrElems, List.length_map] using past)
  have look (cells : List Cell) := @UintStringCalldata.Lookup.outside p (by solcore_extension) ptr i
    ⟨cells, h.evm⟩ lenIn outside
  solcore_run Arr [uint_constructed]


/-- `arrayNested(x)` with `x` the calldata array of `xs` at `ptr` and `xs[0] = ((n, bs), z)`: the first
element's string is copied to the free pointer, and `arrayNested` returns `n + len(bs) + z`. -/
theorem arrayNested_call (xs : List ((Word × Evm.Bytes) × Word)) (ptr n z : Word) (bs : Evm.Bytes) (h : Heap)
    (arr : ArrayAt h.evm.call.calldata ptr (Arg.offsets (nestedElems xs)) (Arg.tails (nestedElems xs)))
    (e : xs[0]? = some ((n, bs), z)) (above : 96 ≤ (freePtr h.evm).val)
    (room : (freePtr h.evm).val + (32 + 32 * Evm.StringMemory.slots bs) < wordModulus)
    (ok1 : AddFits n (Word.ofNatModulo bs.length)) (ok2 : AddFits (n.add (Word.ofNatModulo bs.length)) z) :
    CallOutcome (applyFunction p ArrayNested.instantiation [] [calldataArray nestedTy ptr]) h
      (.ok (uintValue ((n.add (Word.ofNatModulo bs.length)).add z)))
      (grow (CdUintStringUintElement.read h.evm (ptr.add (Word.ofNatModulo 32))
        ((Word.ofIntModulo 0).mul (Word.ofNatModulo 32))).2 ((freePtr h.evm).val + 32)) := by
  have get : (nestedElems xs)[(Word.ofIntModulo 0 : Word).val]? =
      some (.pair (.tuple (.pair (.uint n) (.bytesLike (.constructor (.builtin .string)) bs))) (.uint z)) := by
    rw [show (Word.ofIntModulo 0 : Word).val = 0 from rfl]
    simp [nestedElems, e]
  obtain ⟨-, lenIn, fits, elems⟩ := arr.facts
  have inside := arr.inside get
  have c : Canon CdUintStringUintElement.read CdUintStringUintElement.fits
      (.tuple (.pair (.tuple (.pair (.uint n) (.bytesLike (.constructor (.builtin .string)) bs))) (.uint z))) :=
    canon_tuple (canon_pair (canon_tuple (canon_pair (canon_uint n) (canon_bytesLike _ bs) (by first | rfl | decide)))
      (canon_uint z) (by first | rfl | decide))
  obtain ⟨efits, rd, holds⟩ := canon_element_nested arr get c above room
  have look (cells : List Cell) := @UintStringUintCalldata.Lookup.reads p (by solcore_extension) ptr
    (Word.ofIntModulo 0) ⟨cells, h.evm⟩ lenIn inside fits elems efits
  have w : CdUintStringUintElementAttribs.width = Word.ofNatModulo 32 := rfl
  simp only [w, rd] at look
  have len : lenAt (CdUintStringUintElement.read h.evm (ptr.add (Word.ofNatModulo 32))
      ((Word.ofIntModulo 0).mul (Word.ofNatModulo 32))).2 (freePtr h.evm) = Word.ofNatModulo bs.length := holds.1
  have room' : (freePtr h.evm).val + 32 ≤ wordModulus := by omega
  rw [← len] at ok1 ok2 ⊢
  have ofZero : Word.ofNatModulo 0 = Word.ofIntModulo 0 := by decide
  solcore_run ArrayNested [StdLaws.checkedResult, checkedState, uint_constructed, room', ok1, ok2, ofZero]

theorem arrayNested_returns (xs : List ((Word × Evm.Bytes) × Word)) (ptr n z : Word) (bs : Evm.Bytes)
    (s : Evm.State)
    (arr : ArrayAt s.call.calldata ptr (Arg.offsets (nestedElems xs)) (Arg.tails (nestedElems xs)))
    (e : xs[0]? = some ((n, bs), z)) (above : 96 ≤ (freePtr s).val)
    (room : (freePtr s).val + (32 + 32 * Evm.StringMemory.slots bs) < wordModulus)
    (ok1 : AddFits n (Word.ofNatModulo bs.length)) (ok2 : AddFits (n.add (Word.ofNatModulo bs.length)) z) :
    Returns p (ArrayNested.body p) [] [calldataArray nestedTy ptr] s
      (uintValue ((n.add (Word.ofNatModulo bs.length)).add z))
      (grow (CdUintStringUintElement.read s (ptr.add (Word.ofNatModulo 32))
        ((Word.ofIntModulo 0).mul (Word.ofNatModulo 32))).2 ((freePtr s).val + 32)) := by
  apply returns_of_outcome
  intro h start
  subst s
  have get : (nestedElems xs)[(Word.ofIntModulo 0 : Word).val]? =
      some (.pair (.tuple (.pair (.uint n) (.bytesLike (.constructor (.builtin .string)) bs))) (.uint z)) := by
    rw [show (Word.ofIntModulo 0 : Word).val = 0 from rfl]
    simp [nestedElems, e]
  obtain ⟨-, lenIn, fits, elems⟩ := arr.facts
  have inside := arr.inside get
  have c : Canon CdUintStringUintElement.read CdUintStringUintElement.fits
      (.tuple (.pair (.tuple (.pair (.uint n) (.bytesLike (.constructor (.builtin .string)) bs))) (.uint z))) :=
    canon_tuple (canon_pair (canon_tuple (canon_pair (canon_uint n) (canon_bytesLike _ bs) (by first | rfl | decide)))
      (canon_uint z) (by first | rfl | decide))
  obtain ⟨efits, rd, holds⟩ := canon_element_nested arr get c above room
  have look (cells : List Cell) := @UintStringUintCalldata.Lookup.reads p (by solcore_extension) ptr
    (Word.ofIntModulo 0) ⟨cells, h.evm⟩ lenIn inside fits elems efits
  have w : CdUintStringUintElementAttribs.width = Word.ofNatModulo 32 := rfl
  simp only [w, rd] at look
  have len : lenAt (CdUintStringUintElement.read h.evm (ptr.add (Word.ofNatModulo 32))
      ((Word.ofIntModulo 0).mul (Word.ofNatModulo 32))).2 (freePtr h.evm) = Word.ofNatModulo bs.length := holds.1
  have room' : (freePtr h.evm).val + 32 ≤ wordModulus := by omega
  rw [← len] at ok1 ok2 ⊢
  have ofZero : Word.ofNatModulo 0 = Word.ofIntModulo 0 := by decide
  solcore_run ArrayNested [StdLaws.checkedResult, checkedState, uint_constructed, room', ok1, ok2, ofZero]

/-- ... and an empty array panics with `0x32`, as std's `abiArrayGet` does. -/
theorem arrayNested_call_reverts (ptr : Word) (h : Heap)
    (arr : ArrayAt h.evm.call.calldata ptr (Arg.offsets (nestedElems [])) (Arg.tails (nestedElems []))) :
    CallOutcome (applyFunction p ArrayNested.instantiation [] [calldataArray nestedTy ptr]) h
      (.error (.fault (.halted (.revert (panicBytes boundsCode))))) (panicState boundsCode h.evm) := by
  obtain ⟨-, lenIn, -, -⟩ := arr.facts
  have outside := arr.outside (i := Word.ofIntModulo 0) (by simp [nestedElems])
  have look (cells : List Cell) := @UintStringUintCalldata.Lookup.outside p (by solcore_extension) ptr
    (Word.ofIntModulo 0) ⟨cells, h.evm⟩ lenIn outside
  have ofZero : Word.ofNatModulo 0 = Word.ofIntModulo 0 := by decide
  solcore_run ArrayNested [uint_constructed, ofZero]

theorem arrayNested_reverts (ptr : Word) (s : Evm.State)
    (arr : ArrayAt s.call.calldata ptr (Arg.offsets (nestedElems [])) (Arg.tails (nestedElems []))) :
    Reverts p (ArrayNested.body p) [] [calldataArray nestedTy ptr] s (panicBytes boundsCode) := by
  apply reverts_of_found_fault
  intro h start
  subst s
  obtain ⟨-, lenIn, -, -⟩ := arr.facts
  have outside := arr.outside (i := Word.ofIntModulo 0) (by simp [nestedElems])
  have look (cells : List Cell) := @UintStringUintCalldata.Lookup.outside p (by solcore_extension) ptr
    (Word.ofIntModulo 0) ⟨cells, h.evm⟩ lenIn outside
  have ofZero : Word.ofNatModulo 0 = Word.ofIntModulo 0 := by decide
  solcore_run ArrayNested [uint_constructed, ofZero]

end

section Entry
open StdLaws.Entry

solcore_prepare_entry Sol.Main.abi_tuple_wire.Wire.contract as Wire

local notation "main" => Sol.Main.program
local notation "AtRuntime" => EntryRevertsExact main (Wire.Runtime.body main) [] []

solcore_entry_frame fAdapter_returns using fAdapter_call
solcore_entry Wire["f"] using fAdapter_returns as f_entry
solcore_entry_frame fAdapter_reverts using fAdapter_call_reverts
solcore_entry Wire["f"] using fAdapter_reverts as f_entry_reverts

/-! The guard supplies the room for `staticResult`'s two words. The results with a string take
the room their encoding needs (`outputSpace`). -/
solcore_entry_frame staticAdapter_returns using staticAdapter_call
solcore_entry Wire["staticResult"] using staticAdapter_returns as staticResult_entry
solcore_entry_frame twoResults_returns using twoResults_frame
solcore_entry Wire["twoResults"] using twoResults_returns as twoResults_entry
solcore_entry_frame oneAdapter_returns using oneAdapter_call
solcore_entry Wire["oneResult"] using oneAdapter_returns as oneResult_entry

example : ∀ (s : Evm.State),
    s.call.calldata = callBytes Wire.Methods.staticResult.word [] → Evm.callvalue s = Word.zero →
    EntryOutputs main (Wire.Runtime.body main) [] [] s
      (Evm.wordBytes (Word.ofNatModulo 7) ++ Evm.wordBytes (Word.ofNatModulo 9))
      (Wire.Methods.staticResult.Codec.Output.final (Word.ofNatModulo 7, Word.ofNatModulo 9) (entryMemory s)) :=
  staticResult_entry

example (n ptr : Word) (s : Evm.State) :
    (Wire.Methods.oneResult.Codec.Output.final (n, ptr) s).storage = s.storage :=
  Wire.Methods.oneResult.Codec.Output.storage_final (n, ptr) s

/-! The rows with a `memory<string>` argument: the calldata is the canonical encoding of the
arguments (`canonicalCall`), and each method runs from the state decoding leaves, its string
the bytes `bs` there (`HoldsBytes`). The entry theorems take `bs`, the calldata's size and the room
decoding and the result need from the largest entry pointer. -/
solcore_entry_frame flat_returns_bytes using flat_call
solcore_entry Wire["flat"] using flat_returns_bytes as flat_entry
solcore_entry_frame gAdapter_returns using gAdapter_call
solcore_entry Wire["g"] using gAdapter_returns as g_entry
solcore_entry_frame aliasAdapter_returns using aliasAdapter_call
solcore_entry Wire["aliasArg"] using aliasAdapter_returns as aliasArg_entry
solcore_entry_frame midAdapter_returns using midAdapter_call
solcore_entry Wire["mid"] using midAdapter_returns as mid_entry
solcore_entry_frame nestedAdapter_returns using nestedAdapter_call
solcore_entry Wire["nested"] using nestedAdapter_returns as nested_entry

/-! `arr`: the calldata is the canonical encoding of a calldata array of `(n, bs)` and the index
(`Arg.array`), and the method finds the array where decoding leaves its handle (`ArrayAt`). The
element's string is decoded into memory by the method, so the entry theorem takes the free pointer's
bounds after decoding and the room for the output (`outputSpace`). -/
solcore_entry_frame arr_returns using arr_call
solcore_entry Wire["arr"] using arr_returns as arr_entry
solcore_entry_frame arr_reverts using arr_call_reverts
solcore_entry Wire["arr"] using arr_reverts as arr_entry_bounds

/-! `arrayNested`: as `arr`, at elements `((n, bs), z)` whose head `(n, bs)` is a nested tuple behind its
own offset (Solidity's layout); an empty array panics with `0x32`. -/
solcore_entry_frame arrayNested_returns using arrayNested_call
solcore_entry Wire["arrayNested"] using arrayNested_returns as arrayNested_entry
solcore_entry_frame arrayNested_reverts using arrayNested_call_reverts
solcore_entry Wire["arrayNested"] using arrayNested_reverts as arrayNested_entry_bounds

/-- A transaction calling `flat(a, s)` with no value, its calldata the canonical encoding of `a`
and the string's bytes `bs`, returns `a + len(bs)` when it fits. -/
example (a : Word) (bs : Evm.Bytes) (s : Evm.State) (ok : AddFits a (Word.ofNatModulo bs.length))
    (wire : s.call.calldata = canonicalCall Wire.Methods.flat.word
      (.pair (.uint a) (.bytesLike (.constructor (.builtin .string)) bs)))
    (zero : Evm.callvalue s = Word.zero) (short : s.call.calldata.length < wordModulus)
    (room : entryPtrMax + (32 + 32 * Evm.StringMemory.slots bs) + 64 ≤ wordModulus) :
    EntryOutputs main (Wire.Runtime.body main) [] [] s (Evm.wordBytes (a.add (Word.ofNatModulo bs.length)))
      (wordEncoded (grow (Wire.Methods.flat.Codec.Decode.read (entryMemory s) (Word.ofNatModulo 4) Word.zero).2
        ((freePtr (entryMemory s)).val + 32)) (a.add (Word.ofNatModulo bs.length))) :=
  flat_entry a bs s ok wire zero short (by simpa only [Arg.alloc, Nat.zero_add] using room)

/-- A transaction calling `f((x, y))` with no value, when `x + y` fits, returns the encoded sum:
the row's codec decodes the tuple and calls `f`'s adapter, which calls `f`. -/
example (x y : Word) (s : Evm.State) (ok : AddFits x y)
    (wire : s.call.calldata = callBytes Wire.Methods.f.word [x, y]) (zero : Evm.callvalue s = Word.zero) :
    EntryOutputs main (Wire.Runtime.body main) [] [] s (Evm.wordBytes (x.add y))
      (wordEncoded (entryMemory s) (x.add y)) :=
  f_entry x y s ok wire zero

/-- ... and when it overflows, the transaction reverts with `f`'s arithmetic panic. -/
example (x y : Word) (s : Evm.State) (over : ¬ AddFits x y)
    (wire : s.call.calldata = callBytes Wire.Methods.f.word [x, y]) (zero : Evm.callvalue s = Word.zero) :
    EntryRevertsExact main (Wire.Runtime.body main) [] [] s (panicBytes arithmeticCode) :=
  f_entry_reverts x y s over wire zero

/-- A selector no row matches, without payment, reverts with the default fallback's selector. -/
theorem fallback_zero (s : Evm.State) (fits : s.call.calldata.length < wordModulus)
    (miss : Misses Wire.rows s) (zero : Evm.callvalue s = Word.zero) :
    AtRuntime s [0x49, 0x24, 0xae, 0xf0] :=
  Wire.certificate.revertsExact (.refl _) Sol.Main.faultCatalog (Wire.default_zero (.refl _) s fits miss zero)

/-- Every method and the default fallback reject payment, for every calldata prefix. -/
theorem nonpayable (s : Evm.State) (fits : s.call.calldata.length < wordModulus)
    (paid : Evm.callvalue s ≠ Word.zero) : AtRuntime s [0xb5, 0x98, 0x8e, 0xa3] := by
  apply Wire.certificate.allRevert (.refl _) Sol.Main.faultCatalog fits
    (Wire.Fallback.rejects_value (.refl _) (enter s) paid)
  intro row member
  change row ∈ Wire.rows at member
  simp only [Wire.rows, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Wire.Methods.f.rejects_value (.refl _) (enter s) paid
  · exact Wire.Methods.g.rejects_value (.refl _) (enter s) paid
  · exact Wire.Methods.flat.rejects_value (.refl _) (enter s) paid
  · exact Wire.Methods.aliasArg.rejects_value (.refl _) (enter s) paid
  · exact Wire.Methods.mid.rejects_value (.refl _) (enter s) paid
  · exact Wire.Methods.nested.rejects_value (.refl _) (enter s) paid
  · exact Wire.Methods.twoResults.rejects_value (.refl _) (enter s) paid
  · exact Wire.Methods.oneResult.rejects_value (.refl _) (enter s) paid
  · exact Wire.Methods.staticResult.rejects_value (.refl _) (enter s) paid
  · exact Wire.Methods.arr.rejects_value (.refl _) (enter s) paid
  · exact Wire.Methods.arrayNested.rejects_value (.refl _) (enter s) paid

end Entry
end Solcore.Prove.E2ETest.AbiTupleWire
