import StdProofs
import Sol.Main

/-! std's laws in use: the panics, the word helpers, shifts by each amount type, `toWord` and
`absurd` at a project's program; `Typedef`'s `abs` and `rep` at every type and at a project's;
`Eq` and `Ord` on sums and pairs; `bytes32` in storage. -/

namespace Solcore.Prove.StdProofsTest.ProjectCommands
open StdLaws SourceSemantics Dynamic Eval
open Core (Word)

set_option quotPrecheck false
local notation "B4" => TypeSystem.Ty.nominal Sol.Std.std.bytes4.id []
local notation "Uint" => TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Std.std.uint256.id)
local notation "Addr" => TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Std.std.address.id)

-- The two commands run at a project's program as at std's.
solcore_absurd at B4 as AbsurdBytes4 in Sol.Main.program
solcore_to_word at B4 using RepBytes4.member RepBytes4.encode as ToWordBytes4 in Sol.Main.program
solcore_word_abs Sol.Std.std.«impl#Typedef<memory($0),word>» as AbsMemoryUint in Sol.Main.program at [Uint]
  using (Tactic.storageRef Sol.Std.std.memory.id Uint)
solcore_word_rep Sol.Std.std.«impl#Typedef<memory($0),word>» as RepMemoryUint in Sol.Main.program at [Uint]
  using (Tactic.storageRef Sol.Std.std.memory.id Uint)
solcore_abi_tuple at (TypeSystem.Ty.product Addr Uint) as TupleAddressUint in Sol.Main.program

section
variable {p : Program} (ext : Sol.Std.program.Extends p)
include ext

-- `uint256(1) << word(8)` is 256, and `>>` takes it back.
example (h : Heap) :
    CallOutcome (invokeBody p (ShiftByWord.UintShl.body p) ShiftByWord.UintShl.evidence
      [uintValue (Word.ofNatModulo 1), .word (Word.ofNatModulo 8)]) h (.ok (uintValue (Word.ofNatModulo 256))) h.evm := by
  have run := ShiftByWord.UintShl.law ext (Word.ofNatModulo 1) (Word.ofNatModulo 8) h
  rwa [show (Word.ofNatModulo 1).shiftLeft (Word.ofNatModulo 8) = Word.ofNatModulo 256 by decide] at run

example (h : Heap) :
    CallOutcome (invokeBody p (ShiftByUint.UintShr.body p) ShiftByUint.UintShr.evidence
      [uintValue (Word.ofNatModulo 256), uintValue (Word.ofNatModulo 8)]) h (.ok (uintValue (Word.ofNatModulo 1))) h.evm := by
  have run := ShiftByUint.UintShr.law ext (Word.ofNatModulo 256) (Word.ofNatModulo 8) h
  rwa [show (Word.ofNatModulo 256).shiftRight (Word.ofNatModulo 8) = Word.ofNatModulo 1 by decide] at run

-- `uint256(6) ^ uint256(3)` is 5.
example (h : Heap) :
    CallOutcome (invokeBody p (UintBxor.body p) [] [uintValue (Word.ofNatModulo 6), uintValue (Word.ofNatModulo 3)]) h
      (.ok (uintValue (Word.ofNatModulo 5))) h.evm := by
  have run := uintBxor_law ext (Word.ofNatModulo 6) (Word.ofNatModulo 3) h
  rwa [show (Word.ofNatModulo 6).bitXor (Word.ofNatModulo 3) = Word.ofNatModulo 5 by decide] at run

-- `Num.sub` at `uint256` reverts with `Panic(0x11)` below zero.
example (h : Heap) :
    CallOutcome (invokeBody p (NumSub.body p) NumSub.evidence [uintValue Word.zero, uintValue (Word.ofNatModulo 1)]) h
      (.error (.fault (.halted (.revert (panicBytes arithmeticCode))))) (panicState arithmeticCode h.evm) := by
  have run := numSub_law ext Word.zero (Word.ofNatModulo 1) h
  have under : ¬ SubFits Word.zero (Word.ofNatModulo 1) := by decide
  simpa [StdLaws.checkedResult, checkedState, under] using run

-- `bytes4(2^32)` has a bit above the low 32: `Typedef.abs` reverts with `DirtyPaddingForBytes4()`.
example (h : Heap) :
    CallOutcome (invokeBody p (Bytes4Abs.body p) [] [.word (Word.ofNatModulo (2 ^ 32))]) h
      (.error (.fault (.halted (.revert (errorBytes dirtyBytes4))))) (errorState dirtyBytes4 h.evm) := by
  have run := bytes4Abs_law ext (Word.ofNatModulo (2 ^ 32)) h
  have dirty : ¬ Bytes4Clean (Word.ofNatModulo (2 ^ 32)) := by decide
  simpa [guardedResult, guardedState, dirty] using run

-- `abs` then `rep` at `mapping(address => uint256)` gives the slot back.
example (w : Word) (h : Heap) :
    CallOutcome (invokeBody p (AbsMappingAddressUint.body p) [] [.word w]) h (.ok (mappingRef Addr Uint w)) h.evm ∧
    CallOutcome (invokeBody p (RepMappingAddressUint.body p) [] [mappingRef Addr Uint w]) h (.ok (.word w)) h.evm :=
  ⟨AbsMappingAddressUint.law ext w h, RepMappingAddressUint.law ext w h⟩

-- The identity `abs` returns a pair unchanged.
example (t : TypeSystem.Ty) (valid : InputsAdmitted (identityAbsBody p t)) (h : Heap) :
    CallOutcome (invokeBody p (identityAbsBody p t) [] [.product .unit (.bool true)]) h
      (.ok (.product .unit (.bool true))) h.evm :=
  identityAbs_law ext t valid _ h

-- `out_of_bounds()` reverts with Solidity's `Panic(0x32)` data.
example (h : Heap) :
    CallOutcome (applyFunction p OutOfBounds.instantiation [] []) h
      (.error (.fault (.halted (.revert ([0x4e, 0x48, 0x7b, 0x71] ++ Evm.wordBytes (Word.ofNatModulo 0x32))))))
      (panicState boundsCode h.evm) :=
  outOfBounds_law ext h
-- An enum of two unit constructors, as `sum<(), ()>`: the second is above the first, and they differ.
example (h : Heap) :
    CallOutcome (invokeBody p (SumUnitUnit.Gt.body p) SumUnitUnit.Gt.evidence
      [sumEncode .unit .unit unitEncode unitEncode (.inr ()), sumEncode .unit .unit unitEncode unitEncode (.inl ())]) h
      (.ok (.bool true)) h.evm :=
  SumUnitUnit.Gt.law ext (.inr ()) (.inl ()) h

example (h : Heap) :
    CallOutcome (invokeBody p (SumUnitUnit.Eq.body p) SumUnitUnit.Eq.evidence
      [sumEncode .unit .unit unitEncode unitEncode (.inl ()), sumEncode .unit .unit unitEncode unitEncode (.inr ())]) h
      (.ok (.bool false)) h.evm :=
  SumUnitUnit.Eq.law ext (.inl ()) (.inr ()) h

-- A pair whose first components differ is unequal, whatever its second components.
example (a b c d : Word) (differ : a ≠ b) (h : Heap) :
    CallOutcome (invokeBody p (PairEqWord.body p) PairEqWord.evidence [.product (.word a) (.word c), .product (.word b) (.word d)]) h
      (.ok (.bool false)) h.evm := by
  simpa [differ] using PairEqWord.law ext a b c d h

-- `copySlot` then a load of the destination reads the source's word.
example (d s : Word) (h : Heap) :
    CallOutcome (invokeBody p (CopyBytes32.body p) [] [storedAt (TypeSystem.Ty.constructor (.declaration Sol.Std.std.bytes32.id)) d,
      storedAt (TypeSystem.Ty.constructor (.declaration Sol.Std.std.bytes32.id)) s]) h
      (.ok .unit) (Evm.sstore d (h.evm.storage s) h.evm) ∧
    (Evm.sstore d (h.evm.storage s) h.evm).storage d = h.evm.storage s :=
  ⟨CopyBytes32.law ext d s h, storage_same _ _ _⟩
end

section
variable {p : Program} (ext : Sol.Main.program.Extends p)
include ext

example (h : Heap) :
    CallOutcome (applyFunction p AbsurdBytes4.instantiation [] []) h (.error (.fault (.halted (.revert [])))) h.evm :=
  AbsurdBytes4.law ext h

-- A project's `memory<uint256>` round trip, and its `ABITuple<(address, uint256)>`.
example (w : Word) (h : Heap) :
    CallOutcome (invokeBody p (RepMemoryUint.body p) [] [AbsMemoryUint.encode w]) h (.ok (.word w)) h.evm :=
  RepMemoryUint.law ext w h

example (a u : Word) (h : Heap) :
    CallOutcome (invokeBody p (TupleAddressUint.Rep.body p) []
      [abiTupleValue (.product Addr Uint) (.product (addressValue a) (uintValue u))]) h
      (.ok (.product (addressValue a) (uintValue u))) h.evm :=
  TupleAddressUint.Rep.law ext _ h

example (w : Word) (h : Heap) :
    CallOutcome (applyFunction p ToWordBytes4.instantiation ToWordBytes4.evidence [RepBytes4.encode w]) h
      (.ok (.word w)) h.evm :=
  ToWordBytes4.law ext w h
end

end Solcore.Prove.StdProofsTest.ProjectCommands
