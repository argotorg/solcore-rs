import StdProofs
import Sol.Main

/-! `tests/e2e/abi-input-bounds`, the module `abi_input_bounds` of `Sol.Main` (its contract
`AbiInputBounds`): `value` (a clean `bytes4` constant), `decodeFixed` (a `bytes4`'s word as
`uint256`), `length` (`MemorySize.len` of a `memory<bytes>`) and `arrayCount` (a calldata array's
length word, and its revert when the word is past calldata). `memoryWord`, `memoryArray` and
`memoryBytes` decode with the memory reader through std's word, `DynArray` and `bytes` decoders,
which have no laws yet. -/
namespace Solcore.Prove.E2ETest.AbiInputBounds
open StdLaws SourceSemantics Dynamic Eval UnitABI
open Core (Word wordModulus)

solcore_prepare Sol.Main.abi_input_bounds.AbiInputBounds.contract["value"] as Value4
solcore_prepare Sol.Main.abi_input_bounds.AbiInputBounds.contract["decodeFixed"] as DecodeFixed
solcore_prepare Sol.Main.abi_input_bounds.AbiInputBounds.contract["length"] as Length
solcore_prepare Sol.Main.abi_input_bounds.AbiInputBounds.contract["arrayCount"] as ArrayCount

/-- The length word of the bytes at `b`. -/
abbrev lenAt (s : Evm.State) (b : Word) : Word := Evm.readWord s.memory b.val

section
variable {p : Program} (ext : Sol.Main.program.Extends p)
include ext

theorem value_returns (s : Evm.State) :
    Returns p (Value4.body p) [] [] s (bytes4Value (Word.ofNatModulo 0x12345678)) s := by
  apply returns_of_outcome
  intro h start
  subst s
  have clean : (Word.ofNatModulo 0x12345678).shiftRight (Word.ofNatModulo 32) = Word.zero := by decide
  solcore_run Value4 [clean, Bytes4Clean, guardedResult, guardedState]

theorem decodeFixed_returns (w : Word) (s : Evm.State) :
    Returns p (DecodeFixed.body p) [] [bytes4Value w] s (uintValue w) s := by
  apply returns_of_outcome
  intro h start
  subst s
  have rep (h : Heap) : CallOutcome (invokeBody p (DecodeFixed.method2 p) [] [bytes4Value w]) h (.ok (.word w)) h.evm :=
    @Entry.RepBytes4.law p (by solcore_extension) w h
  solcore_run DecodeFixed [uint_constructed]

theorem length_returns (b : Word) (s : Evm.State) (room : b.val + 32 ≤ wordModulus) :
    Returns p (Length.body p) [] [RepMemoryBytes.encode b] s (uintValue (lenAt s b)) (grow s (b.val + 32)) := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run Length [uint_constructed, room]

theorem arrayCount_returns (ptr : Word) (s : Evm.State) (bound : ptr.val + 32 ≤ (Evm.calldatasize s).val) :
    Returns p (ArrayCount.body p) [] [calldataArray uintTy ptr] s (uintValue (Evm.calldataload ptr s)) s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run ArrayCount [bound]

theorem arrayCount_reverts (ptr : Word) (s : Evm.State) (short : (Evm.calldatasize s).val < ptr.val + 32) :
    Reverts p (ArrayCount.body p) [] [calldataArray uintTy ptr] s (errorBytes truncatedSelector) := by
  apply reverts_of_found_fault
  intro h start
  subst s
  solcore_run ArrayCount [short, selectorFault, selectorState]

end
end Solcore.Prove.E2ETest.AbiInputBounds
