import Solcore.Prove.Std.Laws.ABI.Reader
import Solcore.Prove.Std.Laws.ABI.Heads
import Solcore.Prove.Std.Laws.Arithmetic
import Solcore.Prove.Std.Laws.Signatures

/-! Flat ABI arguments. The read position is a byte offset into the original calldata. -/
namespace Solcore.Prove.StdLaws
open Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word wordModulus)

inductive FlatArgs where
  | unit | uint | address | pair (left right : FlatArgs)

def FlatArgs.width : FlatArgs → Nat
  | .unit => 0
  | .uint | .address => 32
  | .pair a b => a.width + b.width

def cleanAddress (w : Word) : Prop := w.val < 2^160

theorem cleanAddress_iff (w : Word) : w.shiftRight (Word.ofNatModulo 160) = Word.zero ↔ cleanAddress w := by
  rw [Word.shiftRight_of_lt_256 _ _ (by decide), Fin.ext_iff, Fin.shiftRight_val, Nat.shiftRight_eq_div_pow]
  exact Nat.div_eq_zero_iff_lt (by decide)

def wordAt (s : Evm.State) (i : Nat) : Word := Evm.calldataload (Word.ofNatModulo i) s

private def readFlat (uint addr : Word → Value) : FlatArgs → Evm.State → Nat → Option Value
  | .unit, _, _ => some .unit
  | .uint, s, i => some (uint (wordAt s i))
  | .address, s, i => if (wordAt s i).val < 2^160 then some (addr (wordAt s i)) else none
  | .pair a b, s, i => do return .product (← readFlat uint addr a s i) (← readFlat uint addr b s (i + a.width))

/- A full static head can fail only at a dirty address in these argument types. -/
solcore_data FlatArgs.read : FlatArgs → Evm.State → Nat → Option Value := readFlat uintValue addressValue

theorem FlatArgs.read_address (s : Evm.State) (i : Nat) :
    FlatArgs.address.read s i =
      if (wordAt s i).val < 2^160 then some (addressValue (wordAt s i)) else none := rfl

theorem FlatArgs.read_uint (s : Evm.State) (i : Nat) :
    FlatArgs.uint.read s i = some (uintValue (wordAt s i)) := rfl

def decodedResult : Option Value → Except Stop Value
  | some v => .ok v
  | none => selectorFault dirtyAddressSelector

def decodedState (r : Option Value) (s : Evm.State) : Evm.State :=
  if r.isSome then s else selectorState dirtyAddressSelector s

solcore_prepare Sol.Std.std.«impl#Typedef<address,word>».abs.definition as AddressAbs
solcore_prepare Sol.Std.std.«impl#ABIDecode<ABIDecoder(uint256,$0),uint256>».decode.definition as UintDecode
  at [calldataReaderTy] with evidenceDictionary [readerMember]
solcore_prepare Sol.Std.std.«impl#ABIDecode<ABIDecoder(address,$0),address>».decode.definition as AddressDecode
  at [calldataReaderTy] with evidenceDictionary [readerMember]
solcore_data UintDecode.member : TraitEvidence :=
  discharge Sol.Std.std.«impl#ABIDecode<ABIDecoder(uint256,$0),uint256>».signature [calldataReaderTy] [readerMember]
solcore_data AddressDecode.member : TraitEvidence :=
  discharge Sol.Std.std.«impl#ABIDecode<ABIDecoder(address,$0),address>».signature [calldataReaderTy] [readerMember]
solcore_data UnitDecode.member : TraitEvidence :=
  discharge Sol.Std.std.«impl#ABIDecode<ABIDecoder((),$0),()>».signature [calldataReaderTy] [readerMember]

abbrev UintDecode.shape := FlatArgs.uint
abbrev AddressDecode.shape := FlatArgs.address
abbrev UnitDecode.shape := FlatArgs.unit

private theorem readBounds {ptr off last : Word} (bound : ptr.val + off.val + 32 ≤ last.val) :
    ptr.val + off.val ≤ last.val ∧ (ptr.add off).val + 32 ≤ last.val := by
  have := last.isLt
  rw [cursor_add_val ptr off (by omega)]
  omega

section
variable {p : Program} (ext : Sol.Std.program.Extends p)
include ext

@[solcore_law] theorem addressAbs_law (w : Word) (h : Heap) :
    CallOutcome (invokeBody p (AddressAbs.body p) [] [.word w]) h (.ok (addressValue w)) h.evm := by
  solcore_run AddressAbs [wrapped]

@[solcore_law] theorem UintDecode.law (ptr off : Word) (h : Heap)
    (bound : ptr.val + off.val + 32 ≤ (Evm.calldatasize h.evm).val) :
    CallOutcome (invokeBody p (UintDecode.body p) UintDecode.evidence [decoderValue uintTy ptr, .word off]) h
      (.ok (uintValue (wordAt h.evm (ptr.val + off.val)))) h.evm := by
  obtain ⟨a,b⟩ := readBounds bound
  have step (cells : List Cell) := UintReader.advance ext ptr off ⟨cells,h.evm⟩ a
  have get (cells : List Cell) := UintReader.read ext (ptr.add off) ⟨cells,h.evm⟩ b
  solcore_run UintDecode [wordAt]

@[solcore_law] theorem AddressDecode.law (ptr off : Word) (h : Heap)
    (bound : ptr.val + off.val + 32 ≤ (Evm.calldatasize h.evm).val) :
    let val := FlatArgs.address.read h.evm (ptr.val + off.val)
    CallOutcome (invokeBody p (AddressDecode.body p) AddressDecode.evidence [decoderValue addressTy ptr, .word off]) h
      (decodedResult val) (decodedState val h.evm) := by
  dsimp only
  obtain ⟨a,b⟩ := readBounds bound
  have step (cells : List Cell) := AddressReader.advance ext ptr off ⟨cells,h.evm⟩ a
  have get (cells : List Cell) := AddressReader.read ext (ptr.add off) ⟨cells,h.evm⟩ b
  let raw := Evm.calldataload (ptr.add off) h.evm
  have atWord : wordAt h.evm (ptr.val + off.val) = raw := rfl
  have atLoad : Evm.calldataload (ptr.add off) h.evm = raw := rfl
  by_cases ok : raw.val < 2^160
  · have clean := (cleanAddress_iff raw).mpr ok
    solcore_run AddressDecode [FlatArgs.read_address, atWord, atLoad, clean, ok, decodedResult, decodedState]
  · have dirty : raw.shiftRight (Word.ofNatModulo 160) ≠ Word.zero := fun h => ok ((cleanAddress_iff raw).mp h)
    solcore_run AddressDecode [FlatArgs.read_address, atWord, atLoad, dirty, ok, decodedResult, decodedState, error_constructed]

@[solcore_law] theorem AddressDecode.clean (ptr off : Word) (h : Heap)
    (bound : ptr.val + off.val + 32 ≤ (Evm.calldatasize h.evm).val)
    (clean : cleanAddress (wordAt h.evm (ptr.val + off.val))) :
    CallOutcome (invokeBody p (AddressDecode.body p) AddressDecode.evidence [decoderValue addressTy ptr, .word off]) h
      (.ok (addressValue (wordAt h.evm (ptr.val + off.val)))) h.evm := by
  unfold cleanAddress at clean
  simpa only [FlatArgs.read_address, if_pos clean, decodedResult, decodedState, Option.isSome, if_true]
    using AddressDecode.law ext ptr off h bound

@[solcore_law] theorem AddressDecode.dirty (ptr off : Word) (h : Heap)
    (bound : ptr.val + off.val + 32 ≤ (Evm.calldatasize h.evm).val)
    (dirty : ¬ cleanAddress (wordAt h.evm (ptr.val + off.val))) :
    CallOutcome (invokeBody p (AddressDecode.body p) AddressDecode.evidence [decoderValue addressTy ptr, .word off]) h
      (selectorFault dirtyAddressSelector) (selectorState dirtyAddressSelector h.evm) := by
  unfold cleanAddress at dirty
  simpa only [FlatArgs.read_address, if_neg dirty, decodedResult, decodedState, Option.isSome, Bool.false_eq_true, if_false]
    using AddressDecode.law ext ptr off h bound


end

end Solcore.Prove.StdLaws

