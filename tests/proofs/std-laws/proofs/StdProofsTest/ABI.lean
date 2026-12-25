import StdProofs.ABI.Wire
import StdProofs.ABI.DoExec
import StdProofs.ABI.Compose
import StdProofsTest.CodecRows

/-! std's flat argument decoders, the truncated and dirty-address reverts, the nonpayable check and
the output encoders. The reverts are checked at
the codecs of the `approve` and `transferFrom` rows of `codecs.sol` (`CodecRows`). -/

namespace Solcore.Prove.StdProofsTest.ABI
open StdLaws Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word wordModulus)

private def packet (s : Evm.State) (bs : Evm.Bytes) : Evm.State := {s with call := {s.call with calldata := bs}}
private def heap (cells : List Cell) (s : Evm.State) (sel : Word) (args : List Word) : Heap :=
  ⟨cells, packet s (callBytes sel args)⟩

local notation "four" => Word.ofNatModulo 4
local notation "base" => calldataAt four
variable {p : Program} (ext : Sol.Std.program.Extends p)
include ext

example (sel : Word) (s : Evm.State) (cells : List Cell) :
    let h := heap cells s sel []
    CallOutcome (applyFunction p Decode.instantiation Decode.evidence [base,.unit,.unit]) h (.ok .unit) h.evm :=
  abiDecodeUnit_at_four ext ..

example (sel w : Word) (s : Evm.State) (cells : List Cell) :
    let h := heap cells s sel [w]
    CallOutcome (applyFunction p ArgsUint.instantiation ArgsUint.evidence [base,.unit,.unit]) h (.ok (uintValue w)) h.evm :=
  ArgsUint.wire ext _ _ _ sel w rfl

example (sel addr w : Word) (ok : AddressClean addr) (s : Evm.State) (cells : List Cell) :
    let h := heap cells s sel [addr,w]
    CallOutcome (applyFunction p ArgsAddressUint.instantiation ArgsAddressUint.evidence [base,.unit,.unit]) h
      (.ok (.product (addressValue addr) (uintValue w))) h.evm := ArgsAddressUint.wire ext _ _ _ sel addr w rfl ok

example (sel a b w : Word) (ca : AddressClean a) (cb : AddressClean b) (s : Evm.State) (cells : List Cell) :
    let h := heap cells s sel [a,b,w]
    CallOutcome (applyFunction p ArgsAddressAddressUint.instantiation ArgsAddressAddressUint.evidence [base,.unit,.unit]) h
      (.ok (.product (addressValue a) (.product (addressValue b) (uintValue w)))) h.evm :=
  ArgsAddressAddressUint.wire ext _ _ _ sel a b w rfl ca cb

-- One byte short of the two-word head. The callback is arbitrary.
theorem truncated_head (s : Evm.State) (cells : List Cell) (fn : Value) :
    let h : Heap := ⟨cells, packet s (List.replicate 67 0)⟩
    CallOutcome (applyFunction p CodecRows.Codecs.Methods.approve.Codec.instantiation CodecRows.Codecs.Methods.approve.Codec.evidence [.unit,.unit,fn]) h
      (.error (.fault (.halted (.revert [0x08,0x63,0x85,0x56])))) (selectorState truncatedSelector h.evm) := by
  have bytes : selectorBytes truncatedSelector = [0x08,0x63,0x85,0x56] := by decide +kernel
  have short : (Evm.calldatasize (packet s (List.replicate 67 0))).val < 4 + CodecRows.Codecs.Methods.approve.Codec.Decode.shape.width := by
    change (Word.ofNatModulo (List.replicate 67 (0 : Evm.Byte)).length).val < _
    decide
  simpa only [selectorFault, bytes] using CodecRows.Codecs.Methods.approve.Codec.truncated ext .unit .unit fn ⟨cells,packet s (List.replicate 67 0)⟩ short

-- The first address is clean. Bit 160 of the second word is exactly the first dirty bit.
theorem second_address_dirty (sel w : Word) (s : Evm.State) (cells : List Cell) (fn : Value) :
    let bad := Word.ofNatModulo (2^160)
    let h := heap cells s sel [Word.zero,bad,w]
    CallOutcome (applyFunction p CodecRows.Codecs.Methods.transferFrom.Codec.instantiation CodecRows.Codecs.Methods.transferFrom.Codec.evidence [.unit,.unit,fn]) h
      (.error (.fault (.halted (.revert [0x7c,0xc0,0x4f,0xa7])))) (selectorState dirtyAddressSelector h.evm) := by
  let bad := Word.ofNatModulo (2^160)
  let h := heap cells s sel [Word.zero,bad,w]
  have wire : h.evm.call.calldata = callBytes sel [Word.zero,bad,w] := rfl
  have first : wordAt h.evm 4 = Word.zero := argumentWord h.evm sel [] _ [bad,w] wire (by decide)
  have second : wordAt h.evm 36 = bad := argumentWord h.evm sel [Word.zero] bad [w] wire (by decide)
  have bound : 4 + CodecRows.Codecs.Methods.transferFrom.Codec.Decode.shape.width ≤ (Evm.calldatasize h.evm).val := by
    rw [calldataSize_wire wire]; change 100 ≤ 100; decide
  have val : CodecRows.Codecs.Methods.transferFrom.Codec.Decode.shape.read h.evm 4 = none := by
    rw [FlatArgs.read_pair, FlatArgs.read_pair, FlatArgs.read_address, FlatArgs.read_address, first]
    change (if Word.zero.val < 2^160 then some (addressValue Word.zero) else none).bind
      (fun a => Option.map (Value.product a) ((if (wordAt h.evm 36).val < 2^160 then some (addressValue (wordAt h.evm 36)) else none).bind _)) = none
    rw [second, ite_eq_right (show ¬ bad.val < 2^160 by decide)]
    rfl
  have bytes : selectorBytes dirtyAddressSelector = [0x7c,0xc0,0x4f,0xa7] := by decide +kernel
  simpa only [selectorFault, bytes]
    using CodecRows.Codecs.Methods.transferFrom.Codec.dirty ext .unit .unit fn h bound val

example (s : Evm.State) (cells : List Cell) (paid : Evm.callvalue s ≠ Word.zero) :
    CallOutcome (invokeBody p (Nonpayable.body p) [] [.unit]) ⟨cells,s⟩
      (.error (.fault (.halted (.revert [0xb5,0x98,0x8e,0xa3])))) (selectorState nonpayableSelector s) := by
  have bytes : selectorBytes nonpayableSelector = [0xb5,0x98,0x8e,0xa3] := by decide +kernel
  simpa only [selectorFault, bytes] using nonpayable_revert ext .unit ⟨cells,s⟩ paid

omit ext in
example (s : Evm.State) :
    freePtr (entryMemory { s with outside.memoryGuard := Word.ofNatModulo 448 }) = Word.ofNatModulo 448 := by
  rewrite [entryMemory_freePtr]
  rfl

omit ext in
example : freePtr (entryMemory {}) = Word.ofNatModulo 128 := by
  rewrite [entryMemory_freePtr]
  rfl

theorem output_true (s : Evm.State) (cells : List Cell) :
    CallOutcome (encodeAndReturn p (applyFunction p EncodeBool.instantiation EncodeBool.evidence [.bool true]))
      ⟨cells, entryMemory s⟩ (.error (.fault (.halted (.output (Evm.wordBytes (Word.ofNatModulo 1))))))
      (wordEncoded (entryMemory s) (Word.ofNatModulo 1)) := by
  have space : OutputSpace 64 (entryMemory s) := OutputSpace.of_guard (entryMemory_freePtr s) (.inr rfl)
  simpa only [show flagWord true = Word.ofNatModulo 1 by rfl,
    wordDispatchEnd_output (entryMemory s) (Word.ofNatModulo 1) space.1 space.2] using
    boolDispatchEnd ext true ⟨cells,entryMemory s⟩

theorem output_unit (s : Evm.State) (cells : List Cell) :
    CallOutcome (encodeAndReturn p (applyFunction p EncodeUnit.instantiation EncodeUnit.evidence [.unit]))
      ⟨cells,entryMemory s⟩ (.error (.fault (.halted (.output [])))) (unitEncoded (entryMemory s)) := by
  have space : OutputSpace 32 (entryMemory s) := OutputSpace.of_guard (entryMemory_freePtr s) (.inl rfl)
  simpa only [unitDispatchEnd_output (entryMemory s) space.1 space.2] using
    encodeAndReturn_unit ext ⟨cells,entryMemory s⟩

omit ext in
example (s : Evm.State) (i : Nat) (header : i < 64 ∨ 96 ≤ i)
    (buffer : i < (entryPtr s).val ∨ (entryPtr s).val + 64 ≤ i) :
    (wordEncoded (entryMemory s) (Word.ofNatModulo 1)).memory i = s.memory i := by
  rw [wordEncoded_outside (entryMemory s) (Word.ofNatModulo 1) i header (by rw [entryMemory_freePtr]; exact buffer)]
  change Evm.writeBytes s.memory 64 (Evm.wordBytes (entryPtr s)) i = s.memory i
  unfold Evm.writeBytes
  rw [dite_eq_right (by rw [Evm.wordBytes_length]; omega)]

-- A wrapped payload write can succeed before the length write fails.
omit ext in
example (s : Evm.State) (v : Word) :
    wordAllocationAt Word.maximum s v = (none, UnitABI.storeAt (UnitABI.grow s 96) 31 v) := rfl

-- At byte 64 the last free-pointer write overwrites the buffer length.
omit ext in
example (s : Evm.State) (v : Word) (overlap : freePtr s = Word.ofNatModulo 64) :
    (wordDispatchEnd s v).1 = .output (Evm.readBytes (wordEncoded s v).memory 96 128) := by
  have fits : (freePtr s).val + 64 ≤ wordModulus := by rw [overlap]; decide
  have length := wordEncoded_free s v
  rw [overlap] at length
  change Evm.readWord (wordEncoded s v).memory 64 = Word.ofNatModulo 128 at length
  rw [wordDispatchEnd, wordAllocation_fits s v fits]
  change (frameOutput ((freePtr s).add (Word.ofNatModulo 32)) (Evm.readWord (wordEncoded s v).memory (freePtr s).val)
    (UnitABI.grow (wordEncoded s v) ((freePtr s).val + 32))).1 = _
  rw [overlap]
  change (frameOutput (Word.ofNatModulo 96) (Evm.readWord (wordEncoded s v).memory 64) _).1 = _
  rw [length]
  rfl

end Solcore.Prove.StdProofsTest.ABI

