import StdProofs.Signatures
import StdProofs.ABI.Reader

/-! The selector word of calldata: `selectorWord` reads the first four bytes big-endian,
`calldata_selector` is the runtime's `calldataload(0) >> 224` on a full header, and
`selectorWord_eq_iff` compares two headers by their bytes. Also `bytes4`'s representation
(`RepBytes4`) and `uint256`'s spelling (`SigUint`, and `FieldsUint` for a method's `MethodFields`),
which belong with the other representations and spellings (listed for V10). -/

namespace Solcore.Prove.StdLaws.Entry
open SourceSemantics Dynamic Eval
open Core (Word)
open ContractRuntime RuntimeScalar.Internal Util
open Tactic (wrapped)

/-- Big-endian numeric value of the given bytes. -/
def bytesNat (bs : Evm.Bytes) : Nat :=
  FixedRadix.decodeNat (base := 256) (width := bs.length)
    ⟨bs.toArray.map UInt8.toFin, by simp⟩

private theorem bytesNat_cons (a : UInt8) (bs : Evm.Bytes) :
    bytesNat (a :: bs) = a.toNat * 256 ^ bs.length + bytesNat bs := by
  unfold bytesNat FixedRadix.decodeNat
  simp only [Vector.toList_mk, Array.toList_map, List.map_cons]
  change a.toNat * 256 ^ (bs.map UInt8.toFin).length + _ = _
  rw [List.length_map]

private theorem bytesNat_append (a b : Evm.Bytes) :
    bytesNat (a ++ b) = bytesNat a * 256 ^ b.length + bytesNat b := by
  induction a with
  | nil => simp [show bytesNat [] = 0 by simp [bytesNat, FixedRadix.decodeNat] <;> rfl]
  | cons x xs ih =>
    simp [bytesNat_cons, ih, Nat.pow_add, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]

private theorem bytesNat_lt (bs : Evm.Bytes) : bytesNat bs < 256 ^ bs.length :=
  FixedRadix.decodeNat_lt _

private theorem wordOfBytes_val (bs : Evm.Bytes) (width : bs.length = 32) :
    (Evm.wordOfBytes bs).val = bytesNat bs := by
  unfold bytesNat
  simp [Evm.wordOfBytes, decodeWordBytesBE?, wordDigitsOfBytes?, ByteArray.size, width,
    wordOfByteValue, FixedRadix.decode, FixedRadix.decodeNat]

/-- The ABI header as a word, read only from the first four calldata bytes. -/
def selectorWord (calldata : Evm.Bytes) : Word := Word.ofNatModulo (bytesNat (calldata.take 4))

theorem calldata_selector (s : Evm.State) (full : 4 ≤ s.call.calldata.length) :
    (Evm.calldataload Word.zero s).shiftRight (Word.ofNatModulo 224) = selectorWord s.call.calldata := by
  let bs := s.call.calldata
  let loaded := (bs.take 32).rightpad 32 0
  have width : loaded.length = 32 := by simp [loaded, List.rightpad]; omega
  have prefixEq : loaded.take 4 = bs.take 4 := by
    unfold loaded List.rightpad
    have enough : 4 ≤ (bs.take 32).length := by rw [List.length_take]; exact Nat.le_min.mpr ⟨by decide, full⟩
    rw [List.take_append_of_le_length enough]
    rw [List.take_take, Nat.min_eq_left (by decide)]
  have tailWidth : (loaded.drop 4).length = 28 := by simp [width]
  have low := bytesNat_lt (loaded.drop 4)
  rw [tailWidth] at low
  have split := bytesNat_append (loaded.take 4) (loaded.drop 4)
  rw [List.take_append_drop, prefixEq, tailWidth] at split
  apply Fin.ext
  change (Evm.wordOfBytes loaded).val >>> 224 % Core.wordModulus =
    bytesNat (bs.take 4) % Core.wordModulus
  rw [Nat.shiftRight_eq_div_pow, wordOfBytes_val _ width, split]
  change (bytesNat (bs.take 4) * 256 ^ 28 + bytesNat (loaded.drop 4)) / 256 ^ 28 % _ = _
  rw [Nat.mul_comm (bytesNat (bs.take 4)), Nat.mul_add_div (by decide), Nat.div_eq_of_lt low, Nat.add_zero]

private theorem encode_bytesNat (bs : Evm.Bytes) :
    ((FixedRadix.encodeNat 256 bs.length (bytesNat bs) (by decide)).toList.map UInt8.ofFin) = bs := by
  rw [bytesNat, FixedRadix.encodeNat_decodeNat]
  simp [List.map_map, Function.comp_def]

theorem selectorWord_eq_iff (data wire : Evm.Bytes) (full : 4 ≤ data.length) (four : wire.length = 4) :
    selectorWord data = selectorWord wire ↔ data.take 4 = wire := by
  have width : (data.take 4).length = 4 := by simp [Nat.min_eq_left full]
  have a := bytesNat_lt (data.take 4)
  have b := bytesNat_lt wire
  rw [width] at a
  rw [four] at b
  have bound : 256^4 ≤ Core.wordModulus := by decide
  simp only [selectorWord, List.take_of_length_le (Nat.le_of_eq four)]
  constructor
  · intro eq
    have n := congrArg Fin.val eq
    change bytesNat (data.take 4) % Core.wordModulus = bytesNat wire % Core.wordModulus at n
    rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le a bound), Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le b bound)] at n
    have left := encode_bytesNat (data.take 4)
    rw [width, n, ← four, encode_bytesNat] at left
    simpa [four] using left.symm
  · exact fun eq => congrArg (fun bs => Word.ofNatModulo (bytesNat bs)) eq

solcore_word_rep Sol.Std.std.«impl#Typedef<bytes4,word>» as RepBytes4 using (wrapped Sol.Std.std.bytes4.id)
solcore_sig_leaf Sol.Std.dispatch.«impl#SigString<uint256>» as SigUint := "uint256"
solcore_fields_leaf SigUint as FieldsUint

end Solcore.Prove.StdLaws.Entry

