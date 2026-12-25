import StdProofs.Calls

/-! `std.eip712`: `eip712DomainSeparator` hashes the domain's type hash and its four fields, five
words laid out above the free pointer, and `eip712Digest` hashes `0x19 0x01`, the domain separator
and the struct hash, written over each other from the free pointer. Neither moves the free pointer
when it is at least 96. -/

namespace Solcore.Prove.StdLaws
open Tactic Frontend SourceInference SourceSemantics Dynamic Eval UnitABI
open Core (Word wordModulus)

/-- A word written over the tail of bytes written at `o`, from `o + k`, leaves the bytes before
`o + k` and then the word. -/
theorem writeWord_over (m : Nat → Evm.Byte) (o k : Nat) (bs : Evm.Bytes) (w : Word)
    (le : k ≤ bs.length) (cover : bs.length ≤ k + 32) :
    Evm.writeWord (Evm.writeBytes m o bs) (o + k) w = Evm.writeBytes m o (bs.take k ++ Evm.wordBytes w) := by
  funext i
  simp only [Evm.writeWord, Evm.writeBytes, List.length_append, Evm.wordBytes_length, List.length_take,
    Nat.min_eq_left le]
  by_cases inWord : o + k ≤ i ∧ i < o + k + 32
  · rw [dite_eq_left inWord, dite_eq_left (by omega), List.getElem_append_right (by simp; omega)]
    congr 1
    simp only [List.length_take, Nat.min_eq_left le]
    omega
  · rw [dite_eq_right inWord]
    by_cases inBytes : o ≤ i ∧ i < o + bs.length
    · rw [dite_eq_left inBytes, dite_eq_left (by omega), List.getElem_append_left (by simp; omega), List.getElem_take]
    · rw [dite_eq_right inBytes, dite_eq_right (by omega)]

/-- Five words written one after another at `o` read back as their bytes. -/
theorem readBytes_fiveWords (m : Nat → Evm.Byte) (o : Nat) (a b c d e : Word) :
    Evm.readBytes (Evm.writeWord (Evm.writeWord (Evm.writeWord (Evm.writeWord (Evm.writeWord m o a)
      (o + 32) b) (o + 64) c) (o + 96) d) (o + 128) e) o 160 =
      Evm.wordBytes a ++ Evm.wordBytes b ++ Evm.wordBytes c ++ Evm.wordBytes d ++ Evm.wordBytes e := by
  have w1 : Evm.writeWord m o a = Evm.writeBytes m o (Evm.wordBytes a) := rfl
  rw [w1, writeWord_over m o 32 _ b (by simp) (by simp), List.take_of_length_le (by simp),
    writeWord_over m o 64 _ c (by simp) (by simp), List.take_of_length_le (by simp),
    writeWord_over m o 96 _ d (by simp) (by simp), List.take_of_length_le (by simp),
    writeWord_over m o 128 _ e (by simp) (by simp), List.take_of_length_le (by simp)]
  have whole := Evm.readBytes_writeBytes m o
    (Evm.wordBytes a ++ Evm.wordBytes b ++ Evm.wordBytes c ++ Evm.wordBytes d ++ Evm.wordBytes e)
  simpa using whole


solcore_prepare Sol.Std.eip712.eip712DomainSeparator.definition as Eip712Domain
solcore_prepare Sol.Std.eip712.eip712Digest.definition as Eip712Digest

local notation "w32" => Word.ofNatModulo 32
local notation "w64" => Word.ofNatModulo 64
local notation "w96" => Word.ofNatModulo 96
local notation "w128" => Word.ofNatModulo 128

/-- Five words at the free pointer after `get_free_memory` reads it, for `eip712DomainSeparator`
and for `p256verify` before it clears the scratch word at 0. -/
def fiveWords (a b c d e : Word) (s : Evm.State) : Evm.State :=
  storeAt (storeAt (storeAt (storeAt (storeAt (grow s 96) (freePtr s).val a) ((freePtr s).add w32).val b)
    ((freePtr s).add w64).val c) ((freePtr s).add w96).val d) ((freePtr s).add w128).val e

/-- keccak256("EIP712Domain(string name,string version,uint256 chainId,address verifyingContract)"). -/
def eip712DomainTypeHash : Word :=
  Word.ofNatModulo 0x8b73c3c69bb8fe3d512ecc4cf759cc79239f7b179b0ffacaa9a75d522b39400f

/-- EIP-712's `hashStruct` of the standard domain. -/
def domainSeparator (name version chainId contract : Word) : Word :=
  Evm.hashBytes (Evm.wordBytes eip712DomainTypeHash ++ Evm.wordBytes name ++ Evm.wordBytes version ++
    Evm.wordBytes chainId ++ Evm.wordBytes contract)

/-- The state `eip712DomainSeparator` leaves: its five words from the old free pointer. -/
def domainState (name version chainId contract : Word) (s : Evm.State) : Evm.State :=
  grow (fiveWords eip712DomainTypeHash name version chainId contract s) ((freePtr s).val + 160)

theorem fiveWords_read (a b c d e : Word) (s : Evm.State) (fits : (freePtr s).val + 160 ≤ wordModulus) :
    Evm.readBytes (fiveWords a b c d e s).memory (freePtr s).val 160 =
      Evm.wordBytes a ++ Evm.wordBytes b ++ Evm.wordBytes c ++ Evm.wordBytes d ++ Evm.wordBytes e := by
  have h32 : ((freePtr s).add w32).val = (freePtr s).val + 32 := add_val _ 32 (by omega)
  have h64 : ((freePtr s).add w64).val = (freePtr s).val + 64 := add_val _ 64 (by omega)
  have h96 : ((freePtr s).add w96).val = (freePtr s).val + 96 := add_val _ 96 (by omega)
  have h128 : ((freePtr s).add w128).val = (freePtr s).val + 128 := add_val _ 128 (by omega)
  have memory : (fiveWords a b c d e s).memory = Evm.writeWord (Evm.writeWord (Evm.writeWord (Evm.writeWord
      (Evm.writeWord s.memory (freePtr s).val a) ((freePtr s).val + 32) b) ((freePtr s).val + 64) c)
      ((freePtr s).val + 96) d) ((freePtr s).val + 128) e := by
    rw [← h32, ← h64, ← h96, ← h128]
    rfl
  rw [memory]
  exact readBytes_fiveWords _ _ a b c d e

section
variable {p : SourceSemantics.Program} (ext : Sol.Std.program.Extends p)
include ext

theorem eip712DomainSeparator_fits (name version chainId contract : Word) (h : Heap)
    (fits : (freePtr h.evm).val + 160 ≤ wordModulus) :
    CallOutcome (applyFunction p Eip712Domain.instantiation [] [nominalWord Sol.Std.std.bytes32.id name,
      nominalWord Sol.Std.std.bytes32.id version, uintValue chainId, addressValue contract]) h
      (.ok (nominalWord Sol.Std.std.bytes32.id (domainSeparator name version chainId contract)))
      (domainState name version chainId contract h.evm) := by
  have p0 (v : Word) (h' : Heap) := mstore_law ext (freePtr h.evm) v h' (by omega)
  have p32 (v : Word) (h' : Heap) := mstore_law ext ((freePtr h.evm).add w32) v h'
    (by rw [add_val _ 32 (by omega)]; omega)
  have p64 (v : Word) (h' : Heap) := mstore_law ext ((freePtr h.evm).add w64) v h'
    (by rw [add_val _ 64 (by omega)]; omega)
  have p96 (v : Word) (h' : Heap) := mstore_law ext ((freePtr h.evm).add w96) v h'
    (by rw [add_val _ 96 (by omega)]; omega)
  have p128 (v : Word) (h' : Heap) := mstore_law ext ((freePtr h.evm).add w128) v h'
    (by rw [add_val _ 128 (by omega)]; omega)
  have keccak (cells : List Cell) : CallOutcome (applyFunction p OpKeccak256.instantiation []
      [.word (freePtr h.evm), .word (Word.ofNatModulo 160)])
      ⟨cells, fiveWords eip712DomainTypeHash name version chainId contract h.evm⟩
      (.ok (.word (domainSeparator name version chainId contract))) (domainState name version chainId contract h.evm) := by
    apply OpcodeLaw.keccak256 ext
    simp only [Evm.keccak256, Evm.withMemory, show (Word.ofNatModulo 160 : Word).val = 160 from rfl,
      ite_eq_right (show (160 : Nat) ≠ 0 by decide), ite_eq_left fits]
    rw [domainSeparator, ← fiveWords_read _ _ _ _ _ h.evm fits]
    rfl
  simp only [fiveWords, eip712DomainTypeHash] at keccak
  solcore_run Eip712Domain [fiveWords, eip712DomainTypeHash]

/-- The run's form of `eip712DomainSeparator_fits`, from a method's `FreeMemory` premise. -/
@[solcore_law] theorem eip712DomainSeparator_law (name version chainId contract : Word) (h : Heap)
    {t : Evm.State} {c n : Nat} [Allocated h.evm t c] [FreeMemory t n] (room : c + 160 ≤ n) :
    CallOutcome (applyFunction p Eip712Domain.instantiation [] [nominalWord Sol.Std.std.bytes32.id name,
      nominalWord Sol.Std.std.bytes32.id version, uintValue chainId, addressValue contract]) h
      (.ok (nominalWord Sol.Std.std.bytes32.id (domainSeparator name version chainId contract)))
      (domainState name version chainId contract h.evm) :=
  eip712DomainSeparator_fits ext name version chainId contract h (by
    have above := (inferInstance : FreeMemory t n).fits
    rw [(inferInstance : Allocated h.evm t c).ptr]
    show (_ % wordModulus) + 160 ≤ wordModulus
    rw [Nat.mod_eq_of_lt (by omega)]
    omega)
end

/-- `0x1901` in the two leading bytes of a word, as `shl(240, 0x1901)` builds it. -/
def digestPrefix : Word := Word.ofNatModulo (0x1901 * 2 ^ 240)

/-- EIP-712's digest: keccak256 of `0x19 0x01 ‖ domainSeparator ‖ structHash`. -/
def eip712DigestOf (separator structHash : Word) : Word :=
  Evm.hashBytes ([0x19, 0x01] ++ Evm.wordBytes separator ++ Evm.wordBytes structHash)

/-- The three writes of `eip712Digest` from the old free pointer. -/
def digestWrites (separator structHash : Word) (s : Evm.State) : Evm.State :=
  storeAt (storeAt (storeAt (grow s 96) (freePtr s).val digestPrefix) ((freePtr s).add (Word.ofNatModulo 2)).val
    separator) ((freePtr s).add (Word.ofNatModulo 34)).val structHash

/-- The state `eip712Digest` leaves. -/
def digestState (separator structHash : Word) (s : Evm.State) : Evm.State :=
  grow (digestWrites separator structHash s) ((freePtr s).val + 66)

theorem digestPrefix_bytes : (Evm.wordBytes digestPrefix).take 2 = [0x19, 0x01] := by decide +kernel

theorem shiftLeft_digestPrefix :
    (Word.ofNatModulo 0x1901).shiftLeft (Word.ofNatModulo 240) = digestPrefix := by decide +kernel

theorem digestWrites_read (separator structHash : Word) (s : Evm.State)
    (fits : (freePtr s).val + 66 ≤ wordModulus) :
    Evm.readBytes (digestWrites separator structHash s).memory (freePtr s).val 66 =
      [0x19, 0x01] ++ Evm.wordBytes separator ++ Evm.wordBytes structHash := by
  have h2 : ((freePtr s).add (Word.ofNatModulo 2)).val = (freePtr s).val + 2 := add_val _ 2 (by omega)
  have h34 : ((freePtr s).add (Word.ofNatModulo 34)).val = (freePtr s).val + 34 := add_val _ 34 (by omega)
  have memory : (digestWrites separator structHash s).memory = Evm.writeWord (Evm.writeWord
      (Evm.writeBytes s.memory (freePtr s).val (Evm.wordBytes digestPrefix)) ((freePtr s).val + 2) separator)
      ((freePtr s).val + 34) structHash := by
    rw [← h2, ← h34]
    rfl
  rw [memory, writeWord_over _ _ 2 _ _ (by simp) (by simp), writeWord_over _ _ 34 _ _ (by simp) (by simp),
    List.take_of_length_le (by simp), digestPrefix_bytes]
  have whole := Evm.readBytes_writeBytes s.memory (freePtr s).val
    ([0x19, 0x01] ++ Evm.wordBytes separator ++ Evm.wordBytes structHash)
  simpa using whole

section
variable {p : SourceSemantics.Program} (ext : Sol.Std.program.Extends p)
include ext

theorem eip712Digest_fits (separator structHash : Word) (h : Heap)
    (fits : (freePtr h.evm).val + 66 ≤ wordModulus) :
    CallOutcome (applyFunction p Eip712Digest.instantiation [] [nominalWord Sol.Std.std.bytes32.id separator,
      nominalWord Sol.Std.std.bytes32.id structHash]) h
      (.ok (nominalWord Sol.Std.std.bytes32.id (eip712DigestOf separator structHash)))
      (digestState separator structHash h.evm) := by
  have p0 (v : Word) (h' : Heap) := mstore_law ext (freePtr h.evm) v h' (by omega)
  have p2 (v : Word) (h' : Heap) := mstore_law ext ((freePtr h.evm).add (Word.ofNatModulo 2)) v h'
    (by rw [add_val _ 2 (by omega)]; omega)
  have p34 (v : Word) (h' : Heap) := mstore_law ext ((freePtr h.evm).add (Word.ofNatModulo 34)) v h'
    (by rw [add_val _ 34 (by omega)]; omega)
  have keccak (cells : List Cell) : CallOutcome (applyFunction p OpKeccak256.instantiation []
      [.word (freePtr h.evm), .word (Word.ofNatModulo 66)]) ⟨cells, digestWrites separator structHash h.evm⟩
      (.ok (.word (eip712DigestOf separator structHash))) (digestState separator structHash h.evm) := by
    apply OpcodeLaw.keccak256 ext
    simp only [Evm.keccak256, Evm.withMemory, show (Word.ofNatModulo 66 : Word).val = 66 from rfl,
      ite_eq_right (show (66 : Nat) ≠ 0 by decide), ite_eq_left fits]
    rw [eip712DigestOf, ← digestWrites_read _ _ h.evm fits]
    rfl
  simp only [digestWrites] at keccak
  solcore_run Eip712Digest [shiftLeft_digestPrefix, digestWrites]

@[solcore_law] theorem eip712Digest_law (separator structHash : Word) (h : Heap)
    {t : Evm.State} {c n : Nat} [Allocated h.evm t c] [FreeMemory t n] (room : c + 66 ≤ n) :
    CallOutcome (applyFunction p Eip712Digest.instantiation [] [nominalWord Sol.Std.std.bytes32.id separator,
      nominalWord Sol.Std.std.bytes32.id structHash]) h
      (.ok (nominalWord Sol.Std.std.bytes32.id (eip712DigestOf separator structHash)))
      (digestState separator structHash h.evm) :=
  eip712Digest_fits ext separator structHash h (by
    have above := (inferInstance : FreeMemory t n).fits
    rw [(inferInstance : Allocated h.evm t c).ptr]
    show (_ % wordModulus) + 66 ≤ wordModulus
    rw [Nat.mod_eq_of_lt (by omega)]
    omega)
end

end Solcore.Prove.StdLaws
