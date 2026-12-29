import StdProofs
import Sol.Main

/-! `tests/e2e/eip712`, the module `eip712` of `Sol.Main`, proved with std's laws. Its four methods
hash and sign the EIP-712 specification's `Mail` example; for the first three, `*_value` says the
word is the one the e2e test expects (by `decide +kernel` on the hashes, which the kernel evaluates
through `Tactic.Keccak.hashBytes_eq`):

* `domainSeparator`: std's `domainSeparator` of "Ether Mail", "1", chain 1 and the verifying
  contract (`eip712DomainSeparator_fits`);
* `structHash`: `hashMail` of the two `hashPerson`s and the contents' hash; each builds its input
  with std's `concat` at `bytes32` (`StdProofs/ConcatBytes32.lean`) and hashes it with
  `keccak256_` (`keccakBytes_bytesAt`);
* `digest`: std's `eip712Digest` of the two (`eip712Digest_fits`);
* `verify`: std's `ecrecover` of the digest and the published signature, in its three cases
  (`verify_returns`, `verify_zero`, `verify_callFailed`): what the precompile answers is the
  outside's, so the recovered address (the test expects the "Cow" wallet) is not a fact here.

Each of the contract's own functions has a law (`*_law`) from the state it is called in; the
methods' theorems compose them. The free pointer must be at least 96 (above the scratch words) and
leave room for the allocations (1024 bytes for the whole message). -/
namespace Solcore.Prove.E2ETest.Eip712
open StdLaws SourceSemantics Dynamic Eval UnitABI
open Core (Word wordModulus)

solcore_prepare Sol.Main.eip712.EIP712Mail.contract["domainSeparator"] as DomainSeparator
solcore_prepare Sol.Main.eip712.EIP712Mail.contract["structHash"] as StructHash
solcore_prepare Sol.Main.eip712.EIP712Mail.contract["digest"] as Digest
solcore_prepare Sol.Main.eip712.EIP712Mail.contract["verify"] as Verify
solcore_prepare Sol.Main.eip712.mailDomainSeparator.definition as MailDomainSeparator
solcore_prepare Sol.Main.eip712.hashPerson.definition as HashPerson
solcore_prepare Sol.Main.eip712.hashMail.definition as HashMail
solcore_prepare Sol.Main.eip712.mailStructHash.definition as MailStructHash
solcore_prepare Sol.Main.eip712.mailDigest.definition as MailDigest

-- The words are evaluated by the kernel only; compiling them would fold the hashes.
noncomputable section

/-! ## The message's values

The compiler folds each `keccakLit` to its word, so the constants are those words (`*_hash` says
which strings they hash); abbreviations, so that a law stated with them applies to the
literals a run produces. -/

/-- `keccakLit("Ether Mail")`, `keccakLit("1")` and the verifying contract. -/
abbrev mailName : Word := Word.ofNatModulo 0xc70ef06638535b4881fafcac8287e210e3769ff1a8e91f1b95d6246e61e4d3c6
abbrev mailVersion : Word := Word.ofNatModulo 0xc89efdaa54c0f20c7adf612882df0950f5a951637e0307cdcb4c672f298b8bc6
abbrev mailContract : Word := Word.ofNatModulo 0xCcCCccccCCCCcCCCCCCcCcCccCcCCCcCcccccccC
/-- The type hashes of `Person` and `Mail`. -/
abbrev personTypeHash : Word := Word.ofNatModulo 0xb9d8c78acf9b987311de6c7b45bb6a9c8e1bf361fa7fd3467a2163f994c79500
abbrev mailTypeHash : Word := Word.ofNatModulo 0xa0cedeb2dc280ba39b857546d74f5549c3a1d7bdc2dd96bf881f76108e23dac2
/-- The two people and the contents. -/
abbrev cowName : Word := Word.ofNatModulo 0x8c1d2bd5348394761719da11ec67eedae9502d137e8940fee8ecd6f641ee1648
abbrev cowWallet : Word := Word.ofNatModulo 0xCD2a3d9F938E13CD947Ec05AbC7FE734Df8DD826
abbrev bobName : Word := Word.ofNatModulo 0x28cac318a86c8a0a6a9156c2dba2c8c2363677ba0514ef616592d81557e679b6
abbrev bobWallet : Word := Word.ofNatModulo 0xbBbBBBBbbBBBbbbBbbBbbbbBBbBbbbbBbBbbBBbB
abbrev helloHash : Word := Word.ofNatModulo 0xb5aadf3154a261abdd9086fc627b61efca26ae5702701d05cd2305f7c52a2fc8
/-- The published signature. -/
abbrev sigV : Word := Word.ofNatModulo 28
abbrev sigR : Word := Word.ofNatModulo 0x4355c47d63924e8a72e509b65029052eb6c299d53a04e167c5775fd466751c9d
abbrev sigS : Word := Word.ofNatModulo 0x07299936d304c153f6443dfa05f40ff007d72911b6f72307f996231605b91562

/-! The folded words are the hashes of the strings the contract names. -/

theorem mailName_hash : mailName =
    Evm.hashBytes [69, 116, 104, 101, 114, 32, 77, 97, 105, 108] := by
  rw [Tactic.Keccak.hashBytes_eq]
  decide +kernel
theorem mailVersion_hash : mailVersion = Evm.hashBytes [49] := by
  rw [Tactic.Keccak.hashBytes_eq]
  decide +kernel
theorem personTypeHash_hash : personTypeHash =
    Evm.hashBytes [80, 101, 114, 115, 111, 110, 40, 115, 116, 114, 105, 110, 103, 32, 110, 97, 109, 101, 44, 97,
      100, 100, 114, 101, 115, 115, 32, 119, 97, 108, 108, 101, 116, 41] := by
  rw [Tactic.Keccak.hashBytes_eq]
  decide +kernel
theorem mailTypeHash_hash : mailTypeHash =
    Evm.hashBytes [77, 97, 105, 108, 40, 80, 101, 114, 115, 111, 110, 32, 102, 114, 111, 109, 44, 80, 101, 114,
      115, 111, 110, 32, 116, 111, 44, 115, 116, 114, 105, 110, 103, 32, 99, 111, 110, 116, 101, 110,
      116, 115, 41, 80, 101, 114, 115, 111, 110, 40, 115, 116, 114, 105, 110, 103, 32, 110, 97, 109,
      101, 44, 97, 100, 100, 114, 101, 115, 115, 32, 119, 97, 108, 108, 101, 116, 41] := by
  rw [Tactic.Keccak.hashBytes_eq]
  decide +kernel
theorem cowName_hash : cowName = Evm.hashBytes [67, 111, 119] := by
  rw [Tactic.Keccak.hashBytes_eq]
  decide +kernel
theorem bobName_hash : bobName = Evm.hashBytes [66, 111, 98] := by
  rw [Tactic.Keccak.hashBytes_eq]
  decide +kernel
theorem helloHash_hash : helloHash =
    Evm.hashBytes [72, 101, 108, 108, 111, 44, 32, 66, 111, 98, 33] := by
  rw [Tactic.Keccak.hashBytes_eq]
  decide +kernel

/-! ## The hashes -/

/-- EIP-712's `hashStruct` of a `Person`. -/
def personHash (name wallet : Word) : Word :=
  Evm.hashBytes (Evm.wordBytes personTypeHash ++ (Evm.wordBytes name ++ Evm.wordBytes wallet))

/-- EIP-712's `hashStruct` of a `Mail`. -/
def mailHash (fromHash toHash contents : Word) : Word :=
  Evm.hashBytes (Evm.wordBytes mailTypeHash ++
    (Evm.wordBytes fromHash ++ (Evm.wordBytes toHash ++ Evm.wordBytes contents)))

/-- The message's struct hash, separator and digest. -/
def mailStructWord : Word := mailHash (personHash cowName cowWallet) (personHash bobName bobWallet) helloHash
def mailSeparatorWord : Word := domainSeparator mailName mailVersion (Word.ofNatModulo 1) mailContract
def mailDigestWord : Word := eip712DigestOf mailSeparatorWord mailStructWord

theorem mailSeparator_value :
    mailSeparatorWord = Word.ofNatModulo 0xf2cee375fa42b42143804025fc449deafd50cc031ca257e0b194a650a912090f := by
  rw [mailSeparatorWord, domainSeparator, Tactic.Keccak.hashBytes_eq]
  decide +kernel

theorem mailStruct_value :
    mailStructWord = Word.ofNatModulo 0xc52c0ee5d84264471806290a3f2c4cecfc5490626bf912d01f240d7a274b371e := by
  simp only [mailStructWord, mailHash, personHash, Tactic.Keccak.hashBytes_eq]
  decide +kernel

theorem mailDigest_value :
    mailDigestWord = Word.ofNatModulo 0xbe609aee343fb3c4b28e1df9e632fca64fcfaede20f02e86244efddf30957bd2 := by
  simp only [mailDigestWord, eip712DigestOf, mailSeparatorWord, domainSeparator, mailStructWord, mailHash,
    personHash, Tactic.Keccak.hashBytes_eq]
  decide +kernel

/-! ## The states -/

/-- The state `hashPerson` leaves: two `concat`s at the free pointer, then `keccak256_`'s reading. -/
def personState (name wallet : Word) (s : Evm.State) : Evm.State :=
  let s1 := concatWordsState name wallet s
  grow (grow (concatWordBytesState personTypeHash (freePtr s) s1) ((freePtr s1).val + 32))
    (Evm.rangeEnd ((freePtr s1).val + 32) 96)

/-- The state `hashMail` leaves: three `concat`s, then `keccak256_`'s reading. -/
def mailState (fromHash toHash contents : Word) (s : Evm.State) : Evm.State :=
  let s1 := concatWordsState toHash contents s
  let s2 := concatWordBytesState fromHash (freePtr s) s1
  grow (grow (concatWordBytesState mailTypeHash (freePtr s1) s2) ((freePtr s2).val + 32))
    (Evm.rangeEnd ((freePtr s2).val + 32) 128)

/-- The state `mailStructHash` leaves. -/
def mailStructState (s : Evm.State) : Evm.State :=
  let s1 := personState cowName cowWallet s
  let s2 := personState bobName bobWallet s1
  mailState (personHash cowName cowWallet) (personHash bobName bobWallet) helloHash s2

/-- The state `mailDigest` leaves. -/
def mailDigestState (s : Evm.State) : Evm.State :=
  digestState mailSeparatorWord mailStructWord
    (mailStructState (domainState mailName mailVersion (Word.ofNatModulo 1) mailContract s))

/-! ## Where the free pointer moves -/

theorem freePtr_grow (s : Evm.State) (e : Nat) : freePtr (grow s e) = freePtr s := rfl

theorem concatWords_ptr (a b : Word) (s : Evm.State) (low : 96 ≤ (freePtr s).val)
    (room : (freePtr s).val + 96 < wordModulus) :
    (freePtr (concatWordsState a b s)).val = (freePtr s).val + 96 := by
  rw [concatWords_freePtr _ _ _ low, add_val _ 96 room]

theorem concatWordBytes_ptr (a o : Word) (s : Evm.State) (bs : Evm.Bytes) (holds : BytesAt s.memory o.val bs)
    (low : 96 ≤ (freePtr s).val) (room : (freePtr s).val + (64 + bs.length) < wordModulus) :
    (freePtr (concatWordBytesState a o s)).val = (freePtr s).val + (64 + bs.length) := by
  rw [concatWordBytes_freePtr _ _ _ low, holds.length, ofNatModulo_add _ _ (by omega), add_val _ _ room]

theorem personState_ptr (name wallet : Word) (s : Evm.State) (low : 96 ≤ (freePtr s).val)
    (room : (freePtr s).val + 256 < wordModulus) :
    (freePtr (personState name wallet s)).val = (freePtr s).val + 224 := by
  have len : (Evm.wordBytes name ++ Evm.wordBytes wallet).length = 64 := by
    simp only [List.length_append, Evm.wordBytes_length]
  have f1 := concatWords_ptr name wallet s low (by omega)
  have f2 := concatWordBytes_ptr personTypeHash (freePtr s) _ _ (concatWords_bytesAt name wallet s) (by omega)
    (by omega)
  simp only [personState]
  rw [freePtr_grow, freePtr_grow]
  omega

theorem domainState_ptr (name version chainId contract : Word) (s : Evm.State) (low : 96 ≤ (freePtr s).val)
    (fits : (freePtr s).val + 160 ≤ wordModulus) :
    freePtr (domainState name version chainId contract s) = freePtr s := by
  have low' : 96 ≤ (Evm.readWord s.memory 64).val := low
  have a32 : ((Evm.readWord s.memory 64).add (Word.ofNatModulo 32)).val = (Evm.readWord s.memory 64).val + 32 :=
    add_val _ 32 (by simp only [freePtr] at fits; omega)
  have a64 : ((Evm.readWord s.memory 64).add (Word.ofNatModulo 64)).val = (Evm.readWord s.memory 64).val + 64 :=
    add_val _ 64 (by simp only [freePtr] at fits; omega)
  have a96 : ((Evm.readWord s.memory 64).add (Word.ofNatModulo 96)).val = (Evm.readWord s.memory 64).val + 96 :=
    add_val _ 96 (by simp only [freePtr] at fits; omega)
  have a128 : ((Evm.readWord s.memory 64).add (Word.ofNatModulo 128)).val = (Evm.readWord s.memory 64).val + 128 :=
    add_val _ 128 (by simp only [freePtr] at fits; omega)
  simp only [freePtr, domainState, fiveWords, storeAt, grow]
  rw [Evm.readWord_writeWord_disjoint _ _ _ _ (by omega), Evm.readWord_writeWord_disjoint _ _ _ _ (by omega),
    Evm.readWord_writeWord_disjoint _ _ _ _ (by omega), Evm.readWord_writeWord_disjoint _ _ _ _ (by omega),
    Evm.readWord_writeWord_disjoint _ _ _ _ (by omega)]

theorem mailState_ptr (fromHash toHash contents : Word) (s : Evm.State) (low : 96 ≤ (freePtr s).val)
    (room : (freePtr s).val + 512 < wordModulus) :
    (freePtr (mailState fromHash toHash contents s)).val = (freePtr s).val + 384 := by
  have len1 : (Evm.wordBytes toHash ++ Evm.wordBytes contents).length = 64 := by
    simp only [List.length_append, Evm.wordBytes_length]
  have len2 : (Evm.wordBytes fromHash ++ (Evm.wordBytes toHash ++ Evm.wordBytes contents)).length = 96 := by
    simp only [List.length_append, Evm.wordBytes_length]
  have holds1 := concatWords_bytesAt toHash contents s
  have f1 := concatWords_ptr toHash contents s low (by omega)
  have holds2 := concatWordBytes_bytesAt fromHash (freePtr s) _ _ holds1 low (by omega)
  have f2 := concatWordBytes_ptr fromHash (freePtr s) _ _ holds1 (by omega) (by omega)
  have f3 := concatWordBytes_ptr mailTypeHash (freePtr (concatWordsState toHash contents s)) _ _ holds2 (by omega)
    (by omega)
  simp only [mailState]
  rw [freePtr_grow, freePtr_grow]
  omega

theorem mailStructState_ptr (s : Evm.State) (low : 96 ≤ (freePtr s).val)
    (room : (freePtr s).val + 1024 < wordModulus) :
    (freePtr (mailStructState s)).val = (freePtr s).val + 832 := by
  have f1 := personState_ptr cowName cowWallet s low (by omega)
  have f2 := personState_ptr bobName bobWallet (personState cowName cowWallet s) (by omega) (by omega)
  have f3 := mailState_ptr (personHash cowName cowWallet) (personHash bobName bobWallet) helloHash
    (personState bobName bobWallet (personState cowName cowWallet s)) (by omega) (by omega)
  simp only [mailStructState]
  omega

theorem digestState_ptr (separator structHash : Word) (s : Evm.State) (low : 96 ≤ (freePtr s).val)
    (fits : (freePtr s).val + 66 ≤ wordModulus) :
    freePtr (digestState separator structHash s) = freePtr s := by
  have low' : 96 ≤ (Evm.readWord s.memory 64).val := low
  have a2 : ((Evm.readWord s.memory 64).add (Word.ofNatModulo 2)).val = (Evm.readWord s.memory 64).val + 2 :=
    add_val _ 2 (by simp only [freePtr] at fits; omega)
  have a34 : ((Evm.readWord s.memory 64).add (Word.ofNatModulo 34)).val = (Evm.readWord s.memory 64).val + 34 :=
    add_val _ 34 (by simp only [freePtr] at fits; omega)
  simp only [freePtr, digestState, digestWrites, storeAt, grow]
  rw [Evm.readWord_writeWord_disjoint _ _ _ _ (by omega), Evm.readWord_writeWord_disjoint _ _ _ _ (by omega),
    Evm.readWord_writeWord_disjoint _ _ _ _ (by omega)]

theorem mailDigestState_ptr (s : Evm.State) (low : 96 ≤ (freePtr s).val)
    (room : (freePtr s).val + 1024 < wordModulus) :
    (freePtr (mailDigestState s)).val = (freePtr s).val + 832 := by
  have d0 := domainState_ptr mailName mailVersion (Word.ofNatModulo 1) mailContract s low (by omega)
  have m := mailStructState_ptr (domainState mailName mailVersion (Word.ofNatModulo 1) mailContract s)
    (by rw [d0]; exact low) (by rw [d0]; exact room)
  rw [d0] at m
  have d1 := digestState_ptr mailSeparatorWord mailStructWord
    (mailStructState (domainState mailName mailVersion (Word.ofNatModulo 1) mailContract s)) (by omega) (by omega)
  simp only [mailDigestState]
  rw [d1]
  exact m

section
variable {p : Program} (ext : Sol.Main.program.Extends p)
include ext

attribute [local solcore_law] eip712DomainSeparator_fits in
/-- `mailDomainSeparator()` hashes the five words at the free pointer. -/
theorem mailDomainSeparator_law (h : Heap) (fits : (freePtr h.evm).val + 160 ≤ wordModulus) :
    CallOutcome (applyFunction p MailDomainSeparator.instantiation [] []) h
      (.ok (bytes32Value mailSeparatorWord))
      (domainState mailName mailVersion (Word.ofNatModulo 1) mailContract h.evm) := by
  have clean : AddressClean (Word.ofNatModulo 0xCcCCccccCCCCcCCCCCCcCcCccCcCCCcCcccccccC) := by decide
  solcore_run MailDomainSeparator [fits, bytes32_constructed, uint_constructed, guardedResult, guardedState,
    AddressClean, clean, mailSeparatorWord, mailName, mailVersion, mailContract]

/-- `hashPerson(name, wallet)`: `keccak256_(concat(typeHash, concat(name, wallet)))`. -/
theorem hashPerson_law (name wallet : Word) (h : Heap) (low : 96 ≤ (freePtr h.evm).val)
    (room : (freePtr h.evm).val + 256 < wordModulus) :
    CallOutcome (applyFunction p HashPerson.instantiation [] [bytes32Value name, addressValue wallet]) h
      (.ok (bytes32Value (personHash name wallet))) (personState name wallet h.evm) := by
  have std := Sol.Main.extends.trans ext
  have len1 : (Evm.wordBytes name ++ Evm.wordBytes wallet).length = 64 := by
    simp only [List.length_append, Evm.wordBytes_length]
  have len2 : (Evm.wordBytes personTypeHash ++ (Evm.wordBytes name ++ Evm.wordBytes wallet)).length = 96 := by
    simp only [List.length_append, Evm.wordBytes_length]
  have holds1 := concatWords_bytesAt name wallet h.evm
  have f1 := concatWords_ptr name wallet h.evm low (by omega)
  have r1 : (Evm.readWord (concatWordsState name wallet h.evm).memory (freePtr h.evm).val).val = 64 := by
    simp only [holds1.length, len1]; rfl
  have holds2 := concatWordBytes_bytesAt personTypeHash (freePtr h.evm) _ _ holds1 low (by omega)
  have inner (cells : List Cell) := concatWords_law std name wallet ⟨cells, h.evm⟩ (by simp only; omega)
  have outer (cells : List Cell) := concatWordBytes_law std personTypeHash (freePtr h.evm)
    ⟨cells, concatWordsState name wallet h.evm⟩ low (by simp only; omega) (by simp only; omega)
  have keccak (cells : List Cell) := keccakBytes_bytesAt std (freePtr (concatWordsState name wallet h.evm)) _
    ⟨cells, concatWordBytesState personTypeHash (freePtr h.evm) (concatWordsState name wallet h.evm)⟩ holds2
    (by omega)
  simp only [len2] at keccak
  solcore_run HashPerson [bytes32_constructed, personHash, personState]

/-- `hashMail(from, to, contents)`: `keccak256_(concat(typeHash, concat(from, concat(to, contents))))`. -/
theorem hashMail_law (fromHash toHash contents : Word) (h : Heap) (low : 96 ≤ (freePtr h.evm).val)
    (room : (freePtr h.evm).val + 512 < wordModulus) :
    CallOutcome (applyFunction p HashMail.instantiation [] [bytes32Value fromHash, bytes32Value toHash,
      bytes32Value contents]) h
      (.ok (bytes32Value (mailHash fromHash toHash contents))) (mailState fromHash toHash contents h.evm) := by
  have std := Sol.Main.extends.trans ext
  have len1 : (Evm.wordBytes toHash ++ Evm.wordBytes contents).length = 64 := by
    simp only [List.length_append, Evm.wordBytes_length]
  have len2 : (Evm.wordBytes fromHash ++ (Evm.wordBytes toHash ++ Evm.wordBytes contents)).length = 96 := by
    simp only [List.length_append, Evm.wordBytes_length]
  have len3 : (Evm.wordBytes mailTypeHash ++
      (Evm.wordBytes fromHash ++ (Evm.wordBytes toHash ++ Evm.wordBytes contents))).length = 128 := by
    simp only [List.length_append, Evm.wordBytes_length]
  have holds1 := concatWords_bytesAt toHash contents h.evm
  have f1 := concatWords_ptr toHash contents h.evm low (by omega)
  have holds2 := concatWordBytes_bytesAt fromHash (freePtr h.evm) _ _ holds1 low (by omega)
  have f2 := concatWordBytes_ptr fromHash (freePtr h.evm) _ _ holds1 (by omega) (by omega)
  have holds3 := concatWordBytes_bytesAt mailTypeHash (freePtr (concatWordsState toHash contents h.evm)) _ _ holds2
    (by omega) (by omega)
  have r1 : (Evm.readWord (concatWordsState toHash contents h.evm).memory (freePtr h.evm).val).val = 64 := by
    simp only [holds1.length, len1]; rfl
  have r2 : (Evm.readWord
      (concatWordBytesState fromHash (freePtr h.evm) (concatWordsState toHash contents h.evm)).memory
      (freePtr (concatWordsState toHash contents h.evm)).val).val = 96 := by
    simp only [holds2.length, len2]; rfl
  have inner (cells : List Cell) := concatWords_law std toHash contents ⟨cells, h.evm⟩ (by simp only; omega)
  have middle (cells : List Cell) := concatWordBytes_law std fromHash (freePtr h.evm)
    ⟨cells, concatWordsState toHash contents h.evm⟩ low (by simp only; omega) (by simp only; omega)
  have outer (cells : List Cell) := concatWordBytes_law std mailTypeHash
    (freePtr (concatWordsState toHash contents h.evm))
    ⟨cells, concatWordBytesState fromHash (freePtr h.evm) (concatWordsState toHash contents h.evm)⟩
    (by omega) (by simp only; omega) (by simp only; omega)
  have keccak (cells : List Cell) := keccakBytes_bytesAt std
    (freePtr (concatWordBytesState fromHash (freePtr h.evm) (concatWordsState toHash contents h.evm))) _
    ⟨cells, concatWordBytesState mailTypeHash (freePtr (concatWordsState toHash contents h.evm))
      (concatWordBytesState fromHash (freePtr h.evm) (concatWordsState toHash contents h.evm))⟩ holds3
    (by omega)
  simp only [len3] at keccak
  solcore_run HashMail [bytes32_constructed, mailHash, mailState]

/-- `mailStructHash()`: the `Mail` from Cow to Bob. -/
theorem mailStructHash_law (h : Heap) (low : 96 ≤ (freePtr h.evm).val)
    (room : (freePtr h.evm).val + 1024 < wordModulus) :
    CallOutcome (applyFunction p MailStructHash.instantiation [] []) h
      (.ok (bytes32Value mailStructWord)) (mailStructState h.evm) := by
  have f1 := personState_ptr cowName cowWallet h.evm low (by omega)
  have f2 := personState_ptr bobName bobWallet (personState cowName cowWallet h.evm) (by omega) (by omega)
  have cow (cells : List Cell) := hashPerson_law ext cowName cowWallet ⟨cells, h.evm⟩ (by simp only; omega)
    (by simp only; omega)
  have bob (cells : List Cell) := hashPerson_law ext bobName bobWallet
    ⟨cells, personState cowName cowWallet h.evm⟩ (by simp only; omega) (by simp only; omega)
  have mail (cells : List Cell) := hashMail_law ext (personHash cowName cowWallet)
    (personHash bobName bobWallet) helloHash
    ⟨cells, personState bobName bobWallet (personState cowName cowWallet h.evm)⟩ (by simp only; omega)
    (by simp only; omega)
  have cleanCow : AddressClean cowWallet := by decide
  have cleanBob : AddressClean bobWallet := by decide
  solcore_run MailStructHash [bytes32_constructed, guardedResult, guardedState, AddressClean, cleanCow, cleanBob,
    mailStructWord, mailStructState]

/-- `mailDigest()`: std's `eip712Digest` of the separator and the struct hash. -/
theorem mailDigest_law (h : Heap) (low : 96 ≤ (freePtr h.evm).val)
    (room : (freePtr h.evm).val + 1024 < wordModulus) :
    CallOutcome (applyFunction p MailDigest.instantiation [] []) h
      (.ok (bytes32Value mailDigestWord)) (mailDigestState h.evm) := by
  have std := Sol.Main.extends.trans ext
  have d0 := domainState_ptr mailName mailVersion (Word.ofNatModulo 1) mailContract h.evm low (by omega)
  have m := mailStructState_ptr (domainState mailName mailVersion (Word.ofNatModulo 1) mailContract h.evm)
    (by rw [d0]; exact low) (by rw [d0]; exact room)
  rw [d0] at m
  have separator (cells : List Cell) := mailDomainSeparator_law ext ⟨cells, h.evm⟩ (by simp only; omega)
  have struct (cells : List Cell) := mailStructHash_law ext
    ⟨cells, domainState mailName mailVersion (Word.ofNatModulo 1) mailContract h.evm⟩
    (by simp only; rw [d0]; exact low) (by simp only; rw [d0]; exact room)
  have digest (cells : List Cell) := eip712Digest_fits std mailSeparatorWord mailStructWord
    ⟨cells, mailStructState (domainState mailName mailVersion (Word.ofNatModulo 1) mailContract h.evm)⟩
    (by simp only; omega)
  solcore_run MailDigest [bytes32_constructed, mailDigestWord, mailDigestState]

theorem domainSeparator_returns (s : Evm.State) (fits : (freePtr s).val + 160 ≤ wordModulus) :
    Returns p (DomainSeparator.body p) [] [] s (bytes32Value mailSeparatorWord)
      (domainState mailName mailVersion (Word.ofNatModulo 1) mailContract s) := by
  apply returns_of_outcome
  intro h start
  subst s
  have law (cells : List Cell) := mailDomainSeparator_law ext ⟨cells, h.evm⟩ fits
  solcore_run DomainSeparator

theorem structHash_returns (s : Evm.State) (low : 96 ≤ (freePtr s).val)
    (room : (freePtr s).val + 1024 < wordModulus) :
    Returns p (StructHash.body p) [] [] s (bytes32Value mailStructWord) (mailStructState s) := by
  apply returns_of_outcome
  intro h start
  subst s
  have law (cells : List Cell) := mailStructHash_law ext ⟨cells, h.evm⟩ low room
  solcore_run StructHash

theorem digest_returns (s : Evm.State) (low : 96 ≤ (freePtr s).val)
    (room : (freePtr s).val + 1024 < wordModulus) :
    Returns p (Digest.body p) [] [] s (bytes32Value mailDigestWord) (mailDigestState s) := by
  apply returns_of_outcome
  intro h start
  subst s
  have law (cells : List Cell) := mailDigest_law ext ⟨cells, h.evm⟩ low room
  solcore_run Digest

/-! `verify()` is std's `ecrecover` of the digest and the signature, in the three cases of the
precompile's answer (as in the Ecrecover test): the recovered address, `ECRecoverFailed()`,
`ECRecoverCallFailed()`. -/

theorem verify_returns (s : Evm.State) (low : 96 ≤ (freePtr s).val) (room : (freePtr s).val + 1024 < wordModulus)
    (called : (ecrecoverReply mailDigestWord sigV sigR sigS (mailDigestState s)).word ≠ Word.zero)
    (nonzero : ecrecoverSigner mailDigestWord sigV sigR sigS (mailDigestState s) ≠ Word.zero) :
    Returns p (Verify.body p) [] [] s (addressValue (ecrecoverSigner mailDigestWord sigV sigR sigS (mailDigestState s)))
      (ecrecoverAfter mailDigestWord sigV sigR sigS (mailDigestState s)) := by
  apply returns_of_outcome
  intro h start
  subst s
  have std := Sol.Main.extends.trans ext
  have bound : sigS ≤ malleableBound := by decide
  have ptr := mailDigestState_ptr h.evm low room
  have digest (cells : List Cell) := mailDigest_law ext ⟨cells, h.evm⟩ low room
  have recover (cells : List Cell) := ecrecover_fits std mailDigestWord sigV sigR sigS
    ⟨cells, mailDigestState h.evm⟩
    (by simp only; omega)
  solcore_run Verify [bytes32_constructed, uint_constructed, bound, called, nonzero, ecrecoverResult, ecrecoverState,
    sigV, sigR, sigS]

theorem verify_zero (s : Evm.State) (low : 96 ≤ (freePtr s).val) (room : (freePtr s).val + 1024 < wordModulus)
    (called : (ecrecoverReply mailDigestWord sigV sigR sigS (mailDigestState s)).word ≠ Word.zero)
    (zero : ecrecoverSigner mailDigestWord sigV sigR sigS (mailDigestState s) = Word.zero) :
    Reverts p (Verify.body p) [] [] s (errorBytes recoverFailed) := by
  apply reverts_of_found_fault
  intro h start
  subst s
  have std := Sol.Main.extends.trans ext
  have bound : sigS ≤ malleableBound := by decide
  have ptr := mailDigestState_ptr h.evm low room
  have digest (cells : List Cell) := mailDigest_law ext ⟨cells, h.evm⟩ low room
  have recover (cells : List Cell) := ecrecover_fits std mailDigestWord sigV sigR sigS
    ⟨cells, mailDigestState h.evm⟩
    (by simp only; omega)
  solcore_run Verify [bytes32_constructed, uint_constructed, bound, called, zero, ecrecoverResult, ecrecoverState,
    sigV, sigR, sigS]

theorem verify_callFailed (s : Evm.State) (low : 96 ≤ (freePtr s).val) (room : (freePtr s).val + 1024 < wordModulus)
    (failed : (ecrecoverReply mailDigestWord sigV sigR sigS (mailDigestState s)).word = Word.zero) :
    Reverts p (Verify.body p) [] [] s (errorBytes recoverCallFailed) := by
  apply reverts_of_found_fault
  intro h start
  subst s
  have std := Sol.Main.extends.trans ext
  have bound : sigS ≤ malleableBound := by decide
  have ptr := mailDigestState_ptr h.evm low room
  have digest (cells : List Cell) := mailDigest_law ext ⟨cells, h.evm⟩ low room
  have recover (cells : List Cell) := ecrecover_fits std mailDigestWord sigV sigR sigS
    ⟨cells, mailDigestState h.evm⟩
    (by simp only; omega)
  solcore_run Verify [bytes32_constructed, uint_constructed, bound, failed, ecrecoverResult, ecrecoverState,
    sigV, sigR, sigS]

end
end
end Solcore.Prove.E2ETest.Eip712
