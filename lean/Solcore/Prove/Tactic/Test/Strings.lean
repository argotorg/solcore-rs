import Solcore.Prove.Tactic.Test.Fixture

/-! Strings over the fixture: the compiler's string intrinsics, a literal allocated in memory, an
indirect call of an intrinsic, and the every-run forms. The literal in `fixtures/main.sol`
contains an embedded NUL. -/
namespace Solcore.Prove.Tactic.Test.Strings
open Fixture Frontend SourceInference SourceSemantics Dynamic Eval Determinism
open Core (Word)

solcore_prepare Sol.TestMain.main.literalPointer.definition as LiteralPointer
solcore_prepare Sol.TestMain.main.indirectHash.definition as IndirectHash

theorem concat_returns (s : Evm.State) :
    Returns Sol.TestStd.program (ConcatLit.body Sol.TestStd.program) [] [.string [0xff, 0], .string [0x80]]
      s (.string [0xff, 0, 0x80]) s := by solcore_result ConcatLit

theorem indirect_hash (bs : Evm.Bytes) (s : Evm.State) :
    Returns Sol.TestMain.program (IndirectHash.body Sol.TestMain.program) [] [.string bs] s
      (.word (Evm.hashBytes bs)) s := by solcore_run IndirectHash

/-- Ethereum Keccak-256 vectors for raw bytes and for the big-endian encoding of one. -/
theorem hash_abc (s : Evm.State) :
    Returns Sol.TestStd.program (KeccakLit.body Sol.TestStd.program) [] [.string [97, 98, 99]] s
      (.word (Word.ofNatModulo 0x4e03657aea45a94fc7d47ba826c8d667c0d1e6e33a64a036ec44f58fa12d6c45)) s := by
  solcore_result KeccakLit

example (s : Evm.State) :
    Returns Sol.TestStd.program (KeccakWordLit.body Sol.TestStd.program) [] [.word (Word.ofNatModulo 1)] s
      (.word (Word.ofNatModulo 0xb10e2d527612073b26eecdfd717e6a320cf44b4afac2b0732d9fcbe2b7fa0cf6)) s := by
  solcore_run KeccakWordLit

example (s : Evm.State) :
    Returns Sol.TestStd.program (StrlenLit.body Sol.TestStd.program) [] [.string [0, 0xc3, 0xa9]] s
      (.word (Word.ofNatModulo 3)) s := by solcore_result StrlenLit

private abbrev literal : Evm.Bytes := [0x41, 0, 0xc3, 0xa9]

-- The run takes the allocator's step from a local hypothesis.
theorem literalPointer_returns (s t : Evm.State) (ptr : Word)
    (alloc : Evm.StringMemory.allocWord literal s = .next (some ptr) t) :
    Returns Sol.TestMain.program (LiteralPointer.body Sol.TestMain.program) [] [] s (.word ptr) t := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run LiteralPointer

theorem exact_revert (bs : Evm.Bytes) (s : Evm.State) (fits : bs.length < Core.wordModulus) :
    Reverts Sol.TestStd.program (RevertLit.body Sol.TestStd.program) [] [.string bs] s bs := by
  solcore_run RevertLit [fits]

-- The UTF-8 encoding of é straddles offsets 31 and 32.
private def splitMessage := (String.ofList (List.replicate 31 'a') ++ "é").toUTF8.data.toList

example (s : Evm.State) :
    Reverts Sol.TestStd.program (RevertLit.body Sol.TestStd.program) [] [.string splitMessage] s
      (List.replicate 31 0x61 ++ [0xc3, 0xa9]) :=
  exact_revert splitMessage s (by decide)

example (s : Evm.State) :
    let bs : Evm.Bytes := List.replicate 64 0x41
    Reverts Sol.TestStd.program (RevertLit.body Sol.TestStd.program) [] [.string bs] s bs :=
  exact_revert _ s (by decide)

example (s : Evm.State) :
    let bs : Evm.Bytes := List.replicate 65 0x42
    Reverts Sol.TestStd.program (RevertLit.body Sol.TestStd.program) [] [.string bs] s bs :=
  exact_revert _ s (by decide)

example (s : Evm.State) :
    let bs : Evm.Bytes := (List.range 100).map UInt8.ofNat
    Reverts Sol.TestStd.program (RevertLit.body Sol.TestStd.program) [] [.string bs] s bs :=
  exact_revert _ s (by decide)

local instance : FormAdmission := .withFaults

theorem concat_every (h : Heap) (ok : heapOK h) :
    (∀ v k, BodyInvokes Sol.TestStd.program (ConcatLit.body Sol.TestStd.program) [] h
      [.string [0xff, 0], .string [0x80]] v k → v = .string [0xff, 0, 0x80] ∧ k.evm = h.evm) ∧
    (∀ r k, ¬ BodyFaults Sol.TestStd.program (ConcatLit.body Sol.TestStd.program) [] h
      [.string [0xff, 0], .string [0x80]] r k) := by
  have frame := function_frame Sol.TestStd.faultCatalog.bodies (functionInstance?_sound (ConcatLit.instance_eq _ (.refl _)))
  exact (concat_returns h.evm).every rfl (fun run => invokeBody_returns_every Sol.TestStd.faultCatalog frame rfl ok run)

theorem revert_noSuccess (bs : Evm.Bytes) (short : bs.length ≤ 32) (h : Heap) (ok : heapOK h) :
    ∀ v k, ¬ BodyInvokes Sol.TestStd.program (RevertLit.body Sol.TestStd.program) [] h [.string bs] v k := by
  have frame := function_frame Sol.TestStd.faultCatalog.bodies (functionInstance?_sound (RevertLit.instance_eq _ (.refl _)))
  exact (exact_revert bs h.evm (Nat.lt_of_le_of_lt short (by decide))).noSuccess rfl
    (fun run _ _ => (body_determines Sol.TestStd.faultCatalog run frame ok rfl).safe)

#print axioms hash_abc
#print axioms indirect_hash
#print axioms literalPointer_returns
#print axioms concat_every
#print axioms revert_noSuccess

end Solcore.Prove.Tactic.Test.Strings
