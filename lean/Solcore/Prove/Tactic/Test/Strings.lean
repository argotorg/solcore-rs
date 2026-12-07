import Solcore.Prove.Std.Laws.Signatures
import Solcore.Prove.Tactic.Every

/-! Compile `fixtures/strings.sol` with `--emit-sail` and copy its `main.sail.json` to
`fixtures/strings.sail.json`. The string literal in the source contains an embedded NUL. -/

solcore_load Sol.StringTest from "fixtures/strings.sail.json"
  hash "5528b622c03b1b64c79c74ab97dc7c39f25b033cc1b0b4195088b600fcd9fa11"

namespace Solcore.Prove.Tactic.Test.Strings
open StdLaws Frontend SourceInference SourceSemantics Dynamic Eval Determinism
open Core (Word)

solcore_prepare Sol.StringTest.strings.literalPointer.definition as LiteralPointer
solcore_prepare Sol.StringTest.strings.indirectHash.definition as IndirectHash

theorem concat_returns (s : Evm.State) :
    Returns Sol.Std.program (ConcatLit.body Sol.Std.program) [] [.string [0xff, 0], .string [0x80]]
      s (.string [0xff, 0, 0x80]) s := by solcore_result ConcatLit

theorem indirect_hash (bs : Evm.Bytes) (s : Evm.State) :
    Returns Sol.StringTest.program (IndirectHash.body Sol.StringTest.program) [] [.string bs] s
      (.word (Evm.hashBytes bs)) s := by solcore_run IndirectHash

/-- Ethereum Keccak-256 vectors for raw bytes and for the big-endian encoding of one. -/
theorem hash_abc (s : Evm.State) :
    Returns Sol.Std.program (KeccakLit.body Sol.Std.program) [] [.string [97, 98, 99]] s
      (.word (Word.ofNatModulo 0x4e03657aea45a94fc7d47ba826c8d667c0d1e6e33a64a036ec44f58fa12d6c45)) s := by
  solcore_result KeccakLit

example (s : Evm.State) :
    Returns Sol.Std.program (KeccakWordLit.body Sol.Std.program) [] [.word (Word.ofNatModulo 1)] s
      (.word (Word.ofNatModulo 0xb10e2d527612073b26eecdfd717e6a320cf44b4afac2b0732d9fcbe2b7fa0cf6)) s := by
  solcore_run KeccakWordLit

example (s : Evm.State) :
    Returns Sol.Std.program (StrlenLit.body Sol.Std.program) [] [.string [0, 0xc3, 0xa9]] s
      (.word (Word.ofNatModulo 3)) s := by solcore_result StrlenLit

private abbrev literal : Evm.Bytes := [0x41, 0, 0xc3, 0xa9]

theorem literalPointer_returns (s : Evm.State) (ptr : Word)
    (found : Evm.readWord s.memory 64 = ptr) (above : 96 ≤ ptr.val)
    (fits : ptr.val + 64 < Core.wordModulus) :
    Returns Sol.StringTest.program (LiteralPointer.body Sol.StringTest.program) [] [] s
      (.word ptr) (stringAllocation literal ptr s) := by
  apply returns_of_outcome
  intro h start
  have alloc := allocWord_eq_stringAllocation literal s ptr found above fits
  subst s
  solcore_run LiteralPointer

example (s : Evm.State) (ptr : Word) (found : Evm.readWord s.memory 64 = ptr) (above : 96 ≤ ptr.val)
    (fits : ptr.val + 64 < Core.wordModulus) :
    let mem := (stringAllocation literal ptr s).memory
    Evm.readWord mem ptr.val = Word.ofNatModulo 4 ∧
      Evm.readBytes mem (ptr.val + 32) 32 = literal.rightpad 32 0 ∧
      Evm.readWord mem 64 = Word.ofNatModulo (ptr.val + 64) :=
  stringAllocation_reads literal s ptr found above fits

theorem exact_revert (bs : Evm.Bytes) (s : Evm.State) (fits : bs.length < Core.wordModulus) :
    Reverts Sol.Std.program (RevertLit.body Sol.Std.program) [] [.string bs] s bs := by
  solcore_run RevertLit [fits]

-- The UTF-8 encoding of é straddles offsets 31 and 32.
private def splitMessage := (String.ofList (List.replicate 31 'a') ++ "é").toUTF8.data.toList

example (s : Evm.State) :
    Reverts Sol.Std.program (RevertLit.body Sol.Std.program) [] [.string splitMessage] s
      (List.replicate 31 0x61 ++ [0xc3, 0xa9]) :=
  exact_revert splitMessage s (by decide)

example (s : Evm.State) :
    let bs : Evm.Bytes := List.replicate 64 0x41
    Reverts Sol.Std.program (RevertLit.body Sol.Std.program) [] [.string bs] s bs :=
  exact_revert _ s (by decide)

example (s : Evm.State) :
    let bs : Evm.Bytes := List.replicate 65 0x42
    Reverts Sol.Std.program (RevertLit.body Sol.Std.program) [] [.string bs] s bs :=
  exact_revert _ s (by decide)

example (s : Evm.State) :
    let bs : Evm.Bytes := (List.range 100).map UInt8.ofNat
    Reverts Sol.Std.program (RevertLit.body Sol.Std.program) [] [.string bs] s bs :=
  exact_revert _ s (by decide)

local instance : FormAdmission := .withFaults

theorem concat_every (h : Heap) (ok : heapOK h) :
    (∀ v k, BodyInvokes Sol.Std.program (ConcatLit.body Sol.Std.program) [] h
      [.string [0xff, 0], .string [0x80]] v k → v = .string [0xff, 0, 0x80] ∧ k.evm = h.evm) ∧
    (∀ r k, ¬ BodyFaults Sol.Std.program (ConcatLit.body Sol.Std.program) [] h [.string [0xff, 0], .string [0x80]] r k) := by
  have frame := function_frame Sol.Std.faultCatalog.bodies (functionInstance?_sound (ConcatLit.instance_eq _ (.refl _)))
  exact (concat_returns h.evm).every rfl (fun run => invokeBody_returns_every Sol.Std.faultCatalog frame rfl ok run)

theorem revert_noSuccess (bs : Evm.Bytes) (short : bs.length ≤ 32)
    (h : Heap) (ok : heapOK h) :
    ∀ v k, ¬ BodyInvokes Sol.Std.program (RevertLit.body Sol.Std.program) [] h [.string bs] v k := by
  have frame := function_frame Sol.Std.faultCatalog.bodies (functionInstance?_sound (RevertLit.instance_eq _ (.refl _)))
  exact (exact_revert bs h.evm (Nat.lt_of_le_of_lt short (by decide))).noSuccess rfl (fun run _ _ => (body_determines Sol.Std.faultCatalog run frame ok rfl).safe)

#print axioms hash_abc
#print axioms indirect_hash
#print axioms literalPointer_returns
#print axioms concat_every
#print axioms revert_noSuccess
#print axioms SigAddressBool.law
#print axioms BoolSelector.law
#print axioms errorFromString_returns

end Solcore.Prove.Tactic.Test.Strings
