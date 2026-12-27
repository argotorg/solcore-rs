import Solcore.Prove.Tactic.Test.Fixture

/-! Strings over the fixture: the Rust compiler's string intrinsics, a literal in memory, an
indirect call of an intrinsic, and the every-run forms. The literal in `fixtures/main.sol`
contains an embedded NUL. -/
namespace Solcore.Prove.Tactic.Test.Strings
open Fixture Frontend SourceInference SourceSemantics Dynamic Eval Determinism
open Core (Word)

section
open Tactic Frontend SourceInference SourceSemantics Dynamic Eval
variable {p : Program} (ext : Sol.TestStd.program.Extends p)
include ext

@[solcore_law] theorem concatLit_law (a b : Evm.Bytes) (h : Heap) :
    CallOutcome (applyFunction p ConcatLit.instantiation [] [.string a, .string b]) h (.ok (.string (a ++ b))) h.evm := by
  solcore_run ConcatLit

@[solcore_law] theorem strlenLit_law (bs : Evm.Bytes) (h : Heap) :
    CallOutcome (applyFunction p StrlenLit.instantiation [] [.string bs]) h
      (.ok (.word (Word.ofNatModulo bs.length))) h.evm := by
  solcore_run StrlenLit

@[solcore_law] theorem keccakLit_law (bs : Evm.Bytes) (h : Heap) :
    CallOutcome (applyFunction p KeccakLit.instantiation [] [.string bs]) h (.ok (.word (Evm.hashBytes bs))) h.evm := by
  solcore_run KeccakLit

@[solcore_law] theorem keccakWordLit_law (w : Word) (h : Heap) :
    CallOutcome (applyFunction p KeccakWordLit.instantiation [] [.word w]) h
      (.ok (.word (Evm.hashBytes (Evm.wordBytes w)))) h.evm := by
  solcore_run KeccakWordLit

@[solcore_law] theorem invokeKeccakLit_law (bs : Evm.Bytes) (h : Heap) :
    CallOutcome (invokeBody p (InvokeKeccakLit.body p) [] [.global ⟨KeccakLit.instantiation, []⟩, .string bs]) h
      (.ok (.word (Evm.hashBytes bs))) h.evm := by
  solcore_run InvokeKeccakLit

@[solcore_law] theorem revertLit_law (bs : Evm.Bytes) (fits : bs.length < Core.wordModulus) (h : Heap) :
    CallOutcome (applyFunction p RevertLit.instantiation [] [.string bs]) h
      (.error (.fault (.halted (.revert bs)))) (Evm.StringMemory.revertState bs h.evm) := by
  solcore_run RevertLit [fits]

end

solcore_prepare Sol.TestMain.main.literalPointer.definition as LiteralPointer
solcore_prepare Sol.TestMain.main.indirectHash.definition as IndirectHash

theorem concat_returns (s : Evm.State) :
    Returns Sol.TestStd.program (ConcatLit.body Sol.TestStd.program) [] [.string [0xff, 0], .string [0x80]]
      s (.string [0xff, 0, 0x80]) s := by solcore_project ConcatLit

theorem indirect_hash (bs : Evm.Bytes) (s : Evm.State) :
    Returns Sol.TestMain.program (IndirectHash.body Sol.TestMain.program) [] [.string bs] s
      (.word (Evm.hashBytes bs)) s := by solcore_run IndirectHash

/-- Ethereum Keccak-256 vectors for raw bytes and for the big-endian encoding of one. -/
theorem hash_abc (s : Evm.State) :
    Returns Sol.TestStd.program (KeccakLit.body Sol.TestStd.program) [] [.string [97, 98, 99]] s
      (.word (Word.ofNatModulo 0x4e03657aea45a94fc7d47ba826c8d667c0d1e6e33a64a036ec44f58fa12d6c45)) s := by
  solcore_project KeccakLit

example (s : Evm.State) :
    Returns Sol.TestStd.program (KeccakWordLit.body Sol.TestStd.program) [] [.word (Word.ofNatModulo 1)] s
      (.word (Word.ofNatModulo 0xb10e2d527612073b26eecdfd717e6a320cf44b4afac2b0732d9fcbe2b7fa0cf6)) s := by
  solcore_run KeccakWordLit

example (s : Evm.State) :
    Returns Sol.TestStd.program (StrlenLit.body Sol.TestStd.program) [] [.string [0, 0xc3, 0xa9]] s
      (.word (Word.ofNatModulo 3)) s := by solcore_project StrlenLit

private abbrev literal : Evm.Bytes := [0x41, 0, 0xc3, 0xa9]

-- A literal's bytes reach a run as numerals: `loadedTerm` does not open them.
open Lean in
run_meta do
  let bytes := toExpr ([0x41, 0, 0xc3, 0xa9] : List UInt8)
  unless (← loadedTerm bytes) == bytes do
    throwError "loadedTerm changed a list of byte numerals"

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
  have frame := solcore_function_frame Sol.TestStd ConcatLit
  exact (concat_returns h.evm).every rfl (fun run => invokeBody_returns_every Sol.TestStd.faultCatalog frame rfl ok run)

theorem revert_noSuccess (bs : Evm.Bytes) (short : bs.length ≤ 32) (h : Heap) (ok : heapOK h) :
    ∀ v k, ¬ BodyInvokes Sol.TestStd.program (RevertLit.body Sol.TestStd.program) [] h [.string bs] v k := by
  have frame := solcore_function_frame Sol.TestStd RevertLit
  exact (exact_revert bs h.evm (Nat.lt_of_le_of_lt short (by decide))).noSuccess rfl
    (fun run _ _ => (body_determines Sol.TestStd.faultCatalog run frame ok rfl).safe)

#solcore_check_axioms hash_abc indirect_hash literalPointer_returns concat_every revert_noSuccess

end Solcore.Prove.Tactic.Test.Strings
