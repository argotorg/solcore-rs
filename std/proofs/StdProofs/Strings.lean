import StdProofs.Derive
import Solcore.Prove.Tactic.StringAllocation

/-! Strings: the compiler's string intrinsics (`concatLit`, `strlenLit`, `keccakLit`,
`keccakWordLit`, an indirect `keccakLit` through the prelude's `invoke`), `string`'s `Add`, `revertLit`
and `Error.fromString`. Each intrinsic's law is one `solcore_derive`; `revertLit` reverts with the
literal's bytes from scratch memory (`revertScratch`), and `Error.fromString` allocates the string at
the free pointer (`stringAllocation`), by `solcore_run`. -/

namespace Solcore.Prove.StdLaws
open Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word)
open Tactic (storageRef stringAllocation allocWord_eq_stringAllocation)

solcore_derive Sol.Std.std.concatLit.definition as ConcatLit
  | (a b : Evm.Bytes) => [.string a, .string b] yields (.ok (.string (a ++ b))) leaving id
solcore_derive Sol.Std.std.strlenLit.definition as StrlenLit
  | (bs : Evm.Bytes) => [.string bs] yields (.ok (.word (Word.ofNatModulo bs.length))) leaving id
solcore_derive Sol.Std.std.keccakLit.definition as KeccakLit
  | (bs : Evm.Bytes) => [.string bs] yields (.ok (.word (Evm.hashBytes bs))) leaving id
solcore_derive Sol.Std.std.keccakWordLit.definition as KeccakWordLit
  | (w : Word) => [.word w] yields (.ok (.word (Evm.hashBytes (Evm.wordBytes w)))) leaving id
solcore_derive Sol.Prelude.invokable1.invoke.definition as InvokeKeccakLit in Sol.Std.program at [.string, .word]
  | (bs : Evm.Bytes) => [.global ⟨KeccakLit.instantiation, []⟩, .string bs]
    yields (.ok (.word (Evm.hashBytes bs))) leaving id
solcore_derive Sol.Std.std.«impl#Add<string>».add.definition as AddString
  | (a b : Evm.Bytes) => [.string a, .string b] yields (.ok (.string (a ++ b))) leaving id

solcore_prepare Sol.Std.std.revertLit.definition as RevertLit
solcore_prepare Sol.Std.std.«impl#Str<Error>».fromString.definition as ErrorFromString

def revertScratch (bs : Evm.Bytes) (s : Evm.State) : Evm.State :=
  Evm.StringMemory.revertState bs s

solcore_data errorMsg : Word → Value := fun ptr =>
  .constructed ⟨⟨Sol.Std.std.Error.id, 2⟩, [], [TypeSystem.Ty.nominal Sol.Std.std.memory.id [.string]],
    TypeSystem.Ty.nominal Sol.Std.std.Error.id []⟩ [storageRef Sol.Std.std.memory.id .string ptr]

variable {p : Program} (ext : Sol.Std.program.Extends p)
include ext

@[solcore_law] theorem revertLit_law (bs : Evm.Bytes) (fits : bs.length < Core.wordModulus) (h : Heap) :
    CallOutcome (applyFunction p RevertLit.instantiation [] [.string bs]) h
      (.error (.fault (.halted (.revert bs)))) (revertScratch bs h.evm) := by
  solcore_run RevertLit [fits, revertScratch]

theorem revertLit_reverts (bs : Evm.Bytes) (fits : bs.length < Core.wordModulus) (s : Evm.State) :
    Reverts p (RevertLit.body p) [] [.string bs] s bs := by solcore_project RevertLit

/-- Includes successful allocations even when the caller uses a nonstandard free pointer. -/
theorem errorFromString_of_alloc (bs : Evm.Bytes) (ptr : Word) (h : Heap) (t : Evm.State)
    (alloc : Evm.StringMemory.allocWord bs h.evm = .next (some ptr) t) :
    CallOutcome (invokeBody p (ErrorFromString.body p) [] [.string bs]) h (.ok (errorMsg ptr)) t := by
  solcore_run ErrorFromString

@[solcore_law] theorem errorFromString_law (bs : Evm.Bytes) (h : Heap)
    (above : 96 ≤ (Evm.readWord h.evm.memory 64).val)
    (fits : (Evm.readWord h.evm.memory 64).val + 32 * (1 + Evm.StringMemory.slots bs) < Core.wordModulus) :
    let ptr := Evm.readWord h.evm.memory 64
    CallOutcome (invokeBody p (ErrorFromString.body p) [] [.string bs]) h
      (.ok (errorMsg ptr)) (stringAllocation bs ptr h.evm) :=
  errorFromString_of_alloc ext bs _ h _ (allocWord_eq_stringAllocation bs h.evm _ rfl above fits)

theorem errorFromString_returns (bs : Evm.Bytes) (s : Evm.State) (ptr : Word)
    (found : Evm.readWord s.memory 64 = ptr) (above : 96 ≤ ptr.val)
    (fits : ptr.val + 32 * (1 + Evm.StringMemory.slots bs) < Core.wordModulus) :
    Returns p (ErrorFromString.body p) [] [.string bs] s (errorMsg ptr) (stringAllocation bs ptr s) := by
  subst ptr
  solcore_project ErrorFromString

end Solcore.Prove.StdLaws
