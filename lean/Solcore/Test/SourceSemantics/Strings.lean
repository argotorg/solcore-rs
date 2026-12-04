import Solcore.SourceSemantics.Dynamic.Fault
import Solcore.Frontend.SourceStageAnalysis
import Solcore.Frontend.SourceCore.CompatibleCatalog

/-! Byte strings, their memory layout, and the terminal state of a failed allocation. -/
set_option autoImplicit false
namespace Solcore.Test.SourceSemanticsStrings
open Solcore.SourceSemantics Solcore.SourceSemantics.Dynamic
open Solcore.Frontend.SourceInference (TypedSource ExpressionId StringPrim)
open Solcore.Core (Word wordModulus)
open Solcore.Evm (Bytes State)
open Solcore.Evm.StringMemory (allocWord slots)
private abbrev w := Core.Word.ofNatModulo
private def bytes (s : String) : Bytes := s.toUTF8.data.toList
private def initial : State :=
  {memory := Evm.writeWord (fun _ => 0) 64 (w 128), memorySize := 96}
private def heap : Heap := {evm := initial}
private def abcWord := 0x6162630000000000000000000000000000000000000000000000000000000000
private def longText := "0123456789abcdef0123456789abcdef!"
private def firstWord := 0x3031323334353637383961626364656630313233343536373839616263646566
private def lastWord := 0x2100000000000000000000000000000000000000000000000000000000000000

private def allocation (bs : Bytes) : Option (Nat × Nat × Nat × List Nat) :=
  match StringPrim.run? .allocWord [.string bs] heap with
  | some (.value (.word p) k) => some (p.val, (Evm.readWord k.evm.memory 64).val, k.evm.memorySize,
      (List.range (1 + slots bs)).map fun i => (Evm.readWord k.evm.memory (p.val + 32*i)).val)
  | _ => none

private def reverted (bs : Bytes) : Option (Bytes × Nat × Nat × Nat) :=
  match StringPrim.run? .revert [.string bs] heap with
  | some (.fault (.halted (.revert data)) k) => some (data,
      (Evm.readWord k.evm.memory 0).val, (Evm.readWord k.evm.memory 64).val, k.evm.memorySize)
  | _ => none

#guard (Evm.readWord initial.memory 64).val == 128
#guard allocation [] == some (128, 160, 160, [0])
#guard allocation (bytes "abc") == some (128, 192, 192, [3, abcWord])
#guard allocation (bytes longText) == some (128, 224, 224, [33, firstWord, lastWord])
#guard reverted [] == some ([], 0, 128, 96)
#guard reverted (bytes "abc") == some ([97, 98, 99], abcWord, 128, 96)
#guard (reverted (bytes "0123456789abcdef0123456789abcdef")).map (·.1) ==
  some (bytes "0123456789abcdef0123456789abcdef")
#guard (StringPrim.run? .revert [.string (bytes longText)] heap).isNone

private def wordResult (op : StringPrim) (args : List Value) : Option Nat :=
  match StringPrim.run? op args heap with
  | some (.value (.word v) _) => some v.val
  | _ => none

#guard wordResult .keccak [.string (bytes "abc")] ==
  some 0x4e03657aea45a94fc7d47ba826c8d667c0d1e6e33a64a036ec44f58fa12d6c45
#guard wordResult .keccakWord [.word (w 1)] ==
  some 0xb10e2d527612073b26eecdfd717e6a320cf44b4afac2b0732d9fcbe2b7fa0cf6

example (h : Heap) : StringPrim.Applies .concat [.string [0xff], .string [0, 0x80]]
    h (.string [0xff, 0, 0x80]) h := rfl
example (h : Heap) : StringPrim.Applies .length [.string (bytes "é")] h (.word (w 2)) h := rfl
example (source : TypedSource) (context : Context) (bs : Bytes) :
    ExpressionFormHasRawType source context (.stringPrim (.literal bs) []) .string (.ordinary []) :=
  .stringPrim (.nil _)
example (p : Program) (c : Context) (d : EvidenceEnvironment) (source : TypedSource)
    (env : Environment) (h : Heap) (bs : Bytes) :
    ExpressionFormEvaluates p c d source env h (.stringPrim (.literal bs) []) [] [] (.string bs) h :=
  .stringPrim rfl .nil (StringPrim.literal_applies bs h)

example {p : Program} {c : Context} {d : EvidenceEnvironment} {source : TypedSource} {env : Environment}
    {id : ExpressionId} {h mid : Heap} {bs : Bytes}
    (child : ExpressionEvaluates p c d source env h id (.string bs) mid)
    (fits : bs.length < wordModulus) (short : bs.length ≤ 32) :
    ∃ k, ExpressionFormFaults p c d source env h (.stringPrim .revert [id]) [] [] (.halted (.revert bs)) k ∧
      k.cells = mid.cells := by
  obtain ⟨k, halt, frame⟩ := StringPrim.revertFault bs mid fits short
  exact ⟨k, .stringPrimHalts rfl (.cons child .nil) halt, frame⟩

example (c : Context) (h : Heap) (bs : Bytes) : ValueHasType c h (.string bs) .string := .string bs
example (a b : Bytes) : ValueEquivalent (.string a) (.string b) ↔ a = b := by
  constructor
  · intro eqv
    exact Value.string.inj eqv.1
  · rintro rfl
    exact ⟨rfl, .string a⟩

example (cell : Cell) (p : Word) (holds : cell.value = some (.word p)) :
    AssemblyCellWord cell (some p) := .word holds
example {cell : Cell} {bs : Bytes} (holds : cell.value = some (.string bs)) (v : Option Word) :
    ¬ AssemblyCellWord cell v := by
  intro reads
  cases reads <;> simp_all
example : Frontend.SourceStageAnalysis.typeIsComptimeOnly .string = true := rfl

example (bs : Bytes) (short : bs.length ≤ 32) : 32 * max 1 (slots bs) = 32 := by
  unfold slots
  omega

example (catalog : Frontend.SourceCoreDataCatalog.Catalog) :
    catalog.project .string = .error (.missingRepresentation .string) := rfl
example (catalog : Frontend.SourceCoreCompatibleCatalog.Catalog) :
    catalog.project .string = .error (.catalog (.missingRepresentation .string)) := rfl

/-- An assembly block receives the pointer as its only initialized source word. -/
private def readAllocation : Evm.Yul.Block :=
  let ptr := Evm.Yul.Expr.var (.source 0)
  let payload := Evm.Yul.Expr.call (.opcode .add) (.cons ptr (.cons (.lit (.word (w 32))) .nil))
  .cons (.assign [.source 1] (.call (.opcode .mload) (.cons ptr .nil)))
    (.cons (.assign [.source 2] (.call (.opcode .mload) (.cons payload .nil))) .nil)

#guard match StringPrim.run? .allocWord [.string (bytes "abc")] heap with
  | some (.value (.word p) k) =>
    match readAllocation.run 0 (assemblySource [some p, none, none]) k.evm with
    | .done locals _ => locals 1 == some (w 3) && locals 2 == some (w abcWord)
    | _ => false
  | _ => false

#guard match allocWord [] {memory := Evm.writeWord (fun _ => 0) 64 (w 64)} with
  | .next (some p) s => p.val == 64 && (Evm.readWord s.memory 64).val == 96
  | _ => false

/-- The header fits. The next 32-byte store crosses the word address space. -/
private def lastHeader : Word := w (wordModulus - 33)
private def highHeap : Heap := {evm := {memory := Evm.writeWord (fun _ => 0) 64 lastHeader}}
#guard match StringPrim.run? .allocWord [.string (bytes "abc")] highHeap with
  | some (.fault (.halted .invalid) k) =>
    (Evm.readWord k.evm.memory lastHeader.val).val == 3 &&
    Evm.readWord k.evm.memory 64 == lastHeader && k.evm.memorySize == wordModulus
  | _ => false

end Solcore.Test.SourceSemanticsStrings
