import StdProofs.ABI.Decode
import Solcore.Prove.Project.Entry.Prepare

/-! Static pairs of flat arguments decoded from calldata. Each decoder `D` has a uniform law
`D.model`: it returns `decodedResult` of `D.shape.read` (`FlatArgs`), so a dirty address anywhere
reverts. `solcore_abi_decode_pair A B using H as L` prepares the pair decoder at `A`'s and `B`'s
types, where `H` is `A`'s `ABIAttribs` node (its head width places `B`), and proves `L.model`
from `A.model` and `B.model`. -/

namespace Solcore.Prove.StdLaws
open Lean Elab Command
open Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word wordModulus)
open Tactic (implEvidence evidenceDictionary)

solcore_data UintDecode.type : TypeSystem.Ty := uintTy
solcore_data AddressDecode.type : TypeSystem.Ty := addressTy
solcore_data UnitDecode.type : TypeSystem.Ty := .unit

/-- Uniform leaf laws for recursive composition. The uint and unit successes reduce definitionally. -/
theorem UintDecode.model {p} (ext : Sol.Std.program.Extends p) (ptr off : Word) (h : Heap)
    (bound : ptr.val + off.val + UintDecode.shape.width ≤ (Evm.calldatasize h.evm).val) :
    let val := UintDecode.shape.read h.evm (ptr.val + off.val)
    CallOutcome (invokeBody p (UintDecode.body p) UintDecode.evidence [decoderValue UintDecode.type ptr, .word off]) h
      (decodedResult val) (decodedState val h.evm) := UintDecode.law ext ptr off h bound

theorem UnitDecode.model {p} (ext : Sol.Std.program.Extends p) (ptr off : Word) (h : Heap)
    (_ : ptr.val + off.val + UnitDecode.shape.width ≤ (Evm.calldatasize h.evm).val) :
    let val := UnitDecode.shape.read h.evm (ptr.val + off.val)
    CallOutcome (invokeBody p (UnitDecode.body p) UnitDecode.evidence [decoderValue UnitDecode.type ptr, .word off]) h
      (decodedResult val) (decodedState val h.evm) := unitDecode_law ext _ _ h

theorem AddressDecode.model {p} (ext : Sol.Std.program.Extends p) (ptr off : Word) (h : Heap)
    (bound : ptr.val + off.val + AddressDecode.shape.width ≤ (Evm.calldatasize h.evm).val) :
    let val := AddressDecode.shape.read h.evm (ptr.val + off.val)
    CallOutcome (invokeBody p (AddressDecode.body p) AddressDecode.evidence [decoderValue AddressDecode.type ptr, .word off]) h
      (decodedResult val) (decodedState val h.evm) := AddressDecode.law ext ptr off h bound

theorem FlatArgs.read_pair (a b : FlatArgs) (s : Evm.State) (i : Nat) :
    (a.pair b).read s i = (a.read s i).bind fun x => (b.read s (i + a.width)).map (Value.product x) := by
  change (a.read s i >>= fun x => b.read s (i + a.width) >>= fun y => some (Value.product x y)) = _
  cases a.read s i <;> cases b.read s (i + a.width) <;> rfl

/-- A pair reads both halves, the right one where the left one's head ends. -/
theorem FlatArgs.read_pair_some {a b : FlatArgs} {s : Evm.State} {i j : Nat} {x y : Value}
    (left : a.read s i = some x) (next : i + a.width = j) (right : b.read s j = some y) :
    (a.pair b).read s i = some (.product x y) := by
  rw [FlatArgs.read_pair, left, next, right]
  rfl

open Solcore.Prove.Project.Entry (field)

/-- Prepare the loaded pair decoder and compose both child laws, including early failure. -/
elab "solcore_abi_decode_pair " a:ident b:ident " using " head:ident " as " label:ident : command => do
  let tyA := field a `type
  let tyB := field b `type
  let sa := field a `shape
  let sb := field b `shape
  let shape := field label `shape
  let ty := field label `type
  let width := field head `width
  let children ← `([readerMember, $(field b `member), $(field a `member), $(field head `member)])
  let types ← `([$tyA, $tyB, $tyA, $tyB, calldataReaderTy])
  elabCommand (← `(solcore_data $ty : TypeSystem.Ty := .product $tyA $tyB))
  elabCommand (← `(abbrev $shape := FlatArgs.pair $sa $sb))
  elabCommand (← `(solcore_data $(field label `member) : TraitEvidence :=
    implEvidence Sol.Std.std.«impl#ABIDecode<ABIDecoder(($0,$1),$4),($2,$3)>».signature $types $children))
  elabCommand (← `(solcore_prepare Sol.Std.std.«impl#ABIDecode<ABIDecoder(($0,$1),$4),($2,$3)>».decode.definition
    as $label at $types with evidenceDictionary $children))
  elabCommand (← `(@[solcore_law] theorem $(field label `model) {p : Program} (ext : Sol.Std.program.Extends p)
      (ptr off : Word) (h : Heap) (bound : ptr.val + off.val + ($shape).width ≤ (Evm.calldatasize h.evm).val) :
      let val := ($shape).read h.evm (ptr.val + off.val)
      CallOutcome (invokeBody p ($(field label `body) p) $(field label `evidence) [decoderValue $ty ptr, .word off]) h
        (decodedResult val) (decodedState val h.evm) := by
    dsimp only
    change ptr.val + off.val + (($sa).width + ($sb).width) ≤ _ at bound
    have leftBound : ptr.val + off.val + ($sa).width ≤ (Evm.calldatasize h.evm).val := by omega
    have limit := (Evm.calldatasize h.evm).isLt
    have size : ($width).val = ($sa).width := by decide
    have rightOff : (off.add $width).val = off.val + ($sa).width := by
      rw [cursor_add_val _ _ (by rw [size]; omega), size]
    have rightPos : ptr.val + (off.add $width).val = ptr.val + off.val + ($sa).width := by rw [rightOff, Nat.add_assoc]
    have rightBound : ptr.val + (off.add $width).val + ($sb).width ≤ (Evm.calldatasize h.evm).val := by rw [rightPos]; omega
    have left (cells : List Cell) := $(field a `model) ext ptr off ⟨cells,h.evm⟩ leftBound
    have right (cells : List Cell) := $(field b `model) ext ptr (off.add $width) ⟨cells,h.evm⟩ rightBound
    dsimp only at left right
    rw [rightPos] at right
    simp only [decoderValue, TypeSystem.Ty.nominal, TypeSystem.Ty.applyMany, List.foldl_cons, List.foldl_nil] at left right
    rw [FlatArgs.read_pair]
    cases first : ($sa).read h.evm (ptr.val + off.val) with
    | none =>
      simp only [first, decodedResult, decodedState, Option.isSome, Bool.false_eq_true, if_false] at left
      solcore_run $label:ident [decoderValue, decodedResult, decodedState]
    | some x =>
      simp only [first, decodedResult, decodedState, Option.isSome, if_true] at left
      cases second : ($sb).read h.evm (ptr.val + off.val + ($sa).width) <;>
        simp only [second, decodedResult, decodedState, Option.isSome, Bool.false_eq_true, if_false, if_true] at right <;>
        solcore_run $label:ident [decoderValue, decodedResult, decodedState]))

solcore_abi_decode_pair AddressDecode UintDecode using AddressAttribs as AddressUintDecode
solcore_abi_decode_pair AddressDecode AddressUintDecode using AddressAttribs as AddressAddressUintDecode

end Solcore.Prove.StdLaws

