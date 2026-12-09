import StdProofs.ABI.Decode

namespace Solcore.Prove.StdLaws
open Lean Elab Command
open Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word wordModulus)
open Tactic (discharge evidenceDictionary)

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

private def part (x : Ident) (field : Name) := mkIdentFrom x (x.getId ++ field)

/-- Prepare the loaded pair decoder and compose both child laws, including early failure. -/
elab "solcore_abi_decode_pair " a:ident b:ident " using " head:ident " as " label:ident : command => do
  let tyA := part a `type
  let tyB := part b `type
  let sa := part a `shape
  let sb := part b `shape
  let shape := part label `shape
  let ty := part label `type
  let width := part head `width
  let children ← `([readerMember, $(part b `member), $(part a `member), $(part head `member)])
  let types ← `([$tyA, $tyB, $tyA, $tyB, calldataReaderTy])
  elabCommand (← `(solcore_data $ty : TypeSystem.Ty := .product $tyA $tyB))
  elabCommand (← `(abbrev $shape := FlatArgs.pair $sa $sb))
  elabCommand (← `(solcore_data $(part label `member) : TraitEvidence :=
    discharge Sol.Std.std.«impl#ABIDecode<ABIDecoder(($0,$1),$4),($2,$3)>».signature $types $children))
  elabCommand (← `(solcore_prepare Sol.Std.std.«impl#ABIDecode<ABIDecoder(($0,$1),$4),($2,$3)>».decode.definition
    as $label at $types with evidenceDictionary $children))
  elabCommand (← `(@[solcore_law] theorem $(part label `model) {p : Program} (ext : Sol.Std.program.Extends p)
      (ptr off : Word) (h : Heap) (bound : ptr.val + off.val + ($shape).width ≤ (Evm.calldatasize h.evm).val) :
      let val := ($shape).read h.evm (ptr.val + off.val)
      CallOutcome (invokeBody p ($(part label `body) p) $(part label `evidence) [decoderValue $ty ptr, .word off]) h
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
    have left (cells : List Cell) := $(part a `model) ext ptr off ⟨cells,h.evm⟩ leftBound
    have right (cells : List Cell) := $(part b `model) ext ptr (off.add $width) ⟨cells,h.evm⟩ rightBound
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

solcore_abi_decode_pair AddressDecode UintDecode using AddressHead as AddressUintDecode
solcore_abi_decode_pair AddressDecode AddressUintDecode using AddressHead as AddressAddressUintDecode

end Solcore.Prove.StdLaws

