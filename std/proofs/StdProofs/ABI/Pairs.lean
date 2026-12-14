import StdProofs.ABI.Decode
import Solcore.Prove.Project.Entry.Prepare

/-! Pairs of decode nodes. Each node `D` states `D.read` and `D.reads` (`ABI/Decode`); a static node
also has `D.shape` (`FlatArgs`) and the law `D.model`, its read in `decodedResult` form, so a dirty
address anywhere reverts. `solcore_abi_decode_static D` gives a static node's `read`, `fits` and
`reads` from its `model`.

`solcore_abi_decode_pair A B using H as L` prepares the pair decoder at `A`'s and `B`'s types, where
`H` is `A`'s `ABIAttribs` node (its head width places `B`), and proves `L.halves`: the pair decodes
`A` at the head offset, then `B` past `A`'s head, from the state `A` leaves (`pairRead`). With two
static halves `L` is static (`L.shape`, `L.model`); else `L.read` is `pairRead` of the halves'. -/

namespace Solcore.Prove.StdLaws
open Lean Elab Command
open Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word wordModulus)
open Tactic (implEvidence evidenceDictionary)

solcore_data UintDecode.type : TypeSystem.Ty := uintTy
solcore_data AddressDecode.type : TypeSystem.Ty := addressTy
-- `()` as a body spells it, `Ty.constructor (.builtin .unit)` rather than `Ty.unit`, so that a law
-- stated at a node's type matches the body's call.
solcore_data UnitDecode.type : TypeSystem.Ty := .constructor (.builtin .unit)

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

/-- A pair's outcome: its left half at `off`, then its right half at `off + width` from the state
the left one leaves. -/
def pairRead (ra rb : DecodeRead) (width : Word) : DecodeRead := fun s ptr off =>
  match ra s ptr off with
  | (.ok x, t) =>
    match rb t ptr (off.add width) with
    | (.ok y, u) => (.ok (.product x y), u)
    | (.error e, u) => (.error e, u)
  | (.error e, t) => (.error e, t)

/-- A pair fits when its left half fits, and its right half fits at the state the left one leaves. -/
def pairFits (fa : Evm.State → Word → Word → Prop) (ra : DecodeRead) (fb : Evm.State → Word → Word → Prop)
    (width : Word) (s : Evm.State) (ptr off : Word) : Prop :=
  fa s ptr off ∧ ∀ x t, ra s ptr off = (.ok x, t) → fb t ptr (off.add width)

section
variable {ra rb : DecodeRead} {width : Word} {s t u : Evm.State} {ptr off : Word} {x y : Value} {e : Stop}

theorem pairRead_ok_ok (ea : ra s ptr off = (.ok x, t)) (eb : rb t ptr (off.add width) = (.ok y, u)) :
    pairRead ra rb width s ptr off = (.ok (.product x y), u) := by
  simp only [pairRead, ea, eb]

theorem pairRead_ok_error (ea : ra s ptr off = (.ok x, t)) (eb : rb t ptr (off.add width) = (.error e, u)) :
    pairRead ra rb width s ptr off = (.error e, u) := by
  simp only [pairRead, ea, eb]

theorem pairRead_error (ea : ra s ptr off = (.error e, t)) :
    pairRead ra rb width s ptr off = (.error e, t) := by
  simp only [pairRead, ea]
end

/-- A pair of static nodes reads as the static pair. -/
theorem pairRead_static (a b : FlatArgs) (width : Word) (s : Evm.State) (ptr off : Word)
    (size : width.val = a.width) (bound : ptr.val + off.val + (a.width + b.width) ≤ (Evm.calldatasize s).val) :
    pairRead (staticRead a) (staticRead b) width s ptr off = staticRead (a.pair b) s ptr off := by
  have limit := (Evm.calldatasize s).isLt
  have pos : ptr.val + (off.add width).val = ptr.val + off.val + a.width := by
    rw [cursor_add_val _ _ (by omega), size, Nat.add_assoc]
  rcases left : staticRead a s ptr off with ⟨_ | x, t⟩
  · rw [pairRead_error left]
    unfold staticRead at left ⊢
    rw [FlatArgs.read_pair]
    cases r : a.read s (ptr.val + off.val) <;>
      simp only [r, decodedResult, decodedState, Option.isSome, Prod.mk.injEq, reduceCtorEq, false_and,
        Option.bind, Bool.false_eq_true, if_false] at left ⊢
    exact ⟨left.1.symm, left.2.symm⟩
  · have st := staticRead_ok left
    subst st
    have ra : a.read t (ptr.val + off.val) = some x := by
      unfold staticRead at left
      cases r : a.read t (ptr.val + off.val) <;>
        simp only [r, decodedResult, decodedState, Option.isSome, Prod.mk.injEq, reduceCtorEq, false_and,
          Except.ok.injEq] at left
      rw [left.1]
    rcases right : staticRead b t ptr (off.add width) with ⟨_ | y, u⟩
    · rw [pairRead_ok_error left right]
      unfold staticRead at right ⊢
      rw [pos] at right
      rw [FlatArgs.read_pair, ra]
      cases r : b.read t (ptr.val + off.val + a.width) <;>
        simp only [r, decodedResult, decodedState, Option.isSome, Prod.mk.injEq, reduceCtorEq, false_and,
          Option.bind, Option.map, Bool.false_eq_true, if_false] at right ⊢
      exact ⟨right.1.symm, right.2.symm⟩
    · rw [pairRead_ok_ok left right]
      have st := staticRead_ok right
      subst st
      unfold staticRead at right ⊢
      rw [pos] at right
      rw [FlatArgs.read_pair, ra]
      cases r : b.read u (ptr.val + off.val + a.width) <;>
        simp only [r, decodedResult, decodedState, Option.isSome, Prod.mk.injEq, reduceCtorEq, false_and,
          Option.bind, Option.map, Except.ok.injEq, if_true] at right ⊢
      simp only [right.1, and_true]

/-- A pair of static nodes fits where the static pair does. -/
theorem pairFits_static (a b : FlatArgs) (width : Word) (s : Evm.State) (ptr off : Word)
    (size : width.val = a.width) (bound : ptr.val + off.val + (a.width + b.width) ≤ (Evm.calldatasize s).val) :
    pairFits (staticFits a) (staticRead a) (staticFits b) width s ptr off := by
  have limit := (Evm.calldatasize s).isLt
  have pos : ptr.val + (off.add width).val = ptr.val + off.val + a.width := by
    rw [cursor_add_val _ _ (by omega), size, Nat.add_assoc]
  refine ⟨by unfold staticFits; omega, fun x t ok => ?_⟩
  have st := staticRead_ok ok
  subst st
  unfold staticFits
  rw [pos]; omega

open Solcore.Prove.Project.Entry (field)

/-- Whether the node `n` has the part `part`: a static node has a `shape`. -/
def hasPart (n : Ident) (part : Name) : CommandElabM Bool := do
  try
    let _ ← liftCoreM <| realizeGlobalConstNoOverload (field n part)
    return true
  catch _ => return false

/-- Whether the `ABIAttribs` node `n` is static: its `static`, reduced. -/
def staticNode (n : Ident) : CommandElabM Bool := liftTermElabM do
  let e ← Term.elabTerm (← `($(field n `static))) (some (mkConst ``Bool))
  let e ← Meta.whnfD (← instantiateMVars e)
  return e.isConstOf ``Bool.true

/-- A static node's `read`, `fits` and `reads`, from its shape and its `model`. -/
elab "solcore_abi_decode_static " label:ident : command => do
  let shape := field label `shape
  elabCommand (← `(noncomputable def $(field label `read) : DecodeRead := staticRead $shape))
  elabCommand (← `(def $(field label `fits) : Evm.State → Word → Word → Prop := staticFits $shape))
  elabCommand (← `(@[solcore_law] theorem $(field label `reads) {p : Program} (ext : Sol.Std.program.Extends p)
      (ptr off : Word) (h : Heap) (fits : $(field label `fits) h.evm ptr off) :
      CallOutcome (invokeBody p ($(field label `body) p) $(field label `evidence) [decoderValue $(field label `type) ptr, .word off]) h
        ($(field label `read) h.evm ptr off).1 ($(field label `read) h.evm ptr off).2 :=
    $(field label `model) ext ptr off h fits))


solcore_abi_decode_static UintDecode
solcore_abi_decode_static AddressDecode

/-- `()` reads nothing. -/
def UnitDecode.read : DecodeRead := fun s _ _ => (.ok .unit, s)
def UnitDecode.fits : Evm.State → Word → Word → Prop := staticFits UnitDecode.shape
@[solcore_law] theorem UnitDecode.reads {p : Program} (ext : Sol.Std.program.Extends p) (ptr off : Word) (h : Heap)
    (_ : UnitDecode.fits h.evm ptr off) :
    CallOutcome (invokeBody p (UnitDecode.body p) UnitDecode.evidence [decoderValue UnitDecode.type ptr, .word off]) h
      (UnitDecode.read h.evm ptr off).1 (UnitDecode.read h.evm ptr off).2 := unitDecode_law ext _ _ h

/-- The decoder's type at a node, unfolded as the bodies take it. -/
macro "decoder_types" : tactic => `(tactic|
  (try simp only [decoderValue, TypeSystem.Ty.nominal, TypeSystem.Ty.applyMany, List.foldl_cons, List.foldl_nil] at *))

/-- Close a case where the node read `e` reverts, when that node never reverts (`()`, a bytes-like
value under its premise). -/
macro "decode_never_fails " e:ident : tactic => `(tactic|
  exact absurd (congrArg (fun r : Decoded => r.1.toBool) $e) (fun k => Bool.noConfusion (k : true = false)))

/-- Prepare the pair decoder at `A`'s and `B`'s types, where `H` is `A`'s `ABIAttribs` node (its head
width places `B`): `L.halves`, its outcome from the halves' (`pairRead`); with two static halves,
`L.shape` and `L.model`, else `L.read` and `L.fits` are the halves'. -/
elab "solcore_abi_decode_pair " a:ident b:ident " using " head:ident " as " label:ident : command => do
  let tyA := field a `type
  let tyB := field b `type
  let ty := field label `type
  let width := field head `width
  let children ← `([readerMember, $(field b `member), $(field a `member), $(field head `member)])
  let types ← `([$tyA, $tyB, $tyA, $tyB, calldataReaderTy])
  elabCommand (← `(solcore_data $ty : TypeSystem.Ty := .product $tyA $tyB))
  elabCommand (← `(solcore_data $(field label `member) : TraitEvidence :=
    implEvidence Sol.Std.std.«impl#ABIDecode<ABIDecoder(($0,$1),$4),($2,$3)>».signature $types $children))
  elabCommand (← `(solcore_prepare Sol.Std.std.«impl#ABIDecode<ABIDecoder(($0,$1),$4),($2,$3)>».decode.definition
    as $label at $types with evidenceDictionary $children))
  let ra := field a `read
  let rb := field b `read
  let outcome ← `(pairRead $ra $rb $width h.evm ptr off)
  elabCommand (← `(@[solcore_law] theorem $(field label `halves) {p : Program} (ext : Sol.Std.program.Extends p)
      (ptr off : Word) (h : Heap) (fits : pairFits $(field a `fits) $ra $(field b `fits) $width h.evm ptr off) :
      CallOutcome (invokeBody p ($(field label `body) p) $(field label `evidence) [decoderValue $ty ptr, .word off]) h
        ($outcome).1 ($outcome).2 := by
    obtain ⟨fa, fb⟩ := fits
    have left (cells : List Cell) := $(field a `reads) ext ptr off ⟨cells, h.evm⟩ fa
    rcases ea : $ra h.evm ptr off with ⟨_ | x, t⟩
    · first
      | decode_never_fails ea
      | simp only [ea] at left
        rw [pairRead_error ea]
        decoder_types
        solcore_run $label:ident [decoderValue]
    · simp only [ea] at left
      have right (cells : List Cell) := $(field b `reads) ext ptr (off.add $width) ⟨cells, t⟩ (fb _ _ ea)
      rcases eb : $rb t ptr (off.add $width) with ⟨_ | y, u⟩
      · first
        | decode_never_fails eb
        | simp only [eb] at right
          rw [pairRead_ok_error ea eb]
          decoder_types
          solcore_run $label:ident [decoderValue]
      · simp only [eb] at right
        rw [pairRead_ok_ok ea eb]
        try (simp only [$rb:ident, Prod.mk.injEq, Except.ok.injEq] at eb; obtain ⟨e1, e2⟩ := eb; subst e1; subst e2)
        try (simp only [$ra:ident, Prod.mk.injEq, Except.ok.injEq] at ea; obtain ⟨e1, e2⟩ := ea; subst e1; subst e2)
        decoder_types
        solcore_run $label:ident [decoderValue]))
  if (← hasPart a `shape) && (← hasPart b `shape) then
    let sa := field a `shape
    let sb := field b `shape
    let shape := field label `shape
    elabCommand (← `(abbrev $shape := FlatArgs.pair $sa $sb))
    elabCommand (← `(@[solcore_law] theorem $(field label `model) {p : Program} (ext : Sol.Std.program.Extends p)
        (ptr off : Word) (h : Heap) (bound : ptr.val + off.val + ($shape).width ≤ (Evm.calldatasize h.evm).val) :
        let val := ($shape).read h.evm (ptr.val + off.val)
        CallOutcome (invokeBody p ($(field label `body) p) $(field label `evidence) [decoderValue $ty ptr, .word off]) h
          (decodedResult val) (decodedState val h.evm) := by
      have size : ($width).val = ($sa).width := by decide
      have halves : CallOutcome (invokeBody p ($(field label `body) p) $(field label `evidence) [decoderValue $ty ptr, .word off]) h
          (pairRead (staticRead $sa) (staticRead $sb) $width h.evm ptr off).1
          (pairRead (staticRead $sa) (staticRead $sb) $width h.evm ptr off).2 :=
        $(field label `halves) ext ptr off h (pairFits_static $sa $sb $width h.evm ptr off size bound)
      rw [pairRead_static $sa $sb $width h.evm ptr off size bound] at halves
      exact halves))
    elabCommand (← `(solcore_abi_decode_static $label))
  else
    elabCommand (← `(noncomputable def $(field label `read) : DecodeRead := pairRead $ra $rb $width))
    elabCommand (← `(def $(field label `fits) : Evm.State → Word → Word → Prop :=
      pairFits $(field a `fits) $ra $(field b `fits) $width))
    elabCommand (← `(@[solcore_law] theorem $(field label `reads) {p : Program} (ext : Sol.Std.program.Extends p)
        (ptr off : Word) (h : Heap) (fits : $(field label `fits) h.evm ptr off) :
        CallOutcome (invokeBody p ($(field label `body) p) $(field label `evidence) [decoderValue $ty ptr, .word off]) h
          ($(field label `read) h.evm ptr off).1 ($(field label `read) h.evm ptr off).2 :=
      $(field label `halves) ext ptr off h fits))

solcore_abi_decode_pair AddressDecode UintDecode using AddressAttribs as AddressUintDecode
solcore_abi_decode_pair AddressDecode AddressUintDecode using AddressAttribs as AddressAddressUintDecode

end Solcore.Prove.StdLaws

