import StdProofs.Keccak
import StdProofs.Unchecked
import StdProofs.Unsigned

/-! `std.signed`: the widths `int8` to `int256`, each a struct over a word in two's complement,
with the same impls at each width. `solcore_signed_base N` names a width's value and clean-word
premise and proves its checking constructor `intN(w)`, `Typedef.rep` and `Typedef.abs` (at `int8`
these are `Conversion`'s, at `int256` `SignedBasics`'). `solcore_signed N` proves the width's
other impls, with `<<` and `>>` at the shift amounts `word` and `uint256`; `solcore_signed_shifts
N` proves `<<` and `>>` at the amounts `uint8` to `uint128`, through `Unsigned`'s laws.

The laws are over words: a value holds its two's-complement word, and a result below 256 bits is
written `k.signExtend w`, the sign extension of the low `k + 1` bytes (`signextend(k, w)`), as std
computes it. The checked operations' bounds are over `signedInt`, the word's integer: `+ - *` give
`checkedResult` (`Panic(0x11)` out of `signedMin N ..= signedMax N`), `/` gives `sdivResult`
(`Panic(0x12)` at zero, `Panic(0x11)` at `signedMin N / -1`), `%` gives `divCheckedResult`. A value
holding a word that is not its own sign extension still runs, and each law says what it gives.
A load from storage, a decode and `Typedef.abs` check the word with `intN(w)` and revert with
`DirtyHigherBitsForInteger()` when it is dirty; at `int256` every word is clean and nothing is
checked. -/

namespace Solcore.Prove.StdLaws
open Lean Elab Command Widths
open Tactic Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word wordModulus)
open UnitABI (storeAt)

set_option quotPrecheck false
local notation "amountWord" => discharge Sol.Std.std.«impl#ShiftAmount<word>».signature [] []
local notation "amountUint" => discharge Sol.Std.std.«impl#ShiftAmount<uint256>».signature [] []

/-- The least `intN`, `-2^(N-1)`, as its two's-complement word. -/
def signedMin (bits : Nat) : Word := Word.ofNatModulo (2 ^ 256 - 2 ^ (bits - 1))
/-- The greatest `intN`, `2^(N-1) - 1`, as a word. -/
def signedMax (bits : Nat) : Word := Word.ofNatModulo (2 ^ (bits - 1) - 1)

/-- `Typedef.rep` of `int8` at `i8Value`, the value form of the laws below; `RepInt8.law` is
stated at `wrapped`. -/
@[solcore_law] theorem i8Rep_law {p : Program} (ext : Sol.Std.program.Extends p) (x : Word) (h : Heap) :
    CallOutcome (invokeBody p (RepInt8.body p) [] [i8Value x]) h (.ok (.word x)) h.evm :=
  RepInt8.law ext x h

/-! The commands. A width `N` names its type `intN`, its value `iNValue` (`int256Value` at 256),
its clean-word premise `INClean`, and its preparations `IN…` with laws `iN…_law`
(`Widths.Width`). -/

/-- A width's value and clean-word premise; its checking constructor, `rep` and `abs`. For the
widths `int16` to `int128`. -/
syntax "solcore_signed_base " num : command

elab_rules : command
  | `(solcore_signed_base $n:num) => do
    let w : Width := { bits := n.getNat, signed := true }
    let (v, c, ty) := (w.value, w.clean, w.id)
    let k ← w.index
    let (ofP, repP, absP) := (w.label "Of", w.label "Rep", w.label "Abs")
    elabCommand (← `(/-- A signed value of this width holding the word `w`, as the private
      constructor builds it, which checks nothing. -/
      noncomputable abbrev $v (w : Word) : Value :=
        .constructed ⟨⟨$ty, 0⟩, [], [.word], TypeSystem.Ty.nominal $ty []⟩ [.word w]))
    elabCommand (← `(/-- The word is clean at this width: it is the sign extension of its low bytes. -/
      abbrev $c (w : Word) : Prop := ($k).signExtend w = w))
    elabCommand (← `(solcore_prepare $(w.constructor) as $ofP))
    elabCommand (← `(solcore_prepare $(w.method s!"Typedef<{w.ty},word>" "rep") as $repP))
    elabCommand (← `(solcore_prepare $(w.method s!"Typedef<{w.ty},word>" "abs") as $absP))
    elabCommand (← `(@[solcore_law] theorem $(w.law "Of") {p : Program} (ext : Sol.Std.program.Extends p)
        (w : Word) (h : Heap) :
        CallOutcome (applyFunction p $(suffixed ofP "instantiation") [] [.word w]) h
          (guardedResult (decide ($c w)) ($v w) dirtyInteger)
          (guardedState (decide ($c w)) dirtyInteger h.evm) := by
      by_cases clean : $c w
      · solcore_run $ofP:ident [guardedResult, guardedState, $c:ident, clean, dirtyInteger]
      · have fact : ¬ (w = ($k).signExtend w) := fun e => clean e.symm
        solcore_run $ofP:ident [guardedResult, guardedState, $c:ident, clean, fact, dirtyInteger]))
    elabCommand (← `(@[solcore_law] theorem $(w.law "Rep") {p : Program} (ext : Sol.Std.program.Extends p)
        (x : Word) (h : Heap) :
        CallOutcome (invokeBody p ($(suffixed repP "body") p) [] [$v x]) h (.ok (.word x)) h.evm := by
      solcore_run $repP:ident))
    elabCommand (← `(@[solcore_law] theorem $(w.law "Abs") {p : Program} (ext : Sol.Std.program.Extends p)
        (w : Word) (h : Heap) :
        CallOutcome (invokeBody p ($(suffixed absP "body") p) [] [.word w]) h
          (guardedResult (decide ($c w)) ($v w) dirtyInteger)
          (guardedState (decide ($c w)) dirtyInteger h.evm) := by
      by_cases clean : $c w <;> solcore_run $absP:ident [guardedResult, guardedState, $c:ident, clean]))

/-- A width's other impls: checked `+ - * / %`, the bit operations, `<<` and `>>` at `word` and
`uint256`, `Eq`, `Ord`, `Bounded`, the wrapping operations (below `int256`; `int256`'s are
`Unchecked`'s), and `solcore_word_struct_laws`' (`SigString`, the ABI attributes, encoding and
decoding from calldata, storage). Run
after `solcore_signed_base N` (at `int8`, after `Conversion`; at `int256`, after `SignedBasics`). -/
syntax "solcore_signed " num : command

elab_rules : command
  | `(solcore_signed $n:num) => do
    let w : Width := { bits := n.getNat, signed := true }
    let (v, c, t, wide) := (w.value, w.clean, w.ty, w.bits == 256)
    let bits := numeral w.bits
    let k ← w.index
    let L := w.label
    let body (x : Ident) := suffixed x "body"
    let evidence (x : Ident) := suffixed x "evidence"
    let prep (x : Ident) (trait method : String) : CommandElabM Unit := do
      elabCommand (← `(solcore_prepare $(w.method trait method) as $x))
    let law (name : String) (stmt : Term) (proof : TSyntax `Lean.Parser.Tactic.tacticSeq) : CommandElabM Unit := do
      elabCommand (← `(@[solcore_law] theorem $(w.law name) {p : Program} (ext : Sol.Std.program.Extends p) :
        $stmt := by $proof))
    -- The result of an operation that std sign-extends below 256 bits.
    let ext (x : Term) : CommandElabM Term := if wide then pure x else `(($k).signExtend $x)
    -- Checked arithmetic.
    for (x, trait, method, fits, op) in [("Add", s!"Add<{t}>", "add", nameOf "SAddFits", mkIdent ``Word.add),
        ("Sub", s!"Sub<{t}>", "sub", nameOf "SSubFits", mkIdent ``Word.sub),
        ("Mul", s!"Mul<{t}>", "mul", nameOf "SMulFits", mkIdent ``Word.mul)] do
      prep (L x) trait method
      law x (← `(∀ (a b : Word) (h : Heap), CallOutcome (invokeBody p ($(body (L x)) p) [] [$v a, $v b]) h
          (checkedResult (decide ($fits a b (signedMin $bits) (signedMax $bits))) ($v ($op a b)))
          (checkedState (decide ($fits a b (signedMin $bits) (signedMax $bits))) h.evm)))
        (← `(tacticSeq| intro a b h; by_cases ok : $fits a b (signedMin $bits) (signedMax $bits) <;>
          simp only [signedMin, signedMax] at ok ⊢ <;>
          solcore_run $(L x):ident [checkedResult, checkedState, ok]))
    prep (L "Div") s!"Div<{t}>" "div"
    law "Div" (← `(∀ (a b : Word) (h : Heap), CallOutcome (invokeBody p ($(body (L "Div")) p) [] [$v a, $v b]) h
        (sdivResult (decide (b ≠ Word.zero)) (decide (SDivFits a b (signedMin $bits))) ($v (a.sdiv b)))
        (sdivState (decide (b ≠ Word.zero)) (decide (SDivFits a b (signedMin $bits))) h.evm)))
      (← `(tacticSeq|
        intro a b h
        simp only [signedMin]
        by_cases zero : b = Word.zero
        · solcore_run $(L "Div"):ident [sdivResult, sdivState, zero]
        · cases d : decide (SDivFits a b (Word.ofNatModulo (2 ^ 256 - 2 ^ ($bits - 1)))) <;>
            solcore_run $(L "Div"):ident [sdivResult, sdivState, checkedResult, checkedState, zero, d]))
    prep (L "Mod") s!"Mod<{t}>" "mod"
    law "Mod" (← `(∀ (a b : Word) (h : Heap), CallOutcome (invokeBody p ($(body (L "Mod")) p) [] [$v a, $v b]) h
        (divCheckedResult (decide (b ≠ Word.zero)) ($v (a.smod b))) (divCheckedState (decide (b ≠ Word.zero)) h.evm)))
      (← `(tacticSeq| intro a b h; by_cases zero : b = Word.zero <;>
        solcore_run $(L "Mod"):ident [divCheckedResult, divCheckedState, zero]))
    -- The bit operations.
    for (x, trait, method, op) in [("And", s!"BitAnd<{t}>", "band", mkIdent ``Word.bitAnd),
        ("Or", s!"BitOr<{t}>", "bor", mkIdent ``Word.bitOr),
        ("Xor", s!"BitXor<{t}>", "bxor", mkIdent ``Word.bitXor)] do
      prep (L x) trait method
      law x (← `(∀ (a b : Word) (h : Heap), CallOutcome (invokeBody p ($(body (L x)) p) [] [$v a, $v b]) h
          (.ok ($v $(← ext (← `($op a b))))) h.evm))
        (← `(tacticSeq| intro a b h; solcore_run $(L x):ident))
    prep (L "Not") s!"BitNot<{t}>" "bnot"
    law "Not" (← `(∀ (a : Word) (h : Heap), CallOutcome (invokeBody p ($(body (L "Not")) p) [] [$v a]) h
        (.ok ($v $(← ext (← `(Word.bitNot a))))) h.evm))
      (← `(tacticSeq| intro a h; solcore_run $(L "Not"):ident))
    -- Shifts at the amounts `word` and `uint256`.
    for (a, aTy, member, aValue) in [("Word", ← `(.word), ← `(amountWord), ← `(Value.word)),
        ("Uint", ← `(uintTy), ← `(amountUint), ← `(uintValue))] do
      for (dir, method, result) in [("Shl", "bshl", ← ext (← `(Word.shiftLeft x n))),
          ("Shr", "bshr", ← `(Word.shiftArithmeticRight x n))] do
        let label := L s!"{dir}{a}"
        elabCommand (← `(solcore_prepare $(w.method s!"{dir}<{t},$0>" method) as $label
          at [$aTy] with evidenceDictionary [$member]))
        law s!"{dir}{a}" (← `(∀ (x n : Word) (h : Heap),
            CallOutcome (invokeBody p ($(body label) p) $(evidence label) [$v x, $aValue n]) h
              (.ok ($v $result)) h.evm))
          (← `(tacticSeq| intro x n h; solcore_run $label:ident))
    -- Comparisons and bounds.
    prep (L "Eq") s!"Eq<{t}>" "eq"
    law "Eq" (← `(∀ (a b : Word) (h : Heap), CallOutcome (invokeBody p ($(body (L "Eq")) p) [] [$v a, $v b]) h
        (.ok (.bool (decide (a = b)))) h.evm))
      (← `(tacticSeq| intro a b h; solcore_run $(L "Eq"):ident))
    let eqMember ← `(discharge $(suffixed (w.impl s!"Eq<{t}>") "signature") [] [])
    elabCommand (← `(solcore_prepare $(w.method s!"Ord<{t}>" "gt") as $(L "Gt")
      with evidenceDictionary [$eqMember, $eqMember]))
    law "Gt" (← `(∀ (a b : Word) (h : Heap),
        CallOutcome (invokeBody p ($(body (L "Gt")) p) $(evidence (L "Gt")) [$v a, $v b]) h
          (.ok (.bool (decide (signedInt b < signedInt a)))) h.evm))
      (← `(tacticSeq| intro a b h; solcore_run $(L "Gt"):ident))
    for (x, method, bound) in [("Min", "minVal", nameOf "signedMin"), ("Max", "maxVal", nameOf "signedMax")] do
      prep (L x) s!"Bounded<{t}>" method
      law x (← `(∀ (h : Heap), CallOutcome (invokeBody p ($(body (L x)) p) [] []) h
          (.ok ($v ($bound $bits))) h.evm))
        (← `(tacticSeq|
          intro h
          solcore_run $(L x):ident [$bound:ident]
          all_goals exact ⟨[], by cases h; simp⟩))
    -- The struct laws: the signature spelling, the ABI, storage. `encodeInto` stores the word as
    -- the body sign-extends it; at `int256` every word is clean and nothing is checked.
    let check : Option Ident := if wide then none else some c
    elabCommand (← `(solcore_word_struct_laws $(w.decl) as $(nameOf w.short) value $v $[checking $check]?
      storing x => $(← ext (← `(x)))))
    -- The wrapping operations, below `int256`.
    unless wide do
      for (x, trait, method, op) in [("UAdd", s!"UncheckedAdd<{t}>", "add", mkIdent ``Word.add),
          ("USub", s!"UncheckedSub<{t}>", "sub", mkIdent ``Word.sub),
          ("UMul", s!"UncheckedMul<{t}>", "mul", mkIdent ``Word.mul)] do
        prep (L x) trait method
        law x (← `(∀ (a b : Word) (h : Heap), CallOutcome (invokeBody p ($(body (L x)) p) [] [$v a, $v b]) h
            (.ok ($v (($k).signExtend ($op a b)))) h.evm))
          (← `(tacticSeq| intro a b h; solcore_run $(L x):ident))
      for (x, trait, method, result) in [("UDiv", s!"UncheckedDiv<{t}>", "div", ← `(($k).signExtend (a.sdiv b))),
          ("UMod", s!"UncheckedMod<{t}>", "mod", ← `(a.smod b))] do
        prep (L x) trait method
        law x (← `(∀ (a b : Word) (h : Heap), CallOutcome (invokeBody p ($(body (L x)) p) [] [$v a, $v b]) h
            (divCheckedResult (decide (b ≠ Word.zero)) ($v $result))
            (divCheckedState (decide (b ≠ Word.zero)) h.evm)))
          (← `(tacticSeq| intro a b h; by_cases zero : b = Word.zero <;>
            solcore_run $(L x):ident [divCheckedResult, divCheckedState, zero]))

/-- `<<` and `>>` of a width at the shift amounts `uint8` to `uint128`: a law per amount type, as
`solcore_unsigned_shifts` gives them. `<<` runs `Shl<word, uintM>` inline through `Unsigned`'s
preparations; `>>` uses the amount's `ShiftAmount` law. Run after `solcore_signed N` and
`Unsigned`. -/
syntax "solcore_signed_shifts " num : command

elab_rules : command
  | `(solcore_signed_shifts $n:num) => do
    let w : Width := { bits := n.getNat, signed := true }
    let (v, t) := (w.value, w.ty)
    let k ← w.index
    for bits in [8, 16, 32, 64, 128] do
      let amount := (`Sol.Std.unsigned).str s!"uint{bits}"
      let amountTy ← `(TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration $(mkIdent (amount.str "id"))))
      let member ← `(discharge $(mkIdent (((`Sol.Std.unsigned).str s!"impl#ShiftAmount<uint{bits}>").str "signature")) [] [])
      let amountValue := nameOf s!"u{bits}Value"
      for dir in ["Shl", "Shr"] do
        let label := w.label s!"{dir}U{bits}"
        let method := if dir == "Shl" then "bshl" else "bshr"
        elabCommand (← `(solcore_prepare $(w.method s!"{dir}<{t},$0>" method) as $label
          at [$amountTy] with evidenceDictionary [$member]))
        let result ← if dir == "Shr" then `(Word.shiftArithmeticRight x n)
          else if w.bits == 256 then `(Word.shiftLeft x n) else `(($k).signExtend (Word.shiftLeft x n))
        let run ← if dir == "Shl" then
            `(tactic| solcore_run $label:ident [$(nameOf s!"UnsignedWordShlByU{bits}"):ident, $(nameOf "UnsignedBshlWord"):ident])
          else `(tactic| solcore_run $label:ident)
        elabCommand (← `(@[solcore_law] theorem $(w.law s!"{dir}U{bits}") {p : Program}
            (ext : Sol.Std.program.Extends p) (x n : Word) (h : Heap) :
            CallOutcome (invokeBody p ($(suffixed label "body") p) $(suffixed label "evidence")
              [$v x, $amountValue n]) h (.ok ($v $result)) h.evm := by
          $run:tactic))

solcore_signed_base 16
solcore_signed_base 32
solcore_signed_base 64
solcore_signed_base 128

solcore_signed 8
solcore_signed 16
solcore_signed 32
solcore_signed 64
solcore_signed 128
solcore_signed 256

solcore_signed_shifts 8
solcore_signed_shifts 16
solcore_signed_shifts 32
solcore_signed_shifts 64
solcore_signed_shifts 128
solcore_signed_shifts 256

end Solcore.Prove.StdLaws
