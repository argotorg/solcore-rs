import StdProofs.Widths
import StdProofs.MulDiv
import StdProofs.Keccak
import StdProofs.OpcodesMore
import StdProofs.WordHelpers

/-! `std.unsigned`: the widths `uint8` to `uint128`, each a struct over a word, with the same
impls at each width, differing only in the mask. Three commands prove them, run below at each
width:

- `solcore_unsigned_base N` declares the width's value `uNValue`, its clean-word premise `UNClean`,
  its mask and largest value `uNMax` and its add bound `UNFits`, and proves its checking
  constructor `uintN(w)`, `Typedef.rep` and `+` (at `uint8` these are `Arithmetic`'s and
  `Conversion`'s);
- `solcore_unsigned N` proves the width's other impls: `solcore_word_struct_laws` (`Widths`) its
  signature spelling, ABI and storage, and `solcore_shifts_by` (`WordHelpers`) `<<` and `>>` at
  `word` and `uint256` by `uintN` as the amount, as `ShiftByUN`;
- `solcore_unsigned_shifts N` proves the width's `<<` and `>>` by each of std's shift-amount types
  (`Widths.amounts`): a law per amount type, since a preparation selects the amount's
  `ShiftAmount` impl.

The laws are over words: a value of `uintN` holding a word with a bit above the low `N` still
runs, and each law says what it gives. Checked `+ - * / %` revert with `Panic(0x11)` or
`Panic(0x12)`; bit operations, `<<` and the wrapping (`Unchecked*`) operations mask the result;
`>>` does not mask. A load from storage, a decode and `Typedef.abs` check the word with `uintN(w)`
and revert with `DirtyHigherBitsForInteger()` when it is dirty. `ABIEncode.encodeInto` stores
the masked word. -/

namespace Solcore.Prove.StdLaws
open Lean Elab Command Widths
open Tactic Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word wordModulus)
open UnitABI (storeAt)

/-- `xor(a, b)` gives `a ^ b` and leaves the state: `xor_op`. -/
@[deprecated xor_op (since := "2026-12-12")]
theorem unsigned_xor_op {p : Program} (ext : Sol.Std.program.Extends p) (a b : Word) (h : Heap) :
    CallOutcome (applyFunction p OpXor.instantiation [] [.word a, .word b]) h
      (.ok (.word (a.bitXor b))) h.evm :=
  xor_op ext a b h

/-! The commands. A width `N` names its type `uintN`, its value `uNValue`, its clean-word premise
`UNClean`, its mask and largest value `uNMax`, its add bound `UNFits`, and its preparations
`UN…` with laws `uN…_law` (`Widths.Width`). -/

/-- A width's value, clean-word premise, mask and add bound; its checking constructor, `rep` and `+`. -/
syntax "solcore_unsigned_base " num : command

elab_rules : command
  | `(solcore_unsigned_base $n:num) => do
    let w : Width := { bits := n.getNat, signed := false }
    let (v, c, m, f, ty) := (w.value, w.clean, w.max, w.fits, w.id)
    let mask := w.mask
    let (ofP, repP, addP) := (w.label "Of", w.label "Rep", w.label "Add")
    elabCommand (← `(/-- An unsigned value of this width holding the word `w`, as the private
      constructor builds it, which checks nothing. -/
      noncomputable abbrev $v (w : Word) : Value :=
        .constructed ⟨⟨$ty, 0⟩, [], [.word], TypeSystem.Ty.nominal $ty []⟩ [.word w]))
    elabCommand (← `(/-- The word fits this width: no bit above its mask. -/
      abbrev $c (w : Word) : Prop := w.bitAnd (Word.ofNatModulo $mask) = w))
    elabCommand (← `(/-- This width's mask, also its largest value. -/
      def $m : Word := Word.ofNatModulo $mask))
    elabCommand (← `(/-- The sum is at most this width's largest value and did not wrap. -/
      abbrev $f (a b : Word) : Prop := AddFits a b ∧ a.add b ≤ $m))
    elabCommand (← `(solcore_prepare $(w.constructor) as $ofP))
    elabCommand (← `(solcore_prepare $(w.method s!"Typedef<{w.ty},word>" "rep") as $repP))
    elabCommand (← `(solcore_prepare $(w.method s!"Add<{w.ty}>" "add") as $addP))
    elabCommand (← `(@[solcore_law] theorem $(w.law "Of") {p : Program} (ext : Sol.Std.program.Extends p)
        (w : Word) (h : Heap) :
        CallOutcome (applyFunction p $(suffixed ofP "instantiation") [] [.word w]) h
          (guardedResult (decide ($c w)) ($v w) dirtyInteger)
          (guardedState (decide ($c w)) dirtyInteger h.evm) := by
      by_cases clean : $c w
      · solcore_run $ofP:ident [guardedResult, guardedState, $c:ident, clean, dirtyInteger]
      · have fact : ¬ (w = w.bitAnd (Word.ofNatModulo $mask)) := fun e => clean e.symm
        solcore_run $ofP:ident [guardedResult, guardedState, $c:ident, clean, fact, dirtyInteger]))
    elabCommand (← `(@[solcore_law] theorem $(w.law "Rep") {p : Program} (ext : Sol.Std.program.Extends p)
        (x : Word) (h : Heap) :
        CallOutcome (invokeBody p ($(suffixed repP "body") p) [] [$v x]) h (.ok (.word x)) h.evm := by
      solcore_run $repP:ident))
    elabCommand (← `(@[solcore_law] theorem $(w.law "Add") {p : Program} (ext : Sol.Std.program.Extends p)
        (a b : Word) (h : Heap) :
        CallOutcome (invokeBody p ($(suffixed addP "body") p) [] [$v a, $v b]) h
          (checkedResult (decide ($f a b)) ($v (a.add b))) (checkedState (decide ($f a b)) h.evm) := by
      by_cases ok : $f a b
      · have parts : AddFits a b ∧ a.add b ≤ Word.ofNatModulo $mask := ok
        solcore_run $addP:ident [checkedResult, checkedState, ok, parts, $m:ident]
      · have parts : ¬ (a ≤ a.add b ∧ a.add b ≤ Word.ofNatModulo $mask) := ok
        solcore_run $addP:ident [checkedResult, checkedState, ok, parts, $m:ident]))

/-- A width's other impls: `Typedef.abs`, checked `- * / %`, the bit operations, `ShiftAmount`,
`Eq`, `Ord`, `Bounded`, the wrapping operations, and `solcore_word_struct_laws`' (`SigString`, the
ABI attributes, encoding and decoding from calldata, storage). Run after `solcore_unsigned_base N` (at `uint8`, after
`Arithmetic` and `Conversion`). -/
syntax "solcore_unsigned " num : command

elab_rules : command
  | `(solcore_unsigned $n:num) => do
    let w : Width := { bits := n.getNat, signed := false }
    let (v, c, m, t) := (w.value, w.clean, w.max, w.ty)
    let mask := w.mask
    let L := w.label
    let body (x : Ident) := suffixed x "body"
    let evidence (x : Ident) := suffixed x "evidence"
    let prep (x : Ident) (trait method : String) : CommandElabM Unit := do
      elabCommand (← `(solcore_prepare $(w.method trait method) as $x))
    let law (name : String) (stmt : Term) (proof : TSyntax `Lean.Parser.Tactic.tacticSeq) : CommandElabM Unit := do
      elabCommand (← `(@[solcore_law] theorem $(w.law name) {p : Program} (ext : Sol.Std.program.Extends p) :
        $stmt := by $proof))
    -- Typedef.abs: the checking constructor.
    prep (L "Abs") s!"Typedef<{t},word>" "abs"
    law "Abs" (← `(∀ (w : Word) (h : Heap), CallOutcome (invokeBody p ($(body (L "Abs")) p) [] [.word w]) h
        (guardedResult (decide ($c w)) ($v w) dirtyInteger) (guardedState (decide ($c w)) dirtyInteger h.evm)))
      (← `(tacticSeq| intro w h; by_cases clean : $c w <;>
        solcore_run $(L "Abs"):ident [guardedResult, guardedState, $c:ident, clean]))
    -- Checked arithmetic.
    prep (L "Sub") s!"Sub<{t}>" "sub"
    law "Sub" (← `(∀ (a b : Word) (h : Heap), CallOutcome (invokeBody p ($(body (L "Sub")) p) [] [$v a, $v b]) h
        (checkedResult (decide (SubFits a b)) ($v (a.sub b))) (checkedState (decide (SubFits a b)) h.evm)))
      (← `(tacticSeq| intro a b h; by_cases ok : SubFits a b <;>
        solcore_run $(L "Sub"):ident [checkedResult, checkedState, ok]))
    prep (L "Mul") s!"Mul<{t}>" "mul"
    law "Mul" (← `(∀ (a b : Word) (h : Heap), CallOutcome (invokeBody p ($(body (L "Mul")) p) [] [$v a, $v b]) h
        (checkedResult (decide (MulFits a b $m)) ($v (a.mul b))) (checkedState (decide (MulFits a b $m)) h.evm)))
      (← `(tacticSeq| intro a b h; by_cases ok : a.val * b.val ≤ (Word.ofNatModulo $mask).val <;>
        solcore_run $(L "Mul"):ident [checkedResult, checkedState, MulFits, ok, $m:ident]))
    for (x, trait, method, op) in [("Div", s!"Div<{t}>", "div", mkIdent ``Word.udiv),
        ("Mod", s!"Mod<{t}>", "mod", mkIdent ``Word.umod),
        ("UDiv", s!"UncheckedDiv<{t}>", "div", mkIdent ``Word.udiv),
        ("UMod", s!"UncheckedMod<{t}>", "mod", mkIdent ``Word.umod)] do
      prep (L x) trait method
      law x (← `(∀ (a b : Word) (h : Heap), CallOutcome (invokeBody p ($(body (L x)) p) [] [$v a, $v b]) h
          (divCheckedResult (decide (b ≠ Word.zero)) ($v ($op a b)))
          (divCheckedState (decide (b ≠ Word.zero)) h.evm)))
        (← `(tacticSeq| intro a b h; by_cases zero : b = Word.zero <;>
          solcore_run $(L x):ident [divCheckedResult, divCheckedState, zero]))
    -- Masked word operations: the bit operations and the wrapping arithmetic.
    for (x, trait, method, op) in [("And", s!"BitAnd<{t}>", "band", mkIdent ``Word.bitAnd),
        ("Or", s!"BitOr<{t}>", "bor", mkIdent ``Word.bitOr),
        ("Xor", s!"BitXor<{t}>", "bxor", mkIdent ``Word.bitXor),
        ("UAdd", s!"UncheckedAdd<{t}>", "add", mkIdent ``Word.add),
        ("USub", s!"UncheckedSub<{t}>", "sub", mkIdent ``Word.sub),
        ("UMul", s!"UncheckedMul<{t}>", "mul", mkIdent ``Word.mul)] do
      prep (L x) trait method
      law x (← `(∀ (a b : Word) (h : Heap), CallOutcome (invokeBody p ($(body (L x)) p) [] [$v a, $v b]) h
          (.ok ($v (($op a b).bitAnd $m))) h.evm))
        (← `(tacticSeq| intro a b h; solcore_run $(L x):ident [$m:ident]))
    prep (L "Not") s!"BitNot<{t}>" "bnot"
    law "Not" (← `(∀ (a : Word) (h : Heap), CallOutcome (invokeBody p ($(body (L "Not")) p) [] [$v a]) h
        (.ok ($v (a.bitNot.bitAnd $m))) h.evm))
      (← `(tacticSeq| intro a h; solcore_run $(L "Not"):ident [$m:ident]))
    prep (L "Amount") s!"ShiftAmount<{t}>" "amount"
    law "Amount" (← `(∀ (a : Word) (h : Heap), CallOutcome (invokeBody p ($(body (L "Amount")) p) [] [$v a]) h
        (.ok (.word a)) h.evm))
      (← `(tacticSeq| intro a h; solcore_run $(L "Amount"):ident))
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
          (.ok (.bool (decide (a > b)))) h.evm))
      (← `(tacticSeq| intro a b h; solcore_run $(L "Gt"):ident))
    prep (L "Min") s!"Bounded<{t}>" "minVal"
    law "Min" (← `(∀ (h : Heap), CallOutcome (invokeBody p ($(body (L "Min")) p) [] []) h
        (.ok ($v Word.zero)) h.evm))
      (← `(tacticSeq|
        intro h
        solcore_run $(L "Min"):ident
        exact ⟨[], by cases h; simp⟩))
    prep (L "MaxVal") s!"Bounded<{t}>" "maxVal"
    law "MaxVal" (← `(∀ (h : Heap), CallOutcome (invokeBody p ($(body (L "MaxVal")) p) [] []) h
        (.ok ($v $m)) h.evm))
      (← `(tacticSeq|
        intro h
        solcore_run $(L "MaxVal"):ident [$m:ident]
        exact ⟨[], by cases h; simp⟩))
    -- The struct laws: the signature spelling, the ABI, storage; `encodeInto` stores the masked word.
    elabCommand (← `(solcore_word_struct_laws $(w.decl) as $(nameOf w.short) value $v checking $c
      unfolding $m storing x => x.bitAnd $m))
    -- `<<` and `>>` at `word` and `uint256` by this width as the amount (`WordHelpers`).
    elabCommand (← `(solcore_shifts_by ($(← w.tyTerm))
      (discharge $(suffixed (w.impl s!"ShiftAmount<{t}>") "signature") [] []) $v as $(nameOf s!"ShiftBy{w.short}")))

/-- `<<` and `>>` of a width at each of std's shift-amount types (`Widths.amounts`). Run after
`solcore_unsigned` at every width, whose `ShiftAmount` and `ShiftBy…` laws it uses. -/
syntax "solcore_unsigned_shifts " num : command

elab_rules : command
  | `(solcore_unsigned_shifts $n:num) => do
    let w : Width := { bits := n.getNat, signed := false }
    let (v, m, t) := (w.value, w.max, w.ty)
    for a in ← amounts do
      for (dir, method, op, masked) in [("Shl", "bshl", mkIdent ``Word.shiftLeft, true),
          ("Shr", "bshr", mkIdent ``Word.shiftRight, false)] do
        let label := w.label s!"{dir}{a.label}"
        elabCommand (← `(solcore_prepare $(w.method s!"{dir}<{t},$0>" method) as $label
          at [$(a.ty)] with evidenceDictionary [$(a.member)]))
        let result ← if masked then `($v (($op x n).bitAnd $m)) else `($v ($op x n))
        elabCommand (← `(@[solcore_law] theorem $(w.law s!"{dir}{a.label}") {p : Program}
            (ext : Sol.Std.program.Extends p) (x n : Word) (h : Heap) :
            CallOutcome (invokeBody p ($(suffixed label "body") p) $(suffixed label "evidence") [$v x, $(a.value) n]) h
              (.ok $result) h.evm := by
          solcore_run $label:ident [$m:ident]))

solcore_unsigned_base 16
solcore_unsigned_base 32
solcore_unsigned_base 64
solcore_unsigned_base 128

solcore_unsigned 8
solcore_unsigned 16
solcore_unsigned 32
solcore_unsigned 64
solcore_unsigned 128

solcore_unsigned_shifts 8
solcore_unsigned_shifts 16
solcore_unsigned_shifts 32
solcore_unsigned_shifts 64
solcore_unsigned_shifts 128

end Solcore.Prove.StdLaws
