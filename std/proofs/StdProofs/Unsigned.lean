import StdProofs.ABI.Decode
import StdProofs.ABI.Encode
import StdProofs.MulDiv
import StdProofs.Storage
import StdProofs.Keccak

/-! `std.unsigned`: the widths `uint8` to `uint128`, each a struct over a word, with the same
impls at each width, differing only in the mask. `solcore_unsigned_base N` names a width's value,
clean-word premise, mask and add bound, and proves its checking constructor `uintN(w)`,
`Typedef.rep` and `+` (at `uint8` these are `Arithmetic`'s and `Conversion`'s). `solcore_unsigned
N` proves the width's other impls, and `solcore_unsigned_shifts N` its `<<` and `>>` at each of
std's shift-amount types (`word`, `uint256`, `uint8` to `uint128`): a law per amount type, since a
preparation selects the amount's `ShiftAmount` impl.

The laws are over words: a value of `uintN` holding a word with a bit above the low `N` still
runs, and each law says what it gives. Checked `+ - * / %` revert with `Panic(0x11)` or
`Panic(0x12)`; bit operations, `<<` and the wrapping (`Unchecked*`) operations mask the result;
`>>` does not mask. A load from storage, a decode and `Typedef.abs` check the word with `uintN(w)`
and revert with `DirtyHigherBitsForInteger()` when it is dirty. `ABIEncode.encodeInto` stores
the masked word.

`BitOr`, `BitXor`, `Mul` and `ShiftAmount` at `word` and `uint256`, `Shl` and `Shr` at `word`,
their helpers and the `xor` opcode have no registered law here: they run inline, through the
preparations and the `xor` lemma below. -/

namespace Solcore.Prove.StdLaws
open Lean Elab Command
open Tactic Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word wordModulus)
open UnitABI (storeAt)

set_option quotPrecheck false
local notation "amountWord" => discharge Sol.Std.std.«impl#ShiftAmount<word>».signature [] []
local notation "amountUint" => discharge Sol.Std.std.«impl#ShiftAmount<uint256>».signature [] []

solcore_prepare Sol.Std.opcodes.xor.definition as UnsignedXorOp
solcore_prepare Sol.Std.std.borWord.definition as UnsignedBorWord
solcore_prepare Sol.Std.std.bxorWord.definition as UnsignedBxorWord
solcore_prepare Sol.Std.std.bshlWord.definition as UnsignedBshlWord
solcore_prepare Sol.Std.std.bshrWord.definition as UnsignedBshrWord
solcore_prepare Sol.Std.std.mulWord.definition as UnsignedMulWord
solcore_prepare Sol.Std.std.«impl#BitOr<word>».bor.definition as UnsignedWordBor
solcore_prepare Sol.Std.std.«impl#BitXor<word>».bxor.definition as UnsignedWordBxor
solcore_prepare Sol.Std.std.«impl#Mul<word>».mul.definition as UnsignedWordMul
solcore_prepare Sol.Std.std.«impl#ShiftAmount<word>».amount.definition as UnsignedAmountWord
solcore_prepare Sol.Std.std.«impl#ShiftAmount<uint256>».amount.definition as UnsignedAmountUint

/-- `xor(a, b)` gives `a ^ b` and leaves the state. Not registered: the opcode's law is lane O's. -/
theorem unsigned_xor_op {p : Program} (ext : Sol.Std.program.Extends p) (a b : Word) (h : Heap) :
    CallOutcome (applyFunction p UnsignedXorOp.instantiation [] [.word a, .word b]) h
      (.ok (.word (a.bitXor b))) h.evm := by
  solcore_opcode UnsignedXorOp at 0 [Evm.xor]

private theorem unsigned_readBounds {ptr off last : Word} (bound : ptr.val + off.val + 32 ≤ last.val) :
    ptr.val + off.val ≤ last.val ∧ (ptr.add off).val + 32 ≤ last.val := by
  have := last.isLt
  rw [cursor_add_val ptr off (by omega)]
  omega

/-! The commands. A width `N` names its type `uintN`, its value `uNValue`, its clean-word premise
`UNClean`, its mask and largest value `uNMax`, its add bound `UNFits`, and its preparations
`UN…` with laws `uN…_law`. -/

private def nameOf (s : String) : Ident := mkIdent (Name.mkSimple s)
private def numeral (n : Nat) : Term := ⟨Syntax.mkNumLit (toString n)⟩
private def suffixed (x : Ident) (s : String) : Ident := mkIdent (x.getId.str s)
private def simpArgs (xs : Array Ident) : CommandElabM (Array (TSyntax ``Parser.Tactic.simpLemma)) :=
  xs.mapM fun x => `(Parser.Tactic.simpLemma| $x:ident)

/-- The loaded names of `std.unsigned` at type `uintN`. -/
private structure Width where
  bits : Nat
  ty : String := s!"uint{bits}"
  value : Ident := nameOf s!"u{bits}Value"
  clean : Ident := nameOf s!"U{bits}Clean"
  max : Ident := nameOf s!"u{bits}Max"
  fits : Ident := nameOf s!"U{bits}Fits"

private def Width.mask (w : Width) : Term := numeral (2 ^ w.bits - 1)
private def Width.label (w : Width) (s : String) : Ident := nameOf s!"U{w.bits}{s}"
private def Width.law (w : Width) (s : String) : Ident := nameOf s!"u{w.bits}{s}_law"
private def Width.decl (w : Width) : Ident := mkIdent ((`Sol.Std.unsigned).str w.ty)
private def Width.id (w : Width) : Ident := mkIdent (((`Sol.Std.unsigned).str w.ty).str "id")
private def implName (trait : String) : Name := (`Sol.Std.unsigned).str s!"impl#{trait}"
private def Width.impl (_ : Width) (trait : String) : Ident := mkIdent (implName trait)
private def Width.method (_ : Width) (trait method : String) : Ident :=
  mkIdent (((implName trait).str method).str "definition")
/-- The type in the constructor form the evaluator passes to a callee. -/
private def Width.tyTerm (w : Width) : CommandElabM Term :=
  `(TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration $(w.id)))

/-- A width's value, clean-word premise, mask and add bound; its checking constructor, `rep` and `+`. -/
syntax "solcore_unsigned_base " num : command

elab_rules : command
  | `(solcore_unsigned_base $n:num) => do
    let w : Width := { bits := n.getNat }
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
    elabCommand (← `(solcore_prepare $(mkIdent (((`Sol.Std.unsigned).str w.ty).str "function" |>.str "definition")) as $ofP))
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
`Eq`, `Ord`, `Bounded`, `SigString`, the ABI attributes, encoding and decoding from calldata,
storage, and the wrapping operations. Run after `solcore_unsigned_base N` (at `uint8`, after
`Arithmetic` and `Conversion`). -/
syntax "solcore_unsigned " num : command

elab_rules : command
  | `(solcore_unsigned $n:num) => do
    let w : Width := { bits := n.getNat }
    let (v, c, m, t) := (w.value, w.clean, w.max, w.ty)
    let mask := w.mask
    let ty ← w.tyTerm
    let L := w.label
    let body (x : Ident) := suffixed x "body"
    let evidence (x : Ident) := suffixed x "evidence"
    let base := mkIdent ``Sol.Std.program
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
    for (x, trait, method, op, facts) in [
        ("And", s!"BitAnd<{t}>", "band", mkIdent ``Word.bitAnd, (#[] : Array Ident)),
        ("Or", s!"BitOr<{t}>", "bor", mkIdent ``Word.bitOr, #[nameOf "UnsignedWordBor", nameOf "UnsignedBorWord"]),
        ("Xor", s!"BitXor<{t}>", "bxor", mkIdent ``Word.bitXor, #[nameOf "UnsignedWordBxor", nameOf "UnsignedBxorWord"]),
        ("UAdd", s!"UncheckedAdd<{t}>", "add", mkIdent ``Word.add, #[]),
        ("USub", s!"UncheckedSub<{t}>", "sub", mkIdent ``Word.sub, #[]),
        ("UMul", s!"UncheckedMul<{t}>", "mul", mkIdent ``Word.mul, #[nameOf "UnsignedWordMul", nameOf "UnsignedMulWord"])] do
      prep (L x) trait method
      law x (← `(∀ (a b : Word) (h : Heap), CallOutcome (invokeBody p ($(body (L x)) p) [] [$v a, $v b]) h
          (.ok ($v (($op a b).bitAnd $m))) h.evm))
        (← `(tacticSeq|
          intro a b h
          have xor := unsigned_xor_op ext
          solcore_run $(L x):ident [$(← simpArgs (#[m] ++ facts)),*]))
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
    -- The method signature's spelling and the ABI.
    elabCommand (← `(solcore_sig_leaf $(w.impl s!"SigString<{t}>") as $(L "Sig") := $(Syntax.mkStrLit t):str))
    elabCommand (← `(solcore_abi_word_head $(w.impl s!"ABIAttribs<{t}>") as $(L "Head")))
    prep (L "Static") s!"ABIAttribs<{t}>" "isStatic"
    law "Static" (← `(∀ (proxy : Value) (h : Heap), CallOutcome (invokeBody p ($(body (L "Static")) p) [] [proxy]) h
        (.ok (.bool true)) h.evm))
      (← `(tacticSeq| intro proxy h; solcore_run $(L "Static"):ident))
    prep (L "Into") s!"ABIEncode<{t}>" "encodeInto"
    law "Into" (← `(∀ (x base off : Word) (tail : Value) (h : Heap), (base.add off).val + 32 ≤ wordModulus →
        CallOutcome (invokeBody p ($(body (L "Into")) p) [] [$v x, .word base, .word off, tail]) h
          (.ok tail) (storeAt h.evm (base.add off).val (x.bitAnd $m))))
      (← `(tacticSeq|
        intro x base off tail h fits
        have store (h : Heap) := mstore_law ext (base.add off) (x.bitAnd (Word.ofNatModulo $mask)) h fits
        solcore_run $(L "Into"):ident [$m:ident]))
    elabCommand (← `(solcore_abi_reader $ty as $(L "Reader")))
    elabCommand (← `(solcore_prepare $(w.method s!"ABIDecode<ABIDecoder({t},$0),{t}>" "decode") as $(L "Decode")
      at [calldataReaderTy] with evidenceDictionary [readerMember]))
    law "Decode" (← `(∀ (ptr off : Word) (h : Heap), ptr.val + off.val + 32 ≤ (Evm.calldatasize h.evm).val →
        CallOutcome (invokeBody p ($(body (L "Decode")) p) $(evidence (L "Decode")) [decoderValue $ty ptr, .word off]) h
          (guardedResult (decide ($c (wordAt h.evm (ptr.val + off.val)))) ($v (wordAt h.evm (ptr.val + off.val)))
            dirtyInteger)
          (guardedState (decide ($c (wordAt h.evm (ptr.val + off.val)))) dirtyInteger h.evm)))
      (← `(tacticSeq|
        intro ptr off h bound
        obtain ⟨a, b⟩ := unsigned_readBounds bound
        have step (cells : List Cell) := $(suffixed (L "Reader") "advance") ext ptr off ⟨cells, h.evm⟩ a
        have get (cells : List Cell) := $(suffixed (L "Reader") "read") ext (ptr.add off) ⟨cells, h.evm⟩ b
        have atWord : wordAt h.evm (ptr.val + off.val) = Evm.calldataload (ptr.add off) h.evm := rfl
        by_cases clean : $c (Evm.calldataload (ptr.add off) h.evm) <;>
          solcore_run $(L "Decode"):ident [atWord, clean, guardedResult, guardedState, $c:ident]))
    -- Storage.
    prep (L "Size") s!"StorageSize<{t}>" "size"
    law "Size" (← `(∀ (proxy : Value) (h : Heap), CallOutcome (invokeBody p ($(body (L "Size")) p) [] [proxy]) h
        (.ok (.word (Word.ofNatModulo 1))) h.evm))
      (← `(tacticSeq| intro proxy h; solcore_run $(L "Size"):ident))
    elabCommand (← `(solcore_storage_rep at $ty as $(L "RepStored")))
    prep (L "TypeLoad") s!"StorageType<{t}>" "load"
    law "TypeLoad" (← `(∀ (k : Word) (h : Heap), CallOutcome (invokeBody p ($(body (L "TypeLoad")) p) [] [.word k]) h
        (guardedResult (decide ($c (h.evm.storage k))) ($v (h.evm.storage k)) dirtyInteger)
        (guardedState (decide ($c (h.evm.storage k))) dirtyInteger h.evm)))
      (← `(tacticSeq| intro k h; by_cases clean : $c (h.evm.storage k) <;>
        solcore_run $(L "TypeLoad"):ident [guardedResult, guardedState, $c:ident, clean]))
    prep (L "TypeStore") s!"StorageType<{t}>" "store"
    law "TypeStore" (← `(∀ (k x : Word) (h : Heap),
        CallOutcome (invokeBody p ($(body (L "TypeStore")) p) [] [.word k, $v x]) h (.ok .unit) (Evm.sstore k x h.evm)))
      (← `(tacticSeq| intro k x h; solcore_run $(L "TypeStore"):ident))
    prep (L "Write") s!"CanWrite<storage({t}),{t}>" "write"
    law "Write" (← `(∀ (k x : Word) (h : Heap),
        CallOutcome (invokeBody p ($(body (L "Write")) p) [] [storedAt $ty k, $v x]) h (.ok .unit) (Evm.sstore k x h.evm)))
      (← `(tacticSeq| intro k x h; solcore_run $(L "Write"):ident))
    let writeMember ← `(discharge $(suffixed (w.impl s!"CanWrite<storage({t}),{t}>") "signature") [] [])
    elabCommand (← `(solcore_prepare $(w.method s!"CanStore<storage({t}),{t}>" "store") as $(L "Store")
      with evidenceDictionary [$writeMember]))
    law "Store" (← `(∀ (k x : Word) (h : Heap),
        CallOutcome (invokeBody p ($(body (L "Store")) p) $(evidence (L "Store")) [storedAt $ty k, $v x]) h
          (.ok .unit) (Evm.sstore k x h.evm)))
      (← `(tacticSeq| intro k x h; solcore_run $(L "Store"):ident))
    prep (L "Load") s!"CanStore<storage({t}),{t}>" "load"
    law "Load" (← `(∀ (k : Word) (h : Heap), CallOutcome (invokeBody p ($(body (L "Load")) p) [] [storedAt $ty k]) h
        (guardedResult (decide ($c (h.evm.storage k))) ($v (h.evm.storage k)) dirtyInteger)
        (guardedState (decide ($c (h.evm.storage k))) dirtyInteger h.evm)))
      (← `(tacticSeq| intro k h; by_cases clean : $c (h.evm.storage k) <;>
        solcore_run $(L "Load"):ident [guardedResult, guardedState, $c:ident, clean]))
    prep (L "Copy") s!"StorageCopy<{t}>" "copySlot"
    law "Copy" (← `(∀ (d s : Word) (h : Heap),
        CallOutcome (invokeBody p ($(body (L "Copy")) p) [] [storedAt $ty d, storedAt $ty s]) h
          (.ok .unit) (Evm.sstore d (h.evm.storage s) h.evm)))
      (← `(tacticSeq| intro d s h; solcore_run $(L "Copy"):ident))
    let _ := base

/-- A shift amount type: its label, its type, its `ShiftAmount` evidence, its values, and the
preparations that run its `amount` inline when it has no registered law. -/
private structure Amount where
  label : String
  ty : Term
  member : Term
  value : Term
  inline : Array Ident

private def amounts : CommandElabM (List Amount) := do
  let wordTy ← `(TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.builtin TypeSystem.BuiltinType.word))
  let word := Amount.mk "Word" wordTy (← `(amountWord)) (← `(Value.word)) #[nameOf "UnsignedAmountWord"]
  let uint := Amount.mk "Uint" (← `(uintTy)) (← `(amountUint)) (← `(uintValue)) #[nameOf "UnsignedAmountUint"]
  let widths ← [8, 16, 32, 64, 128].mapM fun bits => do
    let w : Width := { bits }
    let member ← `(discharge $(suffixed (w.impl s!"ShiftAmount<{w.ty}>") "signature") [] [])
    return Amount.mk s!"U{bits}" (← w.tyTerm) member (← `($(w.value))) #[]
  return word :: uint :: widths

/-- `<<` and `>>` of a width at each of std's shift-amount types. Run after `solcore_unsigned` at
every width, whose `ShiftAmount` laws it uses. -/
syntax "solcore_unsigned_shifts " num : command

elab_rules : command
  | `(solcore_unsigned_shifts $n:num) => do
    let w : Width := { bits := n.getNat }
    let (v, m, t) := (w.value, w.max, w.ty)
    for a in ← amounts do
      let (ty, member, value) := (a.ty, a.member, a.value)
      for (dir, method, helper, op, masked) in [("Shl", "bshl", "UnsignedBshlWord", mkIdent ``Word.shiftLeft, true),
          ("Shr", "bshr", "UnsignedBshrWord", mkIdent ``Word.shiftRight, false)] do
        let atWord := nameOf s!"UnsignedWord{dir}By{a.label}"
        unless (← getEnv).contains ((← getCurrNamespace) ++ atWord.getId.str "body") do
          elabCommand (← `(solcore_prepare $(mkIdent (((`Sol.Std.std).str s!"impl#{dir}<word,$0>" |>.str method).str "definition"))
            as $atWord at [$ty] with evidenceDictionary [$member]))
        let label := w.label s!"{dir}{a.label}"
        elabCommand (← `(solcore_prepare $(w.method s!"{dir}<{t},$0>" method) as $label
          at [$ty] with evidenceDictionary [$member]))
        let result ← if masked then `($v (($op x n).bitAnd $m)) else `($v ($op x n))
        let facts ← simpArgs (#[m, atWord, nameOf helper] ++ a.inline)
        elabCommand (← `(@[solcore_law] theorem $(w.law s!"{dir}{a.label}") {p : Program}
            (ext : Sol.Std.program.Extends p) (x n : Word) (h : Heap) :
            CallOutcome (invokeBody p ($(suffixed label "body") p) $(suffixed label "evidence") [$v x, $value n]) h
              (.ok $result) h.evm := by
          solcore_run $label:ident [$facts,*]))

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
