import StdProofs.ABI.Decode
import StdProofs.ABI.Encode
import StdProofs.ABI.Heads
import StdProofs.Keccak
import StdProofs.Signatures
import StdProofs.Storage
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
open Lean Elab Command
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
its clean-word premise `INClean`, and its preparations `IN…` with laws `iN…_law`. -/

private def signedName (s : String) : Ident := mkIdent (Name.mkSimple s)
private def signedNumeral (n : Nat) : Term := ⟨Syntax.mkNumLit (toString n)⟩
private def signedSuffixed (x : Ident) (s : String) : Ident := mkIdent (x.getId.str s)

/-- The loaded names of `std.signed` at type `intN`. -/
private structure SignedWidth where
  bits : Nat
  ty : String := s!"int{bits}"

private def SignedWidth.wide (w : SignedWidth) : Bool := w.bits == 256
private def SignedWidth.value (w : SignedWidth) : Ident :=
  if w.bits == 256 then signedName "int256Value" else signedName s!"i{w.bits}Value"
private def SignedWidth.clean (w : SignedWidth) : Ident := signedName s!"I{w.bits}Clean"
/-- The byte index `k` of `signextend(k, w)` at this width, as std's bodies give it. -/
private def SignedWidth.index (w : SignedWidth) : CommandElabM Term :=
  if w.bits == 8 then `(Word.zero) else `(Word.ofNatModulo $(signedNumeral (w.bits / 8 - 1)))
private def SignedWidth.label (w : SignedWidth) (s : String) : Ident := signedName s!"I{w.bits}{s}"
private def SignedWidth.law (w : SignedWidth) (s : String) : Ident := signedName s!"i{w.bits}{s}_law"
private def SignedWidth.id (w : SignedWidth) : Ident := mkIdent (((`Sol.Std.signed).str w.ty).str "id")
private def signedImplName (trait : String) : Name := (`Sol.Std.signed).str s!"impl#{trait}"
private def SignedWidth.impl (_ : SignedWidth) (trait : String) : Ident := mkIdent (signedImplName trait)
private def SignedWidth.method (_ : SignedWidth) (trait method : String) : Ident :=
  mkIdent (((signedImplName trait).str method).str "definition")
/-- The type in the constructor form the evaluator passes to a callee. -/
private def SignedWidth.tyTerm (w : SignedWidth) : CommandElabM Term :=
  `(TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration $(w.id)))

/-- A width's value and clean-word premise; its checking constructor, `rep` and `abs`. For the
widths `int16` to `int128`. -/
syntax "solcore_signed_base " num : command

elab_rules : command
  | `(solcore_signed_base $n:num) => do
    let w : SignedWidth := { bits := n.getNat }
    let (v, c, ty) := (w.value, w.clean, w.id)
    let k ← w.index
    let (ofP, repP, absP) := (w.label "Of", w.label "Rep", w.label "Abs")
    elabCommand (← `(/-- A signed value of this width holding the word `w`, as the private
      constructor builds it, which checks nothing. -/
      noncomputable abbrev $v (w : Word) : Value :=
        .constructed ⟨⟨$ty, 0⟩, [], [.word], TypeSystem.Ty.nominal $ty []⟩ [.word w]))
    elabCommand (← `(/-- The word is clean at this width: it is the sign extension of its low bytes. -/
      abbrev $c (w : Word) : Prop := ($k).signExtend w = w))
    elabCommand (← `(solcore_prepare $(mkIdent (((`Sol.Std.signed).str w.ty).str "function" |>.str "definition")) as $ofP))
    elabCommand (← `(solcore_prepare $(w.method s!"Typedef<{w.ty},word>" "rep") as $repP))
    elabCommand (← `(solcore_prepare $(w.method s!"Typedef<{w.ty},word>" "abs") as $absP))
    elabCommand (← `(@[solcore_law] theorem $(w.law "Of") {p : Program} (ext : Sol.Std.program.Extends p)
        (w : Word) (h : Heap) :
        CallOutcome (applyFunction p $(signedSuffixed ofP "instantiation") [] [.word w]) h
          (guardedResult (decide ($c w)) ($v w) dirtyInteger)
          (guardedState (decide ($c w)) dirtyInteger h.evm) := by
      by_cases clean : $c w
      · solcore_run $ofP:ident [guardedResult, guardedState, $c:ident, clean, dirtyInteger]
      · have fact : ¬ (w = ($k).signExtend w) := fun e => clean e.symm
        solcore_run $ofP:ident [guardedResult, guardedState, $c:ident, clean, fact, dirtyInteger]))
    elabCommand (← `(@[solcore_law] theorem $(w.law "Rep") {p : Program} (ext : Sol.Std.program.Extends p)
        (x : Word) (h : Heap) :
        CallOutcome (invokeBody p ($(signedSuffixed repP "body") p) [] [$v x]) h (.ok (.word x)) h.evm := by
      solcore_run $repP:ident))
    elabCommand (← `(@[solcore_law] theorem $(w.law "Abs") {p : Program} (ext : Sol.Std.program.Extends p)
        (w : Word) (h : Heap) :
        CallOutcome (invokeBody p ($(signedSuffixed absP "body") p) [] [.word w]) h
          (guardedResult (decide ($c w)) ($v w) dirtyInteger)
          (guardedState (decide ($c w)) dirtyInteger h.evm) := by
      by_cases clean : $c w <;> solcore_run $absP:ident [guardedResult, guardedState, $c:ident, clean]))

/-- A width's other impls: checked `+ - * / %`, the bit operations, `<<` and `>>` at `word` and
`uint256`, `Eq`, `Ord`, `Bounded`, `SigString`, the ABI attributes, encoding and decoding from
calldata, storage, and the wrapping operations (below `int256`; `int256`'s are `Unchecked`'s). Run
after `solcore_signed_base N` (at `int8`, after `Conversion`; at `int256`, after `SignedBasics`). -/
syntax "solcore_signed " num : command

elab_rules : command
  | `(solcore_signed $n:num) => do
    let w : SignedWidth := { bits := n.getNat }
    let (v, c, t, wide) := (w.value, w.clean, w.ty, w.wide)
    let bits := signedNumeral w.bits
    let k ← w.index
    let ty ← w.tyTerm
    let L := w.label
    let body (x : Ident) := signedSuffixed x "body"
    let evidence (x : Ident) := signedSuffixed x "evidence"
    let prep (x : Ident) (trait method : String) : CommandElabM Unit := do
      elabCommand (← `(solcore_prepare $(w.method trait method) as $x))
    let law (name : String) (stmt : Term) (proof : TSyntax `Lean.Parser.Tactic.tacticSeq) : CommandElabM Unit := do
      elabCommand (← `(@[solcore_law] theorem $(w.law name) {p : Program} (ext : Sol.Std.program.Extends p) :
        $stmt := by $proof))
    -- The result of an operation that std sign-extends below 256 bits.
    let ext (x : Term) : CommandElabM Term := if wide then pure x else `(($k).signExtend $x)
    -- Checked arithmetic.
    for (x, trait, method, fits, op) in [("Add", s!"Add<{t}>", "add", signedName "SAddFits", mkIdent ``Word.add),
        ("Sub", s!"Sub<{t}>", "sub", signedName "SSubFits", mkIdent ``Word.sub),
        ("Mul", s!"Mul<{t}>", "mul", signedName "SMulFits", mkIdent ``Word.mul)] do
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
    let eqMember ← `(discharge $(signedSuffixed (w.impl s!"Eq<{t}>") "signature") [] [])
    elabCommand (← `(solcore_prepare $(w.method s!"Ord<{t}>" "gt") as $(L "Gt")
      with evidenceDictionary [$eqMember, $eqMember]))
    law "Gt" (← `(∀ (a b : Word) (h : Heap),
        CallOutcome (invokeBody p ($(body (L "Gt")) p) $(evidence (L "Gt")) [$v a, $v b]) h
          (.ok (.bool (decide (signedInt b < signedInt a)))) h.evm))
      (← `(tacticSeq| intro a b h; solcore_run $(L "Gt"):ident))
    for (x, method, bound) in [("Min", "minVal", signedName "signedMin"), ("Max", "maxVal", signedName "signedMax")] do
      prep (L x) s!"Bounded<{t}>" method
      law x (← `(∀ (h : Heap), CallOutcome (invokeBody p ($(body (L x)) p) [] []) h
          (.ok ($v ($bound $bits))) h.evm))
        (← `(tacticSeq|
          intro h
          solcore_run $(L x):ident [$bound:ident]
          all_goals exact ⟨[], by cases h; simp⟩))
    -- The method signature's spelling and the ABI.
    elabCommand (← `(solcore_sig_leaf $(w.impl s!"SigString<{t}>") as $(L "Sig") := $(Syntax.mkStrLit t):str))
    elabCommand (← `(solcore_abi_word_head $(w.impl s!"ABIAttribs<{t}>") as $(L "Head")))
    prep (L "Static") s!"ABIAttribs<{t}>" "isStatic"
    law "Static" (← `(∀ (proxy : Value) (h : Heap), CallOutcome (invokeBody p ($(body (L "Static")) p) [] [proxy]) h
        (.ok (.bool true)) h.evm))
      (← `(tacticSeq| intro proxy h; solcore_run $(L "Static"):ident))
    let stored ← ext (← `(x))
    prep (L "Into") s!"ABIEncode<{t}>" "encodeInto"
    law "Into" (← `(∀ (x base off : Word) (tail : Value) (h : Heap), (base.add off).val + 32 ≤ wordModulus →
        CallOutcome (invokeBody p ($(body (L "Into")) p) [] [$v x, .word base, .word off, tail]) h
          (.ok tail) (storeAt h.evm (base.add off).val $stored)))
      (← `(tacticSeq|
        intro x base off tail h fits
        have store (h : Heap) := mstore_law ext (base.add off) $stored h fits
        solcore_run $(L "Into"):ident))
    -- The outcome of a checking constructor on the word `raw`.
    let checked (raw : Term) : CommandElabM (Term × Term) := do
      if wide then return (← `(.ok ($v $raw)), ← `(h.evm))
      return (← `(guardedResult (decide ($c $raw)) ($v $raw) dirtyInteger),
        ← `(guardedState (decide ($c $raw)) dirtyInteger h.evm))
    let cleanFacts ← if wide then pure (#[] : Array Ident) else pure #[signedName "guardedResult",
      signedName "guardedState", c, signedName "clean"]
    let split (raw : Term) (run : TSyntax `tactic) : CommandElabM (TSyntax `tactic) := do
      if wide then return run
      `(tactic| by_cases $(signedName "clean"):ident : $c $raw <;> $run)
    let simpArgs (xs : Array Ident) : CommandElabM (Array (TSyntax ``Parser.Tactic.simpLemma)) :=
      xs.mapM fun x => `(Parser.Tactic.simpLemma| $x:ident)
    elabCommand (← `(solcore_abi_reader $ty as $(L "Reader")))
    elabCommand (← `(solcore_prepare $(w.method s!"ABIDecode<ABIDecoder({t},$0),{t}>" "decode") as $(L "Decode")
      at [calldataReaderTy] with evidenceDictionary [readerMember]))
    let raw ← `(wordAt h.evm (ptr.val + off.val))
    let (r, s) ← checked raw
    let loaded ← `(Evm.calldataload (ptr.add off) h.evm)
    let decodeRun ← split loaded (← `(tactic| solcore_run $(L "Decode"):ident [$(← simpArgs cleanFacts),*]))
    law "Decode" (← `(∀ (ptr off : Word) (h : Heap), ptr.val + off.val + 32 ≤ (Evm.calldatasize h.evm).val →
        CallOutcome (invokeBody p ($(body (L "Decode")) p) $(evidence (L "Decode")) [decoderValue $ty ptr, .word off]) h
          $r $s))
      (← `(tacticSeq|
        intro ptr off h bound
        have last := (Evm.calldatasize h.evm).isLt
        have a : ptr.val + off.val ≤ (Evm.calldatasize h.evm).val := by omega
        have b : (ptr.add off).val + 32 ≤ (Evm.calldatasize h.evm).val := by
          rw [cursor_add_val ptr off (by omega)]; omega
        have step (cells : List Cell) := $(signedSuffixed (L "Reader") "advance") ext ptr off ⟨cells, h.evm⟩ a
        have get (cells : List Cell) := $(signedSuffixed (L "Reader") "read") ext (ptr.add off) ⟨cells, h.evm⟩ b
        have atWord : wordAt h.evm (ptr.val + off.val) = $loaded := rfl
        rw [atWord]
        $decodeRun:tactic))
    -- Storage.
    prep (L "Size") s!"StorageSize<{t}>" "size"
    law "Size" (← `(∀ (proxy : Value) (h : Heap), CallOutcome (invokeBody p ($(body (L "Size")) p) [] [proxy]) h
        (.ok (.word (Word.ofNatModulo 1))) h.evm))
      (← `(tacticSeq| intro proxy h; solcore_run $(L "Size"):ident))
    elabCommand (← `(solcore_storage_rep at $ty as $(L "RepStored")))
    let slot ← `(h.evm.storage k)
    let (r, s) ← checked slot
    let typeLoadRun ← split slot (← `(tactic| solcore_run $(L "TypeLoad"):ident [$(← simpArgs cleanFacts),*]))
    let loadRun ← split slot (← `(tactic| solcore_run $(L "Load"):ident [$(← simpArgs cleanFacts),*]))
    prep (L "TypeLoad") s!"StorageType<{t}>" "load"
    law "TypeLoad" (← `(∀ (k : Word) (h : Heap), CallOutcome (invokeBody p ($(body (L "TypeLoad")) p) [] [.word k]) h
        $r $s))
      (← `(tacticSeq| intro k h; $typeLoadRun:tactic))
    prep (L "TypeStore") s!"StorageType<{t}>" "store"
    law "TypeStore" (← `(∀ (k x : Word) (h : Heap),
        CallOutcome (invokeBody p ($(body (L "TypeStore")) p) [] [.word k, $v x]) h (.ok .unit) (Evm.sstore k x h.evm)))
      (← `(tacticSeq| intro k x h; solcore_run $(L "TypeStore"):ident))
    prep (L "Write") s!"CanWrite<storage({t}),{t}>" "write"
    law "Write" (← `(∀ (k x : Word) (h : Heap),
        CallOutcome (invokeBody p ($(body (L "Write")) p) [] [storedAt $ty k, $v x]) h (.ok .unit) (Evm.sstore k x h.evm)))
      (← `(tacticSeq| intro k x h; solcore_run $(L "Write"):ident))
    let writeMember ← `(discharge $(signedSuffixed (w.impl s!"CanWrite<storage({t}),{t}>") "signature") [] [])
    elabCommand (← `(solcore_prepare $(w.method s!"CanStore<storage({t}),{t}>" "store") as $(L "Store")
      with evidenceDictionary [$writeMember]))
    law "Store" (← `(∀ (k x : Word) (h : Heap),
        CallOutcome (invokeBody p ($(body (L "Store")) p) $(evidence (L "Store")) [storedAt $ty k, $v x]) h
          (.ok .unit) (Evm.sstore k x h.evm)))
      (← `(tacticSeq| intro k x h; solcore_run $(L "Store"):ident))
    prep (L "Load") s!"CanStore<storage({t}),{t}>" "load"
    law "Load" (← `(∀ (k : Word) (h : Heap), CallOutcome (invokeBody p ($(body (L "Load")) p) [] [storedAt $ty k]) h
        $r $s))
      (← `(tacticSeq| intro k h; $loadRun:tactic))
    prep (L "Copy") s!"StorageCopy<{t}>" "copySlot"
    law "Copy" (← `(∀ (d s : Word) (h : Heap),
        CallOutcome (invokeBody p ($(body (L "Copy")) p) [] [storedAt $ty d, storedAt $ty s]) h
          (.ok .unit) (Evm.sstore d (h.evm.storage s) h.evm)))
      (← `(tacticSeq| intro d s h; solcore_run $(L "Copy"):ident))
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
    let w : SignedWidth := { bits := n.getNat }
    let (v, t) := (w.value, w.ty)
    let k ← w.index
    for bits in [8, 16, 32, 64, 128] do
      let amount := (`Sol.Std.unsigned).str s!"uint{bits}"
      let amountTy ← `(TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration $(mkIdent (amount.str "id"))))
      let member ← `(discharge $(mkIdent (((`Sol.Std.unsigned).str s!"impl#ShiftAmount<uint{bits}>").str "signature")) [] [])
      let amountValue := signedName s!"u{bits}Value"
      for dir in ["Shl", "Shr"] do
        let label := w.label s!"{dir}U{bits}"
        let method := if dir == "Shl" then "bshl" else "bshr"
        elabCommand (← `(solcore_prepare $(w.method s!"{dir}<{t},$0>" method) as $label
          at [$amountTy] with evidenceDictionary [$member]))
        let result ← if dir == "Shr" then `(Word.shiftArithmeticRight x n)
          else if w.wide then `(Word.shiftLeft x n) else `(($k).signExtend (Word.shiftLeft x n))
        let run ← if dir == "Shl" then
            `(tactic| solcore_run $label:ident [$(signedName s!"UnsignedWordShlByU{bits}"):ident, $(signedName "UnsignedBshlWord"):ident])
          else `(tactic| solcore_run $label:ident)
        elabCommand (← `(@[solcore_law] theorem $(w.law s!"{dir}U{bits}") {p : Program}
            (ext : Sol.Std.program.Extends p) (x n : Word) (h : Heap) :
            CallOutcome (invokeBody p ($(signedSuffixed label "body") p) $(signedSuffixed label "evidence")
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
