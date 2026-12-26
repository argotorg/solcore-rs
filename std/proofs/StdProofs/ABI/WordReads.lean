import StdProofs.ABI.Pairs
import StdProofs.ABI.Words
import StdProofs.ABI.Encoding
import StdProofs.Signed

/-! One-word arguments as decode nodes of the reads form (`ABI/Pairs`), for the entry codecs of
rows that hold `bool`, `bytes4`, `bytes32` or a width of `std.unsigned` or `std.signed`
(`Entry/Codec`), and what those types need beside: their `ABIAttribs`, `MethodFields` and encode
nodes, and `abi_encode` at each.

`solcore_abi_word_read L at ty [checking C reverting d] giving v` gives the one-word decode node `L`
(whose law `L.law` std's laws state) its `L.type`, `L.read`, `L.fits` and `L.reads`, and the lemmas a
codec composes them by:

- `L.read_word`: at a position holding the word `w`, the node gives `v w` (a clean `w` when checked);
- `L.read_clean` or `L.read_raw`: it gives the value of the word there (when clean);
- `L.read_dirty`: a word that fails `C` reverts with the error `d`;
- `L.ok_state`: a node that gives a value leaves the state;
- `L.fits_at`: the node fits where its word lies in calldata.

`BoolDecode.read_flag` and `Bytes4Decode.read_bytes4` give `bool`'s and `bytes4`'s value from the
word each is sent as (`flagWord b`, `bytes4Wire w`). `UintRead` and `AddressRead` are `uint256`'s
and `address`'s nodes in this form, which a pair composes by `pairRead` as it does the others.

Each width `uintN` or `intN` gets the decode node `UNDecode` / `INDecode` in this form, the
`ABIAttribs` node `UNAttribs`, the `MethodFields` package `FieldsUN`, the encode node `UNEnc`
(`ABI/Encoding`), and `abi_encode` at it, `EncodeUN` with its law `abiEncodeUN_law`; `bytes4` and
`bytes32` get `EncodeBytes4` and `EncodeBytes32`. -/

namespace Solcore.Prove.StdLaws
open Lean Elab Command
open Frontend SourceInference SourceSemantics Dynamic Eval UnitABI
open Core (Word wordModulus)
open Tactic (implEvidence evidenceDictionary nominalWord)
open Solcore.Prove.Project.Entry (field)

/-- A pair fits when its left half fits, its left half leaves the state when it gives a value, and
its right half fits there. -/
theorem pairFits_of_state {fa fb : Evm.State → Word → Word → Prop} {ra : DecodeRead} {width : Word}
    {s : Evm.State} {ptr off : Word} (left : fa s ptr off)
    (same : ∀ x t, ra s ptr off = (.ok x, t) → t = s) (right : fb s ptr (off.add width)) :
    pairFits fa ra fb width s ptr off :=
  ⟨left, fun x t e => by rw [same x t e]; exact right⟩

/-- `v t`, with `t` put for the bound variable when `v` is written `fun x => b` (`x.f` becoming
`(t).f`). -/
private partial def applyTo (v t : Term) : CommandElabM Term :=
  match v with
  | `(($v)) => applyTo v t
  | `(fun $x:ident => $b) => do
    let t' ← `(($t))
    return ⟨b.raw.rewriteBottomUp fun s =>
      if !s.isIdent then s else
      match s.getId.components with
      | [n] => if n == x.getId then t'.raw else s
      | n :: rest =>
        if n == x.getId then
          Syntax.node .none ``Lean.Parser.Term.proj #[t'.raw, mkAtom ".", mkIdent (rest.foldl (· ++ ·) .anonymous)]
        else s
      | [] => s⟩
  | _ => `($v $t)

syntax "solcore_abi_word_read " ident " at " term:max (&" checking " ident &" reverting " term:max)?
  &" giving " term:max : command

elab_rules : command
  | `(solcore_abi_word_read $label:ident at $ty $[checking $c reverting $d]? giving $v) => do
    let L (n : Name) := field label n
    -- The lemmas' binders keep their names, so that a codec passes `(i := o)`.
    let plain := plainBinders [`s, `ptr, `off, `i, `w, `x, `t, `pos, `word, `clean, `dirty, `e, `bound, `p, `ext,
      `h, `fits]
    let at' ← `(wordAt s (ptr.val + off.val))
    let raw := mkIdent `raw
    let atI ← `(wordAt s i)
    let atW ← `(w)
    elabCommand (← `(solcore_data $(L `type) : TypeSystem.Ty := $ty))
    elabCommand (← `(def $(L `fits) : Evm.State → Word → Word → Prop := staticFits FlatArgs.uint))
    match c, d with
    | some c, some d =>
      -- Irreducible: a proof that asks whether the read gives a value would otherwise evaluate the
      -- check on a symbolic word, past the heartbeat limit for `Bytes4Padded`.
      elabCommand (← `(@[irreducible] noncomputable def $(L `read) (s : Evm.State) (ptr off : Word) : Decoded :=
        let $raw := $at'
        (guardedResult (decide ($c $raw)) $(← applyTo v raw) $d, guardedState (decide ($c $raw)) $d s)))
      elabCommand <| plain (← `(theorem $(L `ok_state) {s : Evm.State} {ptr off : Word} {x : Value} {t : Evm.State}
          (e : $(L `read) s ptr off = (.ok x, t)) : t = s := by
        unfold $(L `read):ident at e
        by_cases clean : $c (wordAt s (ptr.val + off.val))
        · simp only [decide_eq_true clean, guardedResult, guardedState, ite_true, Prod.mk.injEq] at e
          exact e.2.symm
        · simp only [decide_eq_false clean, guardedResult, Bool.false_eq_true, ite_false, Prod.mk.injEq,
            reduceCtorEq, false_and] at e))
      elabCommand <| plain (← `(theorem $(L `read_clean) {s : Evm.State} {ptr off : Word} {i : Nat}
          (pos : ptr.val + off.val = i) (clean : $c (wordAt s i)) :
          $(L `read) s ptr off = (.ok $(← applyTo v atI), s) := by
        subst pos
        simp only [$(L `read):ident, decide_eq_true clean, guardedResult, guardedState, ite_true]))
      elabCommand <| plain (← `(theorem $(L `read_dirty) {s : Evm.State} {ptr off : Word} {i : Nat}
          (pos : ptr.val + off.val = i) (dirty : ¬ $c (wordAt s i)) :
          $(L `read) s ptr off = (selectorFault $d, selectorState $d s) := by
        subst pos
        simp only [$(L `read):ident, decide_eq_false dirty, guardedResult, guardedState, Bool.false_eq_true,
          ite_false] <;> rfl))
      elabCommand <| plain (← `(theorem $(L `read_word) {s : Evm.State} {ptr off : Word} {i : Nat} {w : Word}
          (pos : ptr.val + off.val = i) (word : wordAt s i = w) (clean : $c w) :
          $(L `read) s ptr off = (.ok $(← applyTo v atW), s) := by
        subst word
        exact $(L `read_clean) pos clean))
    | _, _ =>
      elabCommand (← `(noncomputable def $(L `read) (s : Evm.State) (ptr off : Word) : Decoded :=
        (.ok $(← applyTo v at'), s)))
      elabCommand <| plain (← `(theorem $(L `ok_state) {s : Evm.State} {ptr off : Word} {x : Value} {t : Evm.State}
          (e : $(L `read) s ptr off = (.ok x, t)) : t = s := by
        unfold $(L `read):ident at e
        exact (Prod.mk.inj e).2.symm))
      elabCommand <| plain (← `(theorem $(L `read_raw) {s : Evm.State} {ptr off : Word} {i : Nat}
          (pos : ptr.val + off.val = i) : $(L `read) s ptr off = (.ok $(← applyTo v atI), s) := by
        subst pos
        rfl))
      elabCommand <| plain (← `(theorem $(L `read_word) {s : Evm.State} {ptr off : Word} {i : Nat} {w : Word}
          (pos : ptr.val + off.val = i) (word : wordAt s i = w) :
          $(L `read) s ptr off = (.ok $(← applyTo v atW), s) := by
        subst word
        exact $(L `read_raw) pos))
    elabCommand <| plain (← `(theorem $(L `fits_at) {s : Evm.State} {ptr off : Word} {i : Nat}
        (pos : ptr.val + off.val = i) (bound : i + 32 ≤ (Evm.calldatasize s).val) :
        $(L `fits) s ptr off := by
      subst pos
      exact bound))
    elabCommand <| plain (← `(@[solcore_law] theorem $(L `reads) {p : Program} (ext : Sol.Std.program.Extends p)
        (ptr off : Word) (h : Heap) (fits : $(L `fits) h.evm ptr off) :
        CallOutcome (invokeBody p ($(L `body) p) $(L `evidence) [decoderValue $(L `type) ptr, .word off]) h
          ($(L `read) h.evm ptr off).1 ($(L `read) h.evm ptr off).2 := by
      -- Unfolded first: matching the law's checked result against `L.read` by unification may
      -- evaluate the check.
      have law := $(L `law) ext ptr off h fits
      simp only [$(L `read):ident]
      exact law))

solcore_abi_word_read BoolDecode at boolTy checking BoolClean reverting dirtyBool
  giving (fun raw => Value.bool (decide (raw ≠ Word.zero)))
solcore_abi_word_read Bytes4Decode at bytes4Ty checking Bytes4Padded reverting dirtyBytes4
  giving (fun raw => nominalWord Sol.Std.std.bytes4.id (raw.shiftRight (Word.ofNatModulo 224)))
solcore_abi_word_read Bytes32Decode at abiBytes32Ty giving bytes32Value

private theorem ofNatModulo_val {k : Nat} (small : k < 256) : (Word.ofNatModulo k).val = k :=
  Nat.mod_eq_of_lt (Nat.lt_trans small (by decide))

private theorem shiftLeft_val (w : Word) (k : Nat) (small : k < 256) :
    (w.shiftLeft (Word.ofNatModulo k)).val = w.val * 2 ^ k % wordModulus := by
  rw [Word.shiftLeft_of_lt_256 _ _ (by rw [ofNatModulo_val small]; exact small)]
  show (w.val <<< (Word.ofNatModulo k).val) % wordModulus = _
  rw [ofNatModulo_val small, Nat.shiftLeft_eq]

private theorem shiftRight_val (w : Word) (k : Nat) (small : k < 256) :
    (w.shiftRight (Word.ofNatModulo k)).val = w.val / 2 ^ k := by
  rw [Word.shiftRight_of_lt_256 _ _ (by rw [ofNatModulo_val small]; exact small)]
  show (w.val >>> (Word.ofNatModulo k).val) % wordModulus = _
  rw [ofNatModulo_val small, Nat.shiftRight_eq_div_pow]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) w.isLt)

theorem BoolClean.flag (b : Bool) : BoolClean (flagWord b) := by cases b <;> decide

/-- `flagWord b` is a clean `bool` word, and reads as `b`. -/
theorem BoolDecode.read_flag {s : Evm.State} {ptr off : Word} {i : Nat} {b : Bool}
    (pos : ptr.val + off.val = i) (word : wordAt s i = flagWord b) :
    BoolDecode.read s ptr off = (.ok (.bool b), s) := by
  rw [BoolDecode.read_word pos word (BoolClean.flag b), toBool_flag]

/-- A `bytes4` value below `2^32` gives a padded head word that reads as the value. -/
theorem Bytes4Clean.wire {w : Word} (clean : Bytes4Clean w) :
    Bytes4Padded (bytes4Wire w) ∧ (bytes4Wire w).shiftRight (Word.ofNatModulo 224) = w := by
  have small : w.val < 2 ^ 32 := by
    have h := congrArg Fin.val clean
    rw [shiftRight_val w 32 (by decide)] at h
    exact (Nat.div_eq_zero_iff_lt (by decide)).mp h
  have wire : (bytes4Wire w).val = w.val * 2 ^ 224 := by
    unfold bytes4Wire
    rw [shiftLeft_val w 224 (by decide)]
    simp only [wordModulus, Nat.reducePow] at small ⊢
    omega
  have padded : Bytes4Padded (bytes4Wire w) := by
    apply Fin.ext
    rw [shiftLeft_val _ 32 (by decide), wire]
    change _ = 0
    simp only [wordModulus, Nat.reducePow]
    omega
  have back : (bytes4Wire w).shiftRight (Word.ofNatModulo 224) = w := by
    apply Fin.ext
    rw [shiftRight_val _ 224 (by decide), wire]
    simp only [Nat.reducePow]
    omega
  exact ⟨padded, back⟩

/-- A `bytes4` value's word, `w` below `2^32`, is sent shifted up by 224 bits: a clean head word
that reads as `w`. -/
theorem Bytes4Decode.read_bytes4 {s : Evm.State} {ptr off : Word} {i : Nat} {w : Word}
    (pos : ptr.val + off.val = i) (word : wordAt s i = bytes4Wire w) (clean : Bytes4Clean w) :
    Bytes4Decode.read s ptr off = (.ok (bytes4Value w), s) := by
  rw [Bytes4Decode.read_word pos word (Bytes4Clean.wire clean).1, (Bytes4Clean.wire clean).2]
  rfl

/-! `uint256`'s and `address`'s decode nodes in the reads form. -/

solcore_data UintRead.type : TypeSystem.Ty := uintTy
solcore_data AddressRead.type : TypeSystem.Ty := addressTy
solcore_data UintRead.member : TraitEvidence := UintDecode.member
solcore_data AddressRead.member : TraitEvidence := AddressDecode.member
noncomputable abbrev UintRead.read : DecodeRead := UintDecode.read
noncomputable abbrev AddressRead.read : DecodeRead := AddressDecode.read
abbrev UintRead.fits : Evm.State → Word → Word → Prop := UintDecode.fits
abbrev AddressRead.fits : Evm.State → Word → Word → Prop := AddressDecode.fits

@[solcore_law] theorem UintRead.reads {p : Program} (ext : Sol.Std.program.Extends p) (ptr off : Word)
    (h : Heap) (fits : UintRead.fits h.evm ptr off) :
    CallOutcome (invokeBody p (UintDecode.body p) UintDecode.evidence [decoderValue UintRead.type ptr, .word off]) h
      (UintRead.read h.evm ptr off).1 (UintRead.read h.evm ptr off).2 := UintDecode.reads ext ptr off h fits

@[solcore_law] theorem AddressRead.reads {p : Program} (ext : Sol.Std.program.Extends p) (ptr off : Word)
    (h : Heap) (fits : AddressRead.fits h.evm ptr off) :
    CallOutcome (invokeBody p (AddressDecode.body p) AddressDecode.evidence
        [decoderValue AddressRead.type ptr, .word off]) h
      (AddressRead.read h.evm ptr off).1 (AddressRead.read h.evm ptr off).2 := AddressDecode.reads ext ptr off h fits

theorem UintRead.ok_state {s : Evm.State} {ptr off : Word} {x : Value} {t : Evm.State}
    (e : UintRead.read s ptr off = (.ok x, t)) : t = s := staticRead_ok e

theorem AddressRead.ok_state {s : Evm.State} {ptr off : Word} {x : Value} {t : Evm.State}
    (e : AddressRead.read s ptr off = (.ok x, t)) : t = s := staticRead_ok e

theorem UintRead.fits_at {s : Evm.State} {ptr off : Word} {i : Nat}
    (pos : ptr.val + off.val = i) (bound : i + 32 ≤ (Evm.calldatasize s).val) : UintRead.fits s ptr off := by
  subst pos
  exact bound

theorem AddressRead.fits_at {s : Evm.State} {ptr off : Word} {i : Nat}
    (pos : ptr.val + off.val = i) (bound : i + 32 ≤ (Evm.calldatasize s).val) : AddressRead.fits s ptr off := by
  subst pos
  exact bound

theorem UintRead.read_raw {s : Evm.State} {ptr off : Word} {i : Nat} (pos : ptr.val + off.val = i) :
    UintRead.read s ptr off = (.ok (uintValue (wordAt s i)), s) := by
  subst pos
  rfl

theorem UintRead.read_word {s : Evm.State} {ptr off : Word} {i : Nat} {w : Word}
    (pos : ptr.val + off.val = i) (word : wordAt s i = w) : UintRead.read s ptr off = (.ok (uintValue w), s) := by
  subst word
  exact UintRead.read_raw pos

theorem AddressRead.read_clean {s : Evm.State} {ptr off : Word} {i : Nat}
    (pos : ptr.val + off.val = i) (clean : AddressClean (wordAt s i)) :
    AddressRead.read s ptr off = (.ok (addressValue (wordAt s i)), s) := by
  subst pos
  have lt := (addressClean_iff _).mp clean
  simp only [AddressRead.read, AddressDecode.read, staticRead, FlatArgs.read_address, ite_eq_left lt,
    decodedResult, decodedState, Option.isSome, ite_true]

theorem AddressRead.read_dirty {s : Evm.State} {ptr off : Word} {i : Nat}
    (pos : ptr.val + off.val = i) (dirty : ¬ AddressClean (wordAt s i)) :
    AddressRead.read s ptr off = (selectorFault dirtyAddressSelector, selectorState dirtyAddressSelector s) := by
  subst pos
  have ge : ¬ (wordAt s (ptr.val + off.val)).val < 2 ^ 160 := fun lt => dirty ((addressClean_iff _).mpr lt)
  simp only [AddressRead.read, AddressDecode.read, staticRead, FlatArgs.read_address, ite_eq_right ge,
    decodedResult, decodedState, Option.isSome, Bool.false_eq_true, ite_false]

theorem AddressRead.read_word {s : Evm.State} {ptr off : Word} {i : Nat} {w : Word}
    (pos : ptr.val + off.val = i) (word : wordAt s i = w) (clean : AddressClean w) :
    AddressRead.read s ptr off = (.ok (addressValue w), s) := by
  subst word
  exact AddressRead.read_clean pos clean

/-! The widths of `std.unsigned` and `std.signed`. -/

open Widths in
run_cmd do
  let w32 ← `(Word.ofNatModulo 32)
  let widths : List Width := ([8, 16, 32, 64, 128].map fun bits => { bits, signed := false }) ++
    ([8, 16, 32, 64, 128, 256].map fun bits => { bits, signed := true })
  for w in widths do
    let t := w.ty
    let ty ← w.tyTerm
    let wide := w.bits == 256
    let x := mkIdent `x
    -- What `encodeInto` stores: the masked word, its sign extension, or the word at `int256`.
    let stored ← if !w.signed then `(($x).bitAnd $(w.max))
      else if wide then `($x) else `(($(← w.index)).signExtend $x)
    -- The decode node.
    let decode := w.label "Decode"
    elabCommand (← `(solcore_data $(suffixed decode "member") : TraitEvidence :=
      implEvidence $(suffixed (w.impl s!"ABIDecode<ABIDecoder({t},$0),{t}>") "signature")
        [calldataReaderTy] [readerMember]))
    if wide then
      elabCommand (← `(solcore_abi_word_read $decode at $ty giving $(w.value)))
    else
      elabCommand (← `(solcore_abi_word_read $decode at $ty checking $(w.clean) reverting dirtyInteger
        giving $(w.value)))
    -- `ABIAttribs`: one static word; `UNHead.law` and `UNStatic.law` give its `headSize` and
    -- `isStatic`.
    abiAttribsNode (w.label "Attribs") (w.impl s!"ABIAttribs<{t}>") ty (← `([])) (← `([])) w32 (← `(true))
      (head := false) (static? := false) (leaf := true)
    -- `MethodFields` over the width's `SigString`.
    elabCommand (← `(solcore_fields_leaf $(w.label "Sig") as $(nameOf s!"Fields{w.short}")))
    -- `encodeInto`: its evidence and its law when the word does not fit in memory.
    let into := w.label "Into"
    elabCommand (← `(solcore_data $(suffixed into "member") : TraitEvidence :=
      implEvidence $(suffixed (w.impl s!"ABIEncode<{t}>") "signature") [] []))
    let unfold ← if w.signed then `(tactic| skip) else `(tactic| simp only [$(w.max):ident] at store)
    elabCommand (← `(@[solcore_law] theorem $(suffixed into "invalid") {p : Program}
        (ext : Sol.Std.program.Extends p) ($x base off : Word) (tail : Value) (h : Heap)
        (bad : ¬ (base.add off).val + 32 ≤ wordModulus) :
        CallOutcome (invokeBody p ($(suffixed into "body") p) [] [$(w.value) $x, .word base, .word off, tail]) h
          (.error (.fault (.halted .invalid))) h.evm := by
      have store (h : Heap) := mstore_invalid ext (base.add off) $stored h bad
      $unfold:tactic
      solcore_run $into:ident [$(← simpArgs (if w.signed then #[] else #[w.max])),*]))
    -- The encode node, and `abi_encode` at the width.
    elabCommand (← `(solcore_abi_encode_word $(w.label "Enc") from $(w.label "Attribs") by $into
      $(w.law "Into") for Word as $(w.value) with (fun $x:ident => $stored)))
    elabCommand (← `(solcore_abi_word_encoding $(nameOf s!"Encode{w.short}") at $ty with $(w.label "Attribs")
      by $into $(w.law "Into"), $(suffixed into "invalid") at ($x : Word) giving ($(w.value) $x) storing $stored
      named $(nameOf s!"abiEncode{w.short}_all"), $(nameOf s!"abiEncode{w.short}_law")))

/-! `abi_encode` at `bytes4` and `bytes32`. -/

solcore_abi_word_encoding EncodeBytes4 at bytes4Ty with Bytes4Attribs
  by Bytes4Into bytes4EncodeInto_law, bytes4EncodeInto_invalid at (w : Word) giving (bytes4Value w)
  storing (bytes4Wire w) named abiEncodeBytes4_all, abiEncodeBytes4_law
solcore_abi_word_encoding EncodeBytes32 at abiBytes32Ty with Bytes32Attribs
  by Bytes32Into bytes32EncodeInto_law, bytes32EncodeInto_invalid at (w : Word) giving (bytes32Value w)
  storing w named abiEncodeBytes32_all, abiEncodeBytes32_law

end Solcore.Prove.StdLaws
