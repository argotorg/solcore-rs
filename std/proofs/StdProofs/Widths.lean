import StdProofs.ABI.Decode
import StdProofs.ABI.Encode
import StdProofs.ABI.Heads
import StdProofs.Signatures
import StdProofs.Storage
import StdProofs.Base.Words

/-! What the width commands of `Unsigned` and `Signed` share. A width of `std.unsigned` (`uint8`
to `uint128`) or `std.signed` (`int8` to `int256`) is a struct over one word, so its laws differ
from another width's only in names, a mask or a sign-extension index.

- `Width` names what a width's commands declare: its type `uintN` or `intN`, its value `uNValue`
  or `iNValue`, its clean-word premise `UNClean` or `INClean`, its preparations `UN…` or `IN…`,
  and their laws `UN….law` or `IN….law`, each a member of its preparation's label.
- `amounts` lists std's shift-amount types, by which a width's `<<` and `>>` each have a law.
- `solcore_word_struct_laws` proves the laws that a one-word struct has the same way at every
  width: its signature spelling, its ABI attributes, `encodeInto`, the calldata `decode`, and its
  storage impls.
- `solcore_from_integer_laws` proves a width's `Int.fromInteger`, which a literal at a type
  parameter runs when the parameter is the width; a literal written at the width is already the
  constant it gives. -/

namespace Solcore.Prove.StdLaws.Widths
open Lean Elab Command
open Tactic Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word wordModulus)
open UnitABI (storeAt)

/-- The identifier `s`, resolved where the generated command runs. -/
def nameOf (s : String) : Ident := mkIdent (Name.mkSimple s)
/-- The numeral `n` as a term. -/
def numeral (n : Nat) : Term := ⟨Syntax.mkNumLit (toString n)⟩
/-- `x.s`: a name that a preparation declares under its label `x` (`body`, `evidence`, …). -/
def suffixed (x : Ident) (s : String) : Ident := mkIdent (x.getId.str s)
/-- Identifiers as `simp` arguments. -/
def simpArgs (xs : Array Ident) : CommandElabM (Array (TSyntax ``Parser.Tactic.simpLemma)) :=
  xs.mapM fun x => `(Parser.Tactic.simpLemma| $x:ident)

/-- A width of `std.unsigned` or `std.signed`, `bits` wide. -/
structure Width where
  bits : Nat
  signed : Bool

namespace Width

/-- The loaded module that declares the width's type. -/
def module (w : Width) : Name := if w.signed then `Sol.Std.signed else `Sol.Std.unsigned
/-- The type's name in std: `uint16`, `int16`. -/
def ty (w : Width) : String := s!"{if w.signed then "int" else "uint"}{w.bits}"
/-- The prefix of the preparations: `U16`, `I16`. -/
def short (w : Width) : String := s!"{if w.signed then "I" else "U"}{w.bits}"
/-- The preparation `U16…`. -/
def label (w : Width) (s : String) : Ident := nameOf s!"{w.short}{s}"
/-- The law `U16….law`, a member of the preparation `U16…`. -/
def law (w : Width) (s : String) : Ident := suffixed (w.label s) "law"
/-- The value holding a word: `u16Value`, `i16Value`, and `int256Value` (`SignedBasics`) at 256. -/
def value (w : Width) : Ident :=
  if w.signed && w.bits == 256 then nameOf "int256Value" else nameOf s!"{w.short.decapitalize}Value"
/-- The clean-word premise: `U16Clean`, `I16Clean`. -/
def clean (w : Width) : Ident := nameOf s!"{w.short}Clean"
/-- An unsigned width's mask, also its largest value: `u16Max`. -/
def max (w : Width) : Ident := nameOf s!"u{w.bits}Max"
/-- An unsigned width's bound on `+`: `U16Fits`. -/
def fits (w : Width) : Ident := nameOf s!"U{w.bits}Fits"
/-- An unsigned width's mask as a numeral, `2^N - 1`. -/
def mask (w : Width) : Term := numeral (2 ^ w.bits - 1)
/-- A signed width's byte index `k` of `signextend(k, w)`, as std's bodies give it. -/
def index (w : Width) : CommandElabM Term :=
  if w.bits == 8 then `(Word.zero) else `(Word.ofNatModulo $(numeral (w.bits / 8 - 1)))
/-- The loaded type, `Sol.Std.unsigned.uint16`. -/
def decl (w : Width) : Ident := mkIdent (w.module.str w.ty)
/-- The type's id, `Sol.Std.unsigned.uint16.id`. -/
def id (w : Width) : Ident := mkIdent ((w.module.str w.ty).str "id")
/-- The checking constructor `uint16(w)`, loaded under `….function`. -/
def constructor (w : Width) : Ident := mkIdent (((w.module.str w.ty).str "function").str "definition")
/-- The impl `«impl#Trait<…>»` of the width's module. -/
def impl (w : Width) (trait : String) : Ident := mkIdent (w.module.str s!"impl#{trait}")
/-- A method's loaded definition in the impl `«impl#Trait<…>»`. -/
def method (w : Width) (trait method : String) : Ident :=
  mkIdent (((w.module.str s!"impl#{trait}").str method).str "definition")
/-- The type in the constructor form the evaluator passes to a callee. -/
def tyTerm (w : Width) : CommandElabM Term :=
  `(TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration $(w.id)))

/-- The least integer of the width: `0`, or `-2^(N-1)`. -/
def least (w : Width) : CommandElabM Term :=
  if w.signed then `(-$(numeral (2 ^ (w.bits - 1)))) else `(0)
/-- The greatest integer of the width: `2^N - 1`, or `2^(N-1) - 1`. -/
def greatest (w : Width) : Term :=
  if w.signed then numeral (2 ^ (w.bits - 1) - 1) else numeral (2 ^ w.bits - 1)

end Width

/-- `solcore_from_integer_laws uintN` (or `intN`): the width's `Int<…>.fromInteger`, prepared as
`UNFromInteger` (`INFromInteger`). Its law `UNFromInteger.law` gives the value holding
`Word.ofIntModulo n` when `n` is in the width's range; `UNFromInteger.overflow` says that outside
it the body reverts with `Panic(0x11)`, as std's `checkedIntegerWord` does. -/
syntax "solcore_from_integer_laws " ident : command

elab_rules : command
  | `(solcore_from_integer_laws $t:ident) => do
    let name := t.getId.toString
    let (signed, digits) ←
      if name.startsWith "uint" then pure (false, name.drop 4)
      else if name.startsWith "int" then pure (true, name.drop 3)
      else throwErrorAt t "expected a width of std.unsigned or std.signed"
    let some bits := digits.toNat? | throwErrorAt t "expected a width of std.unsigned or std.signed"
    let w : Width := { bits, signed }
    let label := w.label "FromInteger"
    let (lo, hi) := (← w.least, w.greatest)
    elabCommand (← `(solcore_prepare $(w.method s!"Int<{w.ty}>" "fromInteger") as $label))
    elabCommand (← `(@[solcore_law] theorem $(suffixed label "law") {p : Program}
        (ext : Sol.Std.program.Extends p) (n : Int) (h : Heap) (lower : ($lo : Int) ≤ n) (upper : n ≤ $hi) :
        CallOutcome (invokeBody p ($(suffixed label "body") p) [] [.integer n]) h
          (.ok ($(w.value) (Word.ofIntModulo n))) h.evm := by
      solcore_run $label:ident [lower, upper]))
    elabCommand (← `(@[solcore_law] theorem $(suffixed label "overflow") {p : Program}
        (ext : Sol.Std.program.Extends p) (n : Int) (h : Heap) (out : n < ($lo : Int) ∨ $hi < n) :
        CallOutcome (invokeBody p ($(suffixed label "body") p) [] [.integer n]) h
          (.error (.fault (.halted (.revert (panicBytes arithmeticCode))))) (panicState arithmeticCode h.evm) := by
      solcore_run $label:ident [out]))

/-- A shift-amount type: its label in law names, its type, its `ShiftAmount` evidence, and its
values. -/
structure Amount where
  label : String
  ty : Term
  member : Term
  value : Term

/-- std's shift-amount types: `word`, `uint256` and `uint8` to `uint128`. A width's `<<` and `>>`
by an amount call `Shl<word, A>` or `Shr<word, A>`, whose laws `solcore_shifts_by` proves as
`ShiftByA.WordShl.law` (`ShiftByWord`, `ShiftByUint`, `ShiftByU8` to `ShiftByU128`). -/
def amounts : CommandElabM (List Amount) := do
  let word := Amount.mk "Word"
    (← `(TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.builtin TypeSystem.BuiltinType.word)))
    (← `(implEvidence Sol.Std.std.«impl#ShiftAmount<word>».signature [] [])) (← `(Value.word))
  let uint := Amount.mk "Uint" (← `(uintTy))
    (← `(implEvidence Sol.Std.std.«impl#ShiftAmount<uint256>».signature [] [])) (← `(uintValue))
  let widths ← [8, 16, 32, 64, 128].mapM fun bits => do
    let w : Width := { bits, signed := false }
    return Amount.mk w.short (← w.tyTerm)
      (← `(implEvidence $(suffixed (w.impl s!"ShiftAmount<{w.ty}>") "signature") [] [])) (← `($(w.value)))
  return word :: uint :: widths

/-- `solcore_word_struct_laws T as L value v [checking C] [unfolding u] storing x => e`: the laws
of the one-word struct `T` (a loaded type such as `Sol.Std.unsigned.uint16`) that are the same at
every width, with preparations `L…` and laws `L….law`,
where `v w` is the value holding the word `w`:

- `T`'s `SigString` (`solcore_sig_leaf`), its ABI head (`solcore_abi_word_head`) and
  `ABIAttribs.isStatic`, which is `true`;
- `ABIEncode.encodeInto`, which stores `e` (a term over the word `x`) at `base + off`;
- the calldata reader (`solcore_abi_reader`) and `ABIDecode.decode`, which reads the word at
  `ptr + off`;
- `StorageSize` (one slot), the storage representation (`solcore_storage_rep`),
  `StorageType.load` and `store`, `CanWrite.write`, `CanStore.store` and `load`, and
  `StorageCopy.copySlot`.

With `checking C`, a decode and a load check the word with `T`'s constructor: they give
`guardedResult (decide (C w)) (v w) dirtyInteger`, reverting with `DirtyHigherBitsForInteger()`.
Without, they give `v w`. `unfolding u` names a constant in `e` that the body has unfolded (a
mask): the proof of `encodeInto` unfolds it too. -/
syntax "solcore_word_struct_laws " ident " as " ident &" value " ident (&" checking " ident)?
  (&" unfolding " ident)? &" storing " ident " => " term : command

elab_rules : command
  | `(solcore_word_struct_laws $decl as $label value $v $[checking $c]? $[unfolding $unfold]?
      storing $x => $stored) => do
    let .str module t := decl.getId | throwErrorAt decl "expected a loaded type"
    let L (s : String) : Ident := nameOf s!"{label.getId}{s}"
    let law (s : String) : Ident := suffixed (L s) "law"
    let impl (trait : String) : Ident := mkIdent (module.str s!"impl#{trait}")
    let method (trait m : String) : Ident := mkIdent (((module.str s!"impl#{trait}").str m).str "definition")
    let ty ← `(TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration $(mkIdent (decl.getId.str "id"))))
    let body (x : Ident) := suffixed x "body"
    let evidence (x : Ident) := suffixed x "evidence"
    let prep (x : Ident) (trait m : String) : CommandElabM Unit := do
      elabCommand (← `(solcore_prepare $(method trait m) as $x))
    let lawOf (name : String) (stmt : Term) (proof : TSyntax ``Parser.Tactic.tacticSeq) : CommandElabM Unit := do
      elabCommand (← `(@[solcore_law] theorem $(law name) {p : Program} (ext : Sol.Std.program.Extends p) :
        $stmt := by $proof))
    -- What reading the word `raw` gives, and the run that proves it: checked on each side of `C`,
    -- or returned.
    let read (raw : Term) : CommandElabM (Term × Term) := do
      match c with
      | some c => return (← `(guardedResult (decide ($c $raw)) ($v $raw) dirtyInteger),
          ← `(guardedState (decide ($c $raw)) dirtyInteger h.evm))
      | none => return (← `(.ok ($v $raw)), ← `(h.evm))
    let runRead (prepared : Ident) (raw : Term) : CommandElabM (TSyntax `tactic) := do
      match c with
      | some c => `(tactic| by_cases clean : $c $raw <;>
          solcore_run $prepared:ident [guardedResult, guardedState, $c:ident, clean])
      | none => `(tactic| solcore_run $prepared:ident)
    -- The method signature's spelling and the ABI.
    elabCommand (← `(solcore_sig_leaf $(impl s!"SigString<{t}>") as $(L "Sig") := $(Syntax.mkStrLit t):str))
    elabCommand (← `(solcore_abi_word_head $(impl s!"ABIAttribs<{t}>") as $(L "Head")))
    prep (L "Static") s!"ABIAttribs<{t}>" "isStatic"
    lawOf "Static" (← `(∀ (proxy : Value) (h : Heap), CallOutcome (invokeBody p ($(body (L "Static")) p) [] [proxy]) h
        (.ok (.bool true)) h.evm))
      (← `(tacticSeq| intro proxy h; solcore_run $(L "Static"):ident))
    prep (L "Into") s!"ABIEncode<{t}>" "encodeInto"
    let unfoldStore ← match unfold with
      | some u => `(tactic| simp only [$u:ident] at store)
      | none => `(tactic| skip)
    lawOf "Into" (← `(∀ ($x base off : Word) (tail : Value) (h : Heap), (base.add off).val + 32 ≤ wordModulus →
        CallOutcome (invokeBody p ($(body (L "Into")) p) [] [$v $x, .word base, .word off, tail]) h
          (.ok tail) (storeAt h.evm (base.add off).val $stored)))
      (← `(tacticSeq|
        intro $x base off tail h fits
        have store (h : Heap) := mstore_law ext (base.add off) $stored h fits
        $unfoldStore:tactic
        solcore_run $(L "Into"):ident [$(← simpArgs unfold.toArray),*]))
    elabCommand (← `(solcore_abi_reader $ty as $(L "Reader")))
    elabCommand (← `(solcore_prepare $(method s!"ABIDecode<ABIDecoder({t},$0),{t}>" "decode") as $(L "Decode")
      at [calldataReaderTy] with evidenceDictionary [readerMember]))
    let (r, s) ← read (← `(wordAt h.evm (ptr.val + off.val)))
    let loaded ← `(Evm.calldataload (ptr.add off) h.evm)
    lawOf "Decode" (← `(∀ (ptr off : Word) (h : Heap), ptr.val + off.val + 32 ≤ (Evm.calldatasize h.evm).val →
        CallOutcome (invokeBody p ($(body (L "Decode")) p) $(evidence (L "Decode")) [decoderValue $ty ptr, .word off]) h
          $r $s))
      (← `(tacticSeq|
        intro ptr off h bound
        obtain ⟨a, b⟩ := wordRead_fits bound
        have step (cells : List Cell) := $(suffixed (L "Reader") "advance") ext ptr off ⟨cells, h.evm⟩ a
        have get (cells : List Cell) := $(suffixed (L "Reader") "read") ext (ptr.add off) ⟨cells, h.evm⟩ b
        have atWord : wordAt h.evm (ptr.val + off.val) = $loaded := rfl
        rw [atWord]
        $(← runRead (L "Decode") loaded):tactic))
    -- Storage.
    prep (L "Size") s!"StorageSize<{t}>" "size"
    lawOf "Size" (← `(∀ (proxy : Value) (h : Heap), CallOutcome (invokeBody p ($(body (L "Size")) p) [] [proxy]) h
        (.ok (.word (Word.ofNatModulo 1))) h.evm))
      (← `(tacticSeq| intro proxy h; solcore_run $(L "Size"):ident))
    elabCommand (← `(solcore_storage_rep at $ty as $(L "RepStored")))
    let slot ← `(h.evm.storage k)
    let (r, s) ← read slot
    prep (L "TypeLoad") s!"StorageType<{t}>" "load"
    lawOf "TypeLoad" (← `(∀ (k : Word) (h : Heap),
        CallOutcome (invokeBody p ($(body (L "TypeLoad")) p) [] [.word k]) h $r $s))
      (← `(tacticSeq| intro k h; $(← runRead (L "TypeLoad") slot):tactic))
    prep (L "TypeStore") s!"StorageType<{t}>" "store"
    lawOf "TypeStore" (← `(∀ (k x : Word) (h : Heap),
        CallOutcome (invokeBody p ($(body (L "TypeStore")) p) [] [.word k, $v x]) h (.ok .unit) (Evm.sstore k x h.evm)))
      (← `(tacticSeq| intro k x h; solcore_run $(L "TypeStore"):ident))
    prep (L "Write") s!"CanWrite<storage({t}),{t}>" "write"
    lawOf "Write" (← `(∀ (k x : Word) (h : Heap),
        CallOutcome (invokeBody p ($(body (L "Write")) p) [] [storedAt $ty k, $v x]) h (.ok .unit) (Evm.sstore k x h.evm)))
      (← `(tacticSeq| intro k x h; solcore_run $(L "Write"):ident))
    let writeMember ← `(implEvidence $(suffixed (impl s!"CanWrite<storage({t}),{t}>") "signature") [] [])
    elabCommand (← `(solcore_prepare $(method s!"CanStore<storage({t}),{t}>" "store") as $(L "Store")
      with evidenceDictionary [$writeMember]))
    lawOf "Store" (← `(∀ (k x : Word) (h : Heap),
        CallOutcome (invokeBody p ($(body (L "Store")) p) $(evidence (L "Store")) [storedAt $ty k, $v x]) h
          (.ok .unit) (Evm.sstore k x h.evm)))
      (← `(tacticSeq| intro k x h; solcore_run $(L "Store"):ident))
    prep (L "Load") s!"CanStore<storage({t}),{t}>" "load"
    lawOf "Load" (← `(∀ (k : Word) (h : Heap),
        CallOutcome (invokeBody p ($(body (L "Load")) p) [] [storedAt $ty k]) h $r $s))
      (← `(tacticSeq| intro k h; $(← runRead (L "Load") slot):tactic))
    prep (L "Copy") s!"StorageCopy<{t}>" "copySlot"
    lawOf "Copy" (← `(∀ (d s : Word) (h : Heap),
        CallOutcome (invokeBody p ($(body (L "Copy")) p) [] [storedAt $ty d, storedAt $ty s]) h
          (.ok .unit) (Evm.sstore d (h.evm.storage s) h.evm)))
      (← `(tacticSeq| intro d s h; solcore_run $(L "Copy"):ident))

end Solcore.Prove.StdLaws.Widths
