import StdProofs.ABI.Attribs
import StdProofs.ABI.Readers
import StdProofs.ConcatBytes32
import StdProofs.MessageReverts
import StdProofs.Memory
import Solcore.Prove.Project.Entry.Prepare

/-! `ABIEncode.encodeInto` (`Sol.Std.std.«impl#ABIEncode<($0,$1)>».encodeInto`,
`Sol.Std.std.«impl#ABIEncode<ABITuple($0)>».encodeInto`,
`Sol.Std.dispatch.«impl#ABIEncode<TupleValue($0)>».encodeInto`) composed at pairs, `ABITuple` and
dispatch's `TupleValue`, over one-word leaves, std's default raw-word encoder
(`Sol.Std.std.«impl#ABIEncode<$0>#1».encodeInto` at `word` and `byte`) and `memory<string>` and
`memory<bytes>` (`Sol.Std.std.«impl#ABIEncode<memory(string)>».encodeInto`,
`Sol.Std.std.«impl#ABIEncode<memory(bytes)>».encodeInto`, `Sol.Std.std.encodeIntoFromBytesLike`).

An encode node `L` names: `L.Val`, the Lean values it encodes; `L.value`, their source values;
`L.run x base offset tail s`, the new tail and the state after encoding `x` with its head at
`base + offset` and its tail from `tail`; `L.fits`, the premise under which every write lands; and,
from its attribs node, `L.type`, `L.attrs`, `L.width` and `L.static`. `L.law` states `encodeInto`'s
outcome. Every node keeps storage (`L.storage`). A static node names the words it writes in order
(`L.words`) and proves `WritesWords` for them (`L.writes`).

The leaves are std's one-word encoders and `()`. A pair writes its head through the element
view (`ABIElementEncode<ABIElement<a>, a>`: std's default, the head's own encoder, or at a pair head
its `ABITuple`), then its right part at the element's head width, threading the tail. An `ABITuple` of static content is its content in
place; of dynamic content it writes the offset `tail - base` at its head and encodes the content at
`tail`, whose own tail starts after the content's head. A `TupleValue` is its `ABITuple`. -/

namespace Solcore.Prove.StdLaws
open Lean Elab Command
open Frontend SourceInference SourceSemantics Dynamic Eval UnitABI
open Core (Word wordModulus)
open Tactic (implEvidence evidenceDictionary nominalWord storageRef)

-- `TupleValue(v)` at the content type `t`.
solcore_data tupleValueValue : TypeSystem.Ty → Value → Value := fun t v =>
  .constructed ⟨⟨Sol.Std.dispatch.TupleValue.id, 0⟩, [(⟨Sol.Std.dispatch.TupleValue.id, 0⟩, t)], [t],
    TypeSystem.Ty.nominal Sol.Std.dispatch.TupleValue.id [t]⟩ [v]

open Solcore.Prove.Project.Entry (field)

/-- An encode node at one value, and the premise under which its writes land. -/
abbrev EncodeRun := Word → Word → Word → Evm.State → Word × Evm.State
abbrev EncodeFits := Word → Word → Word → Evm.State → Prop

/-- With room for the head, a static encoder fits and keeps the tail. A read through the
head gives the bytes just before it followed by its words. The offset stays representable
even at the end of the head, where a pair may still encode `()`. -/
def WritesWords (run : EncodeRun) (fits : EncodeFits) (ws : List Word) : Prop :=
  ∀ (base off tail : Word) (s : Evm.State),
    off.val + 32 * ws.length < wordModulus →
    base.val + off.val + 32 * ws.length ≤ wordModulus →
    fits base off tail s ∧ (run base off tail s).1 = tail ∧
      ∀ (start n : Nat), start + n = base.val + off.val →
        Evm.readBytes (run base off tail s).2.memory start (n + 32 * ws.length) =
          Evm.readBytes s.memory start n ++ ws.flatMap Evm.wordBytes

theorem WritesWords.word (w : Word) :
    WritesWords (fun base off tail s => (tail, storeAt s (base.add off).val w))
      (fun base off _ _ => (base.add off).val + 32 ≤ wordModulus) [w] := by
  intro base off tail s _ room
  change base.val + off.val + 32 ≤ wordModulus at room
  have addr := cursor_add_val base off (by omega)
  refine ⟨?_, rfl, ?_⟩
  · change (base.add off).val + 32 ≤ wordModulus
    rw [addr]
    exact room
  · intro start n head
    change Evm.readBytes (Evm.writeWord s.memory (base.add off).val w) start (n + 32) =
      Evm.readBytes s.memory start n ++ [w].flatMap Evm.wordBytes
    rw [addr, ← head, readBytes_split, Evm.readBytes_writeWord_disjoint _ _ _ _ _ (.inl (Nat.le_refl _)),
      readBytes_writeWord, List.flatMap_cons, List.flatMap_nil, List.append_nil]

/-- The right encoder reads back the left encoder's head as part of its prefix. -/
theorem WritesWords.pair {a b : EncodeRun} {fa fb : EncodeFits} {xs ys : List Word}
    (left : WritesWords a fa xs) (right : WritesWords b fb ys) (width : Word)
    (size : width.val = 32 * xs.length) :
    WritesWords (fun base off tail s =>
        let r := a base off tail s
        b base (off.add width) r.1 r.2)
      (fun base off tail s => fa base off tail s ∧
        fb base (off.add width) (a base off tail s).1 (a base off tail s).2) (xs ++ ys) := by
  intro base off tail s offset room
  rw [List.length_append, Nat.mul_add] at offset room
  have step := cursor_add_val off width (by omega)
  obtain ⟨fitsA, tailA, readA⟩ := left base off tail s (by omega) (by omega)
  obtain ⟨fitsB, tailB, readB⟩ := right base (off.add width) (a base off tail s).1 (a base off tail s).2
    (by rw [step]; omega) (by rw [step]; omega)
  refine ⟨⟨fitsA, fitsB⟩, tailB.trans tailA, ?_⟩
  intro start n head
  rw [List.length_append, Nat.mul_add, ← Nat.add_assoc n, List.flatMap_append, ← List.append_assoc,
    ← readA start n head]
  exact readB start (n + 32 * xs.length) (by rw [step]; omega)

/-- The fields an encode node takes from its attribs node. -/
private def nodeAttrs (label attribs : Ident) : CommandElabM Unit := do
  elabCommand (← `(noncomputable abbrev $(field label `type) : TypeSystem.Ty := $(field attribs `type)))
  elabCommand (← `(noncomputable abbrev $(field label `attrs) : TraitEvidence := $(field attribs `member)))
  elabCommand (← `(abbrev $(field label `width) : Word := $(field attribs `width)))
  elabCommand (← `(abbrev $(field label `static) : Bool := $(field attribs `static)))

-- `()` writes nothing and returns the tail.
run_cmd nodeAttrs (mkIdent `UnitEnc) (mkIdent `UnitAttribs)

namespace UnitEnc
abbrev Val := Unit
noncomputable abbrev value (_ : Val) : Value := .unit
noncomputable abbrev member := UnitEncodeInto.member
def run (_ : Val) (_base _off tail : Word) (s : Evm.State) : Word × Evm.State := (tail, s)
def fits (_ : Val) (_ _ _ : Word) (_ : Evm.State) : Prop := True
def words (_ : Val) : List Word := []

theorem law {p : Program} (ext : Sol.Std.program.Extends p) (x : Val)
    (base off tail : Word) (h : Heap) (_ : fits x base off tail h.evm) :
    CallOutcome (invokeBody p (UnitEncodeInto.body p) [] [value x, .word base, .word off, .word tail]) h
      (.ok (.word (run x base off tail h.evm).1)) (run x base off tail h.evm).2 :=
  unitEncodeInto_law ext _ _ _ _ h

theorem storage (x : Val) (base off tail : Word) (s : Evm.State) :
    (run x base off tail s).2.storage = s.storage := Eq.refl s.storage

theorem writes (x : Val) : WritesWords (run x) (fits x) (words x) := by
  intro base off tail s _ _
  exact ⟨trivial, rfl, fun start n _ => (List.append_nil (Evm.readBytes s.memory start n)).symm⟩
end UnitEnc

/-- A one-word leaf over its attribs node: the value type, the source value, the word written, the
prepared `encodeInto` body, its law and its evidence. -/
elab "solcore_abi_encode_word " label:ident " from " attribs:ident " by " body:ident law:ident
    " for " val:term " as " value:term " with " wire:term : command => do
  nodeAttrs label attribs
  elabCommand (← `(abbrev $(field label `Val) : Type := $val))
  elabCommand (← `(noncomputable abbrev $(field label `value) : $val → Value := $value))
  elabCommand (← `(noncomputable abbrev $(field label `member) : TraitEvidence := $(field body `member)))
  elabCommand (← `(def $(field label `run) (x : $val) (base off tail : Word) (s : Evm.State) : Word × Evm.State :=
    (tail, storeAt s (base.add off).val ($wire x))))
  elabCommand (← `(def $(field label `fits) (_ : $val) (base off _ : Word) (_ : Evm.State) : Prop :=
    (base.add off).val + 32 ≤ wordModulus))
  elabCommand (← `(theorem $(field label `storage) (x : $val) (base off tail : Word) (s : Evm.State) :
      ($(field label `run) x base off tail s).2.storage = s.storage :=
    storage_storeAt s (base.add off).val _))
  elabCommand (← `(def $(field label `words) (x : $val) : List Word := [$wire x]))
  elabCommand (← `(theorem $(field label `writes) (x : $val) :
      WritesWords ($(field label `run) x) ($(field label `fits) x) ($(field label `words) x) :=
    WritesWords.word _))
  elabCommand (← `(theorem $(field label `law) {p : Program} (ext : Sol.Std.program.Extends p) (x : $val)
      (base off tail : Word) (h : Heap) (fits : $(field label `fits) x base off tail h.evm) :
      CallOutcome (invokeBody p ($(field body `body) p) $(field body `evidence)
        [$(field label `value) x, .word base, .word off, .word tail]) h
        (.ok (.word ($(field label `run) x base off tail h.evm).1)) ($(field label `run) x base off tail h.evm).2 :=
    $law ext _ base off (.word tail) h fits))

/-- Whether node `a`'s `static` reduces to `true`; it is a closed `Bool` at each instance. -/
private def staticOf (a : Ident) : CommandElabM Bool := liftTermElabM do
  let e ← Term.elabTerm (field a `static) (some (mkConst ``Bool))
  Term.synthesizeSyntheticMVarsNoPostponing
  let v ← Meta.reduce (← instantiateMVars e)
  if v.isConstOf ``Bool.true then pure true
  else if v.isConstOf ``Bool.false then pure false
  else throwError "the staticness of {a} does not reduce: {v}"

/-- An element view, a static tuple or a `TupleValue` runs its inner encoder unchanged. -/
private def inheritRun (label n : Ident) : CommandElabM Unit := do
  elabCommand (← `(theorem $(field label `storage) (x : $(field label `Val)) (base off tail : Word)
      (s : Evm.State) : ($(field label `run) x base off tail s).2.storage = s.storage :=
    $(field n `storage) x base off tail s))
  if ← staticOf n then
    elabCommand (← `(abbrev $(field label `words) := $(field n `words)))
    elabCommand (← `(theorem $(field label `writes) (x : $(field label `Val)) :
        WritesWords ($(field label `run) x) ($(field label `fits) x) ($(field label `words) x) :=
      $(field n `writes) x))

/-- The fields an element encode node `L` (`ABIElementEncode<ABIElement<t>, t>`) shares with the encode
node `n` it writes: `L.Val`, `L.value`, `L.run` and `L.fits`. Its head width `L.width` is `width`. -/
private def elementFields (label n : Ident) (width : Term) : CommandElabM Unit := do
  elabCommand (← `(abbrev $(field label `Val) : Type := $(field n `Val)))
  elabCommand (← `(noncomputable abbrev $(field label `value) := $(field n `value)))
  elabCommand (← `(abbrev $(field label `run) := $(field n `run)))
  elabCommand (← `(abbrev $(field label `fits) := $(field n `fits)))
  elabCommand (← `(abbrev $(field label `width) : Word := $width))
  inheritRun label n

/-- `encodeElement`'s law at the element encode node `L` over `n`: it writes as `n` does. -/
private def elementLaw (label n : Ident) (proof : TSyntax `tactic) : CommandElabM Unit := do
  elabCommand (← `(@[solcore_law] theorem $(field label `law) {p : Program} (ext : Sol.Std.program.Extends p)
      (proxy : Value) (x : $(field label `Val)) (base off tail : Word) (h : Heap)
      (fits : $(field label `fits) x base off tail h.evm) :
      CallOutcome (invokeBody p ($(field label `body) p) $(field label `evidence)
        [proxy, $(field label `value) x, .word base, .word off, .word tail]) h
        (.ok (.word ($(field n `run) x base off tail h.evm).1)) ($(field n `run) x base off tail h.evm).2 := by
    $proof:tactic))

/-- std's default `ABIElementEncode<ABIElement<t>, t>` over `t`'s encode node `a`: `t`'s own encoder,
at the head width `width`. -/
def abiEncodeElement (label a : Ident) (width : Term) : CommandElabM Unit := do
  let types ← `([$(field a `type)])
  let children ← `([$(field a `member)])
  elabCommand (← `(solcore_prepare Sol.Std.std.«impl#ABIElementEncode<ABIElement($0),$0>».encodeElement.definition
    as $label at $types with evidenceDictionary $children))
  elabCommand (← `(solcore_data $(field label `member) : TraitEvidence :=
    implEvidence Sol.Std.std.«impl#ABIElementEncode<ABIElement($0),$0>».signature $types $children))
  elementFields label a width
  elementLaw label a (← `(tactic| (
    have inner (cells : List Cell) := $(field a `law) ext x base off tail ⟨cells, h.evm⟩ fits
    solcore_run $label:ident)))

/-- `solcore_abi_encode_element A from H as L`: std's default element encoder over `A`'s encode node,
`H` `A`'s element attribs node. -/
elab "solcore_abi_encode_element " a:ident " from " head:ident " as " label:ident : command =>
  abiEncodeElement label a (field head `width)

/-- `solcore_abi_encode_element_pair P using T from H as L`: `ABIElementEncode<ABIElement<(a, b)>, (a, b)>`
over the pair's encode node `P`, its `ABITuple` encode node `T` and its element attribs node `H`: the
pair encodes as `ABITuple<(a, b)>`. -/
elab "solcore_abi_encode_element_pair " a:ident " using " tuple:ident " from " head:ident " as " label:ident :
    command => do
  let types ← `([$(field a `left), $(field a `right)])
  let children ← `([$(field a `attrs), $(field a `member)])
  elabCommand (← `(solcore_prepare Sol.Std.std.«impl#ABIElementEncode<ABIElement(($0,$1)),($0,$1)>».encodeElement.definition
    as $label at $types with evidenceDictionary $children))
  elabCommand (← `(solcore_data $(field label `member) : TraitEvidence :=
    implEvidence Sol.Std.std.«impl#ABIElementEncode<ABIElement(($0,$1)),($0,$1)>».signature $types $children))
  elabCommand (← `(abbrev $(field label `Val) : Type := $(field a `Val)))
  elabCommand (← `(noncomputable abbrev $(field label `value) := $(field a `value)))
  elabCommand (← `(abbrev $(field label `run) := $(field tuple `run)))
  elabCommand (← `(abbrev $(field label `fits) := $(field tuple `fits)))
  elabCommand (← `(abbrev $(field label `width) : Word := $(field head `width)))
  inheritRun label tuple
  let st ← staticOf a
  let proof ← if st then `(tactic| (
      have inner (cells : List Cell) := $(field a `law) ext x base off tail ⟨cells, h.evm⟩ fits
      have st : $(field a `static) = true := rfl
      solcore_run $label:ident [$tuple:ident, $(field tuple `run):ident, abiTupleValue, $(field tuple `Rep):ident, st]))
    else `(tactic| (
      obtain ⟨fh, fa⟩ := fits
      have store (h : Heap) := mstore_law ext (base.add off) (tail.sub base) h fh
      have inner (cells : List Cell) := $(field a `law) ext x tail Word.zero (tail.add $(field a `width))
        ⟨cells, storeAt h.evm (base.add off).val (tail.sub base)⟩ fa
      have st : $(field a `static) = false := rfl
      solcore_run $label:ident [$tuple:ident, $(field tuple `run):ident, abiTupleValue, $(field tuple `Rep):ident, st,
        Tactic.write_append, Tactic.write_append_zero]))
  elementLaw label tuple proof

/-- A pair of encode nodes over the pair's attribs node `H`: the head through its element view
(`H.Element`), by `L.Element`, std's default element encoder over `A`, or with `head E` the element
encoder `E` of a pair `A` (`solcore_abi_encode_element_pair`); then `B` past the element's head width. -/
syntax "solcore_abi_encode_pair " ident ident (&" head " ident)? " from " ident " as " ident : command

elab_rules : command
  | `(solcore_abi_encode_pair $a:ident $b:ident $[head $e?]? from $attribs:ident as $label:ident) => do
  nodeAttrs label attribs
  let e ← match e? with
    | some e => pure e
    | none =>
      let e := field label `Element
      abiEncodeElement e a (field (field attribs `Element) `width)
      pure e
  let types ← `([$(field a `type), $(field b `type)])
  let children ← `([$(field e `member), $(field (field attribs `Element) `member), $(field b `member)])
  elabCommand (← `(solcore_prepare Sol.Std.std.«impl#ABIEncode<($0,$1)>».encodeInto.definition as $label
    at $types with evidenceDictionary $children))
  elabCommand (← `(solcore_data $(field label `member) : TraitEvidence :=
    implEvidence Sol.Std.std.«impl#ABIEncode<($0,$1)>».signature $types $children))
  elabCommand (← `(noncomputable abbrev $(field label `left) : TypeSystem.Ty := $(field a `type)))
  elabCommand (← `(noncomputable abbrev $(field label `right) : TypeSystem.Ty := $(field b `type)))
  elabCommand (← `(abbrev $(field label `Val) : Type := $(field a `Val) × $(field b `Val)))
  elabCommand (← `(noncomputable def $(field label `value) (x : $(field label `Val)) : Value :=
    .product ($(field e `value) x.1) ($(field b `value) x.2)))
  elabCommand (← `(def $(field label `run) (x : $(field label `Val)) (base off tail : Word) (s : Evm.State) :
      Word × Evm.State :=
    let r := $(field e `run) x.1 base off tail s
    $(field b `run) x.2 base (off.add $(field e `width)) r.1 r.2))
  elabCommand (← `(def $(field label `fits) (x : $(field label `Val)) (base off tail : Word) (s : Evm.State) : Prop :=
    $(field e `fits) x.1 base off tail s ∧
      $(field b `fits) x.2 base (off.add $(field e `width)) ($(field e `run) x.1 base off tail s).1
        ($(field e `run) x.1 base off tail s).2))
  elabCommand (← `(theorem $(field label `storage) (x : $(field label `Val)) (base off tail : Word)
      (s : Evm.State) : ($(field label `run) x base off tail s).2.storage = s.storage :=
    ($(field b `storage) x.2 base (off.add $(field e `width)) ($(field e `run) x.1 base off tail s).1
      ($(field e `run) x.1 base off tail s).2).trans ($(field e `storage) x.1 base off tail s)))
  if ← staticOf label then
    elabCommand (← `(def $(field label `words) (x : $(field label `Val)) : List Word :=
      $(field e `words) x.1 ++ $(field b `words) x.2))
    elabCommand (← `(theorem $(field label `writes) (x : $(field label `Val)) :
        WritesWords ($(field label `run) x) ($(field label `fits) x) ($(field label `words) x) :=
      WritesWords.pair ($(field e `writes) x.1) ($(field b `writes) x.2) $(field e `width) rfl))
  elabCommand (← `(@[solcore_law] theorem $(field label `law) {p : Program} (ext : Sol.Std.program.Extends p)
      (x : $(field label `Val)) (base off tail : Word) (h : Heap) (fits : $(field label `fits) x base off tail h.evm) :
      CallOutcome (invokeBody p ($(field label `body) p) $(field label `evidence)
        [$(field label `value) x, .word base, .word off, .word tail]) h
        (.ok (.word ($(field label `run) x base off tail h.evm).1)) ($(field label `run) x base off tail h.evm).2 := by
    obtain ⟨fa, fb⟩ := fits
    have left (cells : List Cell) (proxy : Value) := $(field e `law) ext proxy x.1 base off tail ⟨cells, h.evm⟩ fa
    have right (cells : List Cell) := $(field b `law) ext x.2 base (off.add $(field e `width))
      ($(field e `run) x.1 base off tail h.evm).1 ⟨cells, ($(field e `run) x.1 base off tail h.evm).2⟩ fb
    solcore_run $label:ident [$(field label `value):ident, $(field label `run):ident]))

/-- `ABITuple<t>` over the encode node `a` of `t` and the tuple's attribs node: static content in
place, or an offset written at the head, then dynamic content encoded at `tail`. -/
elab "solcore_abi_encode_tuple " a:ident " from " attribs:ident " as " label:ident : command => do
  nodeAttrs label attribs
  let st ← staticOf a
  let types ← `([$(field a `type)])
  let children ← `([$(field a `member), $(field a `attrs)])
  elabCommand (← `(solcore_prepare Sol.Std.std.«impl#ABIEncode<ABITuple($0)>».encodeInto.definition as $label
    at $types with evidenceDictionary $children))
  elabCommand (← `(solcore_prepare Sol.Std.std.«impl#Typedef<ABITuple($0),$0>».rep.definition as $(field label `Rep)
    at $types))
  elabCommand (← `(solcore_data $(field label `member) : TraitEvidence :=
    implEvidence Sol.Std.std.«impl#ABIEncode<ABITuple($0)>».signature $types $children))
  elabCommand (← `(abbrev $(field label `Val) : Type := $(field a `Val)))
  elabCommand (← `(noncomputable def $(field label `value) (x : $(field label `Val)) : Value :=
    abiTupleValue $(field a `type) ($(field a `value) x)))
  if st then
    elabCommand (← `(def $(field label `run) (x : $(field label `Val)) (base off tail : Word) (s : Evm.State) :
        Word × Evm.State := $(field a `run) x base off tail s))
    elabCommand (← `(def $(field label `fits) (x : $(field label `Val)) (base off tail : Word) (s : Evm.State) : Prop :=
        $(field a `fits) x base off tail s))
    inheritRun label a
    elabCommand (← `(@[solcore_law] theorem $(field label `law) {p : Program} (ext : Sol.Std.program.Extends p)
        (x : $(field label `Val)) (base off tail : Word) (h : Heap) (fits : $(field label `fits) x base off tail h.evm) :
        CallOutcome (invokeBody p ($(field label `body) p) $(field label `evidence)
          [$(field label `value) x, .word base, .word off, .word tail]) h
          (.ok (.word ($(field label `run) x base off tail h.evm).1)) ($(field label `run) x base off tail h.evm).2 := by
      have inner (cells : List Cell) := $(field a `law) ext x base off tail ⟨cells, h.evm⟩ fits
      have st : $(field a `static) = true := rfl
      solcore_run $label:ident [$(field label `value):ident, $(field label `run):ident, abiTupleValue,
        $(field label `Rep):ident, st]))
  else
    elabCommand (← `(def $(field label `run) (x : $(field label `Val)) (base off tail : Word) (s : Evm.State) :
        Word × Evm.State :=
      $(field a `run) x tail Word.zero (tail.add $(field a `width)) (storeAt s (base.add off).val (tail.sub base))))
    elabCommand (← `(def $(field label `fits) (x : $(field label `Val)) (base off tail : Word) (s : Evm.State) : Prop :=
        (base.add off).val + 32 ≤ wordModulus ∧
          $(field a `fits) x tail Word.zero (tail.add $(field a `width)) (storeAt s (base.add off).val (tail.sub base))))
    elabCommand (← `(theorem $(field label `storage) (x : $(field label `Val)) (base off tail : Word)
        (s : Evm.State) : ($(field label `run) x base off tail s).2.storage = s.storage :=
      ($(field a `storage) x tail Word.zero (tail.add $(field a `width))
        (storeAt s (base.add off).val (tail.sub base))).trans
          (storage_storeAt s (base.add off).val (tail.sub base))))
    elabCommand (← `(@[solcore_law] theorem $(field label `law) {p : Program} (ext : Sol.Std.program.Extends p)
        (x : $(field label `Val)) (base off tail : Word) (h : Heap) (fits : $(field label `fits) x base off tail h.evm) :
        CallOutcome (invokeBody p ($(field label `body) p) $(field label `evidence)
          [$(field label `value) x, .word base, .word off, .word tail]) h
          (.ok (.word ($(field label `run) x base off tail h.evm).1)) ($(field label `run) x base off tail h.evm).2 := by
      obtain ⟨fh, fa⟩ := fits
      have store (h : Heap) := mstore_law ext (base.add off) (tail.sub base) h fh
      have inner (cells : List Cell) := $(field a `law) ext x tail Word.zero (tail.add $(field a `width))
        ⟨cells, storeAt h.evm (base.add off).val (tail.sub base)⟩ fa
      have st : $(field a `static) = false := rfl
      solcore_run $label:ident [$(field label `value):ident, $(field label `run):ident, abiTupleValue,
        $(field label `Rep):ident, st, Tactic.write_append, Tactic.write_append_zero]))

/-- dispatch's `TupleValue<t>`: its `ABITuple` node `tuple`, over `TupleValue`'s attribs node. The
proof opens `tuple`'s body, which dispatch's impl selects without a dictionary. -/
elab "solcore_abi_encode_tuple_value " a:ident " using " tuple:ident " from " attribs:ident " as " label:ident :
    command => do
  nodeAttrs label attribs
  let st ← staticOf a
  let types ← `([$(field a `type)])
  let children ← `([$(field a `attrs), $(field a `member)])
  elabCommand (← `(solcore_prepare Sol.Std.dispatch.«impl#ABIEncode<TupleValue($0)>».encodeInto.definition as $label
    at $types with evidenceDictionary $children))
  elabCommand (← `(solcore_data $(field label `member) : TraitEvidence :=
    implEvidence Sol.Std.dispatch.«impl#ABIEncode<TupleValue($0)>».signature $types $children))
  elabCommand (← `(abbrev $(field label `Val) : Type := $(field a `Val)))
  elabCommand (← `(noncomputable def $(field label `value) (x : $(field label `Val)) : Value :=
    tupleValueValue $(field a `type) ($(field a `value) x)))
  elabCommand (← `(abbrev $(field label `run) := $(field tuple `run)))
  elabCommand (← `(abbrev $(field label `fits) := $(field tuple `fits)))
  inheritRun label tuple
  let proof ← if st then `(tactic| (
      have inner (cells : List Cell) := $(field a `law) ext x base off tail ⟨cells, h.evm⟩ fits
      have st : $(field a `static) = true := rfl
      solcore_run $label:ident [$(field label `value):ident, tupleValueValue, $tuple:ident, $(field tuple `run):ident,
        abiTupleValue, $(field tuple `Rep):ident, st]))
    else `(tactic| (
      obtain ⟨fh, fa⟩ := fits
      have store (h : Heap) := mstore_law ext (base.add off) (tail.sub base) h fh
      have inner (cells : List Cell) := $(field a `law) ext x tail Word.zero (tail.add $(field a `width))
        ⟨cells, storeAt h.evm (base.add off).val (tail.sub base)⟩ fa
      have st : $(field a `static) = false := rfl
      solcore_run $label:ident [$(field label `value):ident, tupleValueValue, $tuple:ident, $(field tuple `run):ident,
        abiTupleValue, $(field tuple `Rep):ident, st, Tactic.write_append, Tactic.write_append_zero]))
  elabCommand (← `(@[solcore_law] theorem $(field label `law) {p : Program} (ext : Sol.Std.program.Extends p)
      (x : $(field label `Val)) (base off tail : Word) (h : Heap) (fits : $(field label `fits) x base off tail h.evm) :
      CallOutcome (invokeBody p ($(field label `body) p) $(field label `evidence)
        [$(field label `value) x, .word base, .word off, .word tail]) h
        (.ok (.word ($(field label `run) x base off tail h.evm).1)) ($(field label `run) x base off tail h.evm).2 := by
    $proof:tactic))

/-! `memory<string>` and `memory<bytes>`: `encodeIntoFromBytesLike` reads the length, writes the
offset word at the head, then copies `length + 32` bytes, a sum in word arithmetic, from the source
to `tail` with MCOPY. `zeroize_memory` fills the padding by CALLDATACOPY from `calldatasize`. -/

/-- `round_up_to_mul_of_32`: `(v + 31) & ~31`. -/
def roundUp32 (v : Word) : Word := (v.add (Word.ofNatModulo 31)).bitAnd (Word.ofNatModulo 31).bitNot

solcore_prepare Sol.Std.std.encodeIntoFromBytesLike.definition as BytesLikeInto

/-- `encodeIntoFromBytesLike src base off tail`: the new tail and state. -/
def bytesLikeRun (src base off tail : Word) (s : Evm.State) : Word × Evm.State :=
  let total := (Evm.readWord s.memory src.val).add (Word.ofNatModulo 32)
  let rounded := roundUp32 total
  let s1 := storeAt (grow s (src.val + 32)) (base.add off).val (tail.sub base)
  let s2 := nextState (Evm.mcopy tail src total s1) s1
  (tail.add rounded, nextState (Evm.calldatacopy (tail.add total) (Evm.calldatasize s2) (rounded.sub total) s2) s2)

/-- Every range `encodeIntoFromBytesLike` touches lies below `2^256`. -/
def bytesLikeFits (src base off tail : Word) (s : Evm.State) : Prop :=
  let total := (Evm.readWord s.memory src.val).add (Word.ofNatModulo 32)
  src.val + 32 ≤ wordModulus ∧ (base.add off).val + 32 ≤ wordModulus ∧
    max tail.val src.val + total.val ≤ wordModulus ∧
    (tail.add total).val + ((roundUp32 total).sub total).val ≤ wordModulus

/-- A copy changes only memory, including when the range is empty or the step halts. -/
private theorem storage_copy (s : Evm.State) (off size dst : Nat) (bs : Evm.Bytes) :
    (nextState (Evm.withMemory off size s fun t =>
      .next none { t with memory := Evm.writeBytes t.memory dst bs }) s).storage = s.storage := by
  unfold Evm.withMemory
  split
  · exact Eq.refl s.storage
  · split
    · exact storage_after_grow s (off + size)
    · exact Eq.refl s.storage

private theorem storage_mcopy (dst src size : Word) (s : Evm.State) :
    (nextState (Evm.mcopy dst src size s) s).storage = s.storage :=
  storage_copy s (max dst.val src.val) size.val dst.val (Evm.readBytes s.memory src.val size.val)

private theorem storage_calldatacopy (dst src size : Word) (s : Evm.State) :
    (nextState (Evm.calldatacopy dst src size s) s).storage = s.storage :=
  storage_copy s dst.val size.val dst.val (copySlice s.call.calldata src.val size.val)

theorem storage_bytesLikeRun (src base off tail : Word) (s : Evm.State) :
    (bytesLikeRun src base off tail s).2.storage = s.storage := by
  unfold bytesLikeRun
  dsimp only
  rw [storage_calldatacopy, storage_mcopy, storage_storeAt, storage_after_grow]

section
variable {p : Program} (ext : Sol.Std.program.Extends p)
include ext

theorem bytesLikeMcopy_law (a b c : Word) (h : Heap) (fits : max a.val b.val + c.val ≤ wordModulus) :
    CallOutcome (applyFunction p OpMcopy.instantiation [] [.word a, .word b, .word c]) h
      (.ok .unit) (nextState (Evm.mcopy a b c h.evm) h.evm) := by
  obtain ⟨t, step⟩ := mcopy_next a b c h.evm fits
  rw [nextState_of step]
  solcore_opcode OpMcopy fuel 0 [step]

/-- `zeroize_memory d n`: CALLDATACOPY of `n` bytes from `calldatasize`, which reads zeros when
calldata is shorter than `2^256` bytes. -/
theorem bytesLikeZero_law (d n : Word) (h : Heap) (fits : d.val + n.val ≤ wordModulus) :
    CallOutcome (applyFunction p ZeroizeMemory.instantiation [] [.word d, .word n]) h
      (.ok .unit) (nextState (Evm.calldatacopy d (Evm.calldatasize h.evm) n h.evm) h.evm) := by
  have zero (cells : List Cell) : CallOutcome (applyFunction p OpCalldatacopy.instantiation []
      [.word d, .word (Evm.calldatasize h.evm), .word n]) ⟨cells, h.evm⟩
      (.ok .unit) (nextState (Evm.calldatacopy d (Evm.calldatasize h.evm) n h.evm) h.evm) := by
    obtain ⟨t, step⟩ := calldatacopy_next d (Evm.calldatasize h.evm) n h.evm fits
    rw [nextState_of step]
    solcore_opcode OpCalldatacopy fuel 0 [step]
  solcore_run ZeroizeMemory

@[solcore_law] theorem bytesLikeInto_law (src base off tail : Word) (h : Heap)
    (fits : bytesLikeFits src base off tail h.evm) :
    CallOutcome (applyFunction p BytesLikeInto.instantiation [] [.word src, .word base, .word off, .word tail]) h
      (.ok (.word (bytesLikeRun src base off tail h.evm).1)) (bytesLikeRun src base off tail h.evm).2 := by
  obtain ⟨fs, fh, fc, fz⟩ := fits
  have load (h : Heap) := mload_law ext src h fs
  have store (h : Heap) := mstore_law ext (base.add off) (tail.sub base) h fh
  have copy (cells : List Cell) (s : Evm.State) := bytesLikeMcopy_law ext tail src
    ((Evm.readWord h.evm.memory src.val).add (Word.ofNatModulo 32)) ⟨cells, s⟩ fc
  have zero (cells : List Cell) (s : Evm.State) := bytesLikeZero_law ext
    (tail.add ((Evm.readWord h.evm.memory src.val).add (Word.ofNatModulo 32)))
    ((roundUp32 ((Evm.readWord h.evm.memory src.val).add (Word.ofNatModulo 32))).sub
      ((Evm.readWord h.evm.memory src.val).add (Word.ofNatModulo 32))) ⟨cells, s⟩ fz
  simp only [roundUp32] at zero
  solcore_run BytesLikeInto [RoundUp32, bytesLikeRun, roundUp32]

end

/-- `memory<string>` or `memory<bytes>` over its attribs node, by its prepared `encodeInto` and the
value form its `Typedef.rep` law reads. -/
elab "solcore_abi_encode_bytes_like " label:ident " from " attribs:ident " by " body:ident " as " value:term :
    command => do
  nodeAttrs label attribs
  elabCommand (← `(abbrev $(field label `Val) : Type := Word))
  elabCommand (← `(noncomputable abbrev $(field label `value) : Word → Value := $value))
  elabCommand (← `(noncomputable abbrev $(field label `member) : TraitEvidence := $(field body `member)))
  elabCommand (← `(abbrev $(field label `run) := bytesLikeRun))
  elabCommand (← `(abbrev $(field label `fits) := bytesLikeFits))
  elabCommand (← `(theorem $(field label `storage) (x base off tail : Word) (s : Evm.State) :
      ($(field label `run) x base off tail s).2.storage = s.storage :=
    storage_bytesLikeRun x base off tail s))
  elabCommand (← `(@[solcore_law] theorem $(field label `law) {p : Program} (ext : Sol.Std.program.Extends p)
      (x : Word) (base off tail : Word) (h : Heap) (fits : $(field label `fits) x base off tail h.evm) :
      CallOutcome (invokeBody p ($(field body `body) p) [] [$(field label `value) x, .word base, .word off, .word tail]) h
        (.ok (.word ($(field label `run) x base off tail h.evm).1)) ($(field label `run) x base off tail h.evm).2 := by
    have inner (cells : List Cell) := bytesLikeInto_law ext x base off tail ⟨cells, h.evm⟩ fits
    solcore_run $body:ident))

solcore_prepare Sol.Std.std.«impl#ABIEncode<memory(string)>».encodeInto.definition as MemoryStringInto
solcore_prepare Sol.Std.std.«impl#ABIEncode<memory(bytes)>».encodeInto.definition as MemoryBytesInto
solcore_data MemoryStringInto.member : TraitEvidence :=
  implEvidence Sol.Std.std.«impl#ABIEncode<memory(string)>».signature [] []
solcore_data MemoryBytesInto.member : TraitEvidence :=
  implEvidence Sol.Std.std.«impl#ABIEncode<memory(bytes)>».signature [] []

/-! std's default `ABIEncode<t>` for a raw ABI word: at `word` (its identity `Typedef`) and `byte`. -/

solcore_prepare Sol.Std.std.«impl#ABIEncode<$0>#1».encodeInto.definition as WordInto at [.word]
  with evidenceDictionary [implEvidence Sol.Std.std.«impl#RawABIWord<word>».signature [] [],
    implEvidence Sol.Std.std.«impl#Typedef<$0,$0>».signature [.word] []]
solcore_data WordInto.member : TraitEvidence :=
  implEvidence Sol.Std.std.«impl#ABIEncode<$0>#1».signature [.word]
    [implEvidence Sol.Std.std.«impl#RawABIWord<word>».signature [] [],
      implEvidence Sol.Std.std.«impl#Typedef<$0,$0>».signature [.word] []]
solcore_prepare Sol.Std.std.«impl#ABIEncode<$0>#1».encodeInto.definition as ByteInto at [.nominal Sol.Std.std.byte.id []]
  with evidenceDictionary [implEvidence Sol.Std.std.«impl#RawABIWord<byte>».signature [] [],
    implEvidence Sol.Std.std.«impl#Typedef<byte,word>».signature [] []]
solcore_data ByteInto.member : TraitEvidence :=
  implEvidence Sol.Std.std.«impl#ABIEncode<$0>#1».signature [.nominal Sol.Std.std.byte.id []]
    [implEvidence Sol.Std.std.«impl#RawABIWord<byte>».signature [] [],
      implEvidence Sol.Std.std.«impl#Typedef<byte,word>».signature [] []]
solcore_prepare Sol.Std.std.«impl#Typedef<byte,word>».rep.definition as ByteIntoRep

section
variable {p : Program} (ext : Sol.Std.program.Extends p)
include ext

@[solcore_law] theorem wordEncodeInto_law (w base off : Word) (tail : Value) (h : Heap)
    (fits : (base.add off).val + 32 ≤ wordModulus) :
    CallOutcome (invokeBody p (WordInto.body p) WordInto.evidence [.word w, .word base, .word off, tail]) h
      (.ok tail) (storeAt h.evm (base.add off).val w) := by
  have store (h : Heap) := mstore_law ext (base.add off) w h fits
  solcore_run WordInto

@[solcore_law] theorem byteEncodeInto_law (w base off : Word) (tail : Value) (h : Heap)
    (fits : (base.add off).val + 32 ≤ wordModulus) :
    CallOutcome (invokeBody p (ByteInto.body p) ByteInto.evidence [nominalWord Sol.Std.std.byte.id w, .word base, .word off, tail]) h
      (.ok tail) (storeAt h.evm (base.add off).val w) := by
  have store (h : Heap) := mstore_law ext (base.add off) w h fits
  solcore_run ByteInto [ByteIntoRep, nominalWord]

end

solcore_abi_encode_word UintEnc from UintAttribs by UintInto uintEncodeInto_law for Word as uintValue with id
solcore_abi_encode_word AddressEnc from AddressAttribs by AddressInto addressEncodeInto_law for Word as addressValue
  with id
solcore_abi_encode_word BoolEnc from BoolAttribs by BoolInto boolEncodeInto_law for Bool as Value.bool with flagWord
solcore_abi_encode_word Bytes32Enc from Bytes32Attribs by Bytes32Into bytes32EncodeInto_law for Word as bytes32Value
  with id
solcore_abi_encode_word Bytes4Enc from Bytes4Attribs by Bytes4Into bytes4EncodeInto_law for Word as bytes4Value
  with bytes4Wire
solcore_abi_encode_word WordEnc from WordAttribs by WordInto wordEncodeInto_law for Word as Value.word with id
solcore_abi_encode_word ByteEnc from ByteAttribs by ByteInto byteEncodeInto_law for Word as nominalWord Sol.Std.std.byte.id
  with id
solcore_abi_encode_bytes_like MemoryStringEnc from MemoryStringAttribs by MemoryStringInto as
  storageRef Sol.Std.std.memory.id (.constructor (.builtin .string))
solcore_abi_encode_bytes_like MemoryBytesEnc from MemoryBytesAttribs by MemoryBytesInto as
  storageRef Sol.Std.std.memory.id abiBytesTy

-- `(uint256, bool)` and `(uint256, memory<string>)`, their `ABITuple`s and `TupleValue`s.
solcore_abi_encode_pair UintEnc BoolEnc from UintBoolAttribs as UintBoolEnc
solcore_abi_encode_tuple UintBoolEnc from UintBoolTuple as UintBoolTupleEnc
solcore_abi_encode_tuple_value UintBoolEnc using UintBoolTupleEnc from UintBoolValue as UintBoolValueEnc
solcore_abi_encode_pair UintEnc MemoryStringEnc from UintMemoryStringAttribs as UintMemoryStringEnc
solcore_abi_encode_tuple UintMemoryStringEnc from UintMemoryStringTuple as UintMemoryStringTupleEnc
solcore_abi_encode_tuple_value UintMemoryStringEnc using UintMemoryStringTupleEnc from UintMemoryStringValue
  as UintMemoryStringValueEnc
-- A pair head, `((uint256, memory<string>), uint256)`: the head is `ABITuple<(uint256, memory<string>)>`.
solcore_abi_encode_element_pair UintMemoryStringEnc using UintMemoryStringTupleEnc from UintMemoryStringElement
  as UintMemoryStringElementEnc
solcore_abi_encode_pair UintMemoryStringEnc UintEnc head UintMemoryStringElementEnc from UintMemoryStringUintAttribs
  as UintMemoryStringUintEnc

end Solcore.Prove.StdLaws
