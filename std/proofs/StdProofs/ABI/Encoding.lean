import StdProofs.ABI.Attribs
import StdProofs.ABI.Readers
import StdProofs.MessageReverts

/-! `ABIEncode.encodeInto` (`Sol.Std.std.«impl#ABIEncode<($0,$1)>».encodeInto`,
`Sol.Std.std.«impl#ABIEncode<ABITuple($0)>».encodeInto`,
`Sol.Std.dispatch.«impl#ABIEncode<TupleValue($0)>».encodeInto`) composed at pairs, `ABITuple` and
dispatch's `TupleValue`, over one-word leaves, std's default raw-word encoder
(`Sol.Std.std.«impl#ABIEncode<$0>».encodeInto` at `word` and `byte`) and `memory<string>` and
`memory<bytes>` (`Sol.Std.std.«impl#ABIEncode<memory(string)>».encodeInto`,
`Sol.Std.std.«impl#ABIEncode<memory(bytes)>».encodeInto`, `Sol.Std.std.encodeIntoFromBytesLike`).

An encode node `L` names: `L.Val`, the Lean values it encodes; `L.value`, their source values;
`L.run x base offset tail s`, the new tail and the state after encoding `x` with its head at
`base + offset` and its tail from `tail`; `L.fits`, the premise under which every write lands; and,
from its attribs node, `L.type`, `L.attrs`, `L.width` and `L.static`. `L.law` states `encodeInto`'s
outcome. The leaves are std's one-word encoders and `()`. A pair writes its left part, then its right
part at the left's head width, threading the tail. An `ABITuple` of static content is its content in
place; of dynamic content it writes the offset `tail - base` at its head and encodes the content at
`tail`, whose own tail starts after the content's head. A `TupleValue` is its `ABITuple`. -/

namespace Solcore.Prove.StdLaws
open Lean Elab Command
open Frontend SourceInference SourceSemantics Dynamic Eval UnitABI
open Core (Word wordModulus)
open Tactic (discharge evidenceDictionary wrapped storageRef)

-- `ABITuple(v)` and `TupleValue(v)` at the content type `t`.
solcore_data abiTupleValue : TypeSystem.Ty → Value → Value := fun t v =>
  .constructed ⟨⟨Sol.Std.std.ABITuple.id, 0⟩, [(⟨Sol.Std.std.ABITuple.id, 0⟩, t)], [t],
    TypeSystem.Ty.nominal Sol.Std.std.ABITuple.id [t]⟩ [v]
solcore_data tupleValueValue : TypeSystem.Ty → Value → Value := fun t v =>
  .constructed ⟨⟨Sol.Std.dispatch.TupleValue.id, 0⟩, [(⟨Sol.Std.dispatch.TupleValue.id, 0⟩, t)], [t],
    TypeSystem.Ty.nominal Sol.Std.dispatch.TupleValue.id [t]⟩ [v]

private def part (x : Ident) (n : Name) := mkIdentFrom x (x.getId ++ n)

/-- A write to a body's own cell after a callee changed the EVM state: `writeValue?_fresh` for a
heap given by its cells and state. -/
theorem writeValue?_fresh_at (cells fresh : List Cell) (s : Evm.State) (offset : Nat) (value : Option Value) :
    writeValue? { cells := cells ++ fresh, evm := s } ⟨cells.length + offset⟩ value =
      fresh[offset]?.map fun previous =>
        { cells := cells ++ fresh.set offset { previous with value := value }, evm := s } :=
  writeValue?_fresh ⟨cells, s⟩ fresh offset value

theorem writeValue?_fresh_at_zero (cells fresh : List Cell) (s : Evm.State) (value : Option Value) :
    writeValue? { cells := cells ++ fresh, evm := s } ⟨cells.length⟩ value =
      fresh[0]?.map fun previous =>
        { cells := cells ++ fresh.set 0 { previous with value := value }, evm := s } :=
  writeValue?_fresh ⟨cells, s⟩ fresh 0 value

/-- The fields an encode node takes from its attribs node. -/
private def nodeAttrs (label attribs : Ident) : CommandElabM Unit := do
  elabCommand (← `(noncomputable abbrev $(part label `type) : TypeSystem.Ty := $(part attribs `type)))
  elabCommand (← `(noncomputable abbrev $(part label `attrs) : TraitEvidence := $(part attribs `member)))
  elabCommand (← `(abbrev $(part label `width) : Word := $(part attribs `width)))
  elabCommand (← `(abbrev $(part label `static) : Bool := $(part attribs `static)))

/-- A one-word leaf over its attribs node: the value type, the source value, the word written, the
prepared `encodeInto` body, its law and its evidence. -/
elab "solcore_abi_encode_word " label:ident " from " attribs:ident " by " body:ident law:ident
    " for " val:term " as " value:term " with " wire:term : command => do
  nodeAttrs label attribs
  elabCommand (← `(abbrev $(part label `Val) : Type := $val))
  elabCommand (← `(noncomputable abbrev $(part label `value) : $val → Value := $value))
  elabCommand (← `(noncomputable abbrev $(part label `member) : TraitEvidence := $(part body `member)))
  elabCommand (← `(def $(part label `run) (x : $val) (base off tail : Word) (s : Evm.State) : Word × Evm.State :=
    (tail, storeAt s (base.add off).val ($wire x))))
  elabCommand (← `(def $(part label `fits) (_ : $val) (base off _ : Word) (_ : Evm.State) : Prop :=
    (base.add off).val + 32 ≤ wordModulus))
  elabCommand (← `(theorem $(part label `law) {p : Program} (ext : Sol.Std.program.Extends p) (x : $val)
      (base off tail : Word) (h : Heap) (fits : $(part label `fits) x base off tail h.evm) :
      CallOutcome (invokeBody p ($(part body `body) p) $(part body `evidence)
        [$(part label `value) x, .word base, .word off, .word tail]) h
        (.ok (.word ($(part label `run) x base off tail h.evm).1)) ($(part label `run) x base off tail h.evm).2 :=
    $law ext _ base off (.word tail) h fits))

/-- A pair of encode nodes over the pair's attribs node. -/
elab "solcore_abi_encode_pair " a:ident b:ident " from " attribs:ident " as " label:ident : command => do
  nodeAttrs label attribs
  let types ← `([$(part a `type), $(part b `type)])
  let children ← `([$(part a `attrs), $(part a `member), $(part b `member)])
  elabCommand (← `(solcore_prepare Sol.Std.std.«impl#ABIEncode<($0,$1)>».encodeInto.definition as $label
    at $types with evidenceDictionary $children))
  elabCommand (← `(solcore_data $(part label `member) : TraitEvidence :=
    discharge Sol.Std.std.«impl#ABIEncode<($0,$1)>».signature $types $children))
  elabCommand (← `(abbrev $(part label `Val) : Type := $(part a `Val) × $(part b `Val)))
  elabCommand (← `(noncomputable def $(part label `value) (x : $(part label `Val)) : Value :=
    .product ($(part a `value) x.1) ($(part b `value) x.2)))
  elabCommand (← `(def $(part label `run) (x : $(part label `Val)) (base off tail : Word) (s : Evm.State) :
      Word × Evm.State :=
    let r := $(part a `run) x.1 base off tail s
    $(part b `run) x.2 base (off.add $(part a `width)) r.1 r.2))
  elabCommand (← `(def $(part label `fits) (x : $(part label `Val)) (base off tail : Word) (s : Evm.State) : Prop :=
    $(part a `fits) x.1 base off tail s ∧
      $(part b `fits) x.2 base (off.add $(part a `width)) ($(part a `run) x.1 base off tail s).1
        ($(part a `run) x.1 base off tail s).2))
  elabCommand (← `(@[solcore_law] theorem $(part label `law) {p : Program} (ext : Sol.Std.program.Extends p)
      (x : $(part label `Val)) (base off tail : Word) (h : Heap) (fits : $(part label `fits) x base off tail h.evm) :
      CallOutcome (invokeBody p ($(part label `body) p) $(part label `evidence)
        [$(part label `value) x, .word base, .word off, .word tail]) h
        (.ok (.word ($(part label `run) x base off tail h.evm).1)) ($(part label `run) x base off tail h.evm).2 := by
    obtain ⟨fa, fb⟩ := fits
    have left (cells : List Cell) := $(part a `law) ext x.1 base off tail ⟨cells, h.evm⟩ fa
    have right (cells : List Cell) := $(part b `law) ext x.2 base (off.add $(part a `width))
      ($(part a `run) x.1 base off tail h.evm).1 ⟨cells, ($(part a `run) x.1 base off tail h.evm).2⟩ fb
    solcore_run $label:ident [$(part label `value):ident, $(part label `run):ident]))

/-- Whether node `a`'s `static` reduces to `true`; it is a closed `Bool` at each instance. -/
private def staticOf (a : Ident) : CommandElabM Bool := liftTermElabM do
  let e ← Term.elabTerm (part a `static) (some (mkConst ``Bool))
  Term.synthesizeSyntheticMVarsNoPostponing
  let v ← Meta.reduce (← instantiateMVars e)
  if v.isConstOf ``Bool.true then pure true
  else if v.isConstOf ``Bool.false then pure false
  else throwError "the staticness of {a} does not reduce: {v}"

/-- `ABITuple<t>` over the encode node `a` of `t` and the tuple's attribs node: static content in
place, dynamic content behind an offset word at `tail`. -/
elab "solcore_abi_encode_tuple " a:ident " from " attribs:ident " as " label:ident : command => do
  nodeAttrs label attribs
  let st ← staticOf a
  let types ← `([$(part a `type)])
  let children ← `([$(part a `member), $(part a `attrs)])
  elabCommand (← `(solcore_prepare Sol.Std.std.«impl#ABIEncode<ABITuple($0)>».encodeInto.definition as $label
    at $types with evidenceDictionary $children))
  elabCommand (← `(solcore_prepare Sol.Std.std.«impl#Typedef<ABITuple($0),$0>».rep.definition as $(part label `Rep)
    at $types))
  elabCommand (← `(solcore_data $(part label `member) : TraitEvidence :=
    discharge Sol.Std.std.«impl#ABIEncode<ABITuple($0)>».signature $types $children))
  elabCommand (← `(abbrev $(part label `Val) : Type := $(part a `Val)))
  elabCommand (← `(noncomputable def $(part label `value) (x : $(part label `Val)) : Value :=
    abiTupleValue $(part a `type) ($(part a `value) x)))
  if st then
    elabCommand (← `(def $(part label `run) (x : $(part label `Val)) (base off tail : Word) (s : Evm.State) :
        Word × Evm.State := $(part a `run) x base off tail s))
    elabCommand (← `(def $(part label `fits) (x : $(part label `Val)) (base off tail : Word) (s : Evm.State) : Prop :=
        $(part a `fits) x base off tail s))
    elabCommand (← `(@[solcore_law] theorem $(part label `law) {p : Program} (ext : Sol.Std.program.Extends p)
        (x : $(part label `Val)) (base off tail : Word) (h : Heap) (fits : $(part label `fits) x base off tail h.evm) :
        CallOutcome (invokeBody p ($(part label `body) p) $(part label `evidence)
          [$(part label `value) x, .word base, .word off, .word tail]) h
          (.ok (.word ($(part label `run) x base off tail h.evm).1)) ($(part label `run) x base off tail h.evm).2 := by
      have inner (cells : List Cell) := $(part a `law) ext x base off tail ⟨cells, h.evm⟩ fits
      have st : $(part a `static) = true := rfl
      solcore_run $label:ident [$(part label `value):ident, $(part label `run):ident, abiTupleValue,
        $(part label `Rep):ident, st]))
  else
    elabCommand (← `(def $(part label `run) (x : $(part label `Val)) (base off tail : Word) (s : Evm.State) :
        Word × Evm.State :=
      $(part a `run) x tail Word.zero (tail.add $(part a `width)) (storeAt s (base.add off).val (tail.sub base))))
    elabCommand (← `(def $(part label `fits) (x : $(part label `Val)) (base off tail : Word) (s : Evm.State) : Prop :=
        (base.add off).val + 32 ≤ wordModulus ∧
          $(part a `fits) x tail Word.zero (tail.add $(part a `width)) (storeAt s (base.add off).val (tail.sub base))))
    elabCommand (← `(@[solcore_law] theorem $(part label `law) {p : Program} (ext : Sol.Std.program.Extends p)
        (x : $(part label `Val)) (base off tail : Word) (h : Heap) (fits : $(part label `fits) x base off tail h.evm) :
        CallOutcome (invokeBody p ($(part label `body) p) $(part label `evidence)
          [$(part label `value) x, .word base, .word off, .word tail]) h
          (.ok (.word ($(part label `run) x base off tail h.evm).1)) ($(part label `run) x base off tail h.evm).2 := by
      obtain ⟨fh, fa⟩ := fits
      have store (h : Heap) := mstore_law ext (base.add off) (tail.sub base) h fh
      have inner (cells : List Cell) := $(part a `law) ext x tail Word.zero (tail.add $(part a `width))
        ⟨cells, storeAt h.evm (base.add off).val (tail.sub base)⟩ fa
      have st : $(part a `static) = false := rfl
      solcore_run $label:ident [$(part label `value):ident, $(part label `run):ident, abiTupleValue,
        $(part label `Rep):ident, st, writeValue?_fresh_at, writeValue?_fresh_at_zero]))

/-- dispatch's `TupleValue<t>`: its `ABITuple` node `tuple`, over `TupleValue`'s attribs node. The
proof opens `tuple`'s body, which dispatch's impl selects without a dictionary. -/
elab "solcore_abi_encode_tuple_value " a:ident " using " tuple:ident " from " attribs:ident " as " label:ident :
    command => do
  nodeAttrs label attribs
  let st ← staticOf a
  let types ← `([$(part a `type)])
  let children ← `([$(part a `attrs), $(part a `member)])
  elabCommand (← `(solcore_prepare Sol.Std.dispatch.«impl#ABIEncode<TupleValue($0)>».encodeInto.definition as $label
    at $types with evidenceDictionary $children))
  elabCommand (← `(solcore_data $(part label `member) : TraitEvidence :=
    discharge Sol.Std.dispatch.«impl#ABIEncode<TupleValue($0)>».signature $types $children))
  elabCommand (← `(abbrev $(part label `Val) : Type := $(part a `Val)))
  elabCommand (← `(noncomputable def $(part label `value) (x : $(part label `Val)) : Value :=
    tupleValueValue $(part a `type) ($(part a `value) x)))
  elabCommand (← `(abbrev $(part label `run) := $(part tuple `run)))
  elabCommand (← `(abbrev $(part label `fits) := $(part tuple `fits)))
  let proof ← if st then `(tactic| (
      have inner (cells : List Cell) := $(part a `law) ext x base off tail ⟨cells, h.evm⟩ fits
      have st : $(part a `static) = true := rfl
      solcore_run $label:ident [$(part label `value):ident, tupleValueValue, $tuple:ident, $(part tuple `run):ident,
        abiTupleValue, $(part tuple `Rep):ident, st]))
    else `(tactic| (
      obtain ⟨fh, fa⟩ := fits
      have store (h : Heap) := mstore_law ext (base.add off) (tail.sub base) h fh
      have inner (cells : List Cell) := $(part a `law) ext x tail Word.zero (tail.add $(part a `width))
        ⟨cells, storeAt h.evm (base.add off).val (tail.sub base)⟩ fa
      have st : $(part a `static) = false := rfl
      solcore_run $label:ident [$(part label `value):ident, tupleValueValue, $tuple:ident, $(part tuple `run):ident,
        abiTupleValue, $(part tuple `Rep):ident, st, writeValue?_fresh_at, writeValue?_fresh_at_zero]))
  elabCommand (← `(@[solcore_law] theorem $(part label `law) {p : Program} (ext : Sol.Std.program.Extends p)
      (x : $(part label `Val)) (base off tail : Word) (h : Heap) (fits : $(part label `fits) x base off tail h.evm) :
      CallOutcome (invokeBody p ($(part label `body) p) $(part label `evidence)
        [$(part label `value) x, .word base, .word off, .word tail]) h
        (.ok (.word ($(part label `run) x base off tail h.evm).1)) ($(part label `run) x base off tail h.evm).2 := by
    $proof:tactic))

/-! `memory<string>` and `memory<bytes>`: `encodeIntoFromBytesLike` writes the offset word at the
head, copies the length word and the bytes to `tail` with MCOPY, and zeroes the padding up to a
multiple of 32 with `zeroize_memory`'s CALLDATACOPY from past calldata's end. -/

/-- `round_up_to_mul_of_32`: `(v + 31) & ~31`. -/
def roundUp32 (v : Word) : Word := (v.add (Word.ofNatModulo 31)).bitAnd (Word.ofNatModulo 31).bitNot

solcore_prepare Sol.Std.std.encodeIntoFromBytesLike.definition as BytesLikeInto
solcore_prepare Sol.Std.std.round_up_to_mul_of_32.definition as BytesLikeRound
solcore_prepare Sol.Std.std.zeroize_memory.definition as BytesLikeZero
solcore_prepare Sol.Std.opcodes.mcopy.definition as BytesLikeMcopy
solcore_prepare Sol.Std.opcodes.calldatacopy.definition as BytesLikeCalldatacopy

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

section
variable {p : Program} (ext : Sol.Std.program.Extends p)
include ext

theorem bytesLikeMcopy_law (a b c : Word) (h : Heap) (fits : max a.val b.val + c.val ≤ wordModulus) :
    CallOutcome (applyFunction p BytesLikeMcopy.instantiation [] [.word a, .word b, .word c]) h
      (.ok .unit) (nextState (Evm.mcopy a b c h.evm) h.evm) := by
  obtain ⟨t, step⟩ := mcopy_next a b c h.evm fits
  rw [nextState_of step]
  solcore_opcode BytesLikeMcopy at 0 [step]

/-- `zeroize_memory d n`: CALLDATACOPY of `n` bytes from calldata's end, which reads zeros. -/
theorem bytesLikeZero_law (d n : Word) (h : Heap) (fits : d.val + n.val ≤ wordModulus) :
    CallOutcome (applyFunction p BytesLikeZero.instantiation [] [.word d, .word n]) h
      (.ok .unit) (nextState (Evm.calldatacopy d (Evm.calldatasize h.evm) n h.evm) h.evm) := by
  have zero (cells : List Cell) : CallOutcome (applyFunction p BytesLikeCalldatacopy.instantiation []
      [.word d, .word (Evm.calldatasize h.evm), .word n]) ⟨cells, h.evm⟩
      (.ok .unit) (nextState (Evm.calldatacopy d (Evm.calldatasize h.evm) n h.evm) h.evm) := by
    obtain ⟨t, step⟩ := calldatacopy_next d (Evm.calldatasize h.evm) n h.evm fits
    rw [nextState_of step]
    solcore_opcode BytesLikeCalldatacopy at 0 [step]
  solcore_run BytesLikeZero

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
  solcore_run BytesLikeInto [BytesLikeRound, bytesLikeRun, roundUp32]

end

/-- `memory<string>` or `memory<bytes>` over its attribs node, by its prepared `encodeInto` and the
value form its `Typedef.rep` law reads. -/
elab "solcore_abi_encode_bytes_like " label:ident " from " attribs:ident " by " body:ident " as " value:term :
    command => do
  nodeAttrs label attribs
  elabCommand (← `(abbrev $(part label `Val) : Type := Word))
  elabCommand (← `(noncomputable abbrev $(part label `value) : Word → Value := $value))
  elabCommand (← `(noncomputable abbrev $(part label `member) : TraitEvidence := $(part body `member)))
  elabCommand (← `(abbrev $(part label `run) := bytesLikeRun))
  elabCommand (← `(abbrev $(part label `fits) := bytesLikeFits))
  elabCommand (← `(@[solcore_law] theorem $(part label `law) {p : Program} (ext : Sol.Std.program.Extends p)
      (x : Word) (base off tail : Word) (h : Heap) (fits : $(part label `fits) x base off tail h.evm) :
      CallOutcome (invokeBody p ($(part body `body) p) [] [$(part label `value) x, .word base, .word off, .word tail]) h
        (.ok (.word ($(part label `run) x base off tail h.evm).1)) ($(part label `run) x base off tail h.evm).2 := by
    have inner (cells : List Cell) := bytesLikeInto_law ext x base off tail ⟨cells, h.evm⟩ fits
    solcore_run $body:ident))

solcore_prepare Sol.Std.std.«impl#ABIEncode<memory(string)>».encodeInto.definition as MemoryStringInto
solcore_prepare Sol.Std.std.«impl#ABIEncode<memory(bytes)>».encodeInto.definition as MemoryBytesInto
solcore_data MemoryStringInto.member : TraitEvidence :=
  discharge Sol.Std.std.«impl#ABIEncode<memory(string)>».signature [] []
solcore_data MemoryBytesInto.member : TraitEvidence :=
  discharge Sol.Std.std.«impl#ABIEncode<memory(bytes)>».signature [] []

/-! std's default `ABIEncode<t>` for a raw ABI word: at `word` (its identity `Typedef`) and `byte`. -/

solcore_prepare Sol.Std.std.«impl#ABIEncode<$0>».encodeInto.definition as WordInto at [.word]
  with evidenceDictionary [discharge Sol.Std.std.«impl#RawABIWord<word>».signature [] [],
    discharge Sol.Std.std.«impl#Typedef<$0,$0>».signature [.word] []]
solcore_data WordInto.member : TraitEvidence :=
  discharge Sol.Std.std.«impl#ABIEncode<$0>».signature [.word]
    [discharge Sol.Std.std.«impl#RawABIWord<word>».signature [] [],
      discharge Sol.Std.std.«impl#Typedef<$0,$0>».signature [.word] []]
solcore_prepare Sol.Std.std.«impl#ABIEncode<$0>».encodeInto.definition as ByteInto at [.nominal Sol.Std.std.byte.id []]
  with evidenceDictionary [discharge Sol.Std.std.«impl#RawABIWord<byte>».signature [] [],
    discharge Sol.Std.std.«impl#Typedef<byte,word>».signature [] []]
solcore_data ByteInto.member : TraitEvidence :=
  discharge Sol.Std.std.«impl#ABIEncode<$0>».signature [.nominal Sol.Std.std.byte.id []]
    [discharge Sol.Std.std.«impl#RawABIWord<byte>».signature [] [],
      discharge Sol.Std.std.«impl#Typedef<byte,word>».signature [] []]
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
    CallOutcome (invokeBody p (ByteInto.body p) ByteInto.evidence [wrapped Sol.Std.std.byte.id w, .word base, .word off, tail]) h
      (.ok tail) (storeAt h.evm (base.add off).val w) := by
  have store (h : Heap) := mstore_law ext (base.add off) w h fits
  solcore_run ByteInto [ByteIntoRep, wrapped]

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
solcore_abi_encode_word ByteEnc from ByteAttribs by ByteInto byteEncodeInto_law for Word as wrapped Sol.Std.std.byte.id
  with id
solcore_abi_encode_bytes_like MemoryStringEnc from MemoryStringAttribs by MemoryStringInto as
  storageRef Sol.Std.std.memory.id (.constructor (.builtin .string))
solcore_abi_encode_bytes_like MemoryBytesEnc from MemoryBytesAttribs by MemoryBytesInto as
  storageRef Sol.Std.std.memory.id abiBytesTy

-- `(uint256, bool)` and `(uint256, memory<string>)`, their `ABITuple`s and `TupleValue`s.
solcore_abi_encode_pair UintEnc BoolEnc from UintBoolAttribs as UintBoolEnc
solcore_abi_encode_tuple UintBoolEnc from UintBoolTuple as UintBoolTupleEnc
solcore_abi_encode_tuple_value UintBoolEnc using UintBoolTupleEnc from UintBoolValue as UintBoolValueEnc
solcore_abi_attribs_pair UintAttribs MemoryStringAttribs as UintMemoryStringAttribs
solcore_abi_attribs_tuple UintMemoryStringAttribs as UintMemoryStringTuple
solcore_abi_attribs_tuple_value UintMemoryStringAttribs using UintMemoryStringTuple as UintMemoryStringValue
solcore_abi_encode_pair UintEnc MemoryStringEnc from UintMemoryStringAttribs as UintMemoryStringEnc
solcore_abi_encode_tuple UintMemoryStringEnc from UintMemoryStringTuple as UintMemoryStringTupleEnc
solcore_abi_encode_tuple_value UintMemoryStringEnc using UintMemoryStringTupleEnc from UintMemoryStringValue
  as UintMemoryStringValueEnc

end Solcore.Prove.StdLaws
