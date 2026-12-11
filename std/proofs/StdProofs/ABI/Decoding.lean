import StdProofs.ABI.Attribs
import StdProofs.ABI.Readers
import StdProofs.ABI.Pairs
import StdProofs.ABI.Encoding
import StdProofs.Memory

/-! Decoding composed at `ABITuple` (`Sol.Std.std.«impl#ABIDecode<ABIDecoder(ABITuple($1),$0),$2>».decode`)
and `ABIElement` (`Sol.Std.std.«impl#ABIDecode<ABIDecoder(ABIElement($0),$1),$2>».decode`,
`Sol.Std.std.«impl#ABIDecode<ABIDecoder(ABIElement(($0,$1)),$2),$3>».decode`) over `Pairs`' decode
nodes, whose `model` laws give the value or a dirty address's revert; std's default raw-word decoder
(`Sol.Std.std.«impl#ABIDecode<ABIDecoder($0,$1),$0>».decode`) at `word` and `byte`; and `memory<string>`
and `memory<bytes>` from calldata (`Sol.Std.std.decodeBytesLike`,
`Sol.Std.std.«impl#ABIDecode<ABIDecoder(memory(string),$0),memory(string)>».decode`,
`Sol.Std.std.«impl#ABIDecode<ABIDecoder(memory(bytes),$0),memory(bytes)>».decode`), also inside
`memory<ABITuple<…>>` (`Sol.Std.std.«impl#ABIDecode<ABIDecoder(memory(ABITuple($1)),$0),memory($2)>».decode`).
A static `ABITuple`
decodes its content in place; a dynamic one, behind an offset word, needs a dynamic content decoder,
which these nodes do not have. -/

namespace Solcore.Prove.StdLaws
open Lean Elab Command
open Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word wordModulus)
open UnitABI (grow storeAt)
open Tactic (discharge evidenceDictionary wrapped storageRef)

private def part (x : Ident) (n : Name) := mkIdentFrom x (x.getId ++ n)

/-- The decode node's proof: split on whether the content reads, then run with the child's law. -/
private def decodeProof (label : Ident) (shape : Term) (facts : Array Term) : CommandElabM (TSyntax `tactic) := do
  let terms : Array Term := #[← `(decoderValue), ← `(decodedResult), ← `(decodedState)] ++ facts
  let all ← terms.mapM fun t => `(Lean.Parser.Tactic.simpLemma| $t:term)
  `(tactic| (
    dsimp only
    dsimp only at inner
    simp only [decoderValue, TypeSystem.Ty.nominal, TypeSystem.Ty.applyMany, List.foldl_cons, List.foldl_nil] at inner
    have rd (cells : List Cell) := $(part label `GetReader.law) ext ptr ⟨cells, h.evm⟩
    simp only [decoderValue, $(part label `type):ident, TypeSystem.Ty.nominal, TypeSystem.Ty.applyMany,
      List.foldl_cons, List.foldl_nil, id] at rd
    cases r : ($shape).read h.evm (ptr.val + off.val) with
    | none =>
      simp only [r, decodedResult, decodedState, Option.isSome, Bool.false_eq_true, if_false, Option.map] at inner ⊢
      solcore_run $label:ident [$all,*]
    | some v =>
      simp only [r, decodedResult, decodedState, Option.isSome, if_true, Option.map] at inner ⊢
      solcore_run $label:ident [$all,*]))

/-- `ABITuple<t>` over `t`'s decode node `a` and attribs node `attribs`, when `t` is static. -/
elab "solcore_abi_decode_tuple " a:ident " from " attribs:ident " as " label:ident : command => do
  let ty := part label `type
  let types ← `([calldataReaderTy, $(part a `type), $(part a `type)])
  let children ← `([readerMember, $(part a `member), $(part attribs `member)])
  elabCommand (← `(solcore_data $ty : TypeSystem.Ty := .nominal Sol.Std.std.ABITuple.id [$(part a `type)]))
  elabCommand (← `(abbrev $(part label `shape) := $(part a `shape)))
  elabCommand (← `(solcore_data $(part label `member) : TraitEvidence :=
    discharge Sol.Std.std.«impl#ABIDecode<ABIDecoder(ABITuple($1),$0),$2>».signature $types $children))
  elabCommand (← `(solcore_abi_get_reader $ty as $(part label `GetReader)))
  elabCommand (← `(solcore_prepare Sol.Std.std.«impl#ABIDecode<ABIDecoder(ABITuple($1),$0),$2>».decode.definition
    as $label at $types with evidenceDictionary $children))
  let proof ← decodeProof label (← `($(part label `shape))) #[← `(st)]
  elabCommand (← `(@[solcore_law] theorem $(part label `model) {p : Program} (ext : Sol.Std.program.Extends p)
      (ptr off : Word) (h : Heap)
      (bound : ptr.val + off.val + ($(part label `shape)).width ≤ (Evm.calldatasize h.evm).val) :
      let val := ($(part label `shape)).read h.evm (ptr.val + off.val)
      CallOutcome (invokeBody p ($(part label `body) p) $(part label `evidence) [decoderValue $ty ptr, .word off]) h
        (decodedResult val) (decodedState val h.evm) := by
    have inner (cells : List Cell) := $(part a `model) ext ptr off ⟨cells, h.evm⟩ bound
    have st : $(part attribs `static) = true := rfl
    $proof:tactic))

/-- std's default `ABIElement<t>` over `t`'s decode node `a`: `t`'s decoder at the element's reader. -/
elab "solcore_abi_decode_element " a:ident " as " label:ident : command => do
  let ty := part label `type
  let types ← `([$(part a `type), calldataReaderTy, $(part a `type)])
  let children ← `([$(part a `member)])
  elabCommand (← `(solcore_data $ty : TypeSystem.Ty := .nominal Sol.Std.std.ABIElement.id [$(part a `type)]))
  elabCommand (← `(abbrev $(part label `shape) := $(part a `shape)))
  elabCommand (← `(solcore_data $(part label `member) : TraitEvidence :=
    discharge Sol.Std.std.«impl#ABIDecode<ABIDecoder(ABIElement($0),$1),$2>».signature $types $children))
  elabCommand (← `(solcore_abi_get_reader $ty as $(part label `GetReader)))
  elabCommand (← `(solcore_prepare Sol.Std.std.«impl#ABIDecode<ABIDecoder(ABIElement($0),$1),$2>».decode.definition
    as $label at $types with evidenceDictionary $children))
  let proof ← decodeProof label (← `($(part label `shape))) #[]
  elabCommand (← `(@[solcore_law] theorem $(part label `model) {p : Program} (ext : Sol.Std.program.Extends p)
      (ptr off : Word) (h : Heap)
      (bound : ptr.val + off.val + ($(part label `shape)).width ≤ (Evm.calldatasize h.evm).val) :
      let val := ($(part label `shape)).read h.evm (ptr.val + off.val)
      CallOutcome (invokeBody p ($(part label `body) p) $(part label `evidence) [decoderValue $ty ptr, .word off]) h
        (decodedResult val) (decodedState val h.evm) := by
    have inner (cells : List Cell) := $(part a `model) ext ptr off ⟨cells, h.evm⟩ bound
    $proof:tactic))

/-- `ABIElement<(a, b)>` over the pair's decode node `ab`, the attribs nodes `fa`, `fb` and the
pair's `ABITuple` decode node `tuple`, whose body it opens. -/
elab "solcore_abi_decode_element_pair " ab:ident " from " fa:ident fb:ident " using " tuple:ident " as "
    label:ident : command => do
  let ty := part label `type
  let types ← `([$(part fa `type), $(part fb `type), calldataReaderTy, $(part ab `type)])
  let children ← `([readerMember, $(part fa `member), $(part fb `member), $(part ab `member)])
  elabCommand (← `(solcore_data $ty : TypeSystem.Ty := .nominal Sol.Std.std.ABIElement.id [$(part ab `type)]))
  elabCommand (← `(abbrev $(part label `shape) := $(part ab `shape)))
  elabCommand (← `(solcore_data $(part label `member) : TraitEvidence :=
    discharge Sol.Std.std.«impl#ABIDecode<ABIDecoder(ABIElement(($0,$1)),$2),$3>».signature $types $children))
  elabCommand (← `(solcore_abi_get_reader $ty as $(part label `GetReader)))
  elabCommand (← `(solcore_prepare Sol.Std.std.«impl#ABIDecode<ABIDecoder(ABIElement(($0,$1)),$2),$3>».decode.definition
    as $label at $types with evidenceDictionary $children))
  let proof ← decodeProof label (← `($(part label `shape))) #[← `($tuple:ident), ← `(st), ← `($(part tuple `GetReader):ident)]
  elabCommand (← `(@[solcore_law] theorem $(part label `model) {p : Program} (ext : Sol.Std.program.Extends p)
      (ptr off : Word) (h : Heap)
      (bound : ptr.val + off.val + ($(part label `shape)).width ≤ (Evm.calldatasize h.evm).val) :
      let val := ($(part label `shape)).read h.evm (ptr.val + off.val)
      CallOutcome (invokeBody p ($(part label `body) p) $(part label `evidence) [decoderValue $ty ptr, .word off]) h
        (decodedResult val) (decodedState val h.evm) := by
    have inner (cells : List Cell) := $(part ab `model) ext ptr off ⟨cells, h.evm⟩ bound
    have st : $(part fa `static) && $(part fb `static) = true := rfl
    $proof:tactic))

/-! std's default raw-word decoder at `word` and `byte`. -/

local notation "abiWordTy" =>
  TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.builtin TypeSystem.BuiltinType.word)
local notation "abiByteTy" =>
  TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Std.std.byte.id)

solcore_abi_reader abiWordTy as WordReaderAt
solcore_abi_reader abiByteTy as ByteReaderAt
solcore_prepare Sol.Std.std.«impl#ABIDecode<ABIDecoder($0,$1),$0>».decode.definition as WordDecode
  at [abiWordTy, calldataReaderTy] with evidenceDictionary [discharge Sol.Std.std.«impl#RawABIWord<word>».signature [] [],
    discharge Sol.Std.std.«impl#Typedef<$0,$0>».signature [abiWordTy] [], readerMember]
solcore_prepare Sol.Std.std.«impl#ABIDecode<ABIDecoder($0,$1),$0>».decode.definition as ByteDecode
  at [abiByteTy, calldataReaderTy]
  with evidenceDictionary [discharge Sol.Std.std.«impl#RawABIWord<byte>».signature [] [],
    discharge Sol.Std.std.«impl#Typedef<byte,word>».signature [] [], readerMember]
solcore_prepare Sol.Std.std.«impl#Typedef<byte,word>».abs.definition as ByteDecodeAbs
solcore_prepare Sol.Std.std.«impl#Typedef<$0,$0>».abs.definition as WordDecodeAbs at [abiWordTy]

private theorem readBounds' {ptr off last : Word} (bound : ptr.val + off.val + 32 ≤ last.val) :
    ptr.val + off.val ≤ last.val ∧ (ptr.add off).val + 32 ≤ last.val := by
  have := last.isLt
  rw [cursor_add_val ptr off (by omega)]
  omega

section
variable {p : Program} (ext : Sol.Std.program.Extends p)
include ext

@[solcore_law] theorem WordDecode.law (ptr off : Word) (h : Heap)
    (bound : ptr.val + off.val + 32 ≤ (Evm.calldatasize h.evm).val) :
    CallOutcome (invokeBody p (WordDecode.body p) WordDecode.evidence [decoderValue abiWordTy ptr, .word off]) h
      (.ok (.word (wordAt h.evm (ptr.val + off.val)))) h.evm := by
  obtain ⟨a,b⟩ := readBounds' bound
  have step (cells : List Cell) := WordReaderAt.advance ext ptr off ⟨cells,h.evm⟩ a
  have get (cells : List Cell) := WordReaderAt.read ext (ptr.add off) ⟨cells,h.evm⟩ b
  solcore_run WordDecode [wordAt, WordDecodeAbs]

@[solcore_law] theorem ByteDecode.law (ptr off : Word) (h : Heap)
    (bound : ptr.val + off.val + 32 ≤ (Evm.calldatasize h.evm).val) :
    CallOutcome (invokeBody p (ByteDecode.body p) ByteDecode.evidence
      [decoderValue abiByteTy ptr, .word off]) h
      (.ok (wrapped Sol.Std.std.byte.id (wordAt h.evm (ptr.val + off.val)))) h.evm := by
  obtain ⟨a,b⟩ := readBounds' bound
  have step (cells : List Cell) := ByteReaderAt.advance ext ptr off ⟨cells,h.evm⟩ a
  have get (cells : List Cell) := ByteReaderAt.read ext (ptr.add off) ⟨cells,h.evm⟩ b
  solcore_run ByteDecode [wordAt, ByteDecodeAbs, wrapped]

end

/-! `memory<string>` and `memory<bytes>` from calldata
(`Sol.Std.std.«impl#ABIDecode<ABIDecoder(memory(string),$0),memory(string)>».decode`,
`Sol.Std.std.«impl#ABIDecode<ABIDecoder(memory(bytes),$0),memory(bytes)>».decode`,
`Sol.Std.std.decodeBytesLike`): the offset word `tail` at the head, the length word `len` at
`ptr + tail`, an allocation of `round_up(32 + len)` bytes at the free pointer, a copy of the length
word and the bytes into it, and zeros up to the rounded end. -/

/-- A copy leaves the call's data alone. -/
theorem calldatacopy_call (d src n : Word) (s : Evm.State) :
    (nextState (Evm.calldatacopy d src n s) s).call = s.call := by
  have e : Evm.calldatacopy d src n s = Evm.withMemory d.val n.val s (fun t =>
      .next none { t with
        memory := (Evm.writeBytes t.memory d.val (((s.call.calldata.drop src.val).take n.val).rightpad n.val 0)) })
      := rfl
  rw [e]; unfold Evm.withMemory
  split
  · rfl
  · split <;> rfl

/-- The offset word at the head, the length word at the tail, the copied size and its rounding. -/
def bytesLikeTail (ptr off : Word) (s : Evm.State) : Word := Evm.calldataload (ptr.add off) s
def bytesLikeLength (ptr off : Word) (s : Evm.State) : Word := Evm.calldataload (ptr.add (bytesLikeTail ptr off s)) s
def bytesLikeTotal (ptr off : Word) (s : Evm.State) : Word := (bytesLikeLength ptr off s).add (Word.ofNatModulo 32)

/-- The allocation, then the copy of `32 + len` bytes from `ptr + tail`. -/
def bytesLikeCopied (ptr off : Word) (s : Evm.State) : Evm.State :=
  let s1 := storeAt (grow s 96) 64 ((freePtr s).add (roundUp32 (bytesLikeTotal ptr off s)))
  nextState (Evm.calldatacopy (freePtr s) (ptr.add (bytesLikeTail ptr off s)) (bytesLikeTotal ptr off s) s1) s1

/-- `decodeBytesLike`'s state: the copy, then zeros from `32 + len` to the rounded end. -/
def bytesLikeDecodeState (ptr off : Word) (s : Evm.State) : Evm.State :=
  zeroFill (bytesLikeCopied ptr off s) ((freePtr s).add (bytesLikeTotal ptr off s)).val
    ((roundUp32 (bytesLikeTotal ptr off s)).sub (bytesLikeTotal ptr off s)).val

/-- When `decodeBytesLike` returns: the head and the tail inside calldata, the length below
`2^256 - 63`, the allocation without wrap and its ranges below `2^256`, calldata below `2^256` bytes. -/
structure BytesLikeDecodes (ptr off : Word) (s : Evm.State) : Prop where
  head : ptr.val + off.val + 32 ≤ (Evm.calldatasize s).val
  body : ptr.val + (bytesLikeTail ptr off s).val + 32 + (bytesLikeLength ptr off s).val ≤ (Evm.calldatasize s).val
  length : bytesLikeLength ptr off s ≤ Word.maximum.sub (Word.ofNatModulo 63)
  alloc : AddFits (freePtr s) (roundUp32 (bytesLikeTotal ptr off s))
  copy : (freePtr s).val + (bytesLikeTotal ptr off s).val ≤ wordModulus
  zero : ((freePtr s).add (bytesLikeTotal ptr off s)).val +
    ((roundUp32 (bytesLikeTotal ptr off s)).sub (bytesLikeTotal ptr off s)).val ≤ wordModulus
  short : s.call.calldata.length < wordModulus


theorem calldatasize_storeAt_grow (cells : List Cell) (s : Evm.State) (n o : Nat) (v : Word) :
    Evm.calldatasize ({ cells := cells, evm := storeAt (grow s n) o v } : Heap).evm = Evm.calldatasize s := by
  simp only [Evm.calldatasize, storeAt, grow]

/-- `decodeBytesLike` at the element type `elem` (`string` or `bytes`, in the frontend's normal form),
with the reader of `memory<elem>`, the decoder copy `copy` at it, and the decoder `impl` of
`memory<elem>` that calls it. -/
elab "solcore_abi_decode_bytes_like " label:ident " from " impl:ident " by " copy:ident " with " elem:term :
    command => do
  let memTy ← `(TypeSystem.Ty.application
    (TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Std.std.memory.id)) $elem)
  elabCommand (← `(solcore_abi_reader $memTy as $(part label `Reader)))
  elabCommand (← `(solcore_prepare Sol.Std.std.decodeBytesLike.definition as $(part label `BytesLike)
    at [$elem, calldataReaderTy] with evidenceDictionary [readerMember]))
  elabCommand (← `(solcore_prepare $impl as $label at [calldataReaderTy] with evidenceDictionary [readerMember]))
  let sig := mkIdentFrom impl (impl.getId.getPrefix.getPrefix ++ `signature)
  elabCommand (← `(solcore_data $(part label `member) : TraitEvidence :=
    discharge $sig [calldataReaderTy] [readerMember]))
  elabCommand (← `(@[solcore_law] theorem $(part label `bytesLike) {p : Program} (ext : Sol.Std.program.Extends p)
      (ptr off : Word) (h : Heap) (ok : BytesLikeDecodes ptr off h.evm) :
    CallOutcome (applyFunction p $(part label `BytesLike.instantiation) $(part label `BytesLike.evidence)
      [decoderValue $memTy ptr, .word off]) h
      (.ok (storageRef Sol.Std.std.memory.id $elem (freePtr h.evm)))
      (bytesLikeDecodeState ptr off h.evm) := by
  obtain ⟨hd, bd, ln, al, cp, zr, sh⟩ := ok
  have size := (Evm.calldatasize h.evm).isLt
  have w32 : (Word.ofNatModulo 32).val = 32 := rfl
  have tailAt : (ptr.add (bytesLikeTail ptr off h.evm)).val = ptr.val + (bytesLikeTail ptr off h.evm).val :=
    cursor_add_val _ _ (by omega)
  have offAt : (ptr.add off).val = ptr.val + off.val := cursor_add_val _ _ (by omega)
  have payAt : ((ptr.add (bytesLikeTail ptr off h.evm)).add (Word.ofNatModulo 32)).val =
      ptr.val + (bytesLikeTail ptr off h.evm).val + 32 := by
    rw [cursor_add_val _ _ (by omega), tailAt, w32]
  have totAt : (bytesLikeTotal ptr off h.evm).val = (bytesLikeLength ptr off h.evm).val + 32 := by
    unfold bytesLikeTotal; rw [cursor_add_val _ _ (by omega), w32]
  have b1 : ptr.val + off.val ≤ (Evm.calldatasize h.evm).val := by omega
  have b2 : (ptr.add off).val + 32 ≤ (Evm.calldatasize h.evm).val := by omega
  have b3 : ptr.val + (bytesLikeTail ptr off h.evm).val ≤ (Evm.calldatasize h.evm).val := by omega
  have b4 : (ptr.add (bytesLikeTail ptr off h.evm)).val + 32 ≤ (Evm.calldatasize h.evm).val := by omega
  have b5 : (ptr.add (bytesLikeTail ptr off h.evm)).val + (Word.ofNatModulo 32).val ≤
      (Evm.calldatasize h.evm).val := by omega
  have b6 : ((ptr.add (bytesLikeTail ptr off h.evm)).add (Word.ofNatModulo 32)).val +
      (bytesLikeLength ptr off h.evm).val ≤ (Evm.calldatasize h.evm).val := by omega
  have b7 : (ptr.add (bytesLikeTail ptr off h.evm)).val + (bytesLikeTotal ptr off h.evm).val ≤
      (Evm.calldatasize h.evm).val := by omega
  have a1 (cells : List Cell) := $(part label `Reader.advance) ext ptr off ⟨cells, h.evm⟩ b1
  have r1 (cells : List Cell) : CallOutcome (invokeBody p ($(part label `Reader.Read.body) p) $(part label `Reader.Read.evidence)
      [decoderValue $memTy (ptr.add off)]) ⟨cells, h.evm⟩
      (.ok (.word (bytesLikeTail ptr off h.evm))) h.evm :=
    $(part label `Reader.read) ext (ptr.add off) ⟨cells, h.evm⟩ b2
  have a2 (cells : List Cell) := $(part label `Reader.advance) ext ptr (bytesLikeTail ptr off h.evm) ⟨cells, h.evm⟩ b3
  have r2 (cells : List Cell) : CallOutcome (invokeBody p ($(part label `Reader.Read.body) p) $(part label `Reader.Read.evidence)
      [decoderValue $memTy (ptr.add (bytesLikeTail ptr off h.evm))]) ⟨cells, h.evm⟩
      (.ok (.word (bytesLikeLength ptr off h.evm))) h.evm :=
    $(part label `Reader.read) ext _ ⟨cells, h.evm⟩ b4
  have a3 (cells : List Cell) := $(part label `Reader.advance) ext (ptr.add (bytesLikeTail ptr off h.evm))
    (Word.ofNatModulo 32) ⟨cells, h.evm⟩ b5
  have a4 (cells : List Cell) := $(part label `Reader.advance) ext
    ((ptr.add (bytesLikeTail ptr off h.evm)).add (Word.ofNatModulo 32)) (bytesLikeLength ptr off h.evm)
    ⟨cells, h.evm⟩ b6
  have tot : (bytesLikeLength ptr off h.evm).add (Word.ofNatModulo 32) = bytesLikeTotal ptr off h.evm := rfl
  have rnd : ((bytesLikeTotal ptr off h.evm).add (Word.ofNatModulo 31)).bitAnd (Word.ofNatModulo 31).bitNot =
    roundUp32 (bytesLikeTotal ptr off h.evm) := rfl
  have copy (cells : List Cell) := $(part copy `law) ext (ptr.add (bytesLikeTail ptr off h.evm)) (freePtr h.evm)
    (bytesLikeTotal ptr off h.evm)
    ⟨cells, storeAt (grow h.evm 96) 64 ((freePtr h.evm).add (roundUp32 (bytesLikeTotal ptr off h.evm)))⟩
    (by rw [calldatasize_storeAt_grow]; exact b7) cp
  have short (cells : List Cell) :
      ({ cells := cells, evm := bytesLikeCopied ptr off h.evm } : Heap).evm.call.calldata.length < wordModulus := by
    simp only [bytesLikeCopied, calldatacopy_call, storeAt, grow]; exact sh
  have cop : nextState (Evm.calldatacopy (freePtr h.evm) (ptr.add (bytesLikeTail ptr off h.evm))
      (bytesLikeTotal ptr off h.evm)
      (storeAt (grow h.evm 96) 64 ((freePtr h.evm).add (roundUp32 (bytesLikeTotal ptr off h.evm)))))
      (storeAt (grow h.evm 96) 64 ((freePtr h.evm).add (roundUp32 (bytesLikeTotal ptr off h.evm)))) =
      bytesLikeCopied ptr off h.evm := rfl
  have zero (cells : List Cell) := zeroizeMemory_law ext ((freePtr h.evm).add (bytesLikeTotal ptr off h.evm))
    ((roundUp32 (bytesLikeTotal ptr off h.evm)).sub (bytesLikeTotal ptr off h.evm))
    ⟨cells, bytesLikeCopied ptr off h.evm⟩ (short cells) zr
  solcore_run $(part label `BytesLike):ident [tot, rnd, ln, al, allocResult, allocState, bytesLikeDecodeState, guardedResult, guardedState, cop]))
  elabCommand (← `(@[solcore_law] theorem $(part label `law) {p : Program} (ext : Sol.Std.program.Extends p)
      (ptr off : Word) (h : Heap) (ok : BytesLikeDecodes ptr off h.evm) :
      CallOutcome (invokeBody p ($(part label `body) p) $(part label `evidence) [decoderValue $memTy ptr, .word off]) h
        (.ok (storageRef Sol.Std.std.memory.id $elem (freePtr h.evm))) (bytesLikeDecodeState ptr off h.evm) := by
    have inner (cells : List Cell) := $(part label `bytesLike) ext ptr off ⟨cells, h.evm⟩ ok
    solcore_run $label:ident))

solcore_abi_decode_bytes_like MemoryStringDecode
  from Sol.Std.std.«impl#ABIDecode<ABIDecoder(memory(string),$0),memory(string)>».decode.definition
  by StringDecoderCopy
  with TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.builtin TypeSystem.BuiltinType.string)
solcore_abi_decode_bytes_like MemoryBytesDecode
  from Sol.Std.std.«impl#ABIDecode<ABIDecoder(memory(bytes),$0),memory(bytes)>».decode.definition
  by BytesDecoderCopy
  with TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Std.std.bytes.id)

/-- `memory<ABITuple<t>>` over the decode node `a` of `memory<t>` (`string` or `bytes`, element type
`elem` in normal form) and `t`'s attribs node `attribs`. `t` is dynamic, so the decoder reads the
offset word at the head and decodes `memory<t>` at offset 0 behind it. -/
elab "solcore_abi_decode_memory_tuple " a:ident " from " attribs:ident " with " elem:term " as " label:ident :
    command => do
  let memTy ← `(TypeSystem.Ty.application
    (TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Std.std.memory.id))
    (TypeSystem.Ty.application
      (TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Std.std.ABITuple.id)) $elem))
  elabCommand (← `(solcore_abi_get_reader $memTy as $(part label `GetReader)))
  elabCommand (← `(solcore_prepare
    Sol.Std.std.«impl#ABIDecode<ABIDecoder(memory(ABITuple($1)),$0),memory($2)>».decode.definition
    as $label at [calldataReaderTy, $elem, $elem]
    with evidenceDictionary [readerMember, $(part a `member), $(part attribs `member)]))
  elabCommand (← `(@[solcore_law] theorem $(part label `law) {p : Program} (ext : Sol.Std.program.Extends p)
      (ptr off : Word) (h : Heap)
      (head : ptr.val + off.val + 32 ≤ (Evm.calldatasize h.evm).val)
      (tail : ptr.val + (Evm.calldataload (ptr.add off) h.evm).val ≤ (Evm.calldatasize h.evm).val)
      (ok : BytesLikeDecodes (ptr.add (Evm.calldataload (ptr.add off) h.evm)) Word.zero h.evm) :
      CallOutcome (invokeBody p ($(part label `body) p) $(part label `evidence) [decoderValue $memTy ptr, .word off]) h
        (.ok (storageRef Sol.Std.std.memory.id $elem (freePtr h.evm)))
        (bytesLikeDecodeState (ptr.add (Evm.calldataload (ptr.add off) h.evm)) Word.zero h.evm) := by
    have size := (Evm.calldatasize h.evm).isLt
    have offAt : (ptr.add off).val = ptr.val + off.val := cursor_add_val _ _ (by omega)
    have b1 : ptr.val + off.val ≤ (Evm.calldatasize h.evm).val := by omega
    have b2 : (ptr.add off).val + 32 ≤ (Evm.calldatasize h.evm).val := by omega
    have rd (cells : List Cell) := $(part label `GetReader.law) ext ptr ⟨cells, h.evm⟩
    have a1 (cells : List Cell) := reader_advance ext ptr off ⟨cells, h.evm⟩ b1
    have r1 (cells : List Cell) := reader_read ext (ptr.add off) ⟨cells, h.evm⟩ b2
    have a2 (cells : List Cell) := reader_advance ext ptr (Evm.calldataload (ptr.add off) h.evm) ⟨cells, h.evm⟩ tail
    have inner (cells : List Cell) := $(part a `law) ext (ptr.add (Evm.calldataload (ptr.add off) h.evm))
      Word.zero ⟨cells, h.evm⟩ ok
    simp only [decoderValue, TypeSystem.Ty.nominal, TypeSystem.Ty.applyMany, List.foldl_cons, List.foldl_nil, id]
      at inner rd
    solcore_run $label:ident [decoderValue]))

solcore_abi_decode_memory_tuple MemoryStringDecode from StringAttribs
  with TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.builtin TypeSystem.BuiltinType.string)
  as MemoryStringTupleDecode
solcore_abi_decode_memory_tuple MemoryBytesDecode from BytesAttribs
  with TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Std.std.bytes.id)
  as MemoryBytesTupleDecode

-- `(address, uint256)`: its attribs, `ABITuple` and `ABIElement`s.
solcore_abi_attribs_pair AddressAttribs UintAttribs as AddressUintAttribs
solcore_abi_attribs_tuple AddressUintAttribs as AddressUintTuple
solcore_abi_decode_tuple AddressUintDecode from AddressUintAttribs as AddressUintTupleDecode
solcore_abi_decode_element UintDecode as UintElementDecode
solcore_abi_decode_element AddressDecode as AddressElementDecode
solcore_abi_decode_element_pair AddressUintDecode from AddressAttribs UintAttribs using AddressUintTupleDecode
  as AddressUintElementDecode

end Solcore.Prove.StdLaws
