import StdProofs.Keccak
import StdProofs.Clear
import StdProofs.Panic
import StdProofs.Storage
import StdProofs.Mapping
import StdProofs.StorageGeneric
import StdProofs.Calls
import StdProofs.WordHelpers
import Solcore.Prove.Project.Entry.Prepare

/-! Storage arrays (`storage<array<t>>`): the length at the array's slot, the elements from the
keccak of the slot (`arrayData`), and the generic bodies over them.

- `solcore_storage_array at T as N with S` proves, at an element type `T` of one slot whose size
  package is `S`, the laws of `StorageSize<array<T>>`, `Length`, `storageArrayOffset`,
  `storageArrayElement`, `setLength`, `pop` and `LValueIdxAccess` at a `uint256` and a `word` index.
- `solcore_storage_array_values "t" at T as N with S` proves the laws of the array reference's
  `CanStore.load`, and, given how an element is written and read, of `push`, `RValueIdxAccess` at a
  `uint256` index and `readStorage`.
- `solcore_index_run` runs a body that checks an index against a length, which reverts with
  `Panic(0x32)` out of bounds.

An `address` element's read checks its word (`address(w)`), so `RValueIdxAccess` and `readStorage`
at `address` are written out; so are `push` and `RValueIdxAccess` at `string` and `bytes`
(`StorageBytes`). The file ends with `RValueIdxAccess` at a mapping. -/

namespace Solcore.Prove.StdLaws
open Lean Meta Elab Command
open Tactic Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word)
open StdTypes
open Project.Entry (field)

-- `array<t>` as a source type.
solcore_data arrayType : TypeSystem.Ty → TypeSystem.Ty := fun t =>
  TypeSystem.Ty.application
    (TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Std.std.array.id)) t

/-- An array's elements start at the keccak of its slot, as Solidity lays them out. -/
def arrayData (k : Word) : Word := Evm.hashBytes (Evm.wordBytes k)

/-- `v`, or the revert of `panic(code)` when `ok` fails. -/
def panicUnless (ok : Bool) (code : Word) (v : Value) : Except Stop Value :=
  if ok then .ok v else .error (.fault (.halted (.revert (panicBytes code))))

/-- The state `t`, or `panic(code)`'s memory over `s` when `ok` fails. -/
def panicStateUnless (ok : Bool) (code : Word) (s t : Evm.State) : Evm.State :=
  if ok then t else panicState code s

/-- `setLength(storage(k), n)` at an element of one slot: the slots between the old and the new
length are zeroed (after `hash1(k)` wrote its word at 0), and `n` is the new length at `k`. -/
def resizeState (k n : Word) (s : Evm.State) : Evm.State :=
  let old := s.storage k
  Evm.sstore k n (if n < old then clearFrom ((arrayData k).add n) (old.sub n).val Word.zero (hashWordMemory k s)
    else clearFrom ((arrayData k).add old) (n.sub old).val Word.zero (hashWordMemory k s))

/-- `push(storage(k), v)` at an element of one slot that writes the word `w`: the length grows by
one, and `w` goes to the new last element. -/
def pushState (k w : Word) (s : Evm.State) : Evm.State :=
  let n := s.storage k
  Evm.sstore ((arrayData k).add n) w (hashWordMemory k (resizeState k (n.add (Word.ofNatModulo 1)) s))

theorem word_mul_one (x : Word) : x.mul (Word.ofNatModulo 1) = x := by
  apply Fin.ext; simp [Word.mul, Word.ofNatModulo, Fin.val_mul, Nat.mod_eq_of_lt x.isLt]

theorem one_ne_zero_word : ¬ (Word.ofNatModulo 1 = Word.zero) := by decide

/-- At a stride of one slot, `storageArrayOffset`'s overflow test never holds. -/
theorem offset_one_fits (i : Word) : ¬ (Word.maximum.udiv (Word.ofNatModulo 1) < i) := by
  have : Word.maximum.udiv (Word.ofNatModulo 1) = Word.maximum := by decide
  rw [this]; exact Fin.not_lt.mpr (atMostMax i)

/-- `solcore_index_run N [facts] at i < n` runs `N`, a body that checks the index `i` against the
length `n` before it reads: when `i < n`, `solcore_run N` with `facts`; else `out_of_bounds()`
reverts with `Panic(0x32)`. The goal states the outcome by `panicUnless` and `panicStateUnless`, or
by an `if` on the check. -/
syntax "solcore_index_run " ident (" [" Parser.Tactic.simpLemma,* "]")? " at " term : tactic

macro_rules
  | `(tactic| solcore_index_run $N:ident $[[$facts,*]]? at $check) => do
    let `($i < $n) := check | Macro.throwErrorAt check "expected an index check `i < n`"
    let inBounds ← match facts with
      | none => `(tactic| solcore_run $N:ident [panicUnless, panicStateUnless, inside, ge])
      | some facts => `(tactic| solcore_run $N:ident [panicUnless, panicStateUnless, inside, ge, $facts,*])
    `(tactic| (
      by_cases inside : $i < $n
      · have ge : ¬ ($n ≤ $i) := Fin.not_le.mpr inside
        $inBounds:tactic
      · have ge : $n ≤ $i := Fin.not_lt.mp inside
        solcore_run $N:ident [panicUnless, panicStateUnless, boundsCode, inside, ge]))

/-- Laws of a storage array of `T`, an element of one slot whose size package is `S` (as
`layoutFor` or `SizeWord` names it):
- `N.Rep.law`, the reference's slot;
- `N.Size.law`: `StorageSize<array<T>>` is 1;
- `N.Length.law`: the length is the word at the slot;
- `N.Offset.law`: `storageArrayOffset(i)` is `i`;
- `N.Element.law`: `storageArrayElement(storage(k), i)` is `storage(arrayData k + i)`, after
  `hash1(k)` wrote its word at 0;
- `N.SetLength.law`, `resizeState`; `N.Pop.law`, `Panic(0x31)` on an empty array;
- `N.Lvalue.law` and `N.LvalueWord.law`: `arr[i]`'s reference at a `uint256` and a `word` index,
  `Panic(0x32)` unless `i` is below the length. -/
syntax "solcore_storage_array " "at " term " as " ident " with " ident : command

elab_rules : command
  | `(solcore_storage_array at $T as $N with $S) => do
    let T ← typeSyntax T
    let base := mkIdent ``Sol.Std.program
    let size ← `($(field S `layout).member)
    let arr ← `(arrayType $T)
    elabCommand (← `(solcore_storage_rep at $arr as $(field N `Rep)))
    let prep (def_ : Name) (label : Name) (types : Term) (ev : Option Term) : CommandElabM Unit := do
      let dict ← ev.mapM fun e => `(evidenceDictionary $e)
      elabCommand (← `(solcore_prepare $(mkIdent def_):ident as $(field N label) in $base at $types $[with $dict]?))
    let one ← `([$T])
    prep `Sol.Std.std.«impl#StorageSize<array($0)>».size.definition `Size one none
    prep `Sol.Std.std.«impl#Length<storage(array($0))>».length.definition `Length one none
    prep `Sol.Std.std.storageArrayOffset.definition `Offset one (some (← `([$size])))
    prep `Sol.Std.std.storageArrayElement.definition `Element one (some (← `([$size])))
    prep `Sol.Std.std.«impl#Array<storage(array($0))>».setLength.definition `SetLength one (some (← `([$size])))
    prep `Sol.Std.std.«impl#Array<storage(array($0))>».pop.definition `Pop one (some (← `([$size])))
    let lval := `Sol.Std.std.«impl#LValueIdxAccess<(storage(array($0)),$1),storage($0)>».lookup.definition
    prep lval `Lvalue (← `([$T, uintTy])) (some (← `([RepUint.member, $size])))
    prep lval `LvalueWord (← `([$T, TypeSystem.Ty.constructor (.builtin .word)])) (some (← `([RepWord.member, $size])))
    let p := mkIdent `p
    let ext := mkIdent `ext
    let k := mkIdent `k
    let i := mkIdent `i
    let n := mkIdent `n
    let h := mkIdent `h
    let proxy := mkIdent `proxy
    let law (label : Name) (xs : Array Ident) (ys : Array Ident) (stmt : Term) (tac : TSyntax `tactic) :
        CommandElabM Unit := do
      let bs ← xs.mapM fun x => `(bracketedBinder| ($x : Word))
      let vs ← ys.mapM fun y => `(bracketedBinder| ($y : Value))
      elabCommand (← `(@[solcore_law] theorem $(field (field N label) `law) {$p : Program}
          ($ext : Program.Extends $base $p) $bs* $vs* ($h : Heap) : $stmt := by $tac:tactic))
    let body (label : Name) : CommandElabM Term := `($(field (field N label) `body) $p)
    let ev (label : Name) : Ident := field (field N label) `evidence
    let inst (label : Name) : Ident := field (field N label) `instantiation
    let ref ← `(storedAt $arr)
    law `Size #[] #[proxy] (← `(CallOutcome (invokeBody $p $(← body `Size) [] [$proxy]) $h
        (.ok (.word (Word.ofNatModulo 1))) ($h).evm)) (← `(tactic| solcore_run $(field N `Size):ident))
    law `Length #[k] #[] (← `(CallOutcome (invokeBody $p $(← body `Length) [] [$ref $k]) $h
        (.ok (uintValue (($h).evm.storage $k))) ($h).evm)) (← `(tactic| solcore_run $(field N `Length):ident))
    law `Offset #[i] #[proxy] (← `(CallOutcome (applyFunction $p $(inst `Offset) $(ev `Offset) [.word $i, $proxy]) $h
        (.ok (.word $i)) ($h).evm))
      (← `(tactic| solcore_run $(field N `Offset):ident [one_ne_zero_word, offset_one_fits, word_mul_one]))
    law `Element #[k, i] #[] (← `(CallOutcome (applyFunction $p $(inst `Element) $(ev `Element) [$ref $k, .word $i]) $h
          (.ok (storedAt $T ((arrayData $k).add $i))) (hashWordMemory $k ($h).evm)))
      (← `(tactic| solcore_run $(field N `Element):ident [arrayData]))
    law `SetLength #[k, n] #[] (← `(CallOutcome (invokeBody $p $(← body `SetLength) $(ev `SetLength) [$ref $k, uintValue $n]) $h
          (.ok .unit) (resizeState $k $n ($h).evm)))
      (← `(tactic| (by_cases less : $n < ($h).evm.storage $k <;> solcore_run $(field N `SetLength):ident [resizeState, arrayData, less])))
    law `Pop #[k] #[] (← `(let ok := decide (($h).evm.storage $k ≠ Word.zero)
        CallOutcome (invokeBody $p $(← body `Pop) $(ev `Pop) [$ref $k]) $h
          (panicUnless ok (Word.ofNatModulo 0x31) .unit)
          (panicStateUnless ok (Word.ofNatModulo 0x31) ($h).evm
            (resizeState $k ((($h).evm.storage $k).sub (Word.ofNatModulo 1)) ($h).evm))))
      (← `(tactic| (dsimp only; by_cases zero : ($h).evm.storage $k = Word.zero <;> solcore_run $(field N `Pop):ident [panicUnless, panicStateUnless, zero, uint_constructed])))
    for (label, index) in [(`Lvalue, ← `(uintValue)), (`LvalueWord, ← `(Value.word))] do
      law label #[k, i] #[] (← `(let ok := decide ($i < ($h).evm.storage $k)
          CallOutcome (invokeBody $p $(← body label) $(ev label) [.product ($ref $k) ($index $i)]) $h
            (panicUnless ok (Word.ofNatModulo 0x32) (storedAt $T ((arrayData $k).add $i)))
            (panicStateUnless ok (Word.ofNatModulo 0x32) ($h).evm (hashWordMemory $k ($h).evm))))
        (← `(tactic| (dsimp only; solcore_index_run $(field N label):ident at $i < ($h).evm.storage $k)))

/-- Laws of the values of a storage array of `T` (std's spelling `"t"`), whose arrays
`solcore_storage_array at T as N with S` named:
- `N.Load.law`, when std has `StorageCopy<t>` (not at `bool`): loading a `storage<array<T>>` field
  gives its reference;
- with `push (x : X) => (v, w)`, `N.Push.law`: `push` of the value `v` is `Panic(0x41)` at the
  largest length, else the length grows by one and the word `w` goes to the new element
  (`pushState`);
- with `reads w => r`, `N.Rvalue.law`: `arr[i]` at a `uint256` index is `Panic(0x32)` unless `i` is
  below the length, else the value `r` of the element's word `w`; and `N.Read.law`:
  `readStorage(storage(k))` is the value `r` of slot `k`'s word. -/
syntax "solcore_storage_array_values " str " at " term " as " ident " with " ident
    (&" push " "(" ident " : " term ")" " => " "(" term ", " term ")")?
    (&" reads " ident " => " term)? : command

/-- The member `member` of the impl `impl` of the module `module`, `impl` as std spells it
(`"CanWrite<storage(bool),bool>"`): `module.«impl#impl».member`. -/
def implIdent (module : Name) (impl : String) (member : Name) : Ident :=
  mkIdent (module ++ Name.mkSimple s!"impl#{impl}" ++ member)

elab_rules : command
  | `(solcore_storage_array_values $t:str at $T as $N with $S
        $[push ($x : $X) => ($v, $w)]? $[reads $r => $read]?) => do
    let t := t.getString
    let T ← typeSyntax T
    let base := mkIdent ``Sol.Std.program
    let size ← `($(field S `layout).member)
    let member (impl : String) : CommandElabM Term := `(discharge $(implIdent `Sol.Std.std impl `signature) [] [])
    let canWrite ← member s!"CanWrite<storage({t}),{t}>"
    let canStore ← member s!"CanStore<storage({t}),{t}>"
    let copy ← member s!"StorageCopy<{t}>"
    let prep (def_ : Name) (label : Name) (types : Term) (ev : Term) : CommandElabM Unit := do
      elabCommand (← `(solcore_prepare $(mkIdent def_):ident as $(field N label) in $base at $types
        with evidenceDictionary $ev))
    let p := mkIdent `p
    let ext := mkIdent `ext
    let k := mkIdent `k
    let i := mkIdent `i
    let h := mkIdent `h
    let law (label : Name) (binders : Array (TSyntax ``Parser.Term.bracketedBinder)) (stmt : Term)
        (tac : TSyntax `tactic) : CommandElabM Unit := do
      elabCommand (← `(@[solcore_law] theorem $(field (field N label) `law) {$p : Program}
          ($ext : Program.Extends $base $p) $binders* ($h : Heap) : $stmt := by $tac:tactic))
    let body (label : Name) : Term := Syntax.mkApp (field (field N label) `body) #[p]
    let ev (label : Name) : Ident := field (field N label) `evidence
    let arr ← `(storedAt (arrayType $T) $k)
    let kBinder ← `(bracketedBinder| ($k : Word))
    if let (some x, some X, some v, some w) := (x, X, v, w) then
      prep `Sol.Std.std.«impl#ArrayPush<storage(array($0)),$1>».push.definition `Push (← `([$T, $T]))
        (← `([$canWrite, $size]))
      law `Push #[kBinder, ← `(bracketedBinder| ($x : $X))]
        (← `(let ok := decide (($h).evm.storage $k ≠ Word.maximum)
          CallOutcome (invokeBody $p $(body `Push) $(ev `Push) [$arr, $v]) $h
            (panicUnless ok (Word.ofNatModulo 0x41) .unit)
            (panicStateUnless ok (Word.ofNatModulo 0x41) ($h).evm (pushState $k ($w) ($h).evm))))
        (← `(tactic| (dsimp only; by_cases full : ($h).evm.storage $k = Word.maximum <;>
          solcore_run $(field N `Push):ident [panicUnless, panicStateUnless, pushState, full, uint_constructed])))
    if let (some r, some read) := (r, read) then
      -- The value of a word: `read` with the word in place of `r`.
      let valueOf (word : Term) : Term := ⟨read.raw.rewriteBottomUp fun s =>
        if s.isIdent && s.getId == r.getId then word.raw else s⟩
      prep `Sol.Std.std.«impl#RValueIdxAccess<(storage(array($0)),$2),$1>».lookup.definition `Rvalue
        (← `([$T, $T, uintTy])) (← `([$canStore, RepUint.member, $size]))
      law `Rvalue #[kBinder, ← `(bracketedBinder| ($i : Word))]
        (← `(let ok := decide ($i < ($h).evm.storage $k)
          CallOutcome (invokeBody $p $(body `Rvalue) $(ev `Rvalue) [.product $arr (uintValue $i)]) $h
            (panicUnless ok (Word.ofNatModulo 0x32) $(valueOf (← `(($h).evm.storage ((arrayData $k).add $i)))))
            (panicStateUnless ok (Word.ofNatModulo 0x32) ($h).evm (hashWordMemory $k ($h).evm))))
        (← `(tactic| (dsimp only; solcore_index_run $(field N `Rvalue):ident at $i < ($h).evm.storage $k)))
      prep `Sol.Std.std.readStorage.definition `Read (← `([$T])) (← `([$canStore]))
      law `Read #[kBinder]
        (← `(CallOutcome (applyFunction $p $(field (field N `Read) `instantiation) $(ev `Read) [storedAt $T $k]) $h
            (.ok $(valueOf (← `(($h).evm.storage $k)))) ($h).evm))
        (← `(tactic| solcore_run $(field N `Read):ident))
    unless (← getEnv).contains (implIdent `Sol.Std.std s!"StorageCopy<{t}>" `signature).getId do return
    prep `Sol.Std.std.«impl#CanStore<storage(array($0)),storage(array($0))>».load.definition `Load (← `([$T]))
      (← `([$copy, $size]))
    law `Load #[kBinder] (← `(CallOutcome (invokeBody $p $(body `Load) $(ev `Load) [$arr]) $h (.ok $arr) ($h).evm))
      (← `(tactic| solcore_run $(field N `Load):ident))

set_option quotPrecheck false
local notation "boolTy" =>
  TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.builtin TypeSystem.BuiltinType.bool)

-- The one-slot sizes of `bytes32`, `string`, `bytes` and their memory references, with their laws.
solcore_size_leaf Sol.Std.std.«impl#StorageSize<bytes32>» : 1 as SizeBytes32
solcore_size_leaf Sol.Std.std.«impl#StorageSize<string>» : 1 as SizeString
solcore_size_leaf Sol.Std.std.«impl#StorageSize<bytes>» : 1 as SizeBytes
solcore_size_leaf Sol.Std.std.«impl#StorageSize<memory(string)>» : 1 as SizeMemoryString
solcore_size_leaf Sol.Std.std.«impl#StorageSize<memory(bytes)>» : 1 as SizeMemoryBytes

-- At std's one-slot element types.
solcore_storage_array at wordTy as ArrayWord with SizeWord
solcore_storage_array at uintTy as ArrayUint with SizeUint
solcore_storage_array at addressTy as ArrayAddress with SizeAddress
solcore_storage_array at boolTy as ArrayBool with SizeBool
solcore_storage_array at bytes32Ty as ArrayBytes32 with SizeBytes32
solcore_storage_array at stringTy as ArrayString with SizeString
solcore_storage_array at bytesTy as ArrayBytes with SizeBytes

solcore_storage_array_values "word" at wordTy as ArrayWord with SizeWord
  push (x : Word) => (.word x, x)
  reads w => .word w
solcore_storage_array_values "uint256" at uintTy as ArrayUint with SizeUint
  push (x : Word) => (uintValue x, x)
  reads w => uintValue w
solcore_storage_array_values "bool" at boolTy as ArrayBool with SizeBool
  push (x : Bool) => (.bool x, flagWord x)
  reads w => Value.bool (decide (w ≠ Word.zero))
solcore_storage_array_values "address" at addressTy as ArrayAddress with SizeAddress
  push (x : Word) => (addressValue x, x)
solcore_storage_array_values "string" at stringTy as ArrayString with SizeString
solcore_storage_array_values "bytes" at bytesTy as ArrayBytes with SizeBytes
solcore_storage_array_values "bytes32" at bytes32Ty as ArrayBytes32 with SizeBytes32

solcore_prepare Sol.Std.std.«impl#RValueIdxAccess<(storage(array($0)),$2),$1>».lookup.definition as ArrayAddress.Rvalue
  at [addressTy, addressTy, uintTy] with evidenceDictionary
  [discharge Sol.Std.std.«impl#CanStore<storage(address),address>».signature [] [], RepUint.member, SizeAddress.layout.member]
solcore_prepare Sol.Std.std.readStorage.definition as ArrayAddress.Read at [addressTy]
  with evidenceDictionary [discharge Sol.Std.std.«impl#CanStore<storage(address),address>».signature [] []]

section
variable {p : Program} (ext : Sol.Std.program.Extends p)
include ext

/-- `arr[i]` read at an `address` element: `Panic(0x32)` unless `i` is below the length, then the
address check of the element's word. -/
@[solcore_law] theorem ArrayAddress.Rvalue.law (k i : Word) (h : Heap) :
    let ok := decide (i < h.evm.storage k)
    let w := h.evm.storage ((arrayData k).add i)
    CallOutcome (invokeBody p (ArrayAddress.Rvalue.body p) ArrayAddress.Rvalue.evidence [.product (storedAt (arrayType addressTy) k) (uintValue i)]) h
      (if ok then guardedResult (decide (AddressClean w)) (addressValue w) dirtyAddress
        else .error (.fault (.halted (.revert (panicBytes (Word.ofNatModulo 0x32))))))
      (if ok then guardedState (decide (AddressClean w)) dirtyAddress (hashWordMemory k h.evm)
        else panicState (Word.ofNatModulo 0x32) h.evm) := by
  dsimp only
  by_cases clean : AddressClean (h.evm.storage ((arrayData k).add i)) <;>
    solcore_index_run ArrayAddress.Rvalue [guardedResult, guardedState, AddressClean, clean] at i < h.evm.storage k

/-- `readStorage(storage(k))` at `address`: the address check of the slot's word. -/
@[solcore_law] theorem ArrayAddress.Read.law (k : Word) (h : Heap) :
    CallOutcome (applyFunction p ArrayAddress.Read.instantiation ArrayAddress.Read.evidence [storedAt addressTy k]) h
      (guardedResult (decide (AddressClean (h.evm.storage k))) (addressValue (h.evm.storage k)) dirtyAddress)
      (guardedState (decide (AddressClean (h.evm.storage k))) dirtyAddress h.evm) := by
  by_cases clean : AddressClean (h.evm.storage k) <;>
    solcore_run ArrayAddress.Read [guardedResult, guardedState, AddressClean, clean]
end

/-! `RValueIdxAccess` at a mapping, `m[key]` read: `readStorage` at the key's hash slot, after
`hash2` wrote the slot and the key at 0 and 32. At keys `address`, `uint256` and `word`, and
values `word`, `uint256` and `bool`; `m[key]`'s reference is `solcore_mapping`'s. -/
-- The reference, load and `LValueIdxAccess` laws at each pair (`AddressUintMap` is `Mapping`'s).
solcore_mapping addressTy wordTy using RepAddress.member RepAddress.encode as MapAddressWord
solcore_mapping addressTy boolTy using RepAddress.member RepAddress.encode as MapAddressBool
solcore_mapping uintTy wordTy using RepUint.member RepUint.encode as MapUintWord
solcore_mapping uintTy uintTy using RepUint.member RepUint.encode as MapUintUint
solcore_mapping uintTy boolTy using RepUint.member RepUint.encode as MapUintBool
solcore_mapping wordTy wordTy using RepWord.member RepWord.encode as MapWordWord
solcore_mapping wordTy uintTy using RepWord.member RepWord.encode as MapWordUint
solcore_mapping wordTy boolTy using RepWord.member RepWord.encode as MapWordBool

solcore_prepare Sol.Std.std.«impl#RValueIdxAccess<(storage(mapping($0,$1)),$0),$1>».lookup.definition
  as MapAddressWord.Rvalue at [addressTy, wordTy] with evidenceDictionary [discharge Sol.Std.std.«impl#CanStore<storage(word),word>».signature [] [], RepAddress.member]
solcore_prepare Sol.Std.std.«impl#RValueIdxAccess<(storage(mapping($0,$1)),$0),$1>».lookup.definition
  as MapAddressUint.Rvalue at [addressTy, uintTy] with evidenceDictionary [discharge Sol.Std.std.«impl#CanStore<storage(uint256),uint256>».signature [] [], RepAddress.member]
solcore_prepare Sol.Std.std.«impl#RValueIdxAccess<(storage(mapping($0,$1)),$0),$1>».lookup.definition
  as MapAddressBool.Rvalue at [addressTy, boolTy] with evidenceDictionary [discharge Sol.Std.std.«impl#CanStore<storage(bool),bool>».signature [] [], RepAddress.member]
solcore_prepare Sol.Std.std.«impl#RValueIdxAccess<(storage(mapping($0,$1)),$0),$1>».lookup.definition
  as MapUintWord.Rvalue at [uintTy, wordTy] with evidenceDictionary [discharge Sol.Std.std.«impl#CanStore<storage(word),word>».signature [] [], RepUint.member]
solcore_prepare Sol.Std.std.«impl#RValueIdxAccess<(storage(mapping($0,$1)),$0),$1>».lookup.definition
  as MapUintUint.Rvalue at [uintTy, uintTy] with evidenceDictionary [discharge Sol.Std.std.«impl#CanStore<storage(uint256),uint256>».signature [] [], RepUint.member]
solcore_prepare Sol.Std.std.«impl#RValueIdxAccess<(storage(mapping($0,$1)),$0),$1>».lookup.definition
  as MapUintBool.Rvalue at [uintTy, boolTy] with evidenceDictionary [discharge Sol.Std.std.«impl#CanStore<storage(bool),bool>».signature [] [], RepUint.member]
solcore_prepare Sol.Std.std.«impl#RValueIdxAccess<(storage(mapping($0,$1)),$0),$1>».lookup.definition
  as MapWordWord.Rvalue at [wordTy, wordTy] with evidenceDictionary [discharge Sol.Std.std.«impl#CanStore<storage(word),word>».signature [] [], RepWord.member]
solcore_prepare Sol.Std.std.«impl#RValueIdxAccess<(storage(mapping($0,$1)),$0),$1>».lookup.definition
  as MapWordUint.Rvalue at [wordTy, uintTy] with evidenceDictionary [discharge Sol.Std.std.«impl#CanStore<storage(uint256),uint256>».signature [] [], RepWord.member]
solcore_prepare Sol.Std.std.«impl#RValueIdxAccess<(storage(mapping($0,$1)),$0),$1>».lookup.definition
  as MapWordBool.Rvalue at [wordTy, boolTy] with evidenceDictionary [discharge Sol.Std.std.«impl#CanStore<storage(bool),bool>».signature [] [], RepWord.member]

section
variable {p : Program} (ext : Sol.Std.program.Extends p)
include ext

@[solcore_law] theorem MapAddressWord.Rvalue.law (m key : Word) (h : Heap) :
    CallOutcome (invokeBody p (MapAddressWord.Rvalue.body p) MapAddressWord.Rvalue.evidence
        [.product (storedAt (mapType addressTy wordTy) m) (addressValue key)]) h
      (.ok (.word (h.evm.storage (mapSlot m key)))) (hashMemory m key h.evm) := by
  solcore_run MapAddressWord.Rvalue

@[solcore_law] theorem MapAddressUint.Rvalue.law (m key : Word) (h : Heap) :
    CallOutcome (invokeBody p (MapAddressUint.Rvalue.body p) MapAddressUint.Rvalue.evidence
        [.product (storedAt (mapType addressTy uintTy) m) (addressValue key)]) h
      (.ok (uintValue (h.evm.storage (mapSlot m key)))) (hashMemory m key h.evm) := by
  solcore_run MapAddressUint.Rvalue

@[solcore_law] theorem MapAddressBool.Rvalue.law (m key : Word) (h : Heap) :
    CallOutcome (invokeBody p (MapAddressBool.Rvalue.body p) MapAddressBool.Rvalue.evidence
        [.product (storedAt (mapType addressTy boolTy) m) (addressValue key)]) h
      (.ok (Value.bool (decide (h.evm.storage (mapSlot m key) ≠ Word.zero)))) (hashMemory m key h.evm) := by
  solcore_run MapAddressBool.Rvalue

@[solcore_law] theorem MapUintWord.Rvalue.law (m key : Word) (h : Heap) :
    CallOutcome (invokeBody p (MapUintWord.Rvalue.body p) MapUintWord.Rvalue.evidence
        [.product (storedAt (mapType uintTy wordTy) m) (uintValue key)]) h
      (.ok (.word (h.evm.storage (mapSlot m key)))) (hashMemory m key h.evm) := by
  solcore_run MapUintWord.Rvalue

@[solcore_law] theorem MapUintUint.Rvalue.law (m key : Word) (h : Heap) :
    CallOutcome (invokeBody p (MapUintUint.Rvalue.body p) MapUintUint.Rvalue.evidence
        [.product (storedAt (mapType uintTy uintTy) m) (uintValue key)]) h
      (.ok (uintValue (h.evm.storage (mapSlot m key)))) (hashMemory m key h.evm) := by
  solcore_run MapUintUint.Rvalue

@[solcore_law] theorem MapUintBool.Rvalue.law (m key : Word) (h : Heap) :
    CallOutcome (invokeBody p (MapUintBool.Rvalue.body p) MapUintBool.Rvalue.evidence
        [.product (storedAt (mapType uintTy boolTy) m) (uintValue key)]) h
      (.ok (Value.bool (decide (h.evm.storage (mapSlot m key) ≠ Word.zero)))) (hashMemory m key h.evm) := by
  solcore_run MapUintBool.Rvalue

@[solcore_law] theorem MapWordWord.Rvalue.law (m key : Word) (h : Heap) :
    CallOutcome (invokeBody p (MapWordWord.Rvalue.body p) MapWordWord.Rvalue.evidence
        [.product (storedAt (mapType wordTy wordTy) m) (Value.word key)]) h
      (.ok (.word (h.evm.storage (mapSlot m key)))) (hashMemory m key h.evm) := by
  solcore_run MapWordWord.Rvalue

@[solcore_law] theorem MapWordUint.Rvalue.law (m key : Word) (h : Heap) :
    CallOutcome (invokeBody p (MapWordUint.Rvalue.body p) MapWordUint.Rvalue.evidence
        [.product (storedAt (mapType wordTy uintTy) m) (Value.word key)]) h
      (.ok (uintValue (h.evm.storage (mapSlot m key)))) (hashMemory m key h.evm) := by
  solcore_run MapWordUint.Rvalue

@[solcore_law] theorem MapWordBool.Rvalue.law (m key : Word) (h : Heap) :
    CallOutcome (invokeBody p (MapWordBool.Rvalue.body p) MapWordBool.Rvalue.evidence
        [.product (storedAt (mapType wordTy boolTy) m) (Value.word key)]) h
      (.ok (Value.bool (decide (h.evm.storage (mapSlot m key) ≠ Word.zero)))) (hashMemory m key h.evm) := by
  solcore_run MapWordBool.Rvalue
end


/-! The word helpers' laws before plan V, now `WordHelpers`' registered ones; kept until V10. -/

@[deprecated wordDiv_law (since := "2026-12-12")]
theorem arrayWordDiv_law : type_of% @wordDiv_law := @wordDiv_law
@[deprecated mulWord_law (since := "2026-12-12")]
theorem arrayMulWord_law : type_of% @mulWord_law := @mulWord_law
@[deprecated wordMul_law (since := "2026-12-12")]
theorem arrayWordMul_law : type_of% @wordMul_law := @wordMul_law
@[deprecated outOfBounds_law (since := "2026-12-12")]
theorem arrayOutOfBounds_law : type_of% @outOfBounds_law := @outOfBounds_law

end Solcore.Prove.StdLaws
