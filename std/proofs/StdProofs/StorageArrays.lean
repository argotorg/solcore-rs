import StdProofs.Keccak
import StdProofs.Clear
import StdProofs.Panic
import StdProofs.Storage
import StdProofs.Mapping
import StdProofs.StorageGeneric
import StdProofs.Calls

/-! Storage arrays (`storage<array<t>>`): the length at the array's slot, the elements from the
keccak of the slot (`arrayData`), and the generic bodies over them. `solcore_storage_array at T as
N with S` proves, at an element type `T` of one slot whose size package is `S`, the laws of
`StorageSize<array<T>>`, `Length`, `storageArrayOffset`, `storageArrayElement`, `setLength`, `pop`
and `LValueIdxAccess` at a `uint256` and a `word` index. `solcore_storage_array_values` adds, at a
leaf `T` given its storage evidence and how its value is written and read, `push`,
`RValueIdxAccess`, `readStorage` and the array reference's `CanStore.load`. -/

namespace Solcore.Prove.StdLaws
open Lean Meta Elab Command
open Tactic Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word)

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

-- The word helpers `storageArrayOffset` and the index check call. Their registered laws are
-- lane Q's; these unregistered ones are passed as facts.
solcore_prepare Sol.Std.std.«impl#Div<word>».div.definition as ArrayWordDiv
solcore_prepare Sol.Std.std.mulWord.definition as ArrayMulWord
solcore_prepare Sol.Std.std.«impl#Mul<word>».mul.definition as ArrayWordMul
solcore_prepare Sol.Std.std.out_of_bounds.definition as ArrayOutOfBounds

section
variable {p : Program} (ext : Sol.Std.program.Extends p)
include ext

theorem arrayWordDiv_law (a b : Word) (h : Heap) :
    CallOutcome (invokeBody p (ArrayWordDiv.body p) [] [.word a, .word b]) h (.ok (.word (a.udiv b))) h.evm := by
  solcore_run ArrayWordDiv

theorem arrayMulWord_law (a b : Word) (h : Heap) :
    CallOutcome (applyFunction p ArrayMulWord.instantiation [] [.word a, .word b]) h
      (.ok (.word (a.mul b))) h.evm := by
  solcore_run ArrayMulWord

theorem arrayWordMul_law (a b : Word) (h : Heap) :
    CallOutcome (invokeBody p (ArrayWordMul.body p) [] [.word a, .word b]) h (.ok (.word (a.mul b))) h.evm := by
  have := arrayMulWord_law ext
  solcore_run ArrayWordMul

theorem arrayOutOfBounds_law (h : Heap) :
    CallOutcome (applyFunction p ArrayOutOfBounds.instantiation [] []) h
      (.error (.fault (.halted (.revert (panicBytes (Word.ofNatModulo 0x32))))))
      (panicState (Word.ofNatModulo 0x32) h.evm) := by
  solcore_run ArrayOutOfBounds
end

private def child (label : Ident) (field : Name) : Ident := mkIdentFrom label (label.getId ++ field)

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
    let size ← `($(child S `layout).member)
    let arr ← `(arrayType $T)
    elabCommand (← `(solcore_storage_rep at $arr as $(child N `Rep)))
    let prep (def_ : Name) (label : Name) (types : Term) (ev : Option Term) : CommandElabM Unit := do
      let dict ← ev.mapM fun e => `(evidenceDictionary $e)
      elabCommand (← `(solcore_prepare $(mkIdent def_):ident as $(child N label) in $base at $types $[with $dict]?))
    let one ← `([$T])
    prep `Sol.Std.std.«impl#StorageSize<array($0)>».size.definition `Size one none
    prep `Sol.Std.std.«impl#Length<storage(array($0))>».length.definition `Length one none
    prep `Sol.Std.std.storageArrayOffset.definition `Offset one (some (← `([$size])))
    prep `Sol.Std.std.storageArrayElement.definition `Element one (some (← `([$size])))
    prep `Sol.Std.std.«impl#Array<storage(array($0))>».setLength.definition `SetLength one (some (← `([$size])))
    prep `Sol.Std.std.«impl#Array<storage(array($0))>».pop.definition `Pop one (some (← `([$size])))
    let lval := `Sol.Std.std.«impl#LValueIdxAccess<(storage(array($0)),$1),storage($0)>».lookup.definition
    prep lval `Lvalue (← `([$T, uintTy])) (some (← `([RepUint.member, $size])))
    prep lval `LvalueWord (← `([$T, TypeSystem.Ty.constructor (.builtin .word)]))
      (some (← `([RepWord.member, $size])))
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
      elabCommand (← `(@[solcore_law] theorem $(child (child N label) `law) {$p : Program}
          ($ext : Program.Extends $base $p) $bs* $vs* ($h : Heap) : $stmt := by $tac:tactic))
    let body (label : Name) : CommandElabM Term := `($(child (child N label) `body) $p)
    let ev (label : Name) : Ident := child (child N label) `evidence
    let inst (label : Name) : Ident := child (child N label) `instantiation
    let ref ← `(storedAt $arr)
    law `Size #[] #[proxy] (← `(CallOutcome (invokeBody $p $(← body `Size) [] [$proxy]) $h
        (.ok (.word (Word.ofNatModulo 1))) ($h).evm)) (← `(tactic| solcore_run $(child N `Size):ident))
    law `Length #[k] #[] (← `(CallOutcome (invokeBody $p $(← body `Length) [] [$ref $k]) $h
        (.ok (uintValue (($h).evm.storage $k))) ($h).evm)) (← `(tactic| solcore_run $(child N `Length):ident))
    law `Offset #[i] #[proxy] (← `(CallOutcome (applyFunction $p $(inst `Offset) $(ev `Offset) [.word $i, $proxy]) $h
        (.ok (.word $i)) ($h).evm))
      (← `(tactic| (have hdiv := arrayWordDiv_law $ext; have hmul := arrayWordMul_law $ext; solcore_run $(child N `Offset):ident [one_ne_zero_word, offset_one_fits, word_mul_one])))
    law `Element #[k, i] #[] (← `(CallOutcome (applyFunction $p $(inst `Element) $(ev `Element) [$ref $k, .word $i]) $h
          (.ok (storedAt $T ((arrayData $k).add $i))) (hashWordMemory $k ($h).evm)))
      (← `(tactic| solcore_run $(child N `Element):ident [arrayData]))
    law `SetLength #[k, n] #[] (← `(CallOutcome (invokeBody $p $(← body `SetLength) $(ev `SetLength) [$ref $k, uintValue $n]) $h
          (.ok .unit) (resizeState $k $n ($h).evm)))
      (← `(tactic| (by_cases less : $n < ($h).evm.storage $k <;> solcore_run $(child N `SetLength):ident [resizeState, arrayData, less])))
    law `Pop #[k] #[] (← `(let ok := decide (($h).evm.storage $k ≠ Word.zero)
        CallOutcome (invokeBody $p $(← body `Pop) $(ev `Pop) [$ref $k]) $h
          (panicUnless ok (Word.ofNatModulo 0x31) .unit)
          (panicStateUnless ok (Word.ofNatModulo 0x31) ($h).evm
            (resizeState $k ((($h).evm.storage $k).sub (Word.ofNatModulo 1)) ($h).evm))))
      (← `(tactic| (dsimp only; by_cases zero : ($h).evm.storage $k = Word.zero <;> solcore_run $(child N `Pop):ident [panicUnless, panicStateUnless, zero, uint_constructed])))
    for (label, index) in [(`Lvalue, ← `(uintValue)), (`LvalueWord, ← `(Value.word))] do
      law label #[k, i] #[] (← `(let ok := decide ($i < ($h).evm.storage $k)
          CallOutcome (invokeBody $p $(← body label) $(ev label) [.product ($ref $k) ($index $i)]) $h
            (panicUnless ok (Word.ofNatModulo 0x32) (storedAt $T ((arrayData $k).add $i)))
            (panicStateUnless ok (Word.ofNatModulo 0x32) ($h).evm (hashWordMemory $k ($h).evm))))
        (← `(tactic| (dsimp only; by_cases inside : $i < ($h).evm.storage $k <;> first | (have ge : ¬ (($h).evm.storage $k ≤ $i) := Fin.not_le.mpr inside; solcore_run $(child N label):ident [panicUnless, panicStateUnless, inside, ge]) | (have ge : ($h).evm.storage $k ≤ $i := Fin.not_lt.mp inside; have hoob := arrayOutOfBounds_law $ext; solcore_run $(child N label):ident [panicUnless, panicStateUnless, inside, ge]))))

set_option quotPrecheck false
local notation "bytes32Ty" => TypeSystem.Ty.constructor (.declaration Sol.Std.std.bytes32.id)
local notation "stringTy" => TypeSystem.Ty.constructor (.builtin .string)
local notation "bytesTy" => TypeSystem.Ty.constructor (.declaration Sol.Std.std.bytes.id)

-- The one-slot sizes of `bytes32`, `string`, `bytes` and their memory references, with their laws.
solcore_size_leaf Sol.Std.std.«impl#StorageSize<bytes32>» : 1 as SizeBytes32
solcore_size_leaf Sol.Std.std.«impl#StorageSize<string>» : 1 as SizeString
solcore_size_leaf Sol.Std.std.«impl#StorageSize<bytes>» : 1 as SizeBytes
solcore_size_leaf Sol.Std.std.«impl#StorageSize<memory(string)>» : 1 as SizeMemoryString
solcore_size_leaf Sol.Std.std.«impl#StorageSize<memory(bytes)>» : 1 as SizeMemoryBytes

-- At std's one-slot element types.
solcore_storage_array at TypeSystem.Ty.constructor (.builtin .word) as ArrayWord with SizeWord
solcore_storage_array at uintTy as ArrayUint with SizeUint
solcore_storage_array at addressTy as ArrayAddress with SizeAddress
solcore_storage_array at TypeSystem.Ty.constructor (.builtin .bool) as ArrayBool with SizeBool
solcore_storage_array at bytes32Ty as ArrayBytes32 with SizeBytes32
solcore_storage_array at stringTy as ArrayString with SizeString
solcore_storage_array at bytesTy as ArrayBytes with SizeBytes

solcore_prepare Sol.Std.std.«impl#ArrayPush<storage(array($0)),$1>».push.definition as ArrayWord.Push
  at [TypeSystem.Ty.constructor (.builtin .word), TypeSystem.Ty.constructor (.builtin .word)] with evidenceDictionary [discharge Sol.Std.std.«impl#CanWrite<storage(word),word>».signature [] [], SizeWord.layout.member]
solcore_prepare Sol.Std.std.«impl#RValueIdxAccess<(storage(array($0)),$2),$1>».lookup.definition as ArrayWord.Rvalue
  at [TypeSystem.Ty.constructor (.builtin .word), TypeSystem.Ty.constructor (.builtin .word), uintTy] with evidenceDictionary [discharge Sol.Std.std.«impl#CanStore<storage(word),word>».signature [] [], RepUint.member, SizeWord.layout.member]
solcore_prepare Sol.Std.std.readStorage.definition as ArrayWord.Read at [TypeSystem.Ty.constructor (.builtin .word)]
  with evidenceDictionary [discharge Sol.Std.std.«impl#CanStore<storage(word),word>».signature [] []]
solcore_prepare Sol.Std.std.«impl#CanStore<storage(array($0)),storage(array($0))>».load.definition as ArrayWord.Load
  at [TypeSystem.Ty.constructor (.builtin .word)] with evidenceDictionary [discharge Sol.Std.std.«impl#StorageCopy<word>».signature [] [], SizeWord.layout.member]
solcore_prepare Sol.Std.std.«impl#ArrayPush<storage(array($0)),$1>».push.definition as ArrayUint.Push
  at [uintTy, uintTy] with evidenceDictionary [discharge Sol.Std.std.«impl#CanWrite<storage(uint256),uint256>».signature [] [], SizeUint.layout.member]
solcore_prepare Sol.Std.std.«impl#RValueIdxAccess<(storage(array($0)),$2),$1>».lookup.definition as ArrayUint.Rvalue
  at [uintTy, uintTy, uintTy] with evidenceDictionary [discharge Sol.Std.std.«impl#CanStore<storage(uint256),uint256>».signature [] [], RepUint.member, SizeUint.layout.member]
solcore_prepare Sol.Std.std.readStorage.definition as ArrayUint.Read at [uintTy]
  with evidenceDictionary [discharge Sol.Std.std.«impl#CanStore<storage(uint256),uint256>».signature [] []]
solcore_prepare Sol.Std.std.«impl#CanStore<storage(array($0)),storage(array($0))>».load.definition as ArrayUint.Load
  at [uintTy] with evidenceDictionary [discharge Sol.Std.std.«impl#StorageCopy<uint256>».signature [] [], SizeUint.layout.member]
solcore_prepare Sol.Std.std.«impl#ArrayPush<storage(array($0)),$1>».push.definition as ArrayBool.Push
  at [TypeSystem.Ty.constructor (.builtin .bool), TypeSystem.Ty.constructor (.builtin .bool)] with evidenceDictionary [discharge Sol.Std.std.«impl#CanWrite<storage(bool),bool>».signature [] [], SizeBool.layout.member]
solcore_prepare Sol.Std.std.«impl#RValueIdxAccess<(storage(array($0)),$2),$1>».lookup.definition as ArrayBool.Rvalue
  at [TypeSystem.Ty.constructor (.builtin .bool), TypeSystem.Ty.constructor (.builtin .bool), uintTy] with evidenceDictionary [discharge Sol.Std.std.«impl#CanStore<storage(bool),bool>».signature [] [], RepUint.member, SizeBool.layout.member]
solcore_prepare Sol.Std.std.readStorage.definition as ArrayBool.Read at [TypeSystem.Ty.constructor (.builtin .bool)]
  with evidenceDictionary [discharge Sol.Std.std.«impl#CanStore<storage(bool),bool>».signature [] []]
solcore_prepare Sol.Std.std.«impl#ArrayPush<storage(array($0)),$1>».push.definition as ArrayAddress.Push
  at [addressTy, addressTy] with evidenceDictionary [discharge Sol.Std.std.«impl#CanWrite<storage(address),address>».signature [] [], SizeAddress.layout.member]
solcore_prepare Sol.Std.std.«impl#RValueIdxAccess<(storage(array($0)),$2),$1>».lookup.definition as ArrayAddress.Rvalue
  at [addressTy, addressTy, uintTy] with evidenceDictionary [discharge Sol.Std.std.«impl#CanStore<storage(address),address>».signature [] [], RepUint.member, SizeAddress.layout.member]
solcore_prepare Sol.Std.std.readStorage.definition as ArrayAddress.Read at [addressTy]
  with evidenceDictionary [discharge Sol.Std.std.«impl#CanStore<storage(address),address>».signature [] []]
solcore_prepare Sol.Std.std.«impl#CanStore<storage(array($0)),storage(array($0))>».load.definition as ArrayAddress.Load
  at [addressTy] with evidenceDictionary [discharge Sol.Std.std.«impl#StorageCopy<address>».signature [] [], SizeAddress.layout.member]
solcore_prepare Sol.Std.std.«impl#CanStore<storage(array($0)),storage(array($0))>».load.definition as ArrayString.Load
  at [stringTy] with evidenceDictionary [discharge Sol.Std.std.«impl#StorageCopy<string>».signature [] [], SizeString.layout.member]
solcore_prepare Sol.Std.std.«impl#CanStore<storage(array($0)),storage(array($0))>».load.definition as ArrayBytes.Load
  at [bytesTy] with evidenceDictionary [discharge Sol.Std.std.«impl#StorageCopy<bytes>».signature [] [], SizeBytes.layout.member]
solcore_prepare Sol.Std.std.«impl#CanStore<storage(array($0)),storage(array($0))>».load.definition as ArrayBytes32.Load
  at [bytes32Ty] with evidenceDictionary [discharge Sol.Std.std.«impl#StorageCopy<bytes32>».signature [] [], SizeBytes32.layout.member]

section
variable {p : Program} (ext : Sol.Std.program.Extends p)
include ext

/-- `push` at a `word` element: `Panic(0x41)` at the largest length, else the length grows and the
value's word goes to the new element. -/
@[solcore_law] theorem ArrayWord.Push.law (k : Word) (x : Word) (h : Heap) :
    let ok := decide (h.evm.storage k ≠ Word.maximum)
    CallOutcome (invokeBody p (ArrayWord.Push.body p) ArrayWord.Push.evidence [storedAt (arrayType (TypeSystem.Ty.constructor (.builtin .word))) k, .word x]) h
      (panicUnless ok (Word.ofNatModulo 0x41) .unit)
      (panicStateUnless ok (Word.ofNatModulo 0x41) h.evm (pushState k (x) h.evm)) := by
  dsimp only
  by_cases full : h.evm.storage k = Word.maximum <;>
    solcore_run ArrayWord.Push [panicUnless, panicStateUnless, pushState, full, uint_constructed]

/-- `arr[i]` read at a `word` element and a `uint256` index: `Panic(0x32)` unless `i` is below the length. -/
@[solcore_law] theorem ArrayWord.Rvalue.law (k i : Word) (h : Heap) :
    let ok := decide (i < h.evm.storage k)
    CallOutcome (invokeBody p (ArrayWord.Rvalue.body p) ArrayWord.Rvalue.evidence [.product (storedAt (arrayType (TypeSystem.Ty.constructor (.builtin .word))) k) (uintValue i)]) h
      (panicUnless ok (Word.ofNatModulo 0x32) (.word (h.evm.storage ((arrayData k).add i))))
      (panicStateUnless ok (Word.ofNatModulo 0x32) h.evm (hashWordMemory k h.evm)) := by
  dsimp only
  by_cases inside : i < h.evm.storage k
  · have ge : ¬ (h.evm.storage k ≤ i) := Fin.not_le.mpr inside
    solcore_run ArrayWord.Rvalue [panicUnless, panicStateUnless, inside, ge]
  · have ge : h.evm.storage k ≤ i := Fin.not_lt.mp inside
    have := arrayOutOfBounds_law ext
    solcore_run ArrayWord.Rvalue [panicUnless, panicStateUnless, inside, ge]

/-- `readStorage(storage(k))` at `word`. -/
@[solcore_law] theorem ArrayWord.Read.law (k : Word) (h : Heap) :
    CallOutcome (applyFunction p ArrayWord.Read.instantiation ArrayWord.Read.evidence [storedAt (TypeSystem.Ty.constructor (.builtin .word)) k]) h
      (.ok (.word (h.evm.storage k))) h.evm := by
  solcore_run ArrayWord.Read

/-- Loading a `storage<array<word>>` field gives its reference. -/
@[solcore_law] theorem ArrayWord.Load.law (k : Word) (h : Heap) :
    CallOutcome (invokeBody p (ArrayWord.Load.body p) ArrayWord.Load.evidence [storedAt (arrayType (TypeSystem.Ty.constructor (.builtin .word))) k]) h
      (.ok (storedAt (arrayType (TypeSystem.Ty.constructor (.builtin .word))) k)) h.evm := by
  solcore_run ArrayWord.Load

/-- `push` at a `uint256` element: `Panic(0x41)` at the largest length, else the length grows and the
value's word goes to the new element. -/
@[solcore_law] theorem ArrayUint.Push.law (k : Word) (x : Word) (h : Heap) :
    let ok := decide (h.evm.storage k ≠ Word.maximum)
    CallOutcome (invokeBody p (ArrayUint.Push.body p) ArrayUint.Push.evidence [storedAt (arrayType uintTy) k, uintValue x]) h
      (panicUnless ok (Word.ofNatModulo 0x41) .unit)
      (panicStateUnless ok (Word.ofNatModulo 0x41) h.evm (pushState k (x) h.evm)) := by
  dsimp only
  by_cases full : h.evm.storage k = Word.maximum <;>
    solcore_run ArrayUint.Push [panicUnless, panicStateUnless, pushState, full, uint_constructed]

/-- `arr[i]` read at a `uint256` element and a `uint256` index: `Panic(0x32)` unless `i` is below the length. -/
@[solcore_law] theorem ArrayUint.Rvalue.law (k i : Word) (h : Heap) :
    let ok := decide (i < h.evm.storage k)
    CallOutcome (invokeBody p (ArrayUint.Rvalue.body p) ArrayUint.Rvalue.evidence [.product (storedAt (arrayType uintTy) k) (uintValue i)]) h
      (panicUnless ok (Word.ofNatModulo 0x32) (uintValue (h.evm.storage ((arrayData k).add i))))
      (panicStateUnless ok (Word.ofNatModulo 0x32) h.evm (hashWordMemory k h.evm)) := by
  dsimp only
  by_cases inside : i < h.evm.storage k
  · have ge : ¬ (h.evm.storage k ≤ i) := Fin.not_le.mpr inside
    solcore_run ArrayUint.Rvalue [panicUnless, panicStateUnless, inside, ge]
  · have ge : h.evm.storage k ≤ i := Fin.not_lt.mp inside
    have := arrayOutOfBounds_law ext
    solcore_run ArrayUint.Rvalue [panicUnless, panicStateUnless, inside, ge]

/-- `readStorage(storage(k))` at `uint256`. -/
@[solcore_law] theorem ArrayUint.Read.law (k : Word) (h : Heap) :
    CallOutcome (applyFunction p ArrayUint.Read.instantiation ArrayUint.Read.evidence [storedAt uintTy k]) h
      (.ok (uintValue (h.evm.storage k))) h.evm := by
  solcore_run ArrayUint.Read

/-- Loading a `storage<array<uint256>>` field gives its reference. -/
@[solcore_law] theorem ArrayUint.Load.law (k : Word) (h : Heap) :
    CallOutcome (invokeBody p (ArrayUint.Load.body p) ArrayUint.Load.evidence [storedAt (arrayType uintTy) k]) h
      (.ok (storedAt (arrayType uintTy) k)) h.evm := by
  solcore_run ArrayUint.Load

/-- `push` at a `bool` element: `Panic(0x41)` at the largest length, else the length grows and the
value's word goes to the new element. -/
@[solcore_law] theorem ArrayBool.Push.law (k : Word) (x : Bool) (h : Heap) :
    let ok := decide (h.evm.storage k ≠ Word.maximum)
    CallOutcome (invokeBody p (ArrayBool.Push.body p) ArrayBool.Push.evidence [storedAt (arrayType (TypeSystem.Ty.constructor (.builtin .bool))) k, .bool x]) h
      (panicUnless ok (Word.ofNatModulo 0x41) .unit)
      (panicStateUnless ok (Word.ofNatModulo 0x41) h.evm (pushState k (flagWord x) h.evm)) := by
  dsimp only
  by_cases full : h.evm.storage k = Word.maximum <;>
    solcore_run ArrayBool.Push [panicUnless, panicStateUnless, pushState, full, uint_constructed]

/-- `arr[i]` read at a `bool` element and a `uint256` index: `Panic(0x32)` unless `i` is below the length. -/
@[solcore_law] theorem ArrayBool.Rvalue.law (k i : Word) (h : Heap) :
    let ok := decide (i < h.evm.storage k)
    CallOutcome (invokeBody p (ArrayBool.Rvalue.body p) ArrayBool.Rvalue.evidence [.product (storedAt (arrayType (TypeSystem.Ty.constructor (.builtin .bool))) k) (uintValue i)]) h
      (panicUnless ok (Word.ofNatModulo 0x32) (Value.bool (decide (h.evm.storage ((arrayData k).add i) ≠ Word.zero))))
      (panicStateUnless ok (Word.ofNatModulo 0x32) h.evm (hashWordMemory k h.evm)) := by
  dsimp only
  by_cases inside : i < h.evm.storage k
  · have ge : ¬ (h.evm.storage k ≤ i) := Fin.not_le.mpr inside
    solcore_run ArrayBool.Rvalue [panicUnless, panicStateUnless, inside, ge]
  · have ge : h.evm.storage k ≤ i := Fin.not_lt.mp inside
    have := arrayOutOfBounds_law ext
    solcore_run ArrayBool.Rvalue [panicUnless, panicStateUnless, inside, ge]

/-- `readStorage(storage(k))` at `bool`. -/
@[solcore_law] theorem ArrayBool.Read.law (k : Word) (h : Heap) :
    CallOutcome (applyFunction p ArrayBool.Read.instantiation ArrayBool.Read.evidence [storedAt (TypeSystem.Ty.constructor (.builtin .bool)) k]) h
      (.ok (Value.bool (decide (h.evm.storage k ≠ Word.zero)))) h.evm := by
  solcore_run ArrayBool.Read

/-- `push` at a `address` element: `Panic(0x41)` at the largest length, else the length grows and the
value's word goes to the new element. -/
@[solcore_law] theorem ArrayAddress.Push.law (k : Word) (x : Word) (h : Heap) :
    let ok := decide (h.evm.storage k ≠ Word.maximum)
    CallOutcome (invokeBody p (ArrayAddress.Push.body p) ArrayAddress.Push.evidence [storedAt (arrayType addressTy) k, addressValue x]) h
      (panicUnless ok (Word.ofNatModulo 0x41) .unit)
      (panicStateUnless ok (Word.ofNatModulo 0x41) h.evm (pushState k (x) h.evm)) := by
  dsimp only
  by_cases full : h.evm.storage k = Word.maximum <;>
    solcore_run ArrayAddress.Push [panicUnless, panicStateUnless, pushState, full, uint_constructed]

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
  by_cases inside : i < h.evm.storage k
  · have ge : ¬ (h.evm.storage k ≤ i) := Fin.not_le.mpr inside
    by_cases clean : AddressClean (h.evm.storage ((arrayData k).add i)) <;>
      solcore_run ArrayAddress.Rvalue [panicUnless, panicStateUnless, guardedResult, guardedState, AddressClean, clean, inside, ge]
  · have ge : h.evm.storage k ≤ i := Fin.not_lt.mp inside
    have := arrayOutOfBounds_law ext
    solcore_run ArrayAddress.Rvalue [panicUnless, panicStateUnless, inside, ge]

/-- `readStorage(storage(k))` at `address`: the address check of the slot's word. -/
@[solcore_law] theorem ArrayAddress.Read.law (k : Word) (h : Heap) :
    CallOutcome (applyFunction p ArrayAddress.Read.instantiation ArrayAddress.Read.evidence [storedAt addressTy k]) h
      (guardedResult (decide (AddressClean (h.evm.storage k))) (addressValue (h.evm.storage k)) dirtyAddress)
      (guardedState (decide (AddressClean (h.evm.storage k))) dirtyAddress h.evm) := by
  by_cases clean : AddressClean (h.evm.storage k) <;>
    solcore_run ArrayAddress.Read [guardedResult, guardedState, AddressClean, clean]

/-- Loading a `storage<array<address>>` field gives its reference. -/
@[solcore_law] theorem ArrayAddress.Load.law (k : Word) (h : Heap) :
    CallOutcome (invokeBody p (ArrayAddress.Load.body p) ArrayAddress.Load.evidence [storedAt (arrayType addressTy) k]) h
      (.ok (storedAt (arrayType addressTy) k)) h.evm := by
  solcore_run ArrayAddress.Load

/-- Loading a `storage<array<string>>` field gives its reference. -/
@[solcore_law] theorem ArrayString.Load.law (k : Word) (h : Heap) :
    CallOutcome (invokeBody p (ArrayString.Load.body p) ArrayString.Load.evidence [storedAt (arrayType stringTy) k]) h
      (.ok (storedAt (arrayType stringTy) k)) h.evm := by
  solcore_run ArrayString.Load

/-- Loading a `storage<array<bytes>>` field gives its reference. -/
@[solcore_law] theorem ArrayBytes.Load.law (k : Word) (h : Heap) :
    CallOutcome (invokeBody p (ArrayBytes.Load.body p) ArrayBytes.Load.evidence [storedAt (arrayType bytesTy) k]) h
      (.ok (storedAt (arrayType bytesTy) k)) h.evm := by
  solcore_run ArrayBytes.Load

/-- Loading a `storage<array<bytes32>>` field gives its reference. -/
@[solcore_law] theorem ArrayBytes32.Load.law (k : Word) (h : Heap) :
    CallOutcome (invokeBody p (ArrayBytes32.Load.body p) ArrayBytes32.Load.evidence [storedAt (arrayType bytes32Ty) k]) h
      (.ok (storedAt (arrayType bytes32Ty) k)) h.evm := by
  solcore_run ArrayBytes32.Load
end


/-! `RValueIdxAccess` at a mapping, `m[key]` read: `readStorage` at the key's hash slot, after
`hash2` wrote the slot and the key at 0 and 32. At keys `address`, `uint256` and `word`, and
values `word`, `uint256` and `bool`; `m[key]`'s reference is `solcore_mapping`'s. -/
-- The reference, load and `LValueIdxAccess` laws at each pair (`AddressUintMap` is `Mapping`'s).
solcore_mapping addressTy (TypeSystem.Ty.constructor (.builtin .word)) using RepAddress.member RepAddress.encode as MapAddressWord
solcore_mapping addressTy (TypeSystem.Ty.constructor (.builtin .bool)) using RepAddress.member RepAddress.encode as MapAddressBool
solcore_mapping uintTy (TypeSystem.Ty.constructor (.builtin .word)) using RepUint.member RepUint.encode as MapUintWord
solcore_mapping uintTy uintTy using RepUint.member RepUint.encode as MapUintUint
solcore_mapping uintTy (TypeSystem.Ty.constructor (.builtin .bool)) using RepUint.member RepUint.encode as MapUintBool
solcore_mapping (TypeSystem.Ty.constructor (.builtin .word)) (TypeSystem.Ty.constructor (.builtin .word)) using RepWord.member RepWord.encode as MapWordWord
solcore_mapping (TypeSystem.Ty.constructor (.builtin .word)) uintTy using RepWord.member RepWord.encode as MapWordUint
solcore_mapping (TypeSystem.Ty.constructor (.builtin .word)) (TypeSystem.Ty.constructor (.builtin .bool)) using RepWord.member RepWord.encode as MapWordBool

solcore_prepare Sol.Std.std.«impl#RValueIdxAccess<(storage(mapping($0,$1)),$0),$1>».lookup.definition
  as MapAddressWord.Rvalue at [addressTy, (TypeSystem.Ty.constructor (.builtin .word))] with evidenceDictionary [discharge Sol.Std.std.«impl#CanStore<storage(word),word>».signature [] [], RepAddress.member]
solcore_prepare Sol.Std.std.«impl#RValueIdxAccess<(storage(mapping($0,$1)),$0),$1>».lookup.definition
  as MapAddressUint.Rvalue at [addressTy, uintTy] with evidenceDictionary [discharge Sol.Std.std.«impl#CanStore<storage(uint256),uint256>».signature [] [], RepAddress.member]
solcore_prepare Sol.Std.std.«impl#RValueIdxAccess<(storage(mapping($0,$1)),$0),$1>».lookup.definition
  as MapAddressBool.Rvalue at [addressTy, (TypeSystem.Ty.constructor (.builtin .bool))] with evidenceDictionary [discharge Sol.Std.std.«impl#CanStore<storage(bool),bool>».signature [] [], RepAddress.member]
solcore_prepare Sol.Std.std.«impl#RValueIdxAccess<(storage(mapping($0,$1)),$0),$1>».lookup.definition
  as MapUintWord.Rvalue at [uintTy, (TypeSystem.Ty.constructor (.builtin .word))] with evidenceDictionary [discharge Sol.Std.std.«impl#CanStore<storage(word),word>».signature [] [], RepUint.member]
solcore_prepare Sol.Std.std.«impl#RValueIdxAccess<(storage(mapping($0,$1)),$0),$1>».lookup.definition
  as MapUintUint.Rvalue at [uintTy, uintTy] with evidenceDictionary [discharge Sol.Std.std.«impl#CanStore<storage(uint256),uint256>».signature [] [], RepUint.member]
solcore_prepare Sol.Std.std.«impl#RValueIdxAccess<(storage(mapping($0,$1)),$0),$1>».lookup.definition
  as MapUintBool.Rvalue at [uintTy, (TypeSystem.Ty.constructor (.builtin .bool))] with evidenceDictionary [discharge Sol.Std.std.«impl#CanStore<storage(bool),bool>».signature [] [], RepUint.member]
solcore_prepare Sol.Std.std.«impl#RValueIdxAccess<(storage(mapping($0,$1)),$0),$1>».lookup.definition
  as MapWordWord.Rvalue at [(TypeSystem.Ty.constructor (.builtin .word)), (TypeSystem.Ty.constructor (.builtin .word))] with evidenceDictionary [discharge Sol.Std.std.«impl#CanStore<storage(word),word>».signature [] [], RepWord.member]
solcore_prepare Sol.Std.std.«impl#RValueIdxAccess<(storage(mapping($0,$1)),$0),$1>».lookup.definition
  as MapWordUint.Rvalue at [(TypeSystem.Ty.constructor (.builtin .word)), uintTy] with evidenceDictionary [discharge Sol.Std.std.«impl#CanStore<storage(uint256),uint256>».signature [] [], RepWord.member]
solcore_prepare Sol.Std.std.«impl#RValueIdxAccess<(storage(mapping($0,$1)),$0),$1>».lookup.definition
  as MapWordBool.Rvalue at [(TypeSystem.Ty.constructor (.builtin .word)), (TypeSystem.Ty.constructor (.builtin .bool))] with evidenceDictionary [discharge Sol.Std.std.«impl#CanStore<storage(bool),bool>».signature [] [], RepWord.member]

section
variable {p : Program} (ext : Sol.Std.program.Extends p)
include ext

@[solcore_law] theorem MapAddressWord.Rvalue.law (m key : Word) (h : Heap) :
    CallOutcome (invokeBody p (MapAddressWord.Rvalue.body p) MapAddressWord.Rvalue.evidence
        [.product (storedAt (mapType addressTy (TypeSystem.Ty.constructor (.builtin .word))) m) (addressValue key)]) h
      (.ok (.word (h.evm.storage (mapSlot m key)))) (hashMemory m key h.evm) := by
  solcore_run MapAddressWord.Rvalue

@[solcore_law] theorem MapAddressUint.Rvalue.law (m key : Word) (h : Heap) :
    CallOutcome (invokeBody p (MapAddressUint.Rvalue.body p) MapAddressUint.Rvalue.evidence
        [.product (storedAt (mapType addressTy uintTy) m) (addressValue key)]) h
      (.ok (uintValue (h.evm.storage (mapSlot m key)))) (hashMemory m key h.evm) := by
  solcore_run MapAddressUint.Rvalue

@[solcore_law] theorem MapAddressBool.Rvalue.law (m key : Word) (h : Heap) :
    CallOutcome (invokeBody p (MapAddressBool.Rvalue.body p) MapAddressBool.Rvalue.evidence
        [.product (storedAt (mapType addressTy (TypeSystem.Ty.constructor (.builtin .bool))) m) (addressValue key)]) h
      (.ok (Value.bool (decide (h.evm.storage (mapSlot m key) ≠ Word.zero)))) (hashMemory m key h.evm) := by
  solcore_run MapAddressBool.Rvalue

@[solcore_law] theorem MapUintWord.Rvalue.law (m key : Word) (h : Heap) :
    CallOutcome (invokeBody p (MapUintWord.Rvalue.body p) MapUintWord.Rvalue.evidence
        [.product (storedAt (mapType uintTy (TypeSystem.Ty.constructor (.builtin .word))) m) (uintValue key)]) h
      (.ok (.word (h.evm.storage (mapSlot m key)))) (hashMemory m key h.evm) := by
  solcore_run MapUintWord.Rvalue

@[solcore_law] theorem MapUintUint.Rvalue.law (m key : Word) (h : Heap) :
    CallOutcome (invokeBody p (MapUintUint.Rvalue.body p) MapUintUint.Rvalue.evidence
        [.product (storedAt (mapType uintTy uintTy) m) (uintValue key)]) h
      (.ok (uintValue (h.evm.storage (mapSlot m key)))) (hashMemory m key h.evm) := by
  solcore_run MapUintUint.Rvalue

@[solcore_law] theorem MapUintBool.Rvalue.law (m key : Word) (h : Heap) :
    CallOutcome (invokeBody p (MapUintBool.Rvalue.body p) MapUintBool.Rvalue.evidence
        [.product (storedAt (mapType uintTy (TypeSystem.Ty.constructor (.builtin .bool))) m) (uintValue key)]) h
      (.ok (Value.bool (decide (h.evm.storage (mapSlot m key) ≠ Word.zero)))) (hashMemory m key h.evm) := by
  solcore_run MapUintBool.Rvalue

@[solcore_law] theorem MapWordWord.Rvalue.law (m key : Word) (h : Heap) :
    CallOutcome (invokeBody p (MapWordWord.Rvalue.body p) MapWordWord.Rvalue.evidence
        [.product (storedAt (mapType (TypeSystem.Ty.constructor (.builtin .word)) (TypeSystem.Ty.constructor (.builtin .word))) m) (Value.word key)]) h
      (.ok (.word (h.evm.storage (mapSlot m key)))) (hashMemory m key h.evm) := by
  solcore_run MapWordWord.Rvalue

@[solcore_law] theorem MapWordUint.Rvalue.law (m key : Word) (h : Heap) :
    CallOutcome (invokeBody p (MapWordUint.Rvalue.body p) MapWordUint.Rvalue.evidence
        [.product (storedAt (mapType (TypeSystem.Ty.constructor (.builtin .word)) uintTy) m) (Value.word key)]) h
      (.ok (uintValue (h.evm.storage (mapSlot m key)))) (hashMemory m key h.evm) := by
  solcore_run MapWordUint.Rvalue

@[solcore_law] theorem MapWordBool.Rvalue.law (m key : Word) (h : Heap) :
    CallOutcome (invokeBody p (MapWordBool.Rvalue.body p) MapWordBool.Rvalue.evidence
        [.product (storedAt (mapType (TypeSystem.Ty.constructor (.builtin .word)) (TypeSystem.Ty.constructor (.builtin .bool))) m) (Value.word key)]) h
      (.ok (Value.bool (decide (h.evm.storage (mapSlot m key) ≠ Word.zero)))) (hashMemory m key h.evm) := by
  solcore_run MapWordBool.Rvalue
end

end Solcore.Prove.StdLaws
