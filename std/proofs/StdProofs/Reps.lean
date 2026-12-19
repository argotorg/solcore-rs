import StdProofs.Generic
import StdProofs.Instances
import StdProofs.Conversion
import StdProofs.Events
import Solcore.Prove.Tactic.Trace

/-! `Typedef`'s `abs` and `rep`: the identity `abs` and the `rep` of `returndata<t>`, `array<t>` and
`mapping(k => v)` at every admitted type; `byte`, `CalldataWordReader` and the checking `bytes4`; `bytes32`'s and
`bytes4`'s word representations (`RepBytes32`, `RepBytes4`);
`abs` of the one-word references at a type (`solcore_word_abs`, beside `solcore_word_rep`); and
`ABITuple<t>` at a type (`solcore_abi_tuple`). -/

namespace Solcore.Prove.StdLaws
open Lean Elab Command
open Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word)
open Tactic (storageRef nominalWord implEvidence)

set_option quotPrecheck false
local notation "Uint" => TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Std.std.uint256.id)
local notation "Addr" => TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Std.std.address.id)
local notation "B32" => TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Std.std.bytes32.id)
local notation "bytesTy" => TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Std.std.bytes.id)

-- A `mapping(k => v)` value at slot `w`: `mapping`'s first parameter is the key.
solcore_data mappingRef : TypeSystem.Ty → TypeSystem.Ty → Word → Value := fun k v w =>
  .constructed ⟨⟨Sol.Std.std.mapping.id, 0⟩, [(⟨Sol.Std.std.mapping.id, 0⟩, k), (⟨Sol.Std.std.mapping.id, 1⟩, v)],
    [.word], mapType k v⟩ [.word w]

-- `ABITuple(v)` at payload type `t`.
solcore_data abiTupleValue : TypeSystem.Ty → Value → Value := fun t v =>
  .constructed ⟨⟨Sol.Std.std.ABITuple.id, 0⟩, [(⟨Sol.Std.std.ABITuple.id, 0⟩, t)], [t],
    TypeSystem.Ty.nominal Sol.Std.std.ABITuple.id [t]⟩ [v]

local notation "identityImpl" => Sol.Std.std.«impl#Typedef<$0,$0>».id

solcore_data identityAbsBody : Program → TypeSystem.Ty → BodyInstance := fun p t =>
  methodBodyInstance p
    ⟨Sol.Std.std.«impl#Typedef<$0,$0>».signature, Sol.Std.std.Typedef.signature,
      Sol.Std.std.«impl#Typedef<$0,$0>».abs.signature, Sol.Std.std.«impl#Typedef<$0,$0>».abs.definition⟩
    [(⟨identityImpl, 0⟩, t)]

/-- The identity implementation's `abs` returns its argument at every admitted type. -/
theorem identityAbs_law {p : Program} (_ext : Sol.Std.program.Extends p) (t : TypeSystem.Ty)
    (valid : InputsAdmitted (identityAbsBody p t)) (v : Value) (h : Heap) :
    CallOutcome (invokeBody p (identityAbsBody p t) [] [v]) h (.ok v) h.evm := by
  solcore_trace

local notation "repImpl_returndata" => Sol.Std.std.«impl#Typedef<returndata($0),word>».id

solcore_data returndataRepBody : Program → TypeSystem.Ty → BodyInstance := fun p t =>
  methodBodyInstance p
    ⟨Sol.Std.std.«impl#Typedef<returndata($0),word>».signature, Sol.Std.std.Typedef.signature,
      Sol.Std.std.«impl#Typedef<returndata($0),word>».rep.signature,
      Sol.Std.std.«impl#Typedef<returndata($0),word>».rep.definition⟩ [(⟨repImpl_returndata, 0⟩, t)]

/-- `Typedef.rep` of a `returndata<t>` returns its word at every admitted type. -/
theorem returndataRepAll_law {p : Program} (ext : Sol.Std.program.Extends p) (t : TypeSystem.Ty)
    (valid : InputsAdmitted (returndataRepBody p t)) (w : Word) (h : Heap) :
    CallOutcome (invokeBody p (returndataRepBody p t) [] [storageRef Sol.Std.std.returndata.id t w]) h (.ok (.word w)) h.evm := by
  solcore_trace [storageRef]

local notation "repImpl_array" => Sol.Std.std.«impl#Typedef<array($0),word>».id

solcore_data arrayRepBody : Program → TypeSystem.Ty → BodyInstance := fun p t =>
  methodBodyInstance p
    ⟨Sol.Std.std.«impl#Typedef<array($0),word>».signature, Sol.Std.std.Typedef.signature,
      Sol.Std.std.«impl#Typedef<array($0),word>».rep.signature,
      Sol.Std.std.«impl#Typedef<array($0),word>».rep.definition⟩ [(⟨repImpl_array, 0⟩, t)]

/-- `Typedef.rep` of an `array<t>` returns its word at every admitted type. -/
theorem arrayRepAll_law {p : Program} (ext : Sol.Std.program.Extends p) (t : TypeSystem.Ty)
    (valid : InputsAdmitted (arrayRepBody p t)) (w : Word) (h : Heap) :
    CallOutcome (invokeBody p (arrayRepBody p t) [] [storageRef Sol.Std.std.array.id t w]) h (.ok (.word w)) h.evm := by
  solcore_trace [storageRef]

local notation "repImpl_map" => Sol.Std.std.«impl#Typedef<mapping($1,$0),word>».id

solcore_data mappingRepBody : Program → TypeSystem.Ty → TypeSystem.Ty → BodyInstance := fun p k v =>
  methodBodyInstance p
    ⟨Sol.Std.std.«impl#Typedef<mapping($1,$0),word>».signature, Sol.Std.std.Typedef.signature,
      Sol.Std.std.«impl#Typedef<mapping($1,$0),word>».rep.signature,
      Sol.Std.std.«impl#Typedef<mapping($1,$0),word>».rep.definition⟩ [(⟨repImpl_map, 0⟩, v), (⟨repImpl_map, 1⟩, k)]

/-- `Typedef.rep` of a `mapping(k => v)` returns its word at every admitted type. -/
theorem mappingRepAll_law {p : Program} (ext : Sol.Std.program.Extends p) (k v : TypeSystem.Ty)
    (valid : InputsAdmitted (mappingRepBody p k v)) (w : Word) (h : Heap) :
    CallOutcome (invokeBody p (mappingRepBody p k v) [] [mappingRef k v w]) h (.ok (.word w)) h.evm := by
  solcore_trace [mappingRef]

/-- `Typedef.abs` of a one-word wrapper: `abs(w)` is the wrapper's value `encode w`. -/
syntax "solcore_word_abs " ident " as " ident (" in " ident)? (" at " term)? " using " term : command

elab_rules : command
  | `(solcore_word_abs $impl:ident as $name:ident $[in $base]? $[at $types]? using $encoder) => do
    let base := base.getD (mkIdent ``Sol.Std.program)
    let types ← match types with | some ts => pure ts | none => `([])
    let fn := mkIdent (impl.getId ++ `abs.definition)
    let encode := mkIdentFrom name (name.getId ++ `encode)
    let body := mkIdent (name.getId ++ `body)
    let law := mkIdentFrom name (name.getId ++ `law)
    elabCommand (← `(solcore_data $encode : Word → Value := $encoder))
    elabCommand (← `(solcore_prepare $fn as $name in $base at $types))
    elabCommand (← `(@[solcore_law] theorem $law {p : Program} (ext : Program.Extends $base p)
        (w : Word) (h : Heap) : CallOutcome (invokeBody p ($body p) [] [.word w]) h (.ok ($encode w)) h.evm := by
      solcore_run $name:ident [$encode:term, storageRef, nominalWord, mappingRef]))

/-- `Typedef<ABITuple<t>, t>` at a payload type `t`: `abs(v)` is `ABITuple(v)` and `rep` takes it
back, for every value `v`. The laws are `<name>.Abs.law` and `<name>.Rep.law`. -/
syntax "solcore_abi_tuple " "at " term " as " ident (" in " ident)? : command

elab_rules : command
  | `(solcore_abi_tuple at $ty as $name $[in $base]?) => do
    let base := base.getD (mkIdent ``Sol.Std.program)
    let ty ← typeSyntax ty
    let absName := mkIdentFrom name (name.getId ++ `Abs)
    let repName := mkIdentFrom name (name.getId ++ `Rep)
    elabCommand (← `(solcore_prepare Sol.Std.std.«impl#Typedef<ABITuple($0),$0>».abs.definition as $absName in $base at [$ty]))
    elabCommand (← `(solcore_prepare Sol.Std.std.«impl#Typedef<ABITuple($0),$0>».rep.definition as $repName in $base at [$ty]))
    elabCommand (← `(@[solcore_law] theorem $(mkIdentFrom absName (absName.getId ++ `law)) {p : Program}
        (ext : Program.Extends $base p) (v : Value) (h : Heap) :
        CallOutcome (invokeBody p ($(mkIdent (absName.getId ++ `body)) p) [] [v]) h (.ok (abiTupleValue $ty v)) h.evm := by
      solcore_run $absName:ident [abiTupleValue]))
    elabCommand (← `(@[solcore_law] theorem $(mkIdentFrom repName (repName.getId ++ `law)) {p : Program}
        (ext : Program.Extends $base p) (v : Value) (h : Heap) :
        CallOutcome (invokeBody p ($(mkIdent (repName.getId ++ `body)) p) [] [abiTupleValue $ty v]) h (.ok v) h.evm := by
      solcore_run $repName:ident [abiTupleValue]))

solcore_word_rep Sol.Std.std.«impl#Typedef<byte,word>» as RepByte using (nominalWord Sol.Std.std.byte.id)
solcore_word_abs Sol.Std.std.«impl#Typedef<byte,word>» as AbsByte using (nominalWord Sol.Std.std.byte.id)
solcore_word_rep Sol.Std.std.«impl#Typedef<CalldataWordReader,word>» as RepReader
  using (nominalWord Sol.Std.std.CalldataWordReader.id)
solcore_word_abs Sol.Std.std.«impl#Typedef<CalldataWordReader,word>» as AbsReader
  using (nominalWord Sol.Std.std.CalldataWordReader.id)

-- The references at the types std reads and writes them at.
solcore_word_abs Sol.Std.std.«impl#Typedef<memory($0),word>» as AbsMemoryString at [.string]
  using (storageRef Sol.Std.std.memory.id .string)
solcore_word_abs Sol.Std.std.«impl#Typedef<memory($0),word>» as AbsMemoryBytes at [bytesTy]
  using (storageRef Sol.Std.std.memory.id bytesTy)
solcore_word_abs Sol.Std.std.«impl#Typedef<storage($0),word>» as AbsStorageWord at [.word]
  using (storageRef Sol.Std.std.storage.id .word)
solcore_word_abs Sol.Std.std.«impl#Typedef<storage($0),word>» as AbsStorageUint at [Uint]
  using (storageRef Sol.Std.std.storage.id Uint)
solcore_word_abs Sol.Std.std.«impl#Typedef<storage($0),word>» as AbsStorageAddress at [Addr]
  using (storageRef Sol.Std.std.storage.id Addr)
solcore_word_abs Sol.Std.std.«impl#Typedef<storage($0),word>» as AbsStorageBytes32 at [B32]
  using (storageRef Sol.Std.std.storage.id B32)
solcore_word_abs Sol.Std.std.«impl#Typedef<storage($0),word>» as AbsStorageBool at [boolTy]
  using (storageRef Sol.Std.std.storage.id boolTy)
solcore_word_abs Sol.Std.std.«impl#Typedef<calldata($0),word>» as AbsCalldataBytes at [bytesTy]
  using (storageRef Sol.Std.std.calldata.id bytesTy)
solcore_word_abs Sol.Std.std.«impl#Typedef<returndata($0),word>» as AbsReturndataBytes at [bytesTy]
  using (storageRef Sol.Std.std.returndata.id bytesTy)
solcore_word_rep Sol.Std.std.«impl#Typedef<returndata($0),word>» as RepReturndataBytes at [bytesTy]
  using (storageRef Sol.Std.std.returndata.id bytesTy)
solcore_word_abs Sol.Std.std.«impl#Typedef<array($0),word>» as AbsArrayUint at [Uint]
  using (storageRef Sol.Std.std.array.id Uint)
solcore_word_rep Sol.Std.std.«impl#Typedef<array($0),word>» as RepArrayUint at [Uint]
  using (storageRef Sol.Std.std.array.id Uint)
-- `impl<member, index> Typedef<mapping(index => member), word>`: the value type comes first.
solcore_word_abs Sol.Std.std.«impl#Typedef<mapping($1,$0),word>» as AbsMappingAddressUint at [Uint, Addr]
  using (mappingRef Addr Uint)
solcore_word_rep Sol.Std.std.«impl#Typedef<mapping($1,$0),word>» as RepMappingAddressUint at [Uint, Addr]
  using (mappingRef Addr Uint)
solcore_abi_tuple at Uint as TupleUint
solcore_abi_tuple at (TypeSystem.Ty.product Uint Uint) as TupleUintUint

solcore_prepare Sol.Std.std.«impl#Typedef<bytes4,word>».abs.definition as Bytes4Abs

/-- `Typedef.abs` at `bytes4` is the checking `bytes4(w)`: a word with a bit above the low 32
reverts with `DirtyPaddingForBytes4()`. -/
@[solcore_law] theorem bytes4Abs_law {p : Program} (ext : Sol.Std.program.Extends p) (w : Word) (h : Heap) :
    CallOutcome (invokeBody p (Bytes4Abs.body p) [] [.word w]) h
      (guardedResult (decide (Bytes4Clean w)) (bytes4Value w) dirtyBytes4)
      (guardedState (decide (Bytes4Clean w)) dirtyBytes4 h.evm) := by
  by_cases clean : Bytes4Clean w <;> solcore_run Bytes4Abs [guardedResult, guardedState, Bytes4Clean, clean]

solcore_word_rep Sol.Std.std.«impl#Typedef<bytes32,word>» as RepBytes32 using (nominalWord Sol.Std.std.bytes32.id)
solcore_prepare Sol.Std.std.«impl#Typedef<bytes32,word>».abs.definition as Bytes32Abs
solcore_word_rep Sol.Std.std.«impl#Typedef<bytes4,word>» as RepBytes4 using (nominalWord Sol.Std.std.bytes4.id)

section
variable {p : Program} (ext : Sol.Std.program.Extends p)
include ext

/-- `Typedef.abs` at `bytes32` wraps the word; `RepBytes32.law` unwraps it. -/
@[solcore_law] theorem bytes32Abs_law (x : Word) (h : Heap) :
    CallOutcome (invokeBody p (Bytes32Abs.body p) [] [.word x]) h (.ok (RepBytes32.encode x)) h.evm := by
  solcore_run Bytes32Abs [RepBytes32.encode, nominalWord]

end

end Solcore.Prove.StdLaws
