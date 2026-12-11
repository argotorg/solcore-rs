import StdProofs.ABI.Readers
import StdProofs.ABI.Attribs
import StdProofs.ABI.Decode
import StdProofs.Comparison
import StdProofs.Reps
import StdProofs.WordHelpers
import StdProofs.MemoryArrays

/-! Calldata arrays decoded from an ABI head and read by index: `calldata(array(t))`'s decode, std's
`abiArrayGet` and its `RValueIdxAccess` lookup (`solcore_calldata_array`), and `calldata(DynArray(t))`'s
decode (`solcore_calldata_dynarray`), each at an element type with its `ABIElementAttribs` or
`ABIAttribs` node and its element decoder's evidence.

A decode follows the head's offset to the length word and checks the elements against calldata
(`checkArrayHead`); its handle is the length word's offset. A read by index decodes the element on
demand: its law takes the element decoder's outcome as a premise, so it holds at any element whose
decode is proved; an index at or past the length panics with `0x32`. -/

namespace Solcore.Prove.StdLaws
open Lean Elab Command
open Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word wordModulus)
open Tactic (discharge evidenceDictionary wrapped storageRef)

theorem cursor_bounds {p0 off last : Word} (bound : p0.val + off.val + 32 ≤ last.val) :
    p0.val + off.val ≤ last.val ∧ (p0.add off).val + 32 ≤ last.val := by
  have := last.isLt
  have e := cursor_add_val p0 off (by omega)
  exact ⟨by omega, by omega⟩

/-- Name the decoder a body builds with its constructor, for the decoder's laws. -/
theorem decoder_constructed (ty : TypeSystem.Ty) (w : Word) :
    Value.constructed ⟨⟨Sol.Std.std.ABIDecoder.id, 0⟩,
      [(⟨Sol.Std.std.ABIDecoder.id, 0⟩, ty),
        (⟨Sol.Std.std.ABIDecoder.id, 1⟩, .constructor (.declaration Sol.Std.std.CalldataWordReader.id))],
      [.constructor (.declaration Sol.Std.std.CalldataWordReader.id)],
      ((TypeSystem.Ty.constructor (.declaration Sol.Std.std.ABIDecoder.id)).application ty).application
        (.constructor (.declaration Sol.Std.std.CalldataWordReader.id))⟩
      [calldataReader w] = decoderValue ty w := rfl

private def part (x : Ident) (n : Name) := mkIdentFrom x (x.getId ++ n)

/-- A calldata `array<t>` decoded to `array<d>`, read by index: `L.Decode.law`, `L.Get.law`,
`L.Get.outside`, `L.Lookup.law`, `L.Lookup.outside`. -/
syntax "solcore_calldata_array " term:max " => " term:max " using " ident ", " ident ", " term " as " ident : command

elab_rules : command
  | `(solcore_calldata_array $t => $d using $E, $N, $child as $L) => do
    let w32 ← `(Word.ofNatModulo 32)
    let cds ← `((Evm.calldatasize h.evm).val)
    elabCommand (← `(solcore_data $(part L `decoderType) : TypeSystem.Ty :=
      (TypeSystem.Ty.constructor (.declaration Sol.Std.std.calldata.id)).application
        ((TypeSystem.Ty.constructor (.declaration Sol.Std.std.array.id)).application $t)))
    elabCommand (← `(solcore_data $(part L `elemType) : TypeSystem.Ty :=
      (TypeSystem.Ty.constructor (.declaration Sol.Std.std.ABIElement.id)).application $t))
    elabCommand (← `(solcore_abi_reader $(part L `decoderType) as $(part L `Reader)))
    elabCommand (← `(solcore_abi_get_reader $(part L `decoderType) as $(part L `GetReader)))
    elabCommand (← `(solcore_word_abs $(mkIdent `Sol.Std.std.«impl#Typedef<calldata($0),word>») as $(part L `Abs)
      at [abiArrayTy $d] using calldataArray $d))
    elabCommand (← `(solcore_data $(part L `elemMember) : TraitEvidence :=
      discharge Sol.Std.std.«impl#ABIDecode<ABIDecoder(ABIElement($0),$1),$2>».signature [$t, calldataReaderTy, $d] [$child]))
    elabCommand (← `(solcore_prepare Sol.Std.std.«impl#ABIDecode<ABIDecoder(ABIElement($0),$1),$2>».decode.definition
      as $(part L `Elem) at [$t, calldataReaderTy, $d] with evidenceDictionary [$child]))
    elabCommand (← `(solcore_prepare
      Sol.Std.std.«impl#ABIDecode<ABIDecoder(calldata(array($0)),CalldataWordReader),calldata(array($1))>».decode.definition
      as $(part L `Decode) at [$t, $d] with evidenceDictionary [$(part E `member), $(part L `elemMember)]))
    elabCommand (← `(solcore_prepare Sol.Std.std.abiArrayGet.definition as $(part L `Get) at [$t, $d]
      with evidenceDictionary [$(part E `member), $(part L `elemMember)]))
    elabCommand (← `(solcore_prepare Sol.Std.std.«impl#RValueIdxAccess<(calldata(array($0)),$2),$1>».lookup.definition
      as $(part L `Lookup) at [$t, $d, uintTy] with evidenceDictionary [$(part E `member), $(part L `elemMember), memTypedefUint]))
    elabCommand (← `(@[solcore_law] theorem $(part L `Decode.law) {p : Program} (ext : Sol.Std.program.Extends p)
        (p0 head : Word) (h : Heap) (headIn : p0.val + head.val + 32 ≤ $cds)
        (dataIn : p0.val + (Evm.calldataload (p0.add head) h.evm).val + 32 ≤ $cds)
        (fits : HeadFits (Evm.calldataload (p0.add (Evm.calldataload (p0.add head) h.evm)) h.evm) $(part E `width))
        (elems : ((p0.add (Evm.calldataload (p0.add head) h.evm)).add $w32).val
          + ((Evm.calldataload (p0.add (Evm.calldataload (p0.add head) h.evm)) h.evm).mul $(part E `width)).val ≤ $cds) :
        CallOutcome (invokeBody p ($(part L `Decode.body) p) $(part L `Decode.evidence)
          [decoderValue $(part L `decoderType) p0, .word head]) h
          (.ok (calldataArray $d (p0.add (Evm.calldataload (p0.add head) h.evm)))) h.evm := by
      let off := Evm.calldataload (p0.add head) h.evm
      let len := Evm.calldataload (p0.add off) h.evm
      obtain ⟨a1, b1⟩ := cursor_bounds headIn
      obtain ⟨a2, b2⟩ := cursor_bounds dataIn
      have a3 : (p0.add off).val + ($w32).val ≤ $cds := b2
      have r1 (cells : List Cell) := $(part L `Reader.advance) ext p0 head ⟨cells,h.evm⟩ a1
      have r2 (cells : List Cell) := $(part L `Reader.read) ext (p0.add head) ⟨cells,h.evm⟩ b1
      have r3 (cells : List Cell) := $(part L `Reader.advance) ext p0 off ⟨cells,h.evm⟩ a2
      have r4 (cells : List Cell) := reader_read ext (p0.add off) ⟨cells,h.evm⟩ b2
      have r5 (cells : List Cell) := reader_advance ext (p0.add off) $w32 ⟨cells,h.evm⟩ a3
      have r6 (cells : List Cell) := checkArrayHead_law ext ((p0.add off).add $w32) len $(part E `width) ⟨cells,h.evm⟩ fits elems
      have g (cells : List Cell) := $(part L `GetReader.law) ext (p0.add off) ⟨cells,h.evm⟩
      solcore_run $(part L `Decode):ident [reader_constructed]))
    elabCommand (← `(@[solcore_law] theorem $(part L `Get.law) {p : Program} (ext : Sol.Std.program.Extends p)
        (ptr i : Word) (h : Heap) (v : Value) (s : Evm.State) :
        let len := Evm.calldataload ptr h.evm
        ptr.val + 32 ≤ $cds → i < len → HeadFits len $(part E `width) →
        (ptr.add $w32).val + (len.mul $(part E `width)).val ≤ $cds →
        (∀ cells : List Cell, CallOutcome (invokeBody p ($(part L `Elem.body) p) $(part L `Elem.evidence)
          [decoderValue $(part L `elemType) (ptr.add $w32), .word (i.mul $(part E `width))]) ⟨cells,h.evm⟩ (.ok v) s) →
        CallOutcome (applyFunction p $(part L `Get.instantiation) $(part L `Get.evidence) [calldataArray $t ptr, uintValue i]) h
          (.ok v) s := by
      intro len lenIn inside fits elems elem
      have l (cells : List Cell) := $(part N `ArrayLength.law) ext ptr ⟨cells,h.evm⟩ lenIn
      have r5 (cells : List Cell) := reader_advance ext ptr $w32 ⟨cells,h.evm⟩ lenIn
      have r6 (cells : List Cell) := checkArrayHead_law ext (ptr.add $w32) len $(part E `width) ⟨cells,h.evm⟩ fits elems
      have notGe : ¬ Evm.calldataload ptr h.evm ≤ i := Fin.not_le.mpr inside
      solcore_run $(part L `Get):ident [reader_constructed, decoder_constructed, notGe]))
    elabCommand (← `(@[solcore_law] theorem $(part L `Get.outside) {p : Program} (ext : Sol.Std.program.Extends p)
        (ptr i : Word) (h : Heap) (lenIn : ptr.val + 32 ≤ $cds) (outside : Evm.calldataload ptr h.evm ≤ i) :
        CallOutcome (applyFunction p $(part L `Get.instantiation) $(part L `Get.evidence) [calldataArray $t ptr, uintValue i]) h
          (.error (.fault (.halted (.revert (panicBytes boundsCode))))) (panicState boundsCode h.evm) := by
      have l (cells : List Cell) := $(part N `ArrayLength.law) ext ptr ⟨cells,h.evm⟩ lenIn
      solcore_run $(part L `Get):ident [outside]))
    elabCommand (← `(@[solcore_law] theorem $(part L `Lookup.law) {p : Program} (ext : Sol.Std.program.Extends p)
        (ptr i : Word) (h : Heap) (v : Value) (s : Evm.State) :
        let len := Evm.calldataload ptr h.evm
        ptr.val + 32 ≤ $cds → i < len → HeadFits len $(part E `width) →
        (ptr.add $w32).val + (len.mul $(part E `width)).val ≤ $cds →
        (∀ cells : List Cell, CallOutcome (invokeBody p ($(part L `Elem.body) p) $(part L `Elem.evidence)
          [decoderValue $(part L `elemType) (ptr.add $w32), .word (i.mul $(part E `width))]) ⟨cells,h.evm⟩ (.ok v) s) →
        CallOutcome (invokeBody p ($(part L `Lookup.body) p) $(part L `Lookup.evidence)
          [.product (calldataArray $t ptr) (uintValue i)]) h (.ok v) s := by
      intro len lenIn inside fits elems elem
      have get (cells : List Cell) := $(part L `Get.law) ext ptr i ⟨cells,h.evm⟩ v s lenIn inside fits elems elem
      solcore_run $(part L `Lookup):ident [uint_constructed]))
    elabCommand (← `(@[solcore_law] theorem $(part L `Lookup.outside) {p : Program} (ext : Sol.Std.program.Extends p)
        (ptr i : Word) (h : Heap) (lenIn : ptr.val + 32 ≤ $cds) (outside : Evm.calldataload ptr h.evm ≤ i) :
        CallOutcome (invokeBody p ($(part L `Lookup.body) p) $(part L `Lookup.evidence)
          [.product (calldataArray $t ptr) (uintValue i)]) h
          (.error (.fault (.halted (.revert (panicBytes boundsCode))))) (panicState boundsCode h.evm) := by
      have get (cells : List Cell) := $(part L `Get.outside) ext ptr i ⟨cells,h.evm⟩ lenIn outside
      solcore_run $(part L `Lookup):ident [uint_constructed]))

solcore_data calldataDynArray : TypeSystem.Ty → Word → Value := fun t =>
  storageRef Sol.Std.std.calldata.id (.nominal Sol.Std.std.DynArray.id [t])

/-- A calldata `DynArray<t>` decoded to a handle of `DynArray<d>`: `L.Decode.law`. -/
syntax "solcore_calldata_dynarray " term:max " => " term:max " using " ident ", " term " as " ident : command

elab_rules : command
  | `(solcore_calldata_dynarray $t => $d using $A, $child as $L) => do
    let w32 ← `(Word.ofNatModulo 32)
    let cds ← `((Evm.calldatasize h.evm).val)
    elabCommand (← `(solcore_data $(part L `decoderType) : TypeSystem.Ty :=
      (TypeSystem.Ty.constructor (.declaration Sol.Std.std.calldata.id)).application
        ((TypeSystem.Ty.constructor (.declaration Sol.Std.std.DynArray.id)).application $t)))
    elabCommand (← `(solcore_abi_reader $(part L `decoderType) as $(part L `Reader)))
    elabCommand (← `(solcore_abi_get_reader $(part L `decoderType) as $(part L `GetReader)))
    elabCommand (← `(solcore_word_abs $(mkIdent `Sol.Std.std.«impl#Typedef<calldata($0),word>») as $(part L `Abs)
      at [.nominal Sol.Std.std.DynArray.id [$d]] using calldataDynArray $d))
    elabCommand (← `(solcore_prepare
      Sol.Std.std.«impl#ABIDecode<ABIDecoder(calldata(DynArray($0)),CalldataWordReader),calldata(DynArray($1))>».decode.definition
      as $(part L `Decode) at [$t, $d] with evidenceDictionary [$child, $(part A `member)]))
    elabCommand (← `(@[solcore_law] theorem $(part L `Decode.law) {p : Program} (ext : Sol.Std.program.Extends p)
        (p0 head : Word) (h : Heap) (headIn : p0.val + head.val + 32 ≤ $cds)
        (dataIn : p0.val + (Evm.calldataload (p0.add head) h.evm).val + 32 ≤ $cds)
        (fits : HeadFits (Evm.calldataload (p0.add (Evm.calldataload (p0.add head) h.evm)) h.evm) $(part A `width))
        (elems : ((p0.add (Evm.calldataload (p0.add head) h.evm)).add $w32).val
          + ((Evm.calldataload (p0.add (Evm.calldataload (p0.add head) h.evm)) h.evm).mul $(part A `width)).val ≤ $cds) :
        CallOutcome (invokeBody p ($(part L `Decode.body) p) $(part L `Decode.evidence)
          [decoderValue $(part L `decoderType) p0, .word head]) h
          (.ok (calldataDynArray $d (p0.add (Evm.calldataload (p0.add head) h.evm)))) h.evm := by
      let off := Evm.calldataload (p0.add head) h.evm
      let len := Evm.calldataload (p0.add off) h.evm
      obtain ⟨a1, b1⟩ := cursor_bounds headIn
      obtain ⟨a2, b2⟩ := cursor_bounds dataIn
      have a3 : (p0.add off).val + ($w32).val ≤ $cds := b2
      have r1 (cells : List Cell) := $(part L `Reader.advance) ext p0 head ⟨cells,h.evm⟩ a1
      have r2 (cells : List Cell) := $(part L `Reader.read) ext (p0.add head) ⟨cells,h.evm⟩ b1
      have g (cells : List Cell) := $(part L `GetReader.law) ext p0 ⟨cells,h.evm⟩
      have r3 (cells : List Cell) := reader_advance ext p0 off ⟨cells,h.evm⟩ a2
      have r4 (cells : List Cell) := reader_read ext (p0.add off) ⟨cells,h.evm⟩ b2
      have r5 (cells : List Cell) := reader_advance ext (p0.add off) $w32 ⟨cells,h.evm⟩ a3
      have r6 (cells : List Cell) := checkArrayHead_law ext ((p0.add off).add $w32) len $(part A `width) ⟨cells,h.evm⟩ fits elems
      solcore_run $(part L `Decode):ident [reader_constructed]))

/-! std's element types. -/

solcore_calldata_array uintTy => uintTy using UintElement, UintCalldataArray, UintDecode.member as UintCalldata
solcore_calldata_array addressTy => addressTy using AddressElement, AddressCalldataArray, AddressDecode.member as AddressCalldata
solcore_calldata_dynarray uintTy => uintTy using UintAttribs, UintDecode.member as UintCalldataDyn
solcore_calldata_dynarray addressTy => addressTy using AddressAttribs, AddressDecode.member as AddressCalldataDyn
end Solcore.Prove.StdLaws
