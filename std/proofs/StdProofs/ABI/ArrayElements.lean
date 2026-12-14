import StdProofs.CalldataArrays
import StdProofs.ABI.Decoding

/-! A calldata array whose element has a decode node (`ABI/Decode`'s `read`, `fits`, `reads`), such
as an `ABIElement` of a dynamic tuple (`solcore_abi_decode_element_pair`).

`solcore_calldata_array_elements t => d attribs E length N element ED as L` prepares the array's
decode at the element's node `ED` (`L.Decode`, its `read`, `fits` and `reads`, as
`solcore_calldata_array` does), `abiArrayGet` (`L.Get`) and the index lookup (`L.Lookup`). An index
below the length gives the element node's outcome at the elements' start and the index's head
offset (`L.Get.reads`, `L.Lookup.reads`); an index at or past the length panics with `0x32`
(`L.Get.outside`, `L.Lookup.outside`). std's instances: `(uint256, memory<string>)`
(`UintStringCalldata`) and `((uint256, memory<string>), uint256)` (`UintStringUintCalldata`), each
element laid out as a dynamic tuple, a head tuple behind its own offset. -/

namespace Solcore.Prove.StdLaws
open Lean Elab Command
open Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word wordModulus)
open Tactic (implEvidence evidenceDictionary nominalWord storageRef)
open Project.Entry (field)

/-- The array's decode at the element's node: `L.Decode` and its `read`, `fits` and `reads`. -/
def calldataArrayDecode (t d : Term) (E ED L : Ident) : CommandElabM Unit := do
    let extTy ← `(Sol.Std.program.Extends p)
    let part := field
    elabCommand (← `(solcore_data $(part L `decoderType) : TypeSystem.Ty :=
      (TypeSystem.Ty.constructor (.declaration Sol.Std.std.calldata.id)).application
        ((TypeSystem.Ty.constructor (.declaration Sol.Std.std.array.id)).application $t)))
    elabCommand (← `(solcore_abi_reader $(part L `decoderType) as $(part L `Reader)))
    elabCommand (← `(solcore_abi_get_reader $(part L `decoderType) as $(part L `GetReader)))
    elabCommand (← `(solcore_word_abs $(mkIdent `Sol.Std.std.«impl#Typedef<calldata($0),word>») as $(part L `Abs)
      at [abiArrayTy $d] using calldataArray $d))
    let dict ← `(evidenceDictionary [$(part E `member), $(part ED `member)])
    elabCommand (← `(solcore_prepare
      Sol.Std.std.«impl#ABIDecode<ABIDecoder(calldata(array($0)),CalldataWordReader),calldata(array($1))>».decode.definition
      as $(part L `Decode) at [$t, $d] with $dict))
    calldataDecodeLaw L (part E `width) (← `(calldataArray $d)) (part L `Reader.advance)
      (← `(p0.add (Evm.calldataload (p0.add head) h.evm))) extTy
    calldataDecodeRead L (← `(calldataArray $d))
      (← `(implEvidence
        Sol.Std.std.«impl#ABIDecode<ABIDecoder(calldata(array($0)),CalldataWordReader),calldata(array($1))>».signature
        [$t, $d] [$(part E `member), $(part ED `member)])) (part E `width) extTy

/-- `solcore_calldata_array_decode t => d attribs E element ED as L`: a calldata `array<t>` decoded to
`array<d>`, with the element's `ABIElementAttribs` node `E` and decode node `ED`: `L.Decode`. -/
syntax "solcore_calldata_array_decode " term:max " => " term:max &" attribs " ident &" element " ident
  " as " ident : command

elab_rules : command
  | `(solcore_calldata_array_decode $t => $d attribs $E element $ED as $L) => calldataArrayDecode t d E ED L

syntax "solcore_calldata_array_elements " term:max " => " term:max &" attribs " ident &" length " ident
  &" element " ident " as " ident : command

elab_rules : command
  | `(solcore_calldata_array_elements $t => $d attribs $E length $N element $ED as $L) => do
    calldataArrayDecode t d E ED L
    let extTy ← `(Sol.Std.program.Extends p)
    let w32 ← `(Word.ofNatModulo 32)
    let cds ← `((Evm.calldatasize h.evm).val)
    let part := field
    let dict ← `(evidenceDictionary [$(part E `member), $(part ED `member)])
    elabCommand (← `(solcore_prepare Sol.Std.std.abiArrayGet.definition as $(part L `Get) at [$t, $d] with $dict))
    elabCommand (← `(solcore_prepare Sol.Std.std.«impl#RValueIdxAccess<(calldata(array($0)),$2),$1>».lookup.definition
      as $(part L `Lookup) at [$t, $d, uintTy]
      with evidenceDictionary [$(part E `member), $(part ED `member), RepUint.member]))
    let read ← `($(part ED `read) h.evm (ptr.add $w32) (i.mul $(part E `width)))
    -- The element node's law at the elements' start and the index's head offset, its type in the
    -- spelling the body's calls carry (`t` written out).
    let elem ← `(tactic| (
      have elem (cells : List Cell) : CallOutcome (invokeBody p ($(part ED `body) p) $(part ED `evidence)
          [decoderValue ((TypeSystem.Ty.constructor (.declaration Sol.Std.std.ABIElement.id)).application $t)
            (ptr.add $w32), .word (i.mul $(part E `width))]) ⟨cells, h.evm⟩ ($read).1 ($read).2 :=
        $(part ED `reads) stdExt (ptr.add $w32) (i.mul $(part E `width)) ⟨cells, h.evm⟩ efits))
    elabCommand (← `(@[solcore_law] theorem $(part L `Get.reads) {p : Program} (ext : $extTy)
        (ptr i : Word) (h : Heap) (lenIn : ptr.val + 32 ≤ $cds) (inside : i < Evm.calldataload ptr h.evm)
        (fits : HeadFits (Evm.calldataload ptr h.evm) $(part E `width))
        (elems : (ptr.add $w32).val + ((Evm.calldataload ptr h.evm).mul $(part E `width)).val ≤ $cds)
        (efits : $(part ED `fits) h.evm (ptr.add $w32) (i.mul $(part E `width))) :
        CallOutcome (applyFunction p $(part L `Get.instantiation) $(part L `Get.evidence) [calldataArray $t ptr, uintValue i]) h
          ($read).1 ($read).2 := by
      have stdExt : Sol.Std.program.Extends p := ext
      have l (cells : List Cell) := @$(part N `ArrayLength.law):ident p (by solcore_extension) ptr ⟨cells,h.evm⟩ lenIn
      have r5 (cells : List Cell) := reader_advance stdExt ptr $w32 ⟨cells,h.evm⟩ lenIn
      have r6 (cells : List Cell) := checkArrayHead_law stdExt (ptr.add $w32) (Evm.calldataload ptr h.evm)
        $(part E `width) ⟨cells,h.evm⟩ fits elems
      have notGe : ¬ Evm.calldataload ptr h.evm ≤ i := Fin.not_le.mpr inside
      $elem:tactic
      rcases e : $read with ⟨_ | x, t⟩ <;> simp only [e] at elem ⊢ <;>
        solcore_run $(part L `Get):ident [reader_constructed, decoder_constructed, notGe]))
    elabCommand (← `(@[solcore_law] theorem $(part L `Get.outside) {p : Program} (ext : $extTy)
        (ptr i : Word) (h : Heap) (lenIn : ptr.val + 32 ≤ $cds) (outside : Evm.calldataload ptr h.evm ≤ i) :
        CallOutcome (applyFunction p $(part L `Get.instantiation) $(part L `Get.evidence) [calldataArray $t ptr, uintValue i]) h
          (.error (.fault (.halted (.revert (panicBytes boundsCode))))) (panicState boundsCode h.evm) := by
      have l (cells : List Cell) := @$(part N `ArrayLength.law):ident p (by solcore_extension) ptr ⟨cells,h.evm⟩ lenIn
      solcore_run $(part L `Get):ident [outside]))
    elabCommand (← `(@[solcore_law] theorem $(part L `Lookup.reads) {p : Program} (ext : $extTy)
        (ptr i : Word) (h : Heap) (lenIn : ptr.val + 32 ≤ $cds) (inside : i < Evm.calldataload ptr h.evm)
        (fits : HeadFits (Evm.calldataload ptr h.evm) $(part E `width))
        (elems : (ptr.add $w32).val + ((Evm.calldataload ptr h.evm).mul $(part E `width)).val ≤ $cds)
        (efits : $(part ED `fits) h.evm (ptr.add $w32) (i.mul $(part E `width))) :
        CallOutcome (invokeBody p ($(part L `Lookup.body) p) $(part L `Lookup.evidence)
          [.product (calldataArray $t ptr) (uintValue i)]) h ($read).1 ($read).2 := by
      have get (cells : List Cell) := $(part L `Get.reads) ext ptr i ⟨cells,h.evm⟩ lenIn inside fits elems efits
      rcases e : $read with ⟨_ | x, t⟩ <;> simp only [e] at get ⊢ <;>
        solcore_run $(part L `Lookup):ident [uint_constructed]))
    elabCommand (← `(@[solcore_law] theorem $(part L `Lookup.outside) {p : Program} (ext : $extTy)
        (ptr i : Word) (h : Heap) (lenIn : ptr.val + 32 ≤ $cds) (outside : Evm.calldataload ptr h.evm ≤ i) :
        CallOutcome (invokeBody p ($(part L `Lookup.body) p) $(part L `Lookup.evidence)
          [.product (calldataArray $t ptr) (uintValue i)]) h
          (.error (.fault (.halted (.revert (panicBytes boundsCode))))) (panicState boundsCode h.evm) := by
      have get (cells : List Cell) := $(part L `Get.outside) ext ptr i ⟨cells,h.evm⟩ lenIn outside
      solcore_run $(part L `Lookup):ident [uint_constructed]))

/-! `(uint256, memory<string>)`: each element a dynamic tuple behind its head word. -/

/-- The element type, written out as the bodies' calls carry it. -/
local macro "uintStringTy" : term => `((TypeSystem.Ty.product uintTy ((TypeSystem.Ty.constructor (.declaration Sol.Std.std.memory.id)).application (TypeSystem.Ty.constructor (.builtin .string)))))

solcore_abi_decode_pair UintDecode MemoryStringDecode using UintAttribs as CdUintStringPair
solcore_abi_decode_tuple CdUintStringPair from UintMemoryStringAttribs as CdUintStringTuple
solcore_abi_decode_element_pair CdUintStringPair from UintAttribs MemoryStringAttribs
  using CdUintStringTuple as CdUintStringElement
solcore_abi_element_pair UintAttribs MemoryStringAttribs using UintMemoryStringTuple as CdUintStringElementAttribs
solcore_abi_calldata_array uintStringTy as CdUintStringLength
solcore_calldata_array_elements uintStringTy => uintStringTy
  attribs CdUintStringElementAttribs length CdUintStringLength element CdUintStringElement
  as UintStringCalldata

/-! `((uint256, memory<string>), uint256)`: each element a dynamic tuple whose head is the nested tuple
`(uint256, memory<string>)`, behind its own offset. -/

/-- The element type, written out as the bodies' calls carry it. -/
local macro "uintStringUintTy" : term => `(TypeSystem.Ty.product uintStringTy uintTy)

solcore_abi_decode_pair CdUintStringPair UintDecode head CdUintStringElement using CdUintStringElementAttribs
  as CdUintStringUintPair
solcore_abi_decode_tuple CdUintStringUintPair from UintMemoryStringUintAttribs as CdUintStringUintTuple
solcore_abi_decode_element_pair CdUintStringUintPair from UintMemoryStringAttribs UintAttribs
  using CdUintStringUintTuple as CdUintStringUintElement
solcore_abi_attribs_tuple UintMemoryStringUintAttribs as CdUintStringUintTupleAttribs
solcore_abi_element_pair UintMemoryStringAttribs UintAttribs using CdUintStringUintTupleAttribs
  as CdUintStringUintElementAttribs
solcore_abi_calldata_array uintStringUintTy as CdUintStringUintLength
solcore_calldata_array_elements uintStringUintTy => uintStringUintTy
  attribs CdUintStringUintElementAttribs length CdUintStringUintLength element CdUintStringUintElement
  as UintStringUintCalldata

end Solcore.Prove.StdLaws
