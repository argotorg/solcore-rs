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
(`checkArrayHead`); its handle is the length word's offset, and it is a decode node (`ABI/Decode`:
`L.Decode.read`, `L.Decode.reads`). A read by index decodes the element on
demand: its law takes the element decoder's outcome as a premise, so it holds at any element whose
decode is proved; an index at or past the length panics with `0x32`. -/

namespace Solcore.Prove.StdLaws
open Lean Elab Command
open Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word wordModulus)
open Tactic (implEvidence evidenceDictionary nominalWord storageRef)
open Project.Entry (field)

theorem cursor_bounds {p0 off last : Word} (bound : p0.val + off.val + 32 ≤ last.val) :
    p0.val + off.val ≤ last.val ∧ (p0.add off).val + 32 ≤ last.val := by
  have := last.isLt
  have e := cursor_add_val p0 off (by omega)
  exact ⟨by omega, by omega⟩

/-- Name the decoder a body builds with its constructor, for the decoder's laws. -/
@[solcore_constructed] theorem decoder_constructed (ty : TypeSystem.Ty) (w : Word) :
    Value.constructed ⟨⟨Sol.Std.std.ABIDecoder.id, 0⟩,
      [(⟨Sol.Std.std.ABIDecoder.id, 0⟩, ty),
        (⟨Sol.Std.std.ABIDecoder.id, 1⟩, .constructor (.declaration Sol.Std.std.CalldataWordReader.id))],
      [.constructor (.declaration Sol.Std.std.CalldataWordReader.id)],
      ((TypeSystem.Ty.constructor (.declaration Sol.Std.std.ABIDecoder.id)).application ty).application
        (.constructor (.declaration Sol.Std.std.CalldataWordReader.id))⟩
      [calldataReader w] = decoderValue ty w := rfl

/-- The law of a calldata array's decode at `L` (`L.Decode`): it follows the head's offset to the
length word, checks the elements against calldata and returns the handle `result`. `width` is the
element's head width; the two decodes differ in the reader steps `third` (the third read, at the
offset) and `getReader` (the element reader, at `p0` or at the offset). `extTy` is the extension
the law states, which `L`'s reader nodes and `third` take; the word reader's laws are std's. -/
def calldataDecodeLaw (L : Ident) (width result third getReader extTy : Term) : CommandElabM Unit := do
  let w32 ← `(Word.ofNatModulo 32)
  let cds ← `((Evm.calldatasize h.evm).val)
  elabCommand (← `(@[solcore_law] theorem $(field L `Decode.law) {p : Program} (ext : $extTy)
      (p0 head : Word) (h : Heap) (headIn : p0.val + head.val + 32 ≤ $cds)
      (dataIn : p0.val + (Evm.calldataload (p0.add head) h.evm).val + 32 ≤ $cds)
      (fits : HeadFits (Evm.calldataload (p0.add (Evm.calldataload (p0.add head) h.evm)) h.evm) $width)
      (elems : ((p0.add (Evm.calldataload (p0.add head) h.evm)).add $w32).val
        + ((Evm.calldataload (p0.add (Evm.calldataload (p0.add head) h.evm)) h.evm).mul $width).val ≤ $cds) :
      CallOutcome (invokeBody p ($(field L `Decode.body) p) $(field L `Decode.evidence)
        [decoderValue $(field L `decoderType) p0, .word head]) h
        (.ok ($result (p0.add (Evm.calldataload (p0.add head) h.evm)))) h.evm := by
    let off := Evm.calldataload (p0.add head) h.evm
    let len := Evm.calldataload (p0.add off) h.evm
    have stdExt : Sol.Std.program.Extends p := by solcore_extension
    obtain ⟨a1, b1⟩ := cursor_bounds headIn
    obtain ⟨a2, b2⟩ := cursor_bounds dataIn
    have a3 : (p0.add off).val + ($w32).val ≤ $cds := b2
    have r1 (cells : List Cell) := $(field L `Reader.advance) ext p0 head ⟨cells,h.evm⟩ a1
    have r2 (cells : List Cell) := $(field L `Reader.read) ext (p0.add head) ⟨cells,h.evm⟩ b1
    have r3 (cells : List Cell) := $third ext p0 off ⟨cells,h.evm⟩ a2
    have r4 (cells : List Cell) := reader_read stdExt (p0.add off) ⟨cells,h.evm⟩ b2
    have r5 (cells : List Cell) := reader_advance stdExt (p0.add off) $w32 ⟨cells,h.evm⟩ a3
    have r6 (cells : List Cell) := checkArrayHead_law stdExt ((p0.add off).add $w32) len $width ⟨cells,h.evm⟩ fits elems
    have g (cells : List Cell) := $(field L `GetReader.law) ext $getReader ⟨cells,h.evm⟩
    solcore_run $(field L `Decode):ident [reader_constructed]))

/-- A calldata array's decode as a decode node (`ABI/Decode`): `L.Decode.type`, `L.Decode.member`
(its evidence `member`), and `L.Decode.read`, `L.Decode.fits`, `L.Decode.reads` from
`L.Decode.law`: the handle `result` at the length word, the state unchanged. -/
def calldataDecodeRead (L : Ident) (result member width extTy : Term) : CommandElabM Unit := do
  let D := field L `Decode
  let cds ← `((Evm.calldatasize s).val)
  let off ← `(Evm.calldataload (p0.add head) s)
  elabCommand (← `(solcore_data $(field D `type) : TypeSystem.Ty := $(field L `decoderType)))
  elabCommand (← `(solcore_data $(field D `member) : TraitEvidence := $member))
  elabCommand (← `(noncomputable def $(field D `read) : DecodeRead := fun s p0 head =>
    (.ok ($result (p0.add $off)), s)))
  elabCommand (← `(def $(field D `fits) : Evm.State → Word → Word → Prop := fun s p0 head =>
    p0.val + head.val + 32 ≤ $cds ∧ p0.val + ($off).val + 32 ≤ $cds ∧
      HeadFits (Evm.calldataload (p0.add $off) s) $width ∧
      ((p0.add $off).add (Word.ofNatModulo 32)).val + ((Evm.calldataload (p0.add $off) s).mul $width).val ≤ $cds))
  elabCommand (← `(@[solcore_law] theorem $(field D `reads) {p : Program} (ext : $extTy) (p0 head : Word) (h : Heap)
      (fits : $(field D `fits) h.evm p0 head) :
      CallOutcome (invokeBody p ($(field D `body) p) $(field D `evidence) [decoderValue $(field D `type) p0, .word head]) h
        ($(field D `read) h.evm p0 head).1 ($(field D `read) h.evm p0 head).2 :=
    $(field D `law) ext p0 head h fits.1 fits.2.1 fits.2.2.1 fits.2.2.2))

/-- `solcore_calldata_array t => d attribs E length N decoder c as L`: a calldata `array<t>` decoded
to `array<d>`, read by index, with the element's `ABIElementAttribs` node `E` (`E.member`,
`E.width`), the array length node `N` (`N.ArrayLength.law`) and the element decoder's evidence `c`.
Laws: `L.Decode.law`, `L.Get.law`, `L.Get.outside`, `L.Lookup.law`, `L.Lookup.outside`. `in base`
prepares the bodies at the element's type (`L.Reader`, `L.GetReader`, `L.Abs`, `L.Elem`, `L.Decode`,
`L.Get`, `L.Lookup`) in `base`, for a project's element type, and their laws state `base`'s extension.
The laws state `t` and `d` as a body spells them (`bodyTy`), whatever their spelling here. -/
syntax "solcore_calldata_array " term:max " => " term:max &" attribs " ident &" length " ident
  &" decoder " term " as " ident (" in " ident)? : command

elab_rules : command
  | `(solcore_calldata_array $t => $d attribs $E length $N decoder $child as $L $[in $base]?) => do
    let (t, d) := (← bodyTy t, ← bodyTy d)
    let extTy ← match base with
      | some b => `(Program.Extends $b p)
      | none => `(Sol.Std.program.Extends p)
    let w32 ← `(Word.ofNatModulo 32)
    let cds ← `((Evm.calldatasize h.evm).val)
    let part := field
    elabCommand (← `(solcore_data $(part L `decoderType) : TypeSystem.Ty :=
      (TypeSystem.Ty.constructor (.declaration Sol.Std.std.calldata.id)).application
        ((TypeSystem.Ty.constructor (.declaration Sol.Std.std.array.id)).application $t)))
    elabCommand (← `(solcore_data $(part L `elemType) : TypeSystem.Ty :=
      (TypeSystem.Ty.constructor (.declaration Sol.Std.std.ABIElement.id)).application $t))
    elabCommand (← `(solcore_abi_reader $(part L `decoderType) as $(part L `Reader) $[in $base]?))
    elabCommand (← `(solcore_abi_get_reader $(part L `decoderType) as $(part L `GetReader) $[in $base]?))
    elabCommand (← `(solcore_word_abs $(mkIdent `Sol.Std.std.«impl#Typedef<calldata($0),word>») as $(part L `Abs)
      $[in $base]? at [abiArrayTy $d] using calldataArray $d))
    elabCommand (← `(solcore_data $(part L `elemMember) : TraitEvidence :=
      implEvidence Sol.Std.std.«impl#ABIDecode<ABIDecoder(ABIElement($0),$1),$2>».signature [$t, calldataReaderTy, $d] [$child]))
    elabCommand (← `(solcore_prepare Sol.Std.std.«impl#ABIDecode<ABIDecoder(ABIElement($0),$1),$2>».decode.definition
      as $(part L `Elem) $[in $base]? at [$t, calldataReaderTy, $d] with evidenceDictionary [$child]))
    elabCommand (← `(solcore_prepare
      Sol.Std.std.«impl#ABIDecode<ABIDecoder(calldata(array($0)),CalldataWordReader),calldata(array($1))>».decode.definition
      as $(part L `Decode) $[in $base]? at [$t, $d] with evidenceDictionary [$(part E `member), $(part L `elemMember)]))
    elabCommand (← `(solcore_prepare Sol.Std.std.abiArrayGet.definition as $(part L `Get) $[in $base]? at [$t, $d]
      with evidenceDictionary [$(part E `member), $(part L `elemMember)]))
    elabCommand (← `(solcore_prepare Sol.Std.std.«impl#RValueIdxAccess<(calldata(array($0)),$2),$1>».lookup.definition
      as $(part L `Lookup) $[in $base]? at [$t, $d, uintTy] with evidenceDictionary [$(part E `member), $(part L `elemMember), RepUint.member]))
    calldataDecodeLaw L (field E `width) (← `(calldataArray $d)) (field L `Reader.advance)
      (← `(p0.add (Evm.calldataload (p0.add head) h.evm))) extTy
    calldataDecodeRead L (← `(calldataArray $d))
      (← `(implEvidence
        Sol.Std.std.«impl#ABIDecode<ABIDecoder(calldata(array($0)),CalldataWordReader),calldata(array($1))>».signature
        [$t, $d] [$(part E `member), $(part L `elemMember)])) (field E `width) extTy
    -- `N`'s laws state the extension of the program `N` was prepared in, which `ext` gives.
    elabCommand (← `(@[solcore_law] theorem $(part L `Get.law) {p : Program} (ext : $extTy)
        (ptr i : Word) (h : Heap) (v : Value) (s : Evm.State) :
        let len := Evm.calldataload ptr h.evm
        ptr.val + 32 ≤ $cds → i < len → HeadFits len $(part E `width) →
        (ptr.add $w32).val + (len.mul $(part E `width)).val ≤ $cds →
        (∀ cells : List Cell, CallOutcome (invokeBody p ($(part L `Elem.body) p) $(part L `Elem.evidence)
          [decoderValue $(part L `elemType) (ptr.add $w32), .word (i.mul $(part E `width))]) ⟨cells,h.evm⟩ (.ok v) s) →
        CallOutcome (applyFunction p $(part L `Get.instantiation) $(part L `Get.evidence) [calldataArray $t ptr, uintValue i]) h
          (.ok v) s := by
      intro len lenIn inside fits elems elem
      have stdExt : Sol.Std.program.Extends p := by solcore_extension
      have l (cells : List Cell) := @$(part N `ArrayLength.law):ident p (by solcore_extension) ptr ⟨cells,h.evm⟩ lenIn
      have r5 (cells : List Cell) := reader_advance stdExt ptr $w32 ⟨cells,h.evm⟩ lenIn
      have r6 (cells : List Cell) := checkArrayHead_law stdExt (ptr.add $w32) len $(part E `width) ⟨cells,h.evm⟩ fits elems
      have notGe : ¬ Evm.calldataload ptr h.evm ≤ i := Fin.not_le.mpr inside
      solcore_run $(part L `Get):ident [reader_constructed, decoder_constructed, notGe]))
    elabCommand (← `(@[solcore_law] theorem $(part L `Get.outside) {p : Program} (ext : $extTy)
        (ptr i : Word) (h : Heap) (lenIn : ptr.val + 32 ≤ $cds) (outside : Evm.calldataload ptr h.evm ≤ i) :
        CallOutcome (applyFunction p $(part L `Get.instantiation) $(part L `Get.evidence) [calldataArray $t ptr, uintValue i]) h
          (.error (.fault (.halted (.revert (panicBytes boundsCode))))) (panicState boundsCode h.evm) := by
      have l (cells : List Cell) := @$(part N `ArrayLength.law):ident p (by solcore_extension) ptr ⟨cells,h.evm⟩ lenIn
      solcore_run $(part L `Get):ident [outside]))
    elabCommand (← `(@[solcore_law] theorem $(part L `Lookup.law) {p : Program} (ext : $extTy)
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
    elabCommand (← `(@[solcore_law] theorem $(part L `Lookup.outside) {p : Program} (ext : $extTy)
        (ptr i : Word) (h : Heap) (lenIn : ptr.val + 32 ≤ $cds) (outside : Evm.calldataload ptr h.evm ≤ i) :
        CallOutcome (invokeBody p ($(part L `Lookup.body) p) $(part L `Lookup.evidence)
          [.product (calldataArray $t ptr) (uintValue i)]) h
          (.error (.fault (.halted (.revert (panicBytes boundsCode))))) (panicState boundsCode h.evm) := by
      have get (cells : List Cell) := $(part L `Get.outside) ext ptr i ⟨cells,h.evm⟩ lenIn outside
      solcore_run $(part L `Lookup):ident [uint_constructed]))

solcore_data calldataDynArray : TypeSystem.Ty → Word → Value := fun t =>
  storageRef Sol.Std.std.calldata.id (.nominal Sol.Std.std.DynArray.id [t])

/-- `solcore_calldata_dynarray t => d attribs A decoder c as L`: a calldata `DynArray<t>` decoded to a
handle of `DynArray<d>`, with the element's `ABIAttribs` node `A` (`A.member`, `A.width`) and the
element decoder's evidence `c`: `L.Decode.law`, stating `t` and `d` as a body spells them
(`bodyTy`). -/
syntax "solcore_calldata_dynarray " term:max " => " term:max &" attribs " ident &" decoder " term
  " as " ident : command

elab_rules : command
  | `(solcore_calldata_dynarray $t => $d attribs $A decoder $child as $L) => do
    let (t, d) := (← bodyTy t, ← bodyTy d)
    let part := field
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
    calldataDecodeLaw L (field A `width) (← `(calldataDynArray $d)) (mkIdent ``reader_advance) (← `(p0))
      (← `(Sol.Std.program.Extends p))
    calldataDecodeRead L (← `(calldataDynArray $d))
      (← `(implEvidence
        Sol.Std.std.«impl#ABIDecode<ABIDecoder(calldata(DynArray($0)),CalldataWordReader),calldata(DynArray($1))>».signature
        [$t, $d] [$child, $(part A `member)])) (field A `width) (← `(Sol.Std.program.Extends p))

/-! std's element types. -/

solcore_calldata_array uintTy => uintTy attribs UintElement length UintCalldataArray decoder UintDecode.member
  as UintCalldata
solcore_calldata_array addressTy => addressTy attribs AddressElement length AddressCalldataArray
  decoder AddressDecode.member as AddressCalldata
solcore_calldata_dynarray uintTy => uintTy attribs UintAttribs decoder UintDecode.member as UintCalldataDyn
solcore_calldata_dynarray addressTy => addressTy attribs AddressAttribs decoder AddressDecode.member
  as AddressCalldataDyn
end Solcore.Prove.StdLaws
