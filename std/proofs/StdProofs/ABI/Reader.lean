import StdProofs.ABI.Guards

/-! The bounded reader for calldata and its decoder wrapper. Cursor bounds use natural addition. -/
namespace Solcore.Prove.StdLaws
open Lean Elab Command
open Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word wordModulus)
open Tactic (implEvidence evidenceDictionary nominalWord)

solcore_data calldataReaderTy : TypeSystem.Ty := .nominal Sol.Std.std.CalldataWordReader.id []
solcore_data abiBytesTy : TypeSystem.Ty := .constructor (.declaration Sol.Std.std.bytes.id)
solcore_data calldataBytesTy : TypeSystem.Ty := .nominal Sol.Std.std.calldata.id [abiBytesTy]
solcore_data readerMember : TraitEvidence := implEvidence Sol.Std.std.«impl#WordReader<CalldataWordReader>».signature [] []
solcore_data getReaderMember : TraitEvidence :=
  implEvidence Sol.Std.std.«impl#HasWordReader<calldata(bytes),CalldataWordReader>».signature [] []
solcore_data calldataReader : Word → Value := nominalWord Sol.Std.std.CalldataWordReader.id
solcore_data decoderValue : TypeSystem.Ty → Word → Value := fun ty ptr =>
  let id := Sol.Std.std.ABIDecoder.id
  .constructed ⟨⟨id, 0⟩, [(⟨id, 0⟩, ty), (⟨id, 1⟩, calldataReaderTy)], [calldataReaderTy],
    TypeSystem.Ty.nominal id [ty, calldataReaderTy]⟩ [calldataReader ptr]

solcore_prepare Sol.Std.std.«impl#WordReader<CalldataWordReader>».read.definition as ReaderRead
solcore_prepare Sol.Std.std.«impl#WordReader<CalldataWordReader>».advance.definition as ReaderAdvance

theorem cursor_add_val (ptr off : Word) (bound : ptr.val + off.val < wordModulus) :
    (ptr.add off).val = ptr.val + off.val := Nat.mod_eq_of_lt bound

section
variable {p : Program} (ext : Sol.Std.program.Extends p)
include ext

@[solcore_law] theorem reader_read (ptr : Word) (h : Heap) (bound : ptr.val + 32 ≤ (Evm.calldatasize h.evm).val) :
    CallOutcome (invokeBody p (ReaderRead.body p) [] [calldataReader ptr]) h
      (.ok (.word (Evm.calldataload ptr h.evm))) h.evm := by
  have checked (cells : List Cell) := checkReaderRange_law ext ptr (Evm.calldatasize h.evm)
    (Word.ofNatModulo 32) ⟨cells,h.evm⟩ bound
  solcore_run ReaderRead [calldataReader, nominalWord]

@[solcore_law] theorem reader_advance (ptr off : Word) (h : Heap)
    (bound : ptr.val + off.val ≤ (Evm.calldatasize h.evm).val) :
    CallOutcome (invokeBody p (ReaderAdvance.body p) [] [calldataReader ptr, .word off]) h
      (.ok (calldataReader (ptr.add off))) h.evm := by
  have checked (cells : List Cell) := checkReaderRange_law ext ptr (Evm.calldatasize h.evm) off ⟨cells,h.evm⟩ bound
  solcore_run ReaderAdvance [calldataReader, nominalWord]

@[solcore_law] theorem reader_read_truncated (ptr : Word) (h : Heap) (short : (Evm.calldatasize h.evm).val < ptr.val + 32) :
    CallOutcome (invokeBody p (ReaderRead.body p) [] [calldataReader ptr]) h
      (selectorFault truncatedSelector) (selectorState truncatedSelector h.evm) := by
  have checked (cells : List Cell) := checkReaderRange_truncated ext ptr (Evm.calldatasize h.evm)
    (Word.ofNatModulo 32) ⟨cells,h.evm⟩ short
  solcore_run ReaderRead [calldataReader, nominalWord]

@[solcore_law] theorem reader_advance_truncated (ptr off : Word) (h : Heap)
    (short : (Evm.calldatasize h.evm).val < ptr.val + off.val) :
    CallOutcome (invokeBody p (ReaderAdvance.body p) [] [calldataReader ptr, .word off]) h
      (selectorFault truncatedSelector) (selectorState truncatedSelector h.evm) := by
  have checked (cells : List Cell) := checkReaderRange_truncated ext ptr (Evm.calldatasize h.evm) off ⟨cells,h.evm⟩ short
  solcore_run ReaderAdvance [calldataReader, nominalWord]

end

/-- The designated WordReader for an ABIDecoder at a closed source type, specialized to calldata.
`in base` prepares the two in `base`, for a project's type, and their laws state `base`'s extension. -/
syntax "solcore_abi_reader " term " as " ident (" in " ident)? : command

elab_rules : command
  | `(solcore_abi_reader $ty:term as $label:ident $[in $base]?) => do
  let extTy ← match base with
    | some b => `(Program.Extends $b p)
    | none => `(Sol.Std.program.Extends p)
  let sub (n : Name) := mkIdentFrom label (label.getId ++ n)
  let read := sub `Read
  let advance := sub `Advance
  elabCommand (← `(solcore_prepare Sol.Std.std.«impl#WordReader<ABIDecoder($0,$1)>».read.definition
    as $read $[in $base]? at [$ty, calldataReaderTy] with evidenceDictionary [readerMember]))
  elabCommand (← `(solcore_prepare Sol.Std.std.«impl#WordReader<ABIDecoder($0,$1)>».advance.definition
    as $advance $[in $base]? at [$ty, calldataReaderTy] with evidenceDictionary [readerMember]))
  elabCommand (← `(@[solcore_law] theorem $(sub `read) {p : Program} (ext : $extTy)
      (ptr : Word) (h : Heap) (bound : ptr.val + 32 ≤ (Evm.calldatasize h.evm).val) :
      CallOutcome (invokeBody p ($(sub `Read.body) p) $(sub `Read.evidence) [decoderValue $ty ptr]) h
        (.ok (.word (Evm.calldataload ptr h.evm))) h.evm := by
    have stdExt : Sol.Std.program.Extends p := by solcore_extension
    have readAt (cells : List Cell) := reader_read stdExt ptr ⟨cells,h.evm⟩ bound
    solcore_run $read:ident [decoderValue]))
  elabCommand (← `(@[solcore_law] theorem $(sub `advance) {p : Program} (ext : $extTy)
      (ptr off : Word) (h : Heap) (bound : ptr.val + off.val ≤ (Evm.calldatasize h.evm).val) :
      CallOutcome (invokeBody p ($(sub `Advance.body) p) $(sub `Advance.evidence) [decoderValue $ty ptr, .word off]) h
        (.ok (decoderValue $ty (ptr.add off))) h.evm := by
    have stdExt : Sol.Std.program.Extends p := by solcore_extension
    have step (cells : List Cell) := reader_advance stdExt ptr off ⟨cells,h.evm⟩ bound
    solcore_run $advance:ident [decoderValue]))

solcore_abi_reader uintTy as UintReader
solcore_abi_reader addressTy as AddressReader

end Solcore.Prove.StdLaws

