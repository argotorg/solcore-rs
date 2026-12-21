import StdProofs.ABI.Words
import StdProofs.Panic
import StdProofs.Scalar
import StdProofs.Keccak
import StdProofs.WordHelpers
import Solcore.Prove.Project.Entry.Prepare

/-! The calldata readers' copy into memory (`Sol.Std.std.«impl#WordReader<CalldataWordReader>».copyToMem`
and `Sol.Std.std.«impl#WordReader<ABIDecoder($0,$1)>».copyToMem`), `Sol.Std.std.getReader`,
`Sol.Std.std.checkArrayHead`, and a calldata array's length (`Sol.Std.std.abiArrayLength`,
`Sol.Std.std.«impl#Length<calldata(array($0))>».length`). A read or a skip past calldata reverts with
`truncatedSelector`. A copy's state is the EVM model's CALLDATACOPY or MCOPY, `Opcodes/Memory`'s `nextState`, under the
bound that keeps it from halting. -/

namespace Solcore.Prove.StdLaws
open Lean Elab Command
open Frontend SourceInference SourceSemantics Dynamic Eval UnitABI
open Core (Word wordModulus)
open Tactic (implEvidence evidenceDictionary nominalWord storageRef)

solcore_data abiArrayTy : TypeSystem.Ty → TypeSystem.Ty := fun t => .nominal Sol.Std.std.array.id [t]
-- A calldata array's handle: the calldata offset of its length word.
solcore_data calldataArray : TypeSystem.Ty → Word → Value := fun t =>
  storageRef Sol.Std.std.calldata.id (abiArrayTy t)

solcore_prepare Sol.Std.std.«impl#WordReader<CalldataWordReader>».copyToMem.definition as CalldataCopyToMem
solcore_prepare Sol.Std.std.checkArrayHead.definition as CheckArrayHead at [calldataReaderTy]
  with evidenceDictionary [readerMember]

/-- `checkArrayHead`'s bound: `length * stride` does not wrap a word. -/
abbrev HeadFits (length stride : Word) : Prop := stride = Word.zero ∨ length ≤ Word.maximum.udiv stride

/-- Name the reader a body builds with its constructor, for the reader's laws. -/
theorem reader_constructed (w : Word) :
    Value.constructed ⟨⟨Sol.Std.std.CalldataWordReader.id, 0⟩, [], [.constructor (.builtin .word)],
      .constructor (.declaration Sol.Std.std.CalldataWordReader.id)⟩ [.word w] = calldataReader w := rfl

section
variable {p : Program} (ext : Sol.Std.program.Extends p)
include ext

/-- `WordReader<CalldataWordReader>.copyToMem` copies `cnt` bytes from calldata at `ptr` to memory at
`dst`, as the EVM model's CALLDATACOPY gives the state. -/
@[solcore_law] theorem readerCopy_law (ptr dst cnt : Word) (h : Heap)
    (bound : ptr.val + cnt.val ≤ (Evm.calldatasize h.evm).val) (fits : dst.val + cnt.val ≤ wordModulus) :
    CallOutcome (invokeBody p (CalldataCopyToMem.body p) [] [calldataReader ptr, .word dst, .word cnt]) h (.ok .unit)
      (nextState (Evm.calldatacopy dst ptr cnt h.evm) h.evm) := by
  have checked (cells : List Cell) := checkReaderRange_law ext ptr (Evm.calldatasize h.evm) cnt ⟨cells,h.evm⟩ bound
  obtain ⟨t, copy⟩ := calldatacopy_next dst ptr cnt h.evm fits
  rw [nextState_of copy]
  have copied (cells : List Cell) : CallOutcome (applyFunction p OpCalldatacopy.instantiation [] [.word dst, .word ptr, .word cnt])
      ⟨cells,h.evm⟩ (.ok .unit) t := by solcore_opcode OpCalldatacopy fuel 0 [copy]
  solcore_run CalldataCopyToMem [calldataReader, nominalWord]

@[solcore_law] theorem readerCopy_truncated (ptr dst cnt : Word) (h : Heap)
    (short : (Evm.calldatasize h.evm).val < ptr.val + cnt.val) :
    CallOutcome (invokeBody p (CalldataCopyToMem.body p) [] [calldataReader ptr, .word dst, .word cnt]) h
      (selectorFault truncatedSelector) (selectorState truncatedSelector h.evm) := by
  have checked (cells : List Cell) := checkReaderRange_truncated ext ptr (Evm.calldatasize h.evm) cnt ⟨cells,h.evm⟩ short
  solcore_run CalldataCopyToMem [calldataReader, nominalWord]

omit ext in
/-- `checkArrayHead`'s two cases of the stride: zero, where the elements take no room, or
positive, where `HeadFits` bounds the length. -/
private theorem stride_cases {length stride : Word} (fits : HeadFits length stride) :
    (stride = Word.zero ∧ length.mul stride = Word.zero) ∨
      (Word.zero < stride ∧ length ≤ Word.maximum.udiv stride) := by
  by_cases zero : stride = Word.zero
  · subst zero
    exact .inl ⟨rfl, Fin.ext (by change (length.val * 0) % _ = 0; simp)⟩
  · exact .inr ⟨by rw [Fin.lt_def]; exact Nat.pos_of_ne_zero fun e => zero (Fin.ext e), fits.resolve_left zero⟩

/-- With no wrap and the elements inside calldata, `checkArrayHead` passes. -/
@[solcore_law] theorem checkArrayHead_law (ptr length stride : Word) (h : Heap) (fits : HeadFits length stride)
    (bound : ptr.val + (length.mul stride).val ≤ (Evm.calldatasize h.evm).val) :
    CallOutcome (applyFunction p CheckArrayHead.instantiation CheckArrayHead.evidence
      [calldataReader ptr, .word length, .word stride]) h (.ok .unit) h.evm := by
  rcases stride_cases fits with ⟨rfl, mul⟩ | ⟨pos, le⟩
  · rw [mul] at bound
    have step (cells : List Cell) := reader_advance ext ptr Word.zero ⟨cells,h.evm⟩ bound
    have notPos : ¬ Word.zero < Word.zero := by decide
    solcore_run CheckArrayHead [WordMul, MulWord, mul, notPos]
  · have step (cells : List Cell) := reader_advance ext ptr (length.mul stride) ⟨cells,h.evm⟩ bound
    solcore_run CheckArrayHead [WordMul, MulWord, WordDiv, le, pos, guardedResult, guardedState]

/-- A length whose product with the stride wraps a word reverts with `truncatedSelector`. -/
@[solcore_law] theorem checkArrayHead_wraps (ptr length stride : Word) (h : Heap) (pos : Word.zero < stride)
    (wraps : ¬ length ≤ Word.maximum.udiv stride) :
    CallOutcome (applyFunction p CheckArrayHead.instantiation CheckArrayHead.evidence
      [calldataReader ptr, .word length, .word stride]) h
      (selectorFault truncatedSelector) (selectorState truncatedSelector h.evm) := by
  solcore_run CheckArrayHead [WordDiv, wraps, pos, guardedResult, guardedState]

/-- Elements past calldata revert with `truncatedSelector`. -/
@[solcore_law] theorem checkArrayHead_truncated (ptr length stride : Word) (h : Heap) (fits : HeadFits length stride)
    (short : (Evm.calldatasize h.evm).val < ptr.val + (length.mul stride).val) :
    CallOutcome (applyFunction p CheckArrayHead.instantiation CheckArrayHead.evidence
      [calldataReader ptr, .word length, .word stride]) h
      (selectorFault truncatedSelector) (selectorState truncatedSelector h.evm) := by
  rcases stride_cases fits with ⟨rfl, mul⟩ | ⟨pos, le⟩
  · rw [mul] at short
    have step (cells : List Cell) := reader_advance_truncated ext ptr Word.zero ⟨cells,h.evm⟩ short
    have notPos : ¬ Word.zero < Word.zero := by decide
    solcore_run CheckArrayHead [WordMul, MulWord, mul, notPos]
  · have step (cells : List Cell) := reader_advance_truncated ext ptr (length.mul stride) ⟨cells,h.evm⟩ short
    solcore_run CheckArrayHead [WordMul, MulWord, WordDiv, le, pos, guardedResult, guardedState]

end

/-- `getReader` at an `ABIDecoder<ty, CalldataWordReader>`: its reader. `in base` prepares it in
`base`, and its law states `base`'s extension. -/
syntax "solcore_abi_get_reader " term " as " ident (" in " ident)? : command

elab_rules : command
  | `(solcore_abi_get_reader $ty:term as $label:ident $[in $base]?) => do
  elabCommand (← `(solcore_derive Sol.Std.std.getReader.definition as $label $[in $base]? at [$ty, calldataReaderTy]
    | (ptr : Word) => [decoderValue $ty ptr] yields (.ok (calldataReader ptr)) leaving id))

open Solcore.Prove.Project.Entry (field)

/-- `WordReader<ABIDecoder<ty, CalldataWordReader>>.copyToMem`: the calldata reader's copy. -/
elab "solcore_abi_decoder_copy " ty:term " as " label:ident : command => do
  elabCommand (← `(solcore_prepare Sol.Std.std.«impl#WordReader<ABIDecoder($0,$1)>».copyToMem.definition
    as $label at [$ty, calldataReaderTy] with evidenceDictionary [readerMember]))
  elabCommand (← `(@[solcore_law] theorem $(field label `law) {p : Program} (ext : Sol.Std.program.Extends p)
      (ptr dst cnt : Word) (h : Heap)
      (bound : ptr.val + cnt.val ≤ (Evm.calldatasize h.evm).val) (fits : dst.val + cnt.val ≤ wordModulus) :
      CallOutcome (invokeBody p ($(field label `body) p) $(field label `evidence) [decoderValue $ty ptr, .word dst, .word cnt]) h
        (.ok .unit) (nextState (Evm.calldatacopy dst ptr cnt h.evm) h.evm) := by
    have copied (cells : List Cell) := readerCopy_law ext ptr dst cnt ⟨cells,h.evm⟩ bound fits
    solcore_run $label:ident [decoderValue]))
  elabCommand (← `(@[solcore_law] theorem $(field label `truncated) {p : Program} (ext : Sol.Std.program.Extends p)
      (ptr dst cnt : Word) (h : Heap) (short : (Evm.calldatasize h.evm).val < ptr.val + cnt.val) :
      CallOutcome (invokeBody p ($(field label `body) p) $(field label `evidence) [decoderValue $ty ptr, .word dst, .word cnt]) h
        (selectorFault truncatedSelector) (selectorState truncatedSelector h.evm) := by
    have copied (cells : List Cell) := readerCopy_truncated ext ptr dst cnt ⟨cells,h.evm⟩ short
    solcore_run $label:ident [decoderValue]))

/-- `t` spelled as a prepared body spells a type: `Ty.nominal id args` as `Ty.constructor
(.declaration id)` applied to `args`, and `Ty.unit` as `Ty.constructor (.builtin .unit)`.
`solcore_run` puts a body's types in that form, but leaves a law's statement as written, so a law
stated at `Ty.nominal id []` never matches. The calldata array commands state their laws at
`bodyTy t`. When `t` uses neither form, the result is `t` itself, as written. -/
def bodyTy (t : Term) : CommandElabM Term := liftTermElabM do
  let e ← Term.elabTerm t (some (mkConst ``TypeSystem.Ty))
  Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  let respelled (x : Expr) := x.isConstOf ``TypeSystem.Ty.nominal || x.isConstOf ``TypeSystem.Ty.unit
  if (e.find? respelled).isNone then return t
  let e ← Meta.transform e (post := fun x => do
    if x.isConstOf ``TypeSystem.Ty.unit then
      return .done (mkApp (mkConst ``TypeSystem.Ty.constructor)
        (mkApp (mkConst ``TypeSystem.TypeConstructorId.builtin) (mkConst ``TypeSystem.BuiltinType.unit)))
    match_expr x with
    | TypeSystem.Ty.nominal d args =>
      let some (_, xs) := args.listLit? | return .continue
      let head := mkApp (mkConst ``TypeSystem.Ty.constructor) (mkApp (mkConst ``TypeSystem.TypeConstructorId.declaration) d)
      return .done (xs.foldl (mkApp2 (mkConst ``TypeSystem.Ty.application)) head)
    | _ => return .continue)
  if (e.find? respelled).isSome then throwErrorAt t "expected `Ty.nominal` with a list of arguments"
  withOptions (fun o => (o.setBool `pp.fullNames true).setBool `pp.notation false) do
    return ⟨← PrettyPrinter.delab e⟩

/-- A calldata array of `t`: its handle's `Typedef.rep`, `abiArrayLength` and `Length.length`, which
read the length word at the handle. `in base` prepares the three in `base`, and their laws state
`base`'s extension. The laws state `t` as a body spells it (`bodyTy`). -/
syntax "solcore_abi_calldata_array " term " as " ident (" in " ident)? : command

elab_rules : command
  | `(solcore_abi_calldata_array $t:term as $label:ident $[in $base]?) => do
  let t ← bodyTy t
  let impl := mkIdent `Sol.Std.std.«impl#Typedef<calldata($0),word>»
  let extTy ← match base with
    | some b => `(Program.Extends $b p)
    | none => `(Sol.Std.program.Extends p)
  elabCommand (← `(solcore_word_rep $impl as $(field label `Rep) $[in $base]? at [abiArrayTy $t] using calldataArray $t))
  elabCommand (← `(solcore_prepare Sol.Std.std.abiArrayLength.definition as $(field label `ArrayLength) $[in $base]? at [$t]))
  elabCommand (← `(solcore_prepare Sol.Std.std.«impl#Length<calldata(array($0))>».length.definition
    as $(field label `Length) $[in $base]? at [$t]))
  for (fn, kind) in [(field label `ArrayLength, `function), (field label `Length, `method)] do
    let call ← if kind == `function then `(applyFunction p $(field fn `instantiation) [])
      else `(invokeBody p ($(field fn `body) p) [])
    elabCommand (← `(@[solcore_law] theorem $(field fn `law) {p : Program} (ext : $extTy)
        (ptr : Word) (h : Heap) (bound : ptr.val + 32 ≤ (Evm.calldatasize h.evm).val) :
        CallOutcome ($call [calldataArray $t ptr]) h (.ok (uintValue (Evm.calldataload ptr h.evm))) h.evm := by
      have stdExt : Sol.Std.program.Extends p := by solcore_extension
      have readAt (cells : List Cell) := reader_read stdExt ptr ⟨cells,h.evm⟩ bound
      solcore_run $fn:ident [reader_constructed]))
    elabCommand (← `(@[solcore_law] theorem $(field fn `truncated) {p : Program} (ext : $extTy)
        (ptr : Word) (h : Heap) (short : (Evm.calldatasize h.evm).val < ptr.val + 32) :
        CallOutcome ($call [calldataArray $t ptr]) h
          (selectorFault truncatedSelector) (selectorState truncatedSelector h.evm) := by
      have stdExt : Sol.Std.program.Extends p := by solcore_extension
      have readAt (cells : List Cell) := reader_read_truncated stdExt ptr ⟨cells,h.evm⟩ short
      solcore_run $fn:ident [reader_constructed]))

solcore_abi_calldata_array uintTy as UintCalldataArray
solcore_abi_calldata_array addressTy as AddressCalldataArray
solcore_abi_calldata_array boolTy as BoolCalldataArray
solcore_abi_calldata_array abiBytes32Ty as Bytes32CalldataArray
solcore_abi_decoder_copy (TypeSystem.Ty.application
  (TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Std.std.memory.id))
  (TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.builtin TypeSystem.BuiltinType.string))) as StringDecoderCopy
solcore_abi_decoder_copy (TypeSystem.Ty.application
  (TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Std.std.memory.id))
  (TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Std.std.bytes.id))) as BytesDecoderCopy
solcore_abi_get_reader (TypeSystem.Ty.nominal Sol.Std.std.ABITuple.id [uintTy]) as UintTupleGetReader
solcore_abi_get_reader (TypeSystem.Ty.nominal Sol.Std.std.ABITuple.id [.product uintTy boolTy]) as UintBoolTupleGetReader

end Solcore.Prove.StdLaws
