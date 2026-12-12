import StdProofs.ABI.Words
import StdProofs.Panic
import StdProofs.Scalar
import StdProofs.Keccak
import Solcore.Prove.Project.Entry.Prepare

/-! The calldata readers' copy into memory (`Sol.Std.std.«impl#WordReader<CalldataWordReader>».copyToMem`
and `Sol.Std.std.«impl#WordReader<ABIDecoder($0,$1)>».copyToMem`), `Sol.Std.std.getReader`,
`Sol.Std.std.checkArrayHead`, and a calldata array's length (`Sol.Std.std.abiArrayLength`,
`Sol.Std.std.«impl#Length<calldata(array($0))>».length`). A read or a skip past calldata reverts with
`truncatedSelector`. A copy's state is the EVM model's CALLDATACOPY or MCOPY, `nextState`, under the
bound that keeps it from halting. -/

namespace Solcore.Prove.StdLaws
open Lean Elab Command
open Frontend SourceInference SourceSemantics Dynamic Eval UnitABI
open Core (Word wordModulus)
open Tactic (discharge evidenceDictionary wrapped storageRef)

solcore_data abiArrayTy : TypeSystem.Ty → TypeSystem.Ty := fun t => .nominal Sol.Std.std.array.id [t]
-- A calldata array's handle: the calldata offset of its length word.
solcore_data calldataArray : TypeSystem.Ty → Word → Value := fun t =>
  storageRef Sol.Std.std.calldata.id (abiArrayTy t)

solcore_prepare Sol.Std.opcodes.calldatacopy.definition as ReaderCalldataCopy
solcore_prepare Sol.Std.std.«impl#WordReader<CalldataWordReader>».copyToMem.definition as CalldataCopyToMem
solcore_prepare Sol.Std.std.«impl#Mul<word>».mul.definition as HeadMulWord
solcore_prepare Sol.Std.std.mulWord.definition as HeadMulWordFn
solcore_prepare Sol.Std.std.«impl#Div<word>».div.definition as HeadDivWord
solcore_prepare Sol.Std.std.checkArrayHead.definition as CheckArrayHead at [calldataReaderTy]
  with evidenceDictionary [readerMember]

/-- The state an EVM step leaves when it continues, else `s`. -/
def nextState (r : Evm.Result) (s : Evm.State) : Evm.State :=
  match r with
  | .next _ t => t
  | _ => s

theorem withMemory_next {o n : Nat} {s : Evm.State} {k : Evm.State → Evm.Result}
    (fits : o + n ≤ wordModulus) (cont : ∀ t, ∃ u, k t = .next none u) :
    ∃ t, Evm.withMemory o n s k = .next none t := by
  unfold Evm.withMemory
  by_cases z : n = 0
  · rw [if_pos z]; exact cont s
  · rw [if_neg z, if_pos fits]; exact cont _

theorem nextState_of {r : Evm.Result} {s t : Evm.State} (e : r = .next none t) : nextState r s = t := by
  rw [e]; rfl

theorem mcopy_next (a b c : Word) (s : Evm.State) (fits : max a.val b.val + c.val ≤ wordModulus) :
    ∃ t, Evm.mcopy a b c s = .next none t := by
  apply withMemory_next fits; intro _; exact ⟨_, rfl⟩

theorem calldatacopy_next (a b c : Word) (s : Evm.State) (fits : a.val + c.val ≤ wordModulus) :
    ∃ t, Evm.calldatacopy a b c s = .next none t := by
  have e : Evm.calldatacopy a b c s = Evm.withMemory a.val c.val s (fun t =>
      .next none { t with
        memory := (Evm.writeBytes t.memory a.val (((s.call.calldata.drop b.val).take c.val).rightpad c.val 0)) })
      := rfl
  rw [e]; apply withMemory_next fits; intro _; exact ⟨_, rfl⟩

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
  have copied (cells : List Cell) : CallOutcome (applyFunction p ReaderCalldataCopy.instantiation [] [.word dst, .word ptr, .word cnt])
      ⟨cells,h.evm⟩ (.ok .unit) t := by solcore_opcode ReaderCalldataCopy fuel 0 [copy]
  solcore_run CalldataCopyToMem [calldataReader, wrapped]

@[solcore_law] theorem readerCopy_truncated (ptr dst cnt : Word) (h : Heap)
    (short : (Evm.calldatasize h.evm).val < ptr.val + cnt.val) :
    CallOutcome (invokeBody p (CalldataCopyToMem.body p) [] [calldataReader ptr, .word dst, .word cnt]) h
      (selectorFault truncatedSelector) (selectorState truncatedSelector h.evm) := by
  have checked (cells : List Cell) := checkReaderRange_truncated ext ptr (Evm.calldatasize h.evm) cnt ⟨cells,h.evm⟩ short
  solcore_run CalldataCopyToMem [calldataReader, wrapped]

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
    solcore_run CheckArrayHead [HeadMulWord, HeadMulWordFn, mul, notPos]
  · have step (cells : List Cell) := reader_advance ext ptr (length.mul stride) ⟨cells,h.evm⟩ bound
    solcore_run CheckArrayHead [HeadMulWord, HeadMulWordFn, HeadDivWord, le, pos, guardedResult, guardedState]

/-- A length whose product with the stride wraps a word reverts with `truncatedSelector`. -/
@[solcore_law] theorem checkArrayHead_wraps (ptr length stride : Word) (h : Heap) (pos : Word.zero < stride)
    (wraps : ¬ length ≤ Word.maximum.udiv stride) :
    CallOutcome (applyFunction p CheckArrayHead.instantiation CheckArrayHead.evidence
      [calldataReader ptr, .word length, .word stride]) h
      (selectorFault truncatedSelector) (selectorState truncatedSelector h.evm) := by
  solcore_run CheckArrayHead [HeadDivWord, wraps, pos, guardedResult, guardedState]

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
    solcore_run CheckArrayHead [HeadMulWord, HeadMulWordFn, mul, notPos]
  · have step (cells : List Cell) := reader_advance_truncated ext ptr (length.mul stride) ⟨cells,h.evm⟩ short
    solcore_run CheckArrayHead [HeadMulWord, HeadMulWordFn, HeadDivWord, le, pos, guardedResult, guardedState]

end

/-- `getReader` at an `ABIDecoder<ty, CalldataWordReader>`: its reader. -/
elab "solcore_abi_get_reader " ty:term " as " label:ident : command => do
  elabCommand (← `(solcore_derive Sol.Std.std.getReader.definition as $label at [$ty, calldataReaderTy]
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

/-- A calldata array of `t`: its handle's `Typedef.rep`, `abiArrayLength` and `Length.length`, which
read the length word at the handle. -/
elab "solcore_abi_calldata_array " t:term " as " label:ident : command => do
  let impl := mkIdent `Sol.Std.std.«impl#Typedef<calldata($0),word>»
  elabCommand (← `(solcore_word_rep $impl as $(field label `Rep) at [abiArrayTy $t] using calldataArray $t))
  elabCommand (← `(solcore_prepare Sol.Std.std.abiArrayLength.definition as $(field label `ArrayLength) at [$t]))
  elabCommand (← `(solcore_prepare Sol.Std.std.«impl#Length<calldata(array($0))>».length.definition
    as $(field label `Length) at [$t]))
  for (fn, kind) in [(field label `ArrayLength, `function), (field label `Length, `method)] do
    let call ← if kind == `function then `(applyFunction p $(field fn `instantiation) [])
      else `(invokeBody p ($(field fn `body) p) [])
    elabCommand (← `(@[solcore_law] theorem $(field fn `law) {p : Program} (ext : Sol.Std.program.Extends p)
        (ptr : Word) (h : Heap) (bound : ptr.val + 32 ≤ (Evm.calldatasize h.evm).val) :
        CallOutcome ($call [calldataArray $t ptr]) h (.ok (uintValue (Evm.calldataload ptr h.evm))) h.evm := by
      have readAt (cells : List Cell) := reader_read ext ptr ⟨cells,h.evm⟩ bound
      solcore_run $fn:ident [reader_constructed]))
    elabCommand (← `(@[solcore_law] theorem $(field fn `truncated) {p : Program} (ext : Sol.Std.program.Extends p)
        (ptr : Word) (h : Heap) (short : (Evm.calldatasize h.evm).val < ptr.val + 32) :
        CallOutcome ($call [calldataArray $t ptr]) h
          (selectorFault truncatedSelector) (selectorState truncatedSelector h.evm) := by
      have readAt (cells : List Cell) := reader_read_truncated ext ptr ⟨cells,h.evm⟩ short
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
