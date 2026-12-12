import StdProofs.Comparison
import StdProofs.Conversion

/-! std's `do_exec` at `() → ()` (`Dispatch`) and the small laws it runs through: calldatasize, the
word comparisons, `require`, and the unit ABI decoder. `dispatch_fault` carries a fault of the
indirectly invoked callback out of `do_exec`; `UnitDispatch`'s `dispatch_return` is the return.
`std.require` is prepared once, as `Conversion`'s `Require`. -/
namespace Solcore.Prove.StdLaws
open Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word)
open Tactic (implEvidence evidenceDictionary nominalWord storageRef)
set_option quotPrecheck false
local notation "wordEq" => implEvidence Sol.Std.std.«impl#Eq<word>».signature [] []
local notation "wordOrd" => implEvidence Sol.Std.std.«impl#Ord<word>».signature [] [wordEq]
local notation "unitABI" => implEvidence Sol.Std.std.«impl#ABIAttribs<()>».signature [] []
local notation "reader" => implEvidence Sol.Std.std.«impl#WordReader<CalldataWordReader>».signature [] []
local notation "decode" => implEvidence Sol.Std.std.«impl#ABIDecode<ABIDecoder((),$0),()>».signature
  [TypeSystem.Ty.nominal Sol.Std.std.CalldataWordReader.id []] [reader]
local notation "encode" => implEvidence Sol.Std.std.«impl#ABIEncode<()>».signature [] []
local notation "callable" => implEvidence Sol.Prelude.invokable1.signature [.unit, .unit] []
solcore_prepare Sol.Std.dispatch.do_exec.definition as Dispatch at [.unit, .unit, .function .unit .unit]
  with evidenceDictionary [callable, unitABI, unitABI, decode, encode]
local notation "readerTy" => TypeSystem.Ty.nominal Sol.Std.std.CalldataWordReader.id []
local notation "bytesTy" => TypeSystem.Ty.constructor (.declaration Sol.Std.std.bytes.id)
local notation "cdBytes" => TypeSystem.Ty.nominal Sol.Std.std.calldata.id [bytesTy]
local notation "getReader" => implEvidence Sol.Std.std.«impl#HasWordReader<calldata(bytes),CalldataWordReader>».signature [] []
solcore_prepare Sol.Std.opcodes.calldatasize.definition as OpCalldatasize
solcore_prepare Sol.Std.std.ge.definition as WordGe at [.word] with evidenceDictionary [wordOrd, wordEq]
solcore_prepare Sol.Std.std.le.definition as WordLe at [.word] with evidenceDictionary [wordOrd, wordEq]
solcore_prepare Sol.Std.std.«impl#ABIAttribs<()>».headSize.definition as UnitHead
solcore_prepare Sol.Std.std.«impl#HasWordReader<calldata(bytes),CalldataWordReader>».getWordReader.definition as GetReader
solcore_prepare Sol.Std.std.«impl#ABIDecode<ABIDecoder((),$0),()>».decode.definition as UnitDecode
  at [readerTy] with evidenceDictionary [reader]
solcore_prepare Sol.Std.std.abi_decode.definition as Decode at [cdBytes, readerTy, .unit, .unit]
  with evidenceDictionary [getReader, decode]
solcore_prepare Sol.Prelude.invokable1.invoke.definition as InvokeUnit in Sol.Std.program at [.unit, .unit]

solcore_prepare Sol.Std.std.«impl#Typedef<calldata($0),word>».rep.definition as RepCalldata at [bytesTy]

variable {p : Program} (ext : Sol.Std.program.Extends p)
include ext

@[solcore_law] theorem calldataSize_law (h : Heap) :
    CallOutcome (applyFunction p OpCalldatasize.instantiation [] []) h
      (.ok (.word (Evm.calldatasize h.evm))) h.evm := by solcore_opcode OpCalldatasize fuel 0

@[solcore_law] theorem wordLe_law (a b : Word) (h : Heap) :
    CallOutcome (applyFunction p WordLe.instantiation WordLe.evidence [.word a, .word b]) h
      (.ok (.bool (decide (a ≤ b)))) h.evm := by solcore_run WordLe <;> simp [← decide_not, Fin.not_le]

@[solcore_law] theorem wordGe_law (a b : Word) (h : Heap) :
    CallOutcome (applyFunction p WordGe.instantiation WordGe.evidence [.word a, .word b]) h
      (.ok (.bool (decide (a ≥ b)))) h.evm := by solcore_run WordGe

@[solcore_law] theorem requireTrue_law (msg : Value) (h : Heap) :
    CallOutcome (applyFunction p Require.instantiation [] [.bool true, msg]) h (.ok .unit) h.evm := by
  solcore_run Require

@[solcore_law] theorem unitHead_law (v : Value) (h : Heap) :
    CallOutcome (invokeBody p (UnitHead.body p) [] [v]) h (.ok (.word Word.zero)) h.evm := by solcore_run UnitHead

@[solcore_law] theorem unitDecode_law (v off : Value) (h : Heap) :
    CallOutcome (invokeBody p (UnitDecode.body p) UnitDecode.evidence [v, off]) h (.ok .unit) h.evm := by solcore_run UnitDecode

@[solcore_law] theorem repCalldata_law (key : Word) (h : Heap) :
    CallOutcome (invokeBody p (RepCalldata.body p) [] [storageRef Sol.Std.std.calldata.id bytesTy key]) h
      (.ok (.word key)) h.evm := by solcore_run RepCalldata [storageRef]

@[solcore_law] theorem getReader_law (key : Word) (h : Heap) :
    CallOutcome (invokeBody p (GetReader.body p) [] [storageRef Sol.Std.std.calldata.id bytesTy key]) h
      (.ok (nominalWord Sol.Std.std.CalldataWordReader.id key)) h.evm := by
  solcore_run GetReader [nominalWord]

@[solcore_law] theorem abiDecodeUnit_law (key : Word) (a r : Value) (h : Heap) :
    CallOutcome (applyFunction p Decode.instantiation Decode.evidence
      [storageRef Sol.Std.std.calldata.id bytesTy key, a, r]) h (.ok .unit) h.evm := by solcore_run Decode

/-- An indirectly invoked global can fault. The callee supplies its fault and final state. -/
@[solcore_law] theorem dispatch_fault (fn : GlobalFunction) (reason : SemanticFault) (effect : Evm.State → Evm.State)
    (callback : ∀ h : Heap, CallOutcome (applyFunction p fn.instantiation fn.evidence [.unit]) h
      (.error (.fault reason)) (effect h.evm)) (args rets : Value) (h : Heap)
    (header : Word.ofNatModulo 4 ≤ Evm.calldatasize h.evm) :
    CallOutcome (applyFunction p Dispatch.instantiation Dispatch.evidence [args, rets, .global fn]) h
      (.error (.fault reason)) (effect h.evm) := by
  have invoked (h : Heap) : CallOutcome (invokeBody p (InvokeUnit.body p) [] [.global fn, .unit]) h
      (.error (.fault reason)) (effect h.evm) := by solcore_run InvokeUnit
  have four : Word.zero.add (Word.ofNatModulo 4) = Word.ofNatModulo 4 := rfl
  have decoded := abiDecodeUnit_law ext
  simp only [storageRef, TypeSystem.Ty.word, TypeSystem.Ty.nominal, TypeSystem.Ty.applyMany,
    List.foldl_cons, List.foldl_nil] at decoded
  solcore_run Dispatch [header, four, guardedResult, guardedState]

end Solcore.Prove.StdLaws
