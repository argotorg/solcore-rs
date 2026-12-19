import StdProofs.ABI.Pairs
import Solcore.Prove.Project.Entry.Prepare

/-! Top-level calldata decoding starts immediately after the selector. -/
namespace Solcore.Prove.StdLaws
open Lean Elab Command
open Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word)
open Tactic (evidenceDictionary storageRef)

solcore_data calldataAt : Word → Value := storageRef Sol.Std.std.calldata.id abiBytesTy

/-- Name the calldata constructor produced by the body of do_exec. -/
theorem calldataAt_constructed (ptr : Word) :
    Value.constructed ⟨⟨Sol.Std.std.calldata.id, 0⟩, [(⟨Sol.Std.std.calldata.id, 0⟩, abiBytesTy)],
      [.constructor (.builtin .word)], .application (.constructor (.declaration Sol.Std.std.calldata.id)) abiBytesTy⟩
      [.word ptr] = calldataAt ptr := rfl

open Solcore.Prove.Project.Entry (field)

/-- `abi_decode` at byte four over a decode node: `L.reads`, the node's outcome at the reader `4`
and head offset `0`; for a static node also `L.law`, its read in `decodedResult` form. -/
elab "solcore_abi_arguments " decoder:ident " as " label:ident : command => do
  let ty := field decoder `type
  let read := field decoder `read
  elabCommand (← `(solcore_prepare Sol.Std.std.abi_decode.definition as $label at [calldataBytesTy, calldataReaderTy, $ty, $ty]
    with evidenceDictionary [getReaderMember, $(field decoder `member)]))
  let outcome ← `($read h.evm (Word.ofNatModulo 4) Word.zero)
  elabCommand (← `(@[solcore_law] theorem $(field label `reads) {p : Program} (ext : Sol.Std.program.Extends p)
      (args reader : Value) (h : Heap) (fits : $(field decoder `fits) h.evm (Word.ofNatModulo 4) Word.zero) :
      CallOutcome (applyFunction p $(field label `instantiation) $(field label `evidence)
        [calldataAt (Word.ofNatModulo 4), args, reader]) h ($outcome).1 ($outcome).2 := by
    have inner (cells : List Cell) := $(field decoder `reads) ext (Word.ofNatModulo 4) Word.zero ⟨cells, h.evm⟩ fits
    simp only [decoderValue, calldataReader, TypeSystem.Ty.nominal, TypeSystem.Ty.applyMany, List.foldl_cons, List.foldl_nil] at inner
    rcases e : $outcome with ⟨_ | x, t⟩
    · first
      | decode_never_fails e
      | simp only [e] at inner
        solcore_run $label:ident [calldataAt]
    · simp only [e] at inner
      solcore_run $label:ident [calldataAt]))
  if ← hasPart decoder `shape then
    let shape := field decoder `shape
    elabCommand (← `(@[solcore_law] theorem $(field label `law) {p : Program} (ext : Sol.Std.program.Extends p)
        (args reader : Value) (h : Heap) (bound : 4 + ($shape).width ≤ (Evm.calldatasize h.evm).val) :
        let val := ($shape).read h.evm 4
        CallOutcome (applyFunction p $(field label `instantiation) $(field label `evidence)
          [calldataAt (Word.ofNatModulo 4), args, reader]) h (decodedResult val) (decodedState val h.evm) :=
      $(field label `reads) ext args reader h bound))

solcore_abi_arguments UintDecode as ArgsUint
solcore_abi_arguments AddressDecode as ArgsAddress
solcore_abi_arguments AddressUintDecode as ArgsAddressUint
solcore_abi_arguments AddressAddressUintDecode as ArgsAddressAddressUint

@[solcore_law] theorem abiDecodeUnit_at_four {p : Program} (ext : Sol.Std.program.Extends p)
    (args reader : Value) (h : Heap) :
    CallOutcome (applyFunction p Decode.instantiation Decode.evidence [calldataAt (Word.ofNatModulo 4), args, reader]) h
      (.ok .unit) h.evm := abiDecodeUnit_law ext _ args reader h

/-- Read a complete big-endian word. A suffix after the word is allowed. -/
theorem wordAt_wire (s : Evm.State) (before after : Evm.Bytes) (w : Word)
    (wire : s.call.calldata = before ++ (Evm.wordBytes w ++ after)) (fits : before.length < Core.wordModulus) :
    wordAt s before.length = w := by
  change Evm.wordOfBytes (((s.call.calldata.drop (before.length % Core.wordModulus)).take 32).rightpad 32 0) = w
  rw [wire, Nat.mod_eq_of_lt fits, List.drop_left, ← Evm.wordBytes_length w, List.take_left]
  simp [List.rightpad]

end Solcore.Prove.StdLaws

