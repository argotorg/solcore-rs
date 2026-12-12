import StdProofs.ABI.Arguments
import StdProofs.ABI.Encode
import Solcore.Prove.Project.Entry.Prepare

/-! dispatch's `do_exec` at the selected codecs: it checks that calldata holds the selector and the
argument head, decodes the arguments, calls the callback and encodes its result.

`solcore_abi_dispatch A D returning R E via sig at types as L` prepares `do_exec` as `L` at the
arguments' `ABIAttribs` node `A` and decoder `D`, the result's node `R` and encoder `E`, and the
callback's `invokable` impl `sig`; `L.truncated` says it reverts with `ABIInputTruncated()` when
calldata is shorter than the head. `solcore_abi_dispatch_dirty` adds `L.dirty` for arguments with an
address: a dirty address reverts before the callback runs. Below, the six codecs `ABI/Selected`
finishes. This module was `ABI/Truncated`, which still imports it. -/

namespace Solcore.Prove.StdLaws
open Lean Elab Command
open Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word)
open Tactic (discharge evidenceDictionary)
open Solcore.Prove.Project.Entry (field)

/-- `do_exec` at a codec. Its first guard, the calldata length, does not depend on the callback. -/
elab "solcore_abi_dispatch " args:ident decoder:ident &" returning " rets:ident encoder:ident
    &" via " sig:ident " at " types:term " as " label:ident : command => do
  let a := field args `member
  let b := field rets `member
  let shape := field decoder `shape
  let width := field args `width
  elabCommand (← `(solcore_prepare Sol.Std.dispatch.do_exec.definition as $label
    at [($a).goal.subject, ($b).goal.subject, .function ($a).goal.subject ($b).goal.subject]
    with evidenceDictionary [discharge $sig $types [], $a, $b, $(field decoder `member), $(field encoder `member)]))
  elabCommand (← `(@[solcore_law] theorem $(field label `truncated) {p : Program} (ext : Sol.Std.program.Extends p)
      (argProxy retProxy fn : Value) (h : Heap) (short : (Evm.calldatasize h.evm).val < 4 + ($shape).width) :
      CallOutcome (applyFunction p $(field label `instantiation) $(field label `evidence) [argProxy, retProxy, fn]) h
        (selectorFault truncatedSelector) (selectorState truncatedSelector h.evm) := by
    have size : (($width).add (Word.ofNatModulo 4)).val = 4 + ($shape).width := by decide
    have fails : ¬ Evm.calldatasize h.evm ≥ ($width).add (Word.ofNatModulo 4) := by
      change ¬ _ ≤ (Evm.calldatasize h.evm).val
      rw [size]
      omega
    solcore_run $label:ident [fails, guardedResult, guardedState]))

solcore_abi_dispatch UnitAttribs UnitDecode returning UintAttribs UintInto via Sol.Prelude.invokable0.signature
  at [uintTy] as Dispatch0Uint
solcore_abi_dispatch UintAttribs UintDecode returning UnitAttribs UnitEncodeInto via Sol.Prelude.invokable1.signature
  at [uintTy, .unit] as Dispatch1Unit
solcore_abi_dispatch AddressUintAttribs AddressUintDecode returning BoolAttribs BoolInto via Sol.Prelude.invokable2.signature
  at [addressTy, uintTy, .bool] as Dispatch2Bool
solcore_abi_dispatch AddressAddressUintAttribs AddressAddressUintDecode returning BoolAttribs BoolInto via Sol.Prelude.invokable3.signature
  at [addressTy, addressTy, uintTy, .bool] as Dispatch3Bool

solcore_abi_dispatch UnitAttribs UnitDecode returning AddressAttribs AddressInto via Sol.Prelude.invokable0.signature
  at [addressTy] as Dispatch0Address
solcore_abi_dispatch AddressAttribs AddressDecode returning UnitAttribs UnitEncodeInto via Sol.Prelude.invokable1.signature
  at [addressTy, .unit] as DispatchAddressUnit

/-- A dirty address ends do_exec during decoding, before the callback can run. -/
elab "solcore_abi_dispatch_dirty " dispatch:ident args:ident decoder:ident head:ident : command => do
  let shape := field decoder `shape
  let width := field head `width
  elabCommand (← `(@[solcore_law] theorem $(field dispatch `dirty) {p : Program} (ext : Sol.Std.program.Extends p)
      (argProxy retProxy fn : Value) (h : Heap) (bound : 4 + ($shape).width ≤ (Evm.calldatasize h.evm).val)
      (dirty : ($shape).read h.evm 4 = none) :
      CallOutcome (applyFunction p $(field dispatch `instantiation) $(field dispatch `evidence) [argProxy, retProxy, fn]) h
        (selectorFault dirtyAddressSelector) (selectorState dirtyAddressSelector h.evm) := by
    have size : (($width).add (Word.ofNatModulo 4)).val = 4 + ($shape).width := by decide
    have enough : Evm.calldatasize h.evm ≥ ($width).add (Word.ofNatModulo 4) := by
      change _ ≤ (Evm.calldatasize h.evm).val
      rw [size]
      exact bound
    have decoded (proxy reader : Value) (cells : List Cell) := $(field args `law) ext proxy reader ⟨cells,h.evm⟩ bound
    simp only [dirty, decodedResult, decodedState, Option.isSome, Bool.false_eq_true, if_false] at decoded
    solcore_run $dispatch:ident [enough, calldataAt_constructed, guardedResult, guardedState]))

solcore_abi_dispatch_dirty Dispatch2Bool ArgsAddressUint AddressUintDecode AddressUintAttribs
solcore_abi_dispatch_dirty Dispatch3Bool ArgsAddressAddressUint AddressAddressUintDecode AddressAddressUintAttribs

end Solcore.Prove.StdLaws
