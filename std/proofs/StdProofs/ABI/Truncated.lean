import StdProofs.ABI.Arguments
import StdProofs.ABI.Encode

namespace Solcore.Prove.StdLaws
open Lean Elab Command
open Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word)
open Tactic (discharge evidenceDictionary)

private def field (x : Ident) (k : Name) := mkIdentFrom x (x.getId ++ k)

/-- The actual do_exec specialization. Its initial guard is independent of the callback value. -/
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

solcore_abi_dispatch UnitHead UnitDecode returning UintHead UintInto via Sol.Prelude.invokable0.signature
  at [uintTy] as Dispatch0Uint
solcore_abi_dispatch UintHead UintDecode returning UnitHead UnitEncodeInto via Sol.Prelude.invokable1.signature
  at [uintTy, .unit] as Dispatch1Unit
solcore_abi_dispatch AddressUintHead AddressUintDecode returning BoolHead BoolInto via Sol.Prelude.invokable2.signature
  at [addressTy, uintTy, .bool] as Dispatch2Bool
solcore_abi_dispatch AddressAddressUintHead AddressAddressUintDecode returning BoolHead BoolInto via Sol.Prelude.invokable3.signature
  at [addressTy, addressTy, uintTy, .bool] as Dispatch3Bool

solcore_abi_dispatch UnitHead UnitDecode returning AddressHead AddressInto via Sol.Prelude.invokable0.signature
  at [addressTy] as Dispatch0Address
solcore_abi_dispatch AddressHead AddressDecode returning UnitHead UnitEncodeInto via Sol.Prelude.invokable1.signature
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

solcore_abi_dispatch_dirty Dispatch2Bool ArgsAddressUint AddressUintDecode AddressUintHead
solcore_abi_dispatch_dirty Dispatch3Bool ArgsAddressAddressUint AddressAddressUintDecode AddressAddressUintHead

end Solcore.Prove.StdLaws

