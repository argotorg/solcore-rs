import StdProofs.ABI.Arguments
import StdProofs.ABI.Encode
import Solcore.Prove.Project.Entry.Prepare

/-! dispatch's `do_exec` at a row's codec: it checks that calldata holds the selector and the
argument head, decodes the arguments, calls the callback and encodes its result.

`solcore_abi_dispatch A D returning R E via sig at types as L` prepares `do_exec` as `L` at the
arguments' `ABIAttribs` node `A` and decoder `D`, the result's node `R` and encoder `E`, and the
callback's `invokable` impl `sig`; `L.truncated` says it reverts with `ABIInputTruncated()` when
calldata is shorter than the head. `solcore_abi_dispatch_dirty` adds `L.dirty` for arguments with an
address: a dirty address reverts before the callback runs. `Entry/Codec` runs both at each row of a
contract. -/

namespace Solcore.Prove.StdLaws
open Lean Elab Command
open Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word)
open Tactic (implEvidence evidenceDictionary)
open Solcore.Prove.Project.Entry (field)

/-- `do_exec` at a codec. Its first guard, the calldata length, does not depend on the callback. -/
elab "solcore_abi_dispatch " args:ident decoder:ident &" returning " rets:ident encoder:ident
    &" via " sig:ident " at " types:term " as " label:ident : command => do
  let a := field args `member
  let b := field rets `member
  let width := field args `width
  -- The head's width: the static decoder's shape, or the arguments' head (a dynamic decoder).
  let head ← if ← hasPart decoder `shape then `(($(field decoder `shape)).width) else `(($width).val)
  elabCommand (← `(solcore_prepare Sol.Std.dispatch.do_exec.definition as $label
    at [($a).goal.subject, ($b).goal.subject, .function ($a).goal.subject ($b).goal.subject]
    with evidenceDictionary [implEvidence $sig $types [], $a, $b, $(field decoder `member), $(field encoder `member)]))
  elabCommand (← `(@[solcore_law] theorem $(field label `truncated) {p : Program} (ext : Sol.Std.program.Extends p)
      (argProxy retProxy fn : Value) (h : Heap) (short : (Evm.calldatasize h.evm).val < 4 + $head) :
      CallOutcome (applyFunction p $(field label `instantiation) $(field label `evidence) [argProxy, retProxy, fn]) h
        (selectorFault truncatedSelector) (selectorState truncatedSelector h.evm) := by
    have size : (($width).add (Word.ofNatModulo 4)).val = 4 + $head := by decide
    have fails : ¬ Evm.calldatasize h.evm ≥ ($width).add (Word.ofNatModulo 4) := by
      change ¬ _ ≤ (Evm.calldatasize h.evm).val
      rw [size]
      omega
    solcore_run $label:ident [fails, guardedResult, guardedState]))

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
    simp only [dirty, decodedResult, decodedState, Option.isSome, Bool.false_eq_true, ite_false] at decoded
    solcore_run $dispatch:ident [enough, calldataAt_constructed, guardedResult, guardedState]))

end Solcore.Prove.StdLaws
