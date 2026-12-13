import StdProofs.ABI.Guards

/-! The message context, by `solcore_run`: `msgSender()` returns the caller as an `address` and
`msgValue()` the call's value as a `uint256`, each with its `_returns` result and the `_every`
theorem from std's entry. `callvalue` is `Opcodes/Env`'s `OpCallvalue`. -/

namespace Solcore.Prove.StdLaws
open Tactic Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word)

solcore_prepare Sol.Std.std.msgSender.definition as MsgSender
solcore_prepare Sol.Std.std.msgValue.definition as MsgValue

section
variable {p : SourceSemantics.Program} (ext : Sol.Std.program.Extends p)
include ext

/-- `msgSender()` wraps the caller with `address`'s constructor, so no check runs; the caller is
a clean address all the same (`caller_clean`). -/
@[solcore_law] theorem msgSender_law (h : Heap) :
    CallOutcome (applyFunction p MsgSender.instantiation [] []) h
      (.ok (addressValue (Evm.caller h.evm))) h.evm := by
  solcore_run MsgSender

@[solcore_law] theorem msgValue_law (h : Heap) :
    CallOutcome (applyFunction p MsgValue.instantiation [] []) h
      (.ok (uintValue (Evm.callvalue h.evm))) h.evm := by
  solcore_run MsgValue

theorem msgSender_returns (s : Evm.State) :
    Returns p (MsgSender.body p) [] [] s (addressValue (Evm.caller s)) s := by
  solcore_project MsgSender

theorem msgValue_returns (s : Evm.State) :
    Returns p (MsgValue.body p) [] [] s (uintValue (Evm.callvalue s)) s := by
  solcore_project MsgValue
end

open Determinism in
local instance contextAdmission : FormAdmission := .withFaults
open Determinism
local notation "std" => Sol.Std.program

/-- Every run of `msgSender()` returns the caller as an `address` and leaves the state. -/
theorem msgSender_every (s : Evm.State) :
    EntryReturns std (MsgSender.body std) [] [] s (addressValue (Evm.caller s)) s :=
  Returns.atEntry Sol.Std.faultCatalog (std_function_frame MsgSender) rfl (msgSender_returns (.refl _) s)

/-- Every run of `msgValue()` returns the call value as a `uint256` and leaves the state. -/
theorem msgValue_every (s : Evm.State) :
    EntryReturns std (MsgValue.body std) [] [] s (uintValue (Evm.callvalue s)) s :=
  Returns.atEntry Sol.Std.faultCatalog (std_function_frame MsgValue) rfl (msgValue_returns (.refl _) s)

end Solcore.Prove.StdLaws
