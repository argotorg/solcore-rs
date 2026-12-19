import StdProofs.ABI.Compose
import StdProofs.ABI.DoExec
import StdProofs.ABI.Wire
import StdProofs.ABI.CheckedCall
import StdProofs.ABI.MemoryGuard

/-! What an entry theorem needs around a row's codec (`Entry/Codec`): the header and the length
bound from a `wire` equation of words (`staticWire_header`, `staticWire_fits`), and the step from the
codec's body to its call at the row (`framedDispatch`). -/
namespace Solcore.Prove.StdLaws
open Frontend SourceInference SourceSemantics Dynamic Eval UnitABI Tactic
open Core (Word)

/-- Supply the dispatch certificate's header and representable-length premises from the same wire as the decoder. -/
theorem staticWire_header {s : Evm.State} {sel : Word} {words : List Word}
    (wire : s.call.calldata = callBytes sel words) : s.call.calldata.take 4 = selectorBytes sel := by
  have size : (selectorBytes sel).length = 4 := by simp [selectorBytes, errorBytes]
  rw [wire, callBytes, ← size, List.take_left]

theorem staticWire_fits {s : Evm.State} {sel : Word} {words : List Word}
    (wire : s.call.calldata = callBytes sel words) (arity : words.length ≤ 3) : s.call.calldata.length < Core.wordModulus := by
  rw [wire, callBytes_length]
  have bound : 100 < Core.wordModulus := by decide
  omega

/-- Use the selected body's terminal equation at the direct call made by ExecMethod. -/
theorem framedDispatch {p inst body dict fn s why t} (resolve : functionInstance? p inst = some body)
    (k : ∀ a b, Runs (invokeBody p body dict [a,b,fn]) s (.error (.fault why)) t) :
    ∀ a b cs, CallOutcome (applyFunction p inst dict [a,b,fn]) ⟨cs,s⟩ (.error (.fault why)) t := by
  intro a b cs
  rw [applyFunction_of_instance resolve]
  exact k a b cs

end Solcore.Prove.StdLaws

