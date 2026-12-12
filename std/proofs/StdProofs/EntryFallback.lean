import StdProofs.ABI.Guards
import StdProofs.Panic

/-! A contract's entry before its dispatch: the memory guard (`enter`, `memory_guard`), the inline
stop, the payable check, the default fallback's revert (`default_fallback`) and a fallback's
callback through `invokable0` (`fallback_callback_returns`, `fallback_callback_halts`). The revert
data of the nonpayable check and of the default fallback are named here (`nonpayableBytes`,
`defaultFallbackSelector`, `defaultFallbackBytes`). -/

namespace Solcore.Prove.StdLaws.Entry
open Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word)

/-- The state after the runtime's memory guard: the free pointer is 128. -/
def enter (s : Evm.State) : Evm.State := UnitABI.storeAt s 64 (Word.ofNatModulo 128)

/-- The revert data of std's nonpayable check, `selectorBytes nonpayableSelector`
(`nonpayableSelector_bytes`). -/
abbrev nonpayableBytes : Evm.Bytes := [0xb5, 0x98, 0x8e, 0xa3]

/-- The selector the default fallback reverts with. -/
abbrev defaultFallbackSelector : Word := Word.ofNatModulo 0x4924aef0

/-- The default fallback's revert data, `selectorBytes defaultFallbackSelector`. -/
abbrev defaultFallbackBytes : Evm.Bytes := [0x49, 0x24, 0xae, 0xf0]

theorem defaultFallbackSelector_bytes : selectorBytes defaultFallbackSelector = defaultFallbackBytes := by
  decide +kernel

/-- An outcome at any caller heap with this EVM state. Private cells can be appended. -/
abbrev Runs (a : EvalM Value) (s : Evm.State) (out : Except Stop Value) (t : Evm.State) :=
  ∀ cells : List Cell, CallOutcome a ⟨cells, s⟩ out t

/-- A fault at any caller heap with this EVM state. -/
abbrev Halts (a : EvalM Value) (s : Evm.State) (why : SemanticFault) (t : Evm.State) :=
  Runs a s (.error (.fault why)) t

abbrev guardBlock : Evm.Yul.Block := .cons (.expr (.call (.opcode .mstore)
  (.cons (.lit (.word (Word.ofNatModulo 64)))
    (.cons (.call (.opcode .memoryguard) (.cons (.lit (.word (Word.ofNatModulo 128))) .nil)) .nil)))) .nil

@[solcore_eval] theorem memory_guard (f : Frame) (h : Heap) :
    (evalStatementForm f (.assembly [] guardBlock)).outcome h =
      some (.ok (f.context, .fallthrough f.environment), { h with evm := enter h.evm }) := by
  rw [Tactic.assembly_atFuel 0]
  rfl

abbrev stopBlock : Evm.Yul.Block :=
  .cons (.expr (.call (.opcode .stop) .nil)) .nil

@[solcore_eval] theorem inline_stop (f : Frame) (h : Heap) :
    (evalStatementForm f (.assembly [] stopBlock)).outcome h =
      some (.error (.fault (.halted .stop)), h) := by
  rw [Tactic.assembly_atFuel 0]
  rfl

solcore_prepare Sol.Std.dispatch.«impl#MethodLevelCallvalueCheck<Payable>».checkCallvalue.definition as Payable
solcore_prepare Sol.Std.dispatch.fallback_default_implementation.definition as DefaultFallback
solcore_prepare Sol.Prelude.invokable0.invoke.definition as InvokeFallback in Sol.Std.program at [.unit]

variable {p : Program} (ext : Sol.Std.program.Extends p)
include ext

@[solcore_law] theorem payable_any (proxy : Value) (h : Heap) :
    CallOutcome (invokeBody p (Payable.body p) [] [proxy]) h (.ok .unit) h.evm := by
  solcore_run Payable

@[solcore_law] theorem default_fallback (h : Heap) :
    CallOutcome (applyFunction p DefaultFallback.instantiation [] []) h
      (.error (.fault (.halted (.revert defaultFallbackBytes))))
      (selectorState defaultFallbackSelector h.evm) := by
  solcore_run DefaultFallback
  decide +kernel
theorem fallback_callback_returns (fn : GlobalFunction)
    (s t : Evm.State) (k : Runs (applyFunction p fn.instantiation fn.evidence []) s (.ok .unit) t) :
    Runs (invokeBody p (InvokeFallback.body p) [] [.global fn, .unit]) s (.ok .unit) t := by
  intro cells
  solcore_run InvokeFallback

theorem fallback_callback_halts (fn : GlobalFunction)
    (s t : Evm.State) (why : SemanticFault) (k : Halts (applyFunction p fn.instantiation fn.evidence []) s why t) :
    Halts (invokeBody p (InvokeFallback.body p) [] [.global fn, .unit]) s why t := by
  intro cells
  solcore_run InvokeFallback

end Solcore.Prove.StdLaws.Entry
