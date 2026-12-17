import Solcore.Prove.Tactic.Test.Fixture
import Solcore.Prove.Tactic.RuntimeEvery

/-! How a contract's written runtime entry ends, on the tactic tests' std.

`fixtures/runtime/gate.sol` is the source, module `gate` of the library `runtime`;
`fixtures/runtime.sol` only imports it. `Gate`'s `main` reverts with the word 42 for calldata
whose selector is `0x12345678`, and returns for any other calldata: the frame then ends with
STOP, with the state unchanged. `Store`'s `main` writes storage slot 1 and returns the word 9:
the frame stops with the write kept and the word dropped. `Emit`'s `main` ends the frame with
RETURN of the word 5, and `Halt`'s with STOP after writing storage slot 2.

To regenerate, run the pinned compiler in `fixtures/`:
`solcore --std-root ../../../Tactic/Test/fixtures/base --lib runtime=runtime --emit-sail -o OUT
runtime.sol`; copy `OUT/runtime.sail.json` to `runtime.sail.json` and update the hash below. -/

solcore_load_project Sol.TestRuntime from "fixtures/runtime.sail.json"
  hash "d3bba1c70b25184dadbc998fac68cfa9853b3334ac89c359ced5c527ed7aa2ec"

namespace Solcore.Prove.Determinism.Test.RuntimeTerminal
open Tactic.Test.Fixture SourceSemantics SourceSemantics.Dynamic Eval Determinism
open Core (Word)
private local instance : FormAdmission := .withFaults

solcore_prepare Sol.TestRuntime.gate.selector.definition as Selector
solcore_prepare Sol.TestRuntime.gate.Gate.main.definition as Gate
solcore_prepare Sol.TestRuntime.gate.Store.main.definition as Store
solcore_prepare Sol.TestRuntime.gate.Emit.main.definition as Emit
solcore_prepare Sol.TestRuntime.gate.Halt.main.definition as Halt

/-- The selector `main` reads: the first four bytes of the calldata. -/
abbrev selectorOf (s : Evm.State) : Word :=
  Evm.shr (Word.ofNatModulo 224) (Evm.calldataload Word.zero s) s

section
variable {q : Program} (ext : Sol.TestRuntime.program.Extends q)
include ext

@[solcore_law] theorem selector_law (h : Heap) :
    CallOutcome (applyFunction q Selector.instantiation [] []) h (.ok (.word (selectorOf h.evm))) h.evm := by
  solcore_opcode Selector fuel 0

end

local notation "p" => Sol.TestRuntime.program

def initial (calldata : Evm.Bytes) : Evm.State := { call := { calldata } }

def missCalldata : Evm.Bytes := [1, 2, 3, 4]
def gateCalldata : Evm.Bytes := [0x12, 0x34, 0x56, 0x78]

private theorem frame : FrameAdmitted p (Gate.body p).context (Gate.body p).source :=
  solcore_function_frame Sol.TestRuntime Gate

private theorem gate_miss (h : Heap)
    (miss : Evm.eq (selectorOf h.evm) (Word.ofNatModulo 0x12345678) h.evm = Word.zero) :
    CallOutcome (invokeBody p (Gate.body p) [] []) h (.ok .unit) h.evm := by
  solcore_run Gate [miss]

private theorem gate_hit (h : Heap)
    (hit : Evm.eq (selectorOf h.evm) (Word.ofNatModulo 0x12345678) h.evm ≠ Word.zero) :
    CallOutcome (invokeBody p (Gate.body p) [] []) h
      (.error (.fault (.halted (.revert (Evm.wordBytes (Word.ofNatModulo 42))))))
      (messageState (Word.ofNatModulo 42) h.evm) := by
  solcore_run Gate [hit]

private theorem miss_returns :
    Returns p (Gate.body p) [] [] (initial missCalldata) .unit (initial missCalldata) :=
  returns_of_outcome fun h atState =>
    ⟨_, gate_miss h (by rw [atState]; decide +kernel), atState⟩

private theorem gate_reverts :
    Reverts p (Gate.body p) [] [] (initial gateCalldata) (Evm.wordBytes (Word.ofNatModulo 42)) :=
  reverts_of_found_fault fun h atState =>
    ⟨_, _, gate_hit h (by rw [atState]; decide +kernel), rfl⟩

/-- Calldata that `main` does not handle: it returns, so the frame stops with the state unchanged. -/
theorem miss_stops : RuntimeStops p (Gate.body p) (initial missCalldata) (initial missCalldata) :=
  Returns.atRuntime Sol.TestRuntime.faultCatalog frame miss_returns

/-- The selector `main` handles: every run reverts with the word 42. -/
theorem gate_reverts_exact :
    RuntimeRevertsExact p (Gate.body p) (initial gateCalldata) (Evm.wordBytes (Word.ofNatModulo 42)) :=
  Reverts.atRuntimeExact Sol.TestRuntime.faultCatalog frame gate_reverts

/-- A runtime entry that returns satisfies no entry statement. -/
example (want) : ¬ EntryTerminal p (Gate.body p) [] [] (initial missCalldata) want := fun entry => by
  obtain ⟨run, -, -⟩ := returns_every_entry Sol.TestRuntime.faultCatalog frame rfl miss_returns
  exact entry.no_source_return _ _ run

/-! A runtime entry that returns a word after changing the state: the frame stops with the
changed state, and the word is dropped. -/

private theorem storeFrame : FrameAdmitted p (Store.body p).context (Store.body p).source :=
  solcore_function_frame Sol.TestRuntime Store

private theorem store_law (h : Heap) :
    CallOutcome (invokeBody p (Store.body p) [] []) h (.ok (.word (Word.ofNatModulo 9)))
      (Evm.sstore (Word.ofNatModulo 1) (Word.ofNatModulo 7) h.evm) := by
  solcore_opcode (maxSteps := 100000) Store fuel 0

private theorem store_returns (s : Evm.State) :
    Returns p (Store.body p) [] [] s (.word (Word.ofNatModulo 9))
      (Evm.sstore (Word.ofNatModulo 1) (Word.ofNatModulo 7) s) :=
  returns_of_outcome fun h atState => ⟨_, store_law h, by rw [atState]⟩

/-- The write is kept and the returned word dropped: every run stops at the stored state. -/
theorem store_stops (s : Evm.State) :
    RuntimeStops p (Store.body p) s (Evm.sstore (Word.ofNatModulo 1) (Word.ofNatModulo 7) s) :=
  Returns.atRuntime Sol.TestRuntime.faultCatalog storeFrame (store_returns s)

/-- No other final state is a runtime statement of `Store`: in particular not the initial one. -/
theorem store_stops_only (s final : Evm.State) (stops : RuntimeStops p (Store.body p) s final) :
    final = Evm.sstore (Word.ofNatModulo 1) (Word.ofNatModulo 7) s := by
  cases RuntimeTerminal.unique stops (store_stops s)
  rfl

/-! A runtime entry that ends the frame itself, with RETURN or STOP. -/

private theorem emitFrame : FrameAdmitted p (Emit.body p).context (Emit.body p).source :=
  solcore_function_frame Sol.TestRuntime Emit

private theorem outputMessage (msg : Word) (s : Evm.State) :
    Evm.«return» Word.zero (Word.ofNatModulo 32) (messageState msg s) =
      .halt (.output (Evm.wordBytes msg)) (messageState msg s) := by
  change Evm.Result.halt (.output (Evm.readBytes (Evm.writeWord s.memory 0 msg) 0 32))
      { messageState msg s with memorySize := max (max s.memorySize 32) 32 } = _
  rw [read_messageState, Nat.max_assoc, Nat.max_self]
  rfl

private theorem emit_law (h : Heap) :
    CallOutcome (invokeBody p (Emit.body p) [] []) h
      (.error (.fault (.halted (.output (Evm.wordBytes (Word.ofNatModulo 5))))))
      (messageState (Word.ofNatModulo 5) h.evm) := by
  solcore_opcode Emit fuel 0 [storeMessage, outputMessage]

theorem emit_outputs (s : Evm.State) :
    RuntimeOutputs p (Emit.body p) s (Evm.wordBytes (Word.ofNatModulo 5))
      (messageState (Word.ofNatModulo 5) s) :=
  Outputs.atRuntime Sol.TestRuntime.faultCatalog emitFrame fun h atState => by
    subst atState
    exact ⟨_, EvalM.faults_iff_outcome.mpr (emit_law h), rfl⟩

private theorem haltFrame : FrameAdmitted p (Halt.body p).context (Halt.body p).source :=
  solcore_function_frame Sol.TestRuntime Halt

private theorem halt_law (h : Heap) :
    CallOutcome (invokeBody p (Halt.body p) [] []) h (.error (.fault (.halted .stop)))
      (Evm.sstore (Word.ofNatModulo 2) (Word.ofNatModulo 3) h.evm) := by
  solcore_opcode (maxSteps := 100000) Halt fuel 0 [Evm.stop]

theorem halt_stops (s : Evm.State) :
    RuntimeStops p (Halt.body p) s (Evm.sstore (Word.ofNatModulo 2) (Word.ofNatModulo 3) s) :=
  Stops.atRuntime Sol.TestRuntime.faultCatalog haltFrame fun h atState => by
    subst atState
    exact ⟨_, EvalM.faults_iff_outcome.mpr (halt_law h), rfl⟩

#solcore_check_axioms selector_law miss_stops gate_reverts_exact store_stops store_stops_only
  emit_outputs halt_stops

end Solcore.Prove.Determinism.Test.RuntimeTerminal
