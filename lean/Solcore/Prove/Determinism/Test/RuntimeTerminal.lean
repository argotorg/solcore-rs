import Solcore.Prove.Tactic.Test.Fixture
import Solcore.Prove.Tactic.RuntimeEvery

/-! How a contract's written runtime entry ends, on the tactic tests' std.

`fixtures/runtime/gate.sol` is the source, module `gate` of the library `runtime`;
`fixtures/runtime.sol` only imports it. `Gate`'s `main` reverts with the word 42 for calldata
whose selector is `0x12345678`, and returns for any other calldata: the frame then ends with
STOP, with the state unchanged.

To regenerate, run the pinned compiler in `fixtures/`:
`solcore --std-root ../../../Tactic/Test/fixtures/base --lib runtime=runtime --emit-sail -o OUT
runtime.sol`; copy `OUT/runtime.sail.json` to `runtime.sail.json` and update the hash below. -/

solcore_load_project Sol.TestRuntime from "fixtures/runtime.sail.json"
  hash "03a7a198a3a4cdf25d1f0078c8f62d850a6c31ac6a45ea4322a5b1adf65f38a9"

namespace Solcore.Prove.Determinism.Test.RuntimeTerminal
open Tactic.Test.Fixture SourceSemantics SourceSemantics.Dynamic Eval Determinism
open Core (Word)
private local instance : FormAdmission := .withFaults

solcore_prepare Sol.TestRuntime.gate.selector.definition as Selector
solcore_prepare Sol.TestRuntime.gate.Gate.main.definition as Gate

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

#solcore_check_axioms selector_law miss_stops gate_reverts_exact

end Solcore.Prove.Determinism.Test.RuntimeTerminal
