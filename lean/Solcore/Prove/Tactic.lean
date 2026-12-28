import Solcore.Prove.Tactic.Attr
import Solcore.Prove.Tactic.Outcome
import Solcore.Prove.Tactic.Cells
import Solcore.Prove.Tactic.Equations
import Solcore.Prove.Tactic.Extension
import Solcore.Prove.Tactic.Helpers
import Solcore.Prove.Tactic.Sites
import Solcore.Prove.Tactic.Match
import Solcore.Prove.Tactic.Prepare
import Solcore.Prove.Tactic.Run
import Solcore.Prove.Tactic.Apart
import Solcore.Prove.Tactic.Paths
import Solcore.Prove.Tactic.Loop.Laws
import Solcore.Prove.Tactic.Loop.Command
import Solcore.Prove.Tactic.Trace
import Solcore.Prove.Tactic.Opcode
import Solcore.Prove.Tactic.Callback
import Solcore.Prove.Tactic.Every
import Solcore.Prove.Tactic.RuntimeEvery
import Solcore.Prove.Tactic.Frame
import Solcore.Prove.Tactic.Values
import Solcore.Prove.Tactic.StringAllocation
import Solcore.Prove.Tactic.Keccak
import Solcore.Prove.Tactic.Report

/-! The evaluator tactics: proving what a loaded body does, by running it.

A law states a body's outcome from any heap (`CallOutcome`); a result states it from every heap at
an EVM state (`Returns`, `Reverts`); an entry theorem lifts a result to every run from an external
entry (`EntryReturns`, `EntryRevertsExact`). The files, in the order a proof meets them:

- `Attr`: the simp sets `solcore_eval` (the evaluator's equations) and `solcore_law` (laws).
- `Outcome`: `Returns` and `Reverts`, and how to prove them from an outcome.
- `Cells`: `CallOutcome`, and the caller's cells past a callee's suffix.
- `Equations`: the evaluator's equations in `solcore_eval`.
- `Extension`, `Helpers`, `Sites`, `Match`, `Prepare` (`Prepare/*`): `solcore_prepare`, which
  reads a loaded body and states the facts a run needs (its lookups, static checks, binders and
  match arms).
- `Run`: `solcore_run` (a law, by running a prepared body), `solcore_step A in p` (part of a
  body, inside a larger proof) and `solcore_project` (a result, from a law).
- `Apart`, `Paths`: `EntriesApart`, the premise that mapping entries do not share slots or fall
  among a contract's fields, and `solcore_outcomes`, a final state, law and result for each path
  the run of a prepared function finds.
- `Loop/Laws`, `Loop/Command`: `solcore_loop` and a loop's law by induction over its rounds, with
  the simp set `solcore_loop_round`.
- `Trace`: `solcore_trace`, a law of a body at type variables.
- `Opcode`: `solcore_opcode`, a law of a wrapper around an EVM opcode, by running its Yul block.
- `Callback`: a callee passed as a value, and `solcore_obtain_call`.
- `Every`: `Returns.atEntry` and the other lifts to every run from an entry.
- `RuntimeEvery`: `Returns.atRuntime` and the other lifts to how a contract's runtime entry ends.
- `Frame`: `solcore_method_frame` and `solcore_function_frame`, the frame `Every` takes.
- `Values`: `solcore_data`, `implEvidence`, `nominalWord`, `storageRef`: values and evidence from ids.
- `StringAllocation`: the memory a string allocation leaves.
- `Keccak`: `Keccak.hashBytes`, Keccak-256 as the kernel evaluates it fast, equal to
  `Evm.hashBytes`: a closed hash by `rw [Keccak.hashBytes_eq]` and `decide +kernel`. -/
