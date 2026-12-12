import Solcore.Prove.Tactic.Loop.Command

/-!
# Loops

A `for` or `while` loop runs as `evalLoop frame condition post body`: rounds of the condition,
the body and the post items at one frame, until the condition is false. `solcore_run` stops
there; this file proves the loop apart and lets the run go on past it.

* `solcore_loop A as L` names the first loop of the body prepared as `A` (`solcore_loop A 1 as L`
  the second, and so on, in source order): `L.run p env` is its `evalLoop` call at environment
  `env`, `L.env l₀ … lₙ` the environment with the frame's locals at cells `l₀ … lₙ` (parameters
  first, in declaration order), `L.context p` its frame's context, and `L.round` its round
  equation. A proof names the loop by `L` and writes no expression or local id.
* A loop's law is a `LoopOutcome` of `L.run p (L.env l₀ … lₙ)` from any cells `cells` whose
  premises are reads `cells[lᵢ]? = some c` and that the indices differ: it ends with `cells`
  written in place (`cells.set l c`) followed by `freshCells`, the cells its callees appended.
  So the law holds at whatever heap the body reaches the loop with, a nest of callee cells
  included: after `solcore_run A` (and `solcore_generalize_fresh` when callees ran before the
  loop), `rw [law]` rewrites the loop, its premises are closed by
  `solcore_frame_facts`, and `solcore_step A in p` runs the body to its end.
* `evalLoop_induction` proves such a law from an invariant `Inv k h` (`k` rounds left at the heap
  `h`): each round from `Inv (k + 1)` goes on to a heap where `Inv k` holds, and the round at
  `Inv 0` ends the loop. `loopRound` is one round with `again` in place of the rounds after it.
* `read_set` and `write_set` read and write the frame's cells inside a round, where the heap is
  `cells.set l c ++ tail`; `read_prefix` and `write_prefix` below any append of cells.

`Tactic/Test/Loop.lean` and solcore-rs `std/proofs/StdProofs/Clear.lean` prove loops this way.
`Loop/Laws.lean` holds the lemmas and `Loop/Command.lean` the commands.
-/
