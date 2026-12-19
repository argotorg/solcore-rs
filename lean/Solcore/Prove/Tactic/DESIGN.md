# Proofs over loaded code

Import `Solcore.Prove.Tactic` for the evaluator tactics. Their laws hold for any loaded
program `p` that extends the library they are proved over, so a program loaded on a library
inherits its laws through its checked chain of prefix extensions. std's laws and std's
commands (field layouts, signatures and selectors, ABI codecs, the entry certificate) are in
[`std/proofs`](../../../../std/proofs).

## A function or method

`solcore_prepare F.definition as A` prepares one loaded body. For a contract method,
use `solcore_prepare C.contract["method"] as A`. A specialization takes `at [types]`
and `with dictionary`. It checks the numbered nodes, binder contexts, direct
calls, method dispatch and match decisions in that body (`Tactic/Prepare/*`).

Register a `CallOutcome` with `@[solcore_law]`. Use `applyFunction p A.instantiation`
for a function and `invokeBody p (A.body p)` for an impl. `solcore_run A [facts]`
unfolds the body and applies the registered callee laws. Its heap retains the caller's
cells followed by the opaque suffix `freshCells`. `solcore_project A` projects the law to
`Returns` or `Reverts` for every heap with the given EVM state. Direct proofs of these
predicates can also use `solcore_run`. A loop is proved apart from its body (below). For a
straight-line Yul block use `solcore_opcode A fuel 0 [step]`. A Yul loop can supply its fuel and
run.

## A loop

`solcore_run` stops at a `for` or `while` loop. The loop gets a law of its own, proved by
induction, and the run goes on past it by that law. `Tactic/Loop/Laws.lean` (the lemmas) and
`Tactic/Loop/Command.lean` (the commands) give the pieces;
[`std/proofs/StdProofs/Clear.lean`](../../../../std/proofs/StdProofs/Clear.lean) is the example to copy.

1. `solcore_loop A as L` names the first loop of the body prepared as `A` (`solcore_loop A i as L`
   its `i`-th, from 0, in source order). `L.run p env` is the loop from its condition on,
   `L.env l₀ … lₙ` its environment with the frame's locals (parameters first) at cells `lᵢ`,
   `L.context p` its frame's context.
2. State the loop's law from any `cells` and indices: premises are the frame's reads
   (`cells[lᵢ]? = some c`) and that the counter's index differs from the others; the conclusion
   is a `LoopOutcome` of `L.run p (L.env l₀ … lₙ)` at `⟨cells, s⟩`, falling through at
   `(L.context p, .fallthrough env)` with `cells.set l c` (the counter's last value) and a final
   state. Such a law holds at any heap the body reaches the loop with, callee cells included.
3. Prove it with `loopOutcome_of_append` and `evalLoop_induction written final Inv`, where
   `Inv k h` says that `k` rounds are left at `h = ⟨cells.set l c ++ tail, s⟩` and that the
   remaining rounds lead to `final`. Two goals remain, each one round, unfolded by
   `solcore_step A in p [solcore_loop_round, facts]` with the read premises in both forms
   (`getElem_of_at`); the simp set `solcore_loop_round` holds `read_set`, `write_set`,
   `List.getElem?_set_ne`, `List.getElem?_set_self`, `List.set_set` and the `written` lemmas:
   * `round`: from `Inv (k + 1)` the round goes on, `again.outcome next`, with `Inv k next`.
     Give `next` as `_` and the parts the run computes as `?_`; `solcore_step` closes the run
     by `rfl` and so fixes them.
   * `exit`: from `Inv 0` the condition is false and the loop falls through.
4. In the body's law: `solcore_run A`, then `rw [law …]` at the loop it stopped at, then
   `solcore_step A in p [facts]` to the end; `solcore_frame_facts` closes the law's premises.

`read_prefix` and `write_prefix` read and write a local below any append of cells.

A loop that writes several locals states its result and invariant with
`written cells [(l₁, c₁), …, (lₙ, cₙ)]` (`cells` with each `lᵢ` set to `cᵢ`, the indices
distinct) instead of `cells.set l c`, and its premises add that the written indices differ from
each other and from the read ones. Rounds use `read_written`, `write_written` (a write keeps the
list's order, through `updateAt`), `getElem?_written_cons` and `getElem_written_cons` with the
distinct-index facts; at the use site, `solcore_step A in p [List.set, written]`. `clearLoop_written`
in `Tactic/Test/Loop.lean` is the one-local case.

How to use, in a body's law (as `clearSlots_law` in `Clear.lean`):

```lean
  solcore_run A                            -- stops at the loop, whatever cells it reached
  solcore_generalize_fresh                 -- only when callees ran before the loop
  rw [loop_law ext _ _ _ _ _ start count]  -- rewrites the loop; cells and indices unify
  · solcore_step A in p [List.set]         -- runs the body on to its end
  solcore_frame_facts                      -- closes the law's reads and distinct indices
```

When callees ran before the loop, the heap holds one `freshCells call h` per callee, each with
the whole heap before it inside: after ten calls every premise of the loop's law is a huge term,
and `rw` and `solcore_frame_facts` spend the heartbeats on it. `solcore_generalize_fresh` makes
each such term a variable first; the law only needs them to be lists of cells. It fails when the
goal has none.

A state function's lemma that it keeps a field, such as `(dynArrayState true true n s).call =
s.call`, is proved through one lemma per function it is built from, each over a variable state
(`(storeAt s o v).call = s.call := rfl`): `unfold` the function, `split` its branches and `rw`
by them, as `call_dynArrayState` in [`std/proofs/StdProofs/ABI/Arrays.lean`](../../../../std/proofs/StdProofs/ABI/Arrays.lean). A
`:= rfl` at the whole function, or at the state a run reached, makes the kernel compare whole
states and fail by deep recursion; so did `cases` on its flags with `simp only` by the same lemmas.

`solcore prove` supplies the absolute path of [the Lean package](../../../) beside
[std](../../../../std/) to Lake through `SOLCORE_LEAN`. If `lake-manifest.json` retains an old
path, remove that generated manifest and run `solcore prove` again.

## A body at type variables

`solcore_prepare` runs a body at closed type arguments. A law for every admitted type argument
states its body as a term over type variables (`fooBody p t`, a `solcore_data` of
`functionBodyInstance` or `methodBodyInstance`), and `solcore_trace [facts]`
(`Tactic/Trace.lean`, imported directly) closes its goal
`CallOutcome (invokeBody p (fooBody p t) ev args) h result state`. It reads the body's nodes, match
arms and binders from the body, states each lookup, each pattern's code and each static check,
and runs the body in one `simp` with `solcore_eval`, `solcore_law` and `facts` (the definitions
that build the arguments, such as `storageRef`). A `base.Extends p` hypothesis first takes `p` to
`base.extend tail`.

A check that reduces at the type variables is proved by reduction. One that does not, typically
a binder or constructor at a type variable, comes from a premise: `StaticChecks (fooBody p t)`
covers all of them; the evaluator's own statement (`extendBinders? … = some …`, its `.isSome`,
`constructorInstantiationValid … = true`) also serves. At closed types each premise is `rfl`. A
call in such a body needs the callee's law among `facts`.

```lean
theorem unbox_law (a : Ty) (checks : StaticChecks (unboxBody p a)) (v : Value) (h : Heap) :
    CallOutcome (invokeBody p (unboxBody p a) [] [boxed a v]) h (.ok v) h.evm := by
  solcore_trace [boxed]
```

## Values and strings

`Tactic/Values.lean` builds values and evidence from a loaded library's ids: `nominalWord` and
`storageRef` for one-word constructors, `implEvidence` and `evidenceDictionary` for a
specialization's dictionary, and `solcore_data` to name kernel-reducible loaded data.

String values contain bytes. The evaluator tactics append them, take their length,
and reduce Keccak on literal bytes and concrete encoded words. A hash on variable
bytes stays symbolic. `stringAllocation` (`Tactic/StringAllocation.lean`) gives the
complete state after allocation, and `stringAllocation_reads` reads back the header,
padded payload and next free pointer. `solcore_run A` uses a local successful allocator
step, and `solcore_project A` uses bounds stated on the initial state.

`Tactic/Callback.lean` follows a body's call of a global callback: `CallFrom` and
`solcore_obtain_call` name the call, `Returns.callback` and `Reverts.callback` lift the
callee's law, and `CallWitness` with `OutputsBytes` give the bytes a dispatch returns.

A body that makes a lambda runs by `solcore_run` too: its preparation states the lambda's
frame, parameters and copied binders, so a closure that the body passes on runs on those facts
once a law of the callee gives the callee's outcome as the closure's
(`closureStep evalFunctionStatements p fn args`) on the callee's cells.
`Tactic/Test/Lambda.lean` states such laws through the prelude's `invoke`. Such a law cannot
show that the closure kept the callee's cells, so a callee that reads its own locals after the
closure returns runs inline instead: a prepared body named among `solcore_run`'s facts opens there.

## Contract results

`Returns.atEntry` and `Reverts.atEntry` give the every-run forms using the load's
`faultCatalog`, frame admission and argument admission. [`examples/erc20`](../../../../examples/erc20)
uses them over its generated `Sol.Main`. `solcore_function_frame L A` and
`solcore_method_frame L M` (`Tactic/Frame.lean`) give the frame of a body
prepared from library `L`, so a proofs project of any library lifts its laws the same
way; `Tactic/Test/Frame.lean` uses them over the pinned std fixture. The method form reads
`M`'s impl, the impl's trait, the trait's definition and `M`'s position among the impl's
methods from what `L` loaded.

For a contract's runtime entry, `Returns.atRuntime` (`Tactic/RuntimeEvery.lean`) lifts a return
to `RuntimeStops`, the frame ending with STOP; `Outputs.atRuntime`, `Stops.atRuntime` and
`Reverts.atRuntimeExact` give the other runtime statements. They take the catalog and the
runtime body's frame; the entry takes no argument. `Determinism/Test/RuntimeTerminal.lean` uses
each of them, and `RuntimeTerminal.unique`, over contracts whose `main` is written, one of them
returning a word after writing storage. That the body is the contract's runtime entry is a
premise of their use, not something they check.

`solcore_prepare` also prepares a builtin Int implementation's `fromInteger`
body directly, with the context specified by `FromIntegerMethodSelected`. A
literal at a closed program type is the constant that body gave at compile time;
a literal with no constant, at a type parameter, runs that body: the evaluator
selects it by `selectFromInteger?`, and a prepared body's facts give the selection, so a run
steps through the literal with the body's law as through a method call.
