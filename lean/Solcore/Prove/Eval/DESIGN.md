# The evaluator of the source semantics

`evalExpression`, `evalStatement` and `invokeBody` run the judgments of
`SourceSemantics.Dynamic`. A `Frame` supplies the program, context, evidence dictionary,
typed source and lexical environment. The monad threads the remaining index, the heap.

```lean
abbrev EvalM := ExceptT Stop (StateT Dynamic.Heap Option)
-- action.outcome before : Option (Except Stop α × Dynamic.Heap)
```

A value gives a success derivation. A `Stop.fault reason` gives a fault derivation at the
returned heap, including effects before the fault. A failed check or an unsupported form
gives `Stop.refused why`. A computation that runs forever denotes `none`.

```lean
(evalStatement f id).Returns h (ctx, control) h' →
  StatementExecutes f.program f.context f.evidence f.source f.environment h id ctx control h'
(evalStatement f id).Faults h reason h' →
  StatementFaults f.program f.context f.evidence f.source f.environment h id reason h'
(invokeBody p inst evidence args).Returns h v h' → BodyInvokes p inst evidence h args v h'
(invokeBody p inst evidence args).Faults h reason h' → BodyFaults p inst evidence h args reason h'
```

Use `evalStatement_executes`, `evalStatement_faults`, `invokeBody_invokes` and
`invokeBody_faults` for these implications. There are corresponding theorems for
expressions, statement lists, loops, and callable application. `invoke?` and `evaluate?`
package a closed run with its derivation. [Soundness.lean](Soundness.lean)

## Why soundness holds

Each step establishes the premises of the rule it applies. The evaluator looks up nodes
and cells, checks layouts, instantiations and binder extensions, and constructs the evidence
required by a call. Parent checks precede child execution where the fault rule requires
them. A soundness theorem needs no well-formedness premise about the program.

The recursive functions use `partial_fixpoint` because children are IDs looked up in node
tables and loops can repeat. Their mutual `fixpoint_induct` proof combines success and
fault in `EvalM.Sound`. The functions run with `#eval`. Kernel proofs use their equations.

## Proving a call law

1. Use `applyFunction_of_instance` and `invokeBody_of_facts` with the instance, dictionary
   coverage, roots and binder-extension facts. Keep the program, source and contexts named.
2. Rewrite a node with `evalExpression_of_lookup` or `evalStatement_of_lookup`. Use the
   equation for its form and `EvalM.outcome_bind` to compute the next action at its heap.
   `readCell?_fresh` and `writeValue?_fresh` operate at offsets after the caller's cells.
3. For a direct call, `evalForm_directApply` evaluates the arguments then exposes
   `applyFunction`, where the callee's law applies. For a loop, rewrite `evalLoop_round`
   once and use an induction hypothesis for the remaining rounds.
4. Exhibit the suffix of cells the function allocated. The proof layer's
   `callOutcome_of_append` hides that suffix while exposing the result and final EVM state.

[Evaluator equations](Evaluator.lean) · [Statements and calls](Test/Statements.lean) · [Loops](Test/Loops.lean)

## Strings

Use `evalForm_stringPrim` to expose the operand list and the corresponding
`applyStringPrim_*` equation to rewrite the primitive. The five pure equations work on
symbolic bytes and words. For allocation, supply the EVM result from a run or from
`Evm.StringMemory.allocationLayout`. For a byte length that fits in an EVM word, the revert equation gives the
padded scratch words from offset zero, the expanded memory size and the exact message bytes.
The 65th byte starts the word at `0x40` in the halted frame.
Both allocation and revert keep the heap reached on a halt. [String bodies](Test/Strings.lean)

## Assembly

`evalAssembly` resolves the listed locals and reads each word or uninitialized cell in
order. It runs the block from `assemblySource words` and the current EVM state at fuels
starting at zero, retrying only on `outOfFuel`. The search carries an erased witness.
`Block.run_mono` identifies its answer with a terminating run at any supplied fuel.

Use `evalStatementForm_assembly_done` or `evalStatementForm_assembly_halt` with the
`assemblyLocals?` and `assemblyReads?` facts and the block equation. On completion,
`assemblyAfter` installs the final EVM state and writes present words in binder order.
`assemblyStores?_total` proves every location read is still writable.
`assemblyAfter_eq` rewrites the resulting heap from the computed stores. On a halt, the
fault is `.halted reason` and the heap is `{ before with evm := state }`.

For `solcore_run`, give the specialized outcome equation to the `solcore_eval` simp set.
Supplying the witness fuel in a block equation keeps the search out of symbolic reduction.
The hand-built std wrappers show the parameter and result-cell layouts and the six call laws.
[Assembly.lean](Assembly.lean) · [Bodies](Test/AssemblyBodies.lean) · [Laws](Test/Assembly.lean)

## Method selection

`selectMethod?` closes the primary requirement under the caller's dictionary and looks up
the implementation, trait, named method and definition. `selectEntry?` matches the head
and the ordered where predicates against the primary goal and its child goals. It
instantiates the method and produces the dispatch evidence. `MethodDictionary.method?`
uses the definition's header recipe, copies the primary children in order, and fills each
method slot with the first matching dispatch row or, failing that, the first matching
primary child. Repeated slots retain their positions. The evaluator checks the resulting
dictionary covers the specialized body.

Use `methodEntry?_of_indices` from `Eval.MethodIndex` to certify the four positions in a
loaded prefix. Its lookup holds in every extension. Rewrite a call with
`selectMethod?_of_entry` at that lookup and `selectEntry?_of_facts` at the cached checks of
the specialization. `selectMethod?_sound` gives the method-selection judgment.
[Method.lean](Method.lean) · [Indexed lookup](MethodIndex.lean) · [Generic method example](Test/Methods.lean)

## Surveying loaded bodies

Run `lake env lean Solcore/Prove/Eval/Test/StdSurvey.lean` for the body-local survey of
`Sol.Std.program` and `Sol.Main.program`. It checks the typed nodes and ledger, follows
definite initialization across statements, and checks method candidates against the catalog.
It reports dispatch that needs a concrete dictionary separately from an unavailable method.
`Test/StdRuns.lean` exercises the loaded functions, including indirect calls and an EVM
outside answer. Both use the loader's reader and compare each source and ledger with its
imported constant. [Survey](Survey.lean) · [Runs](Test/StdRuns.lean)

## Scope

The evaluator covers the expression and control forms in its step functions. A lambda
evaluates to a closure that copies the frame's environment; a closure applies as the closure
rules do, after a test of its frame, whose equality of signatures
[SignatureEquality](SignatureEquality.lean) decides. Generalized local binders, assignments
through projections, compound assignments and bitwise-not assignments still have refusal
paths. A non-Boolean condition is refused.
Constructor matching skips the whole pattern when the constructor or its arity differs.
Assembly propagates a Yul refusal and a block can exhaust every fuel.

Soundness proves the existence of the particular derivation a run finds. A theorem about
all derivations also needs agreement on the semantic choices, including evidence origins,
call coercions and generalized local instantiation. [Determinism design](../Determinism/DESIGN.md)
