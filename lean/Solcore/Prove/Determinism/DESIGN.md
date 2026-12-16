# Determinism of source execution

For an admitted program and entry, a successful run fixes its result and the entire final heap and excludes every fault. The starting heap and argument values must also be admitted. `program_determines` packages both conclusions. `successFamily` and `exclusionFamily` expose the corresponding statements for expressions, statements, calls, bodies and their companion judgments. They compare all outputs, including contexts, environments and control outcomes. When the evaluator reports a fault, every fault derivation from that input has its reason and whole final heap.

## Admission

`sourceOK` checks unique occurrence IDs, initialized generalized binders, and the requirement layout used to compare two successful direct calls. If both the signature predicates and result coercions are nonempty, the owned requirement IDs must be distinct. Raw mapping reads are admitted. Both form policies now use the same checks. `definitionOK` also checks ledger IDs. `valueOK` and `heapOK` check retained source in closures and stored values. The checks are preserved by specialization and by every successful prefix. Fault comparison uses a dictionary that covers the active frame where a literal or primitive can fault for unavailable evidence.

`ComparisonCatalog` and `FaultCatalog` cover every catalog body, unique function owners and `MethodSelection.selectionOK` for the whole program. That check requires unique implementation, trait and method-definition IDs, distinct method names within each implementation, and each implementation parameter to occur in its head or a where predicate. Duplicate assumptions retain their order and multiplicity.

The loader issues `L.faultCatalog` when it loads an admitted library. It checks each named implementation signature and numbered body separately, reuses the underlying library's certificate, and proves identity uniqueness across the extension. `L.faultCatalog.programOK` gives the executable whole-program check. For a hand-built program, `FaultCatalog.of_programOK` constructs the same certificate.

## Method calls and raw forms

The primary evidence's ordered child goals fix the implementation substitution, including where-only parameters. The definition owns its header recipe. A SAIL document supplies the primary's superclass suffix. A native definition pins its producer's resolver. The dictionary contains the designated header entries, all primary children, and the entries for the method's own specialized goals. Each own slot takes the first matching dispatched proof, then the first matching primary child. Integer methods use the primary children and their own slots. `MethodSelection.method_functional` and `integer_functional` compare the whole body and dictionary using the catalog check and the unique frame ledger.

A successful mapping read supplies the key's runtime type. A direct requirement fault uses a signature segment of the same occurrence as success. Agreement along the shared prefix rules out both faults. Assembly and string primitives compare through their underlying functional executions.

## Using the result

`invokeBody_returns_every` compares every source invocation from the given heap to the evaluator's value and final heap and excludes all faults. `invokeBody_faults_noSuccess` excludes every successful invocation after an evaluator fault. `invokeBody_faults_every` compares every source fault to a reported evaluator fault. The proof uses the evaluator's fixed-point induction, the successful-prefix comparisons and the deterministic primitive halts. All three theorems take the loaded catalog, an admitted body frame, admitted arguments and an admitted starting heap.

At the empty-cell entry heap, `Returns.atEntry` compares each success and excludes faults. `Reverts.atEntry` witnesses a revert and excludes successes. For an arbitrary admitted initial heap, `returns_every_heap` gives the shared whole heap and `reverts_at_heap` gives the evaluator's particular fault witness.

`Outputs.atEntry`, `Reverts.atEntryExact` and `Stops.atEntry` take the catalog, body frame admission, argument admission and a state-level evaluator specification. `TerminalWitness.atEntry` also accepts a witness just at the empty-cell heap. `every_terminal` gives the bytes and final EVM state for RETURN, the revert bytes for REVERT, or the final EVM state for STOP. `agrees` compares the complete final heaps, including private cells.

A contract's runtime entry is the body that is the frame's code, so its return ends the frame: the code runs off its end, which the EVM ends with STOP. `RuntimeEnds` (`Terminal/Runtime.lean`) is how such a frame ends: a fault of the body with its reason, or `.halted .stop` when the body returns, the value dropped. `RuntimeTerminal`, with `RuntimeOutputs`, `RuntimeRevertsExact` and `RuntimeStops`, states it as `EntryTerminal` does, without excluding a return. Use the runtime statements for a contract's runtime entry, which may return when it writes its own `main`; use the entry statements for any other body, whose return goes back to its caller. `EntryTerminal.runtime` turns an entry statement of the runtime body into the runtime one.
