# Synthesis

`Solcore/Synthesis` generates checked Core programs and emits Solcore source for them.
A case pairs the original Core program with the text an emitter prints from it.

- **Generators** draw checked programs or plans from a seed, and reduce them.
- **Emitters** print a program or plan as a contract.
- **Profiles** pair a generator with an emitter and a case format; a stateful profile adds a
  transaction model.
- **Emitter meaning** (`Source/ScalarMeaning/`) proves, for some emitters, that the printed text
  means what the Core program computes, under an independent source semantics.

The area builds on Core (the checker, the Wire codec, the machine) and on ContractRuntime (the
top-level transaction). The tests in `Solcore/Test/Synthesis/` exercise the profiles. The
[umbrella](../../Solcore/Synthesis.lean) gives the reading order.

## Where things are

### Front

| File | Holds |
| --- | --- |
| [`Core/Seed`](../../Solcore/Synthesis/Core/Seed.lean) | `Seed` (`lcg64-v1`), `Seed.ofNat`, `Seed.draw`, `Seed.choose`: the stream every generator draws from |
| [`Core/Fragment`](../../Solcore/Synthesis/Core/Fragment.lean) | The G0 fragment: `CheckedWordProgram`, `CheckedWordProgram.wellTyped`, `Target`, `Feature`, `acceptsAt` |
| [`Core/Generator`](../../Solcore/Synthesis/Core/Generator.lean) | The G0 generator: `GeneratorRevision` (`v1` to `v4`), `FeatureMask`, `GeneratedProgram` |
| [`Core/Shrink`](../../Solcore/Synthesis/Core/Shrink.lean) | G0 reductions: `Complexity`, `complexity`, `ShrinkCandidate` |
| [`Core/StdDispatch`](../../Solcore/Synthesis/Core/StdDispatch.lean) | The Core model of std's dispatcher behind the stateful contracts: `StdDispatch.host`, `StdDispatch.readAt` |
| [`Core/EnumData`](../../Solcore/Synthesis/Core/EnumData.lean) | User enums as plans (`Enums.Decl`, `Enums.Ty`, `Enums.Value`, `Enums.Form`), and the draw helpers `Enums.Gen`, `Enums.draw`, `Enums.drawWeighted` that newer plans use |
| [`Source/Cases`](../../Solcore/Synthesis/Source/Cases.lean) | The `closed-g0` case and corpus: `caseSchema`, `corpusSchema`, `observe`, `generateCases`, `replayCase`, `savedMask`, `savedRevision` |
| [`Source/Acceptance`](../../Solcore/Synthesis/Source/Acceptance.lean) | `Acceptance` (the filter `exclude-boundary-identity-v1`) and `InputSelection` (`seeded-inputs-v1/splitmix64`) |
| [`Source/Emitter`](../../Solcore/Synthesis/Source/Emitter.lean) | `EmittedProgram`, which most emitters return, `EmitError`, and `ScalarRenderer` with the closed G0 `emit` |
| [`Stateful/Sequence`](../../Solcore/Synthesis/Stateful/Sequence.lean) | `Sequence.maxTransactions`, `Sequence.blocks`, `AccountStorage.contractJson`, and the section `StdCalldata`, a byte-level model of std's calldata decoder for the malformed profiles |

### Emitter meaning

The syntax, semantics and grammar files are the specification and have no reference to Core; the
theorem files connect them to the emitters and to Core.

| File | Holds |
| --- | --- |
| [`Source/ScalarMeaning/Syntax`](../../Solcore/Synthesis/Source/ScalarMeaning/Syntax.lean) | `Expr`, `Stmt`, `FunctionDecl`, `BinaryOp`, `UnaryOp`, `LocalType` |
| [`Source/ScalarMeaning/Semantics`](../../Solcore/Synthesis/Source/ScalarMeaning/Semantics.lean) | `Value`, `Frames`, `Context`, `Expr.eval` |
| [`Source/ScalarMeaning/FragmentSemantics`](../../Solcore/Synthesis/Source/ScalarMeaning/FragmentSemantics.lean) | Loop, generic, storage, rollback and keyed programs: `LoopStmt`, `InfixStmt`, `StorageStmt`, `RollbackStmt`, `KeyedStmt`, `Operand` |
| [`Source/ScalarMeaning/LogSemantics`](../../Solcore/Synthesis/Source/ScalarMeaning/LogSemantics.lean) | Log programs: `LogStmt`, `LogOutcome` |
| [`Source/ScalarMeaning/Grammar`](../../Solcore/Synthesis/Source/ScalarMeaning/Grammar.lean) | `Token`, `Expr.print`, `parseSource`, `sourceCall`, and the round trip `parseSource_print`: printed text parses back to its file |
| [`Source/ScalarMeaning/LoopGrammar`](../../Solcore/Synthesis/Source/ScalarMeaning/LoopGrammar.lean) | `parseLoopSource`, `loopSourceCall`, `parseGenericSource`, `genericSourceCall`; `parseLoopSource_print`, `parseGenericSource_print` |
| [`Source/ScalarMeaning/StorageGrammar`](../../Solcore/Synthesis/Source/ScalarMeaning/StorageGrammar.lean) | The storage, rollback, keyed and log grammars and calls; `parseStorageSource_print`, `parseRollbackSource_print`, `parseKeyedSource_print`, `parseLogSource_print` |
| [`PureTheorems`](../../Solcore/Synthesis/Source/ScalarMeaning/PureTheorems.lean), [`LoopTheorems`](../../Solcore/Synthesis/Source/ScalarMeaning/LoopTheorems.lean), [`StatefulTheorems`](../../Solcore/Synthesis/Source/ScalarMeaning/StatefulTheorems.lean) | The `emit_source_meaning` theorems, by kind of emitter |
| `Internal/` [`Renderer`](../../Solcore/Synthesis/Source/ScalarMeaning/Internal/Renderer.lean), [`CallGraphs`](../../Solcore/Synthesis/Source/ScalarMeaning/Internal/CallGraphs.lean), [`Mutation`](../../Solcore/Synthesis/Source/ScalarMeaning/Internal/Mutation.lean), [`Aggregates`](../../Solcore/Synthesis/Source/ScalarMeaning/Internal/Aggregates.lean) | The proofs, one file per renderer, each with its induction: `render_spec` (over `ScalarRenderer`), `primitive_render_spec` and `callGraph_render_spec` (with Core Word operations against EVM ones), `mutation_render_spec`, `aggregate_render_spec` and `aggregateCallGraph_render_spec` |

### Profiles

`Internal/` has one file per family of profiles; its module doc names them. A file holds its
sections in dependency order: the plans (`Solcore.Synthesis.Core.*`, each with its Core reference,
generation and reductions), the emitters, for stateful profiles the transaction models
(`Solcore.Synthesis.Stateful.*Execution`), and the cases. A profile's cases, and usually its
emitter, are in its namespace below, under `Solcore.Synthesis.Source`, with `generateCases`,
`emitCase` and, for a stateful profile, `observe`.

The assembly, memory and storage profiles use the [Core Keccak builders](../../Solcore/Synthesis/Internal/Keccak.lean)
for the permutation and digest.

| Profile | Namespace | File |
| --- | --- | --- |
| `closed-g0` | (root) | [`Source/Cases`](../../Solcore/Synthesis/Source/Cases.lean) |
| `runtime-word` | `Input` | [`Internal/Functions`](../../Solcore/Synthesis/Internal/Functions.lean) |
| `runtime-functions` | `Function` | [`Internal/Functions`](../../Solcore/Synthesis/Internal/Functions.lean) |
| `runtime-primitives` | `Primitive` | [`Internal/Functions`](../../Solcore/Synthesis/Internal/Functions.lean) |
| `runtime-mutation` | `Mutation` | [`Internal/Functions`](../../Solcore/Synthesis/Internal/Functions.lean) |
| `runtime-call-graphs` | `CallGraph` | [`Internal/CallGraphs`](../../Solcore/Synthesis/Internal/CallGraphs.lean) |
| `runtime-aggregates` | `Aggregate` | [`Internal/Aggregates`](../../Solcore/Synthesis/Internal/Aggregates.lean) |
| `runtime-aggregate-call-graphs` | `AggregateCallGraph` | [`Internal/Aggregates`](../../Solcore/Synthesis/Internal/Aggregates.lean) |
| `runtime-loops` | `Loop` | [`Internal/Loops`](../../Solcore/Synthesis/Internal/Loops.lean) |
| `runtime-nested-loops` | `NestedLoop` | [`Internal/Loops`](../../Solcore/Synthesis/Internal/Loops.lean) |
| `runtime-call-graph-loops` | `CallGraphLoop` | [`Internal/Loops`](../../Solcore/Synthesis/Internal/Loops.lean) |
| `runtime-loop-closures` | `LoopClosure` | [`Internal/Loops`](../../Solcore/Synthesis/Internal/Loops.lean) |
| `runtime-recursion` | `Recursion` | [`Internal/Loops`](../../Solcore/Synthesis/Internal/Loops.lean) |
| `runtime-recursive-loops` | `RecursiveLoop` | [`Internal/Loops`](../../Solcore/Synthesis/Internal/Loops.lean) |
| `runtime-closures` | `Closure` | [`Internal/LanguageFeatures`](../../Solcore/Synthesis/Internal/LanguageFeatures.lean) |
| `runtime-comptime` | `Comptime` | [`Internal/LanguageFeatures`](../../Solcore/Synthesis/Internal/LanguageFeatures.lean) |
| `runtime-generics` | `Generic` | [`Internal/LanguageFeatures`](../../Solcore/Synthesis/Internal/LanguageFeatures.lean) |
| `runtime-modules` | `Modules` | [`Internal/LanguageFeatures`](../../Solcore/Synthesis/Internal/LanguageFeatures.lean) |
| `runtime-assembly` | `Assembly` | [`Internal/Assembly`](../../Solcore/Synthesis/Internal/Assembly.lean) |
| `runtime-assembly-memory` | `AssemblyMemory` | [`Internal/Assembly`](../../Solcore/Synthesis/Internal/Assembly.lean) |
| `runtime-assembly-loops` | `AssemblyLoop` | [`Internal/Assembly`](../../Solcore/Synthesis/Internal/Assembly.lean) |
| `runtime-enums` | `Enums` | [`Internal/Enums`](../../Solcore/Synthesis/Internal/Enums.lean) |
| `runtime-traits` | `Traits` | [`Internal/Traits`](../../Solcore/Synthesis/Internal/Traits.lean) |
| `runtime-trait-hierarchies` | `Hierarchies` | [`Internal/Traits`](../../Solcore/Synthesis/Internal/Traits.lean) |
| `runtime-memory-values` | `MemoryValues` | [`Internal/MemoryValues`](../../Solcore/Synthesis/Internal/MemoryValues.lean) |
| `runtime-memory-calls` | `MemoryCalls` | [`Internal/MemoryCalls`](../../Solcore/Synthesis/Internal/MemoryCalls.lean) |
| `runtime-revert-data` | `RevertData` | [`Internal/RevertData`](../../Solcore/Synthesis/Internal/RevertData.lean) |
| `runtime-halts` | `Halts` | [`Internal/RevertData`](../../Solcore/Synthesis/Internal/RevertData.lean) |
| `runtime-checked-arithmetic` | `CheckedArithmetic` | [`Internal/Integers`](../../Solcore/Synthesis/Internal/Integers.lean) |
| `runtime-shifts` | `Shifts` | [`Internal/Integers`](../../Solcore/Synthesis/Internal/Integers.lean) |
| `runtime-memory-arrays` | `MemoryArrays` | [`Internal/Arrays`](../../Solcore/Synthesis/Internal/Arrays.lean) |
| `runtime-array-abi` | `ArrayAbi` | [`Internal/Arrays`](../../Solcore/Synthesis/Internal/Arrays.lean) |
| `runtime-closure-captures` | `ClosureCaptures` | [`Internal/Captures`](../../Solcore/Synthesis/Internal/Captures.lean) |
| `runtime-closure-factories` | `ClosureFactories` | [`Internal/Captures`](../../Solcore/Synthesis/Internal/Captures.lean) |
| `stateful-storage` | `Storage` | [`Internal/Storage`](../../Solcore/Synthesis/Internal/Storage.lean) |
| `stateful-storage-rollback` | `StorageRollback` | [`Internal/Storage`](../../Solcore/Synthesis/Internal/Storage.lean) |
| `stateful-keyed-storage` | `KeyedStorage` | [`Internal/Storage`](../../Solcore/Synthesis/Internal/Storage.lean) |
| `stateful-mapping` | `StorageMapping` | [`Internal/Storage`](../../Solcore/Synthesis/Internal/Storage.lean) |
| `stateful-ledger` | `StorageLedger` | [`Internal/Storage`](../../Solcore/Synthesis/Internal/Storage.lean) |
| `stateful-storage-loops` | `StorageLoop` | [`Internal/StorageLoops`](../../Solcore/Synthesis/Internal/StorageLoops.lean) |
| `stateful-keccak-loops` | `KeccakLoop` | [`Internal/StorageLoops`](../../Solcore/Synthesis/Internal/StorageLoops.lean) |
| `stateful-assembly-storage-loops` | `AssemblyStorageLoop` | [`Internal/Assembly`](../../Solcore/Synthesis/Internal/Assembly.lean) |
| `stateful-assembly-keccak-loops` | `AssemblyKeccakLoop` | [`Internal/Assembly`](../../Solcore/Synthesis/Internal/Assembly.lean) |
| `stateful-adt-storage` | `AdtStorage` | [`Internal/AdtStorage`](../../Solcore/Synthesis/Internal/AdtStorage.lean) |
| `stateful-logs` | `EventLog` | [`Internal/AdtStorage`](../../Solcore/Synthesis/Internal/AdtStorage.lean) |
| `stateful-calls` | `NestedCall` | [`Internal/Calls`](../../Solcore/Synthesis/Internal/Calls.lean) |
| `stateful-call-value` | `CallValue` | [`Internal/Calls`](../../Solcore/Synthesis/Internal/Calls.lean) |
| `stateful-forwarded-value` | `ForwardedCall` | [`Internal/Calls`](../../Solcore/Synthesis/Internal/Calls.lean) |
| `stateful-methods` | `Methods` | [`Internal/Calls`](../../Solcore/Synthesis/Internal/Calls.lean) |
| `stateful-call-returns` | `CallReturn` | [`Internal/CallReturns`](../../Solcore/Synthesis/Internal/CallReturns.lean) |
| `stateful-call-sequences` | `CallSequence` | [`Internal/CallReturns`](../../Solcore/Synthesis/Internal/CallReturns.lean) |
| `stateful-call-branches` | `CallBranch` | [`Internal/CallReturns`](../../Solcore/Synthesis/Internal/CallReturns.lean) |
| `stateful-constructor-arguments` | `ConstructorArguments` | [`Internal/ConstructorArguments`](../../Solcore/Synthesis/Internal/ConstructorArguments.lean) |
| `stateful-bytes-returns` | `BytesReturn` | [`Internal/AbiReturns`](../../Solcore/Synthesis/Internal/AbiReturns.lean) |
| `stateful-tuple-returns` | `TupleReturn` | [`Internal/AbiReturns`](../../Solcore/Synthesis/Internal/AbiReturns.lean) |
| `stateful-array-returns` | `ArrayReturn` | [`Internal/AbiReturns`](../../Solcore/Synthesis/Internal/AbiReturns.lean) |
| `stateful-enum-returns` | `EnumReturn` | [`Internal/EnumAbi`](../../Solcore/Synthesis/Internal/EnumAbi.lean) |
| `stateful-enum-arguments` | `EnumArgument` | [`Internal/EnumAbi`](../../Solcore/Synthesis/Internal/EnumAbi.lean) |
| `stateful-enum-array-arguments` | `EnumArray` | [`Internal/EnumAbi`](../../Solcore/Synthesis/Internal/EnumAbi.lean) |
| `stateful-dynamic-array` | `DynamicArray` | [`Internal/AbiValues`](../../Solcore/Synthesis/Internal/AbiValues.lean) |
| `stateful-bytes` | `DynamicBytes` | [`Internal/AbiValues`](../../Solcore/Synthesis/Internal/AbiValues.lean) |
| `stateful-long-bytes` | `LongBytes` | [`Internal/AbiValues`](../../Solcore/Synthesis/Internal/AbiValues.lean) |
| `stateful-nested-array` | `NestedArray` | [`Internal/AbiValues`](../../Solcore/Synthesis/Internal/AbiValues.lean) |
| `stateful-malformed-calldata` | `MalformedCalldata` | [`Internal/Malformed`](../../Solcore/Synthesis/Internal/Malformed.lean) |
| `stateful-malformed-bytes` | `MalformedBytes` | [`Internal/Malformed`](../../Solcore/Synthesis/Internal/Malformed.lean) |
| `stateful-malformed-nested-array` | `MalformedNestedArray` | [`Internal/Malformed`](../../Solcore/Synthesis/Internal/Malformed.lean) |

## Definitions and theorems you build on

- **Sealed checked programs.** `CheckedWordProgram` and each family's `CheckedPlan`,
  `CheckedScenario` or `CheckedDAG` have a private constructor, so only the family's admission in
  the same file, which runs the full Core checker, builds one. `CheckedWordProgram.wellTyped` turns
  the check into Core typing through Core's `Wire.Program.check_full_sound`. Nothing else is proved
  about a profile without a theorem below.
- **The case format.** Each profile's `caseSchema`, plan schema and versions (`profileVersion`,
  `generatorVersion`, `emitterVersion`, `wrapperVersion`) are recorded in its cases and corpora.
  `replayCase` requires the versions to match, re-checks the plan, re-emits the source and compares
  it. It never trusts a saved result.
- **`Sequence.maxTransactions`** bounds the number of transactions in a scenario.
- **The emitter theorems.** `<Name>.emit_source_meaning`, in
  `Solcore.Synthesis.Source.ScalarMeaning`, says: if `<Name>.emit` succeeds, running the emitted
  text under the source semantics, which lexes and parses it, gives what the original Core computes.
  Pure ones conclude `CoreReturns` or `CoreReturnsWithStore` over Core's `Program.runStateful`;
  stateful ones cover one top-level transaction and conclude `CoreCommits`, `CoreSettles` or
  `CoreLogs` over ContractRuntime's `TopLevelExecution.run`, so a change to either machine can
  break them. Each `emit_preserves_meaning` is the same result with the parsed file exposed.
  - `PureTheorems`: `closed-g0` (`emit_source_meaning` about `emit`), `Input` (`runtime-word`),
    `Function`, `Primitive`, `Mutation`, `CallGraph`, `Aggregate`, `AggregateCallGraph`;
  - `LoopTheorems`: `Loop` (`runtime-loops`), `CallGraphLoop`, `Generic`;
  - `StatefulTheorems`: `Storage`, `StorageRollback`, `KeyedStorage`, `EventLog` (`stateful-logs`).

## Making changes

### Add a profile

1. **Definitions first.** Settle the profile's definitions, what it generates and how its Core
   reference models it, before any profile code.
2. **Lean sections** in the family's `Internal/` file, or in a new file for a new family (import a
   new pure family from [`Solcore/Synthesis/Source.lean`](../../Solcore/Synthesis/Source.lean), as
   the others are):
   - `Core.<Name>`: the plan, its Core reference, generation from a `Seed`, reductions, and a
     sealed checked plan whose admission runs the Core checker;
   - `Source.<Name>`: the emitter, with its own `emitterVersion`, returning `EmittedProgram` (or a
     record of the family's own, such as `EmittedContracts` for two contracts);
   - for a stateful profile, `Stateful.<Name>Execution`: the transactions on ContractRuntime;
   - the cases in the profile's namespace: `caseSchema`, `generateCases`, `emitCase`,
     `replayCase`, `shrinkCases`, `observe` (`Source.CheckedArithmetic` is short).
3. **Lean tests,** as sections of the family's file in `Solcore/Test/Synthesis/`, each registered
   in `Tests/Main.lean` (see [Tests](tests.md)): for a pure profile a cases test with golden sources
   and results from an independent model (`Tests.SourceIntegerCases`). For a stateful profile, add
   golden tests and case tests (`Tests.SourceCallBranchGolden`, `Tests.SourceCallBranchCases`).
4. **Docs.** Add the profile's row to this page.

### Change what an emitter prints

1. Find every profile whose emitter uses what you change. `AggregateRenderer`
   (`Internal/Aggregates`) is used by most families; `git grep AggregateRenderer.` lists them.
2. Bump each affected profile's `emitterVersion`, so that older saved cases fail their version
   check instead of replaying under the new text. Bump its `profileVersion` too only when the
   programs it accepts change.
3. Update the golden sources in the profiles' Lean tests.
4. If the emitter has a theorem, update its proof: the `*_render_spec` induction in
   `Source/ScalarMeaning/Internal/` and the profile's `emit_preserves_meaning`. A new printed form
   also needs the grammar, its round trip, and possibly the semantics.

### Prove an emitter's meaning

The event-log and keyed-storage emitters were proved this way.

1. If the text uses forms outside the existing fragments, add a fragment: its statements and meaning
   in `FragmentSemantics` (or a file of its own, as `LogSemantics`), its text in the grammar file of
   its kind, and the `parse…Source_print` round trip.
2. Prove `<Name>.emit_preserves_meaning` and `<Name>.emit_source_meaning` in the theorem file of its
   kind, with lemmas in `Source/ScalarMeaning/Internal/`.
3. Add an executable check to `Solcore/Test/Synthesis/SourceMeaning.lean`: it runs actual emitter
   output through the source semantics and compares it with Core. Register it in `Tests/Main.lean`.
4. Update the list above and README's [Proof status](../../README.md#proof-status).

## Pitfalls

- **Saved cases replay exactly.** A different draw is a new `GeneratorRevision`. Bump a profile's
  versions whenever its generation or its text changes.
- **The emitted text is the test input.** A renderer change changes the cases of every
  profile that uses it. Where no theorem covers an emitter, it is trusted: Core typing of a checked
  plan says nothing about what the emitter prints.
- **The source scan covers `Source/ScalarMeaning/` and follows project imports.** Words such as `partial`,
  `axiom` or `sorry` fail there even in comments ([Conventions](conventions.md#proof-rules)).
- **Some files stay apart** because Lean reuses a matcher within a file: each fragment's
  `*Semantics` derives `Repr`, whose matcher would rename the binders of its grammar file's
  `tokens` equations, and `LogSemantics` stays apart from `FragmentSemantics` because `loadMeaning`
  would lend its matcher to `memoryLoadMeaning`.
- **`lake build Solcore.Synthesis` does not build everything.** The umbrella reaches neither
  `Source/ScalarMeaning/` nor `Internal/AbiReturns`, `CallReturns`, `ConstructorArguments`,
  `EnumAbi` and `Malformed`. Build those by module name; `lake build` and `lake test` reach all.

## Testing

| Test file (in `Solcore/Test/Synthesis/` unless named) | Covers |
| --- | --- |
| [`Generators`](../../Solcore/Test/Synthesis/Generators.lean) | Seeds, the G0 fragment and its revisions, reductions, acceptance, seeded inputs, `closed-g0`, stateful sequences |
| [`Scalars`](../../Solcore/Test/Synthesis/Scalars.lean) | `runtime-word`, `-functions`, `-primitives`, `-mutation`, `-generics`, `-comptime`, `-modules`, `-checked-arithmetic`, `-shifts` |
| [`Aggregates`](../../Solcore/Test/Synthesis/Aggregates.lean) | `runtime-aggregates`, `-aggregate-call-graphs`, `-closures`, `-loop-closures` |
| [`CallGraphs`](../../Solcore/Test/Synthesis/CallGraphs.lean) | `runtime-call-graphs`, `-call-graph-loops`, `-recursion`, `-recursive-loops`, `stateful-calls` |
| [`Loops`](../../Solcore/Test/Synthesis/Loops.lean) | `runtime-loops`, `-nested-loops`, the three runtime assembly profiles, the storage and Keccak loops and their assembly forms |
| [`Enums`](../../Solcore/Test/Synthesis/Enums.lean) | `runtime-enums`, `stateful-enum-returns`, `-enum-arguments`, `-enum-array-arguments` |
| [`Traits`](../../Solcore/Test/Synthesis/Traits.lean) | `runtime-traits`, `-trait-hierarchies`, `stateful-methods` |
| [`Memory`](../../Solcore/Test/Synthesis/Memory.lean) | `runtime-memory-values`, `-memory-calls` |
| [`EventsAndReverts`](../../Solcore/Test/Synthesis/EventsAndReverts.lean) | `runtime-revert-data`, `-halts`, `stateful-logs` |
| [`Arrays`](../../Solcore/Test/Synthesis/Arrays.lean) | `runtime-memory-arrays`, `-array-abi`, `stateful-array-returns`, `-dynamic-array`, `-nested-array` |
| [`Captures`](../../Solcore/Test/Synthesis/Captures.lean) | `runtime-closure-captures`, `-closure-factories` |
| [`Bytes`](../../Solcore/Test/Synthesis/Bytes.lean) | `stateful-bytes-returns`, `-tuple-returns`, `-bytes`, `-long-bytes` |
| [`Storage`](../../Solcore/Test/Synthesis/Storage.lean) | `stateful-storage`, `-storage-rollback`, `-keyed-storage`, `-mapping`, `-ledger`, `-adt-storage` |
| [`Calls`](../../Solcore/Test/Synthesis/Calls.lean) | `stateful-call-value`, `-forwarded-value`, `-call-returns`, `-call-sequences`, `-call-branches`, `-constructor-arguments` |
| [`Malformed`](../../Solcore/Test/Synthesis/Malformed.lean) | The three malformed-calldata profiles |
| [`SourceMeaning`](../../Solcore/Test/Synthesis/SourceMeaning.lean) | The emitter theorems' definitions on actual emitter output |
| [`Solcore/Test/SourceCallReturnGolden`](../../Solcore/Test/SourceCallReturnGolden.lean) | The golden rows of `stateful-call-returns` |

```sh
lake build Solcore.Synthesis                                          # front and most families
lake build Solcore.Synthesis.Internal.Integers                        # one family
lake build Solcore.Synthesis.Source.ScalarMeaning.StatefulTheorems    # every emitter proof
lake build Solcore.Test.Synthesis.Scalars                             # one test file's build checks
lake test                                                             # all IO tests
node scripts/check-kernel.mjs                                         # after touching ScalarMeaning
```
