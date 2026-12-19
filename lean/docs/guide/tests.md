# Tests

`Solcore/Test/` holds the tests and their shared fixtures, by subject, in directories that mirror
the library. `Tests/` holds the test driver [`Tests/Main.lean`](../../Tests/Main.lean), the
fixtures and checks for the evaluator and the source frontend. Each
area's page lists the tests that cover it; this page says how tests are written, registered, run
and compared.

## Kinds of test

- **Checks that run when a file builds.** `example`s and `theorem`s proved by `decide`, `rfl`,
  `simp` or `native_decide`, and `#check_failure` probes. Building the file runs them.
- **IO tests.** A `def … : IO Unit` that throws `IO.userError` when a check fails, usually through
  a private helper of its section (`assertTrue`, `check`, `ensure`, `require`, `get`).
  The driver runs the registered tests.
- **Golden tests** compare results with expected values written in the test file.
  See [Expected values](#expected-values).

A merged test file is a sequence of sections. Each starts at a line
`-- leanmerge: from <old module>` and keeps that module's namespace, such as
`Tests.SourceArrayCases`.

## Where things are

### `Solcore/Test/`

| Directory | Area page | Files |
| --- | --- | --- |
| [`Syntax/`](../../Solcore/Test/Syntax) | [Syntax](syntax.md): lexer, parser, diagnostics, traces | `CanonicalTraces`, `CoreBlocks`, `Declarations`, `Diagnostics`, `ExpressionAtoms`, `ExpressionsAndPatterns`, `LexerAndTrivia`, `ModulesAndImports`, `Parameters`, `Pragmas`, `PublicBoundary`, `Recovery`, `Statements`, `Structs`, `Types`, `Yul` |
| [`Core/`](../../Solcore/Test/Core) | [Core](core.md): semantics, typing, cells, the wire format | `DataAndCells`, `HostMachine`, `LocalFragments`, `Primitives`, `Wire` |
| [`Abi/`](../../Solcore/Test/Abi), [`Resolved/`](../../Solcore/Test/Resolved), [`TypeSystem/`](../../Solcore/Test/TypeSystem) | [Foundations](foundations.md): ABI words, resolved syntax, inference | `Abi/StaticWord`, `Resolved/Semantics`, `TypeSystem/Inference` |
| [`ContractRuntime/`](../../Solcore/Test/ContractRuntime) | [ContractRuntime](contract-runtime.md): frames, worlds, hosts, calls, creation, logs | `AddressSelectedHost`, `ContractCalls`, `Creation`, `Frames`, `HostDriver`, `Logs`, `NestedExecution`, `ParentIndexedFrames`, `SelectedExecution`, `TopLevelExecution`, `ValueCalls`, `WorldState` |
| [`Frontend/`](../../Solcore/Test/Frontend) | [Frontend](frontend.md): checked programs and runtime fragments | `ClosedSourceBodies`, `ClosedSourceData`, `ClosedStrictWords`, `ComputationOwners`, `ComputationRuntime`, `DeepGroupedConditionals`, `ExpectedDataImages`, `ExpectedLambdas`, `ExpectedPairedBridges`, `GroupedConditionals`, `LambdaDepth`, `LocalApplicationGroups`, `LocalExpressions`, `LocalFunctions`, `MatchCounts`, `OwnerExpressions`, `Programs`, `PublicBoundary`, `RecursiveComputations`, `RecursiveConditionals`, `RecursiveEntries`, `RecursiveFunctions`, `RecursiveLazy`, `RecursiveRuntimeEntries`, `RecursiveTypedLetEntries`, `RecursiveUnary`, `ReturnBodies`, `RuntimeFunctions`, `RuntimeParameters`, `RuntimeValues`, `StructuralForms`, `SymbolicDepth`, `TerminalBodies`, `TerminalTreeInvariance`, `TerminalTreeRunner`, `TypedLetBodies`, `TypedLetBodyRunner`, `TypedLetBodyStore`, `WordOperators`; and the native frontend's rules, each case at upstream's measured verdict or at the rule Lean keeps: `BuiltinSum`, `ComptimeLocals`, `DataArrays`, `FieldElementWrites`, `FromIntegerSelection`, `ImportParity`, `IntImplementations`, `LiteralTargets`, `MatchBinderStages`, `MethodKeys`, `MethodTypeParameters`, `OperatorImplementations`, `OperatorMethodCalls`, `Panic`, `QualifiedNames`, `Spellings`, `StagedCalls`, `StandardMode`, `StdOpcodes`, `TraitMethodCalls` |
| [`Frontend/TypedLetTrees/`](../../Solcore/Test/Frontend/TypedLetTrees) | [Frontend](frontend.md): typed let trees | `Evaluation`, `Evaluator`, `Owner`, `RawOwner`, `Runner`, `Store`, `Trees`, `TypeExtension` |
| [`Frontend/Source/`](../../Solcore/Test/Frontend/Source) | [Frontend](frontend.md): the native compiler | `CompilationPlan`, `Compiler`, `CompilerFeatureSupport` (a shared fixture), `Inference`, `Specialization`, `Staged`, `StagedIntegers`, `TypedRuntime` |
| [`SourceSemantics/`](../../Solcore/Test/SourceSemantics) | [Source semantics](source-semantics.md): the semantics and inference | `Assembly`, `CompiledOrigins`, `Inference`, `IntegerBitNot`, `Semantics`, `SemanticsBoundary`, `SemanticsSubstitution` |
| [Strings](../../Solcore/Test/SourceSemantics/Strings.lean) | Allocation and revert on empty, short and multiword strings, Keccak on bytes and words, concatenation, byte length, and an invalid store after a successful header write. |
| [`SourceSemantics/CoreLowering/`](../../Solcore/Test/SourceSemantics/CoreLowering) | [Core lowering](core-lowering.md): fixtures, compiled programs, public execution | The table below |
| [`Synthesis/`](../../Solcore/Test/Synthesis) | [Synthesis](synthesis.md#testing): generators, emitters, golden rows | `Aggregates`, `Arrays`, `Bytes`, `CallGraphs`, `Calls`, `Captures`, `Enums`, `EventsAndReverts`, `Generators`, `Loops`, `Malformed`, `Memory`, `Scalars`, `SourceMeaning`, `Storage`, `Traits` |
| [`SourceCallReturnGolden.lean`](../../Solcore/Test/SourceCallReturnGolden.lean) | [Synthesis](synthesis.md#testing) | Golden rows for call return data |

`SourceSemantics/CoreLowering/`:

| Subdirectory | Files |
| --- | --- |
| (top level) | `Builtin`, `ClosureDirect`, `CoercionPublic`, `Constructor`, `GenericDirect`, `LexicalFailure`, `LexicalFailureForward`, `NestedFormation`, `OperatorCalls`, `Protected`, `TypedStatements`, `UnifiedCorpus`, `UnifiedCorpusSupport` (a shared fixture), `UnifiedOperatorCorpus` |
| `Accepted/` | `Fixture` (a shared fixture), `OneCall`, `Indirect`, `Closures`, `MatchedClosures`, `Factories`, `Richer`, `HeaderElements`, `HeaderWrites`, `Fallthrough`, `NestedClosures`, `Chained` |
| `Callable/` | `Ancestry`, `Coercion`, `Indexed`, `IndexedLambda`, `LambdaViews`, `Paired`, `Prepared` |
| `Canonical/` | `Formation`, `Scoped` |
| `Captured/` | `Assignments`, `Branches`, `Locals`, `Loops`, `Mappings`, `Nested` |
| `Chosen/` | `Admission`, `Bodies`, `OuterBodies`, `PublicOutcomes` |
| `Closed/` | `Admitted`, `Owned` |
| `Compatible/` | `Ambient`, `Encoding`, `Expressions`, `General`, `Matches`, `Payloads`, `Statements` |
| `Data/` | `Places`, `Values` |
| `Direct/` | `Calls`, `Linking` |
| `Evidence/` | `Closure`, `Direct`, `Method`, `Scoped` |
| `Foundations/` | `EntryPoints`, `Execution`, `Heaps`, `ReachableDiagnostics`, `Snapshots`, `Stages`, `Statements` |
| `Generalized/` | `Body`, `Export` |
| `Method/` | `Closure`, `DirectEvidence`, `GenericSubstitution`, `ImplementationScoped`, `NamedScoped`, `OriginEvidence`, `OriginFixture`, `OwnEvidence`, `PublicSequences`, `Scoped` |
| `Mixed/` | `Control`, `Loops`, `Operators`, `Reads` |
| `Named/` | `Branches`, `Loops`, `Operators` |
| `Recursive/` | `Formation`, `Index`, `NamedCatalog`, `NamedExpressions`, `NamedHeaders`, `NamedPublic`, `NamedStatements`, `Stages` |
| `Selected/` | `Faulting`, `Generalized`, `GeneralizedSource`, `Interleaved`, `OperatorAlias`, `Profiles`, `ProfilesControl`, `Projected` |

### `Tests/`

| Path | What it is | How it runs |
| --- | --- | --- |
| [`Main.lean`](../../Tests/Main.lean) | The test driver. A few older tests are defined in it. | `lake test` (`lean_exe solcoreTests`, executable `solcore-tests`) |
| [`Fixtures/`](../../Tests/Fixtures) | Yul blocks, token examples and recursive layouts | Yul tests and frontend checks |

## The driver

`Tests/Main.lean` imports the test files and calls their IO entry points, in `main` and in the
groups `main` calls (`Tests.run`, `Tests.staticSemanticsSpineTests`). It takes no arguments and
runs everything. The first failing check throws, which stops the run with its message; at the end
it prints `solcore-lean tests passed` and returns 0.

The entry points keep the namespaces of the modules they came from:
`Tests.SourceArrayCases.testSourceArrayCases` is in `Solcore/Test/Synthesis/Arrays.lean`. To find
one, search for its namespace or for the marker `-- leanmerge: from Solcore.Test.SourceArrayCases`.

## Adding a test

1. **Pick the file** by subject from the tables above, or from the area's page. Create a file only
   when no subject fits.
2. **Add a section** at the end of the file: `section`, a module doc that says what the tests check,
   `set_option autoImplicit false` as in the other sections, and a namespace of its own, such as
   `namespace Tests.SourceFooCases`. Do not add a `-- leanmerge:` marker.
3. **Write the checks.**
   - A check that runs at build time is an `example` or a `theorem`, usually by `decide`, `rfl` or
     `simp`.
   - An IO test is a `def testFoo : IO Unit`, with the section's own private helpers that throw
     `IO.userError`.
   - Use an independent source for expected values; see [Expected values](#expected-values).
4. **Register it** in `Tests/Main.lean`: `import` the file if it is new, and call the entry point
   from `main` or from `Tests.run`.
5. **Build the file, then run the driver:** `lake build Solcore.Test.<Dir>.<File>`, then
   `lake test`.

For example, the cases test of two synthesis profiles, the section `Tests.SourceIntegerCases` of
`Solcore/Test/Synthesis/Scalars.lean`, took one import and one call in the driver.

## Running tests

```sh
lake build Solcore.Test.Syntax.Yul                  # one file: its examples, theorems and probes
lake build                                          # every module under Solcore/, tests included
lake test                                           # builds and runs the driver: every IO test
```

- `lake build` builds every test file, because the library's glob is `Solcore.*`. `lake test`
  builds only what the driver imports.
- A full `lake test` takes about half an hour.
- There is no option to run part of the driver. Run it from `lean/` so that the Yul tests
  can read `Tests/Fixtures/Yul/assembly-blocks.json`.
- [Workflow](workflow.md#before-you-commit) lists the checks to run before committing.

## `native_decide`

Tests outside the [protected modules](conventions.md#proof-rules) may decide concrete
fixtures with `native_decide`, as several ContractRuntime tests do. The source scan rejects
that word even in comments in protected files. It starts at the roots in
[`check-kernel.mjs`](../../scripts/check-kernel.mjs) and follows their project imports,
so a test directory alone does not exempt a file.

## Expected values

- **No expected-output files.** Tests compare values in Lean. Some print progress lines, but
  nothing compares what the driver prints. A `#check_failure` probe's message in the build output
  is expected.
- **Golden tests** write the expected source text or rows in the test file. The values come from a
  model independent of the code under test, such as a Python model, `cast`, or fixed boundary Words.
  For example, `Tests.SourceCallBranchGolden` takes its rows from an independent Python model.
  When a deliberate change moves a golden value, take the new value from the independent model.

## Pitfalls

- **Warnings are errors** in test files too ([Conventions](conventions.md#proof-rules)).
- **A built test is not a run test.** A new file is compiled by `lake build` whether or not the
  driver imports it, but its IO tests run only once `Tests/Main.lean` calls them.
- **`private` is per file.** Two sections that declare a private helper of the same name in the
  same namespace clash; a namespace of its own avoids that.
- **Shared fixtures.** `Frontend/Source/CompilerFeatureSupport` and
  `SourceSemantics/CoreLowering/UnifiedCorpusSupport` are imported by many test files, and other
  test files import each other. Check the importers before you change a helper.
- **Isolation probes.** A `#check_failure` that names a constant of a module outside the file's
  imports, as in `Frontend/Source/CompilationPlan`, asserts that the file does not reach that
  module. A new import that reaches it makes the probe succeed, and the build fails.
- **Some files must stay apart,** because merging them would change a declaration:
  - **Recursive helpers.** A definition by well-founded recursion has a compiled twin,
    `f._unsafe_rec`, that names itself, so renaming a differing private copy changes the twin. So
    each feature of typed let trees, with its own `certify`, is a file in `Frontend/TypedLetTrees`,
    and `TypedLetBodyRunner`, `TypedLetBodyStore`, `TerminalTreeInvariance`, `TerminalTreeRunner`,
    `RecursiveRuntimeEntries` and `RecursiveTypedLetEntries` stay apart.
  - **Matchers and binder annotations.** Within a file Lean reuses a matcher even when its bound
    names differ, and an auxiliary whose binders differ only in annotations. This keeps
    `RecursiveFunctions`, `RecursiveConditionals`, `RecursiveLazy`, `RecursiveUnary` and
    `SymbolicDepth` apart, `ExpectedPairedBridges` apart from `ExpectedDataImages`, and
    `Selected/OperatorAlias`, `Selected/GeneralizedSource`, `Foundations/Snapshots` and
    `Chosen/OuterBodies` alone.
  - **Names in reach.** `LexicalFailureForward` keeps its names out of `Selected/Faulting`, which
    opens their namespace, and `UnifiedOperatorCorpus` keeps a public `Compiled` from
    `Callable/Prepared`.
