# solcore-lean

An executable specification of Solcore in Lean 4. See [Proving a contract](../docs/proving.md)
for the [Rust compiler](../README.md) workflow.

The project has three main parts.

- a **source frontend**, which parses and type-checks Solcore and compiles it to Core;
- **Core**, a typed intermediate language with an evaluator and a machine that runs with a step
  budget and can resume from a checkpoint;
- a **contract runtime**, which models accounts, storage, calls, and transaction commits and
  rollbacks.

[Proof status](#proof-status) summarizes the results.

## Build and test

Use Lean and Lake at the version in [lean-toolchain](lean-toolchain). Run these commands from `lean/`.

```sh
lake build
node scripts/check-kernel.mjs
lake test
```

Node.js is needed for the kernel check. Lean warnings are treated as errors.

## Using the frontend

The compiler is a Lean library:

```lean
import Solcore.Frontend.SourceCompiler
```

A small source program:

```text
pragma solcore;

function main() returns (word) {
  return 55;
}
```

Source files are passed as a `Workspace.RawWorkspace`. The
[execution tests](Solcore/Test/SourceSemantics/CoreLowering/Foundations/Execution.lean) show how to
compile a workspace, open a session, call an entry point, and resume when the fuel runs out.

The language includes checked integer types, `unchecked` blocks,
shifts, memory arrays and slices, closures that capture by value, and the `pragma solcore;` that
begins every source file. The
[source semantics guide](docs/guide/source-semantics.md) describes the semantics.

## Proof status

Core has proofs of type preservation and finite execution safety. The
independent source semantics also has a type preservation proof. Correspondence
between native source execution and generated Core code has been proved for
parts of the language; the theorem covering the complete compiler remains
unfinished.

The [synthesis proofs](docs/guide/synthesis.md#emitter-meaning) relate the text produced by
fifteen emitters to the original Core programs under an independent source semantics.

The native source compiler handles closed entry points with a finite
specialization plan. Its source contract members, persistent storage and
external calls have yet to be connected to `ContractRuntime`; its ABI wrapper
is limited to static Word values.

## Code layout

Each area has an umbrella module, a short front with the specification and main theorems, and an
`Internal/` directory with the rest. The [developer guide](docs/guide/README.md) has a page per
area: where things are, which definitions and theorems other code builds on, and how to make and
test a change. Its [conventions](docs/guide/conventions.md) and [workflow](docs/guide/workflow.md)
pages apply to every area.

| Module | Contents | Guide |
| --- | --- | --- |
| [Syntax](Solcore/Syntax.lean) | AST, lexer, parser, and parser proofs. | [Syntax](docs/guide/syntax.md) |
| [TypeSystem](Solcore/TypeSystem.lean) | Types, substitutions, unification, and inference. | [Foundations](docs/guide/foundations.md) |
| [Frontend.Current](Solcore/Frontend/Current.lean) | Source checking, staging, specialization, and compilation to Core. | [Frontend](docs/guide/frontend.md) |
| [Core](Solcore/Core.lean) | Typed syntax, mutable cells, evaluator, execution machines, and safety proofs. | [Core](docs/guide/core.md) |
| [SourceSemantics](Solcore/SourceSemantics.lean) | Independent source semantics and type preservation proofs. | [Source semantics](docs/guide/source-semantics.md) |
| [ContractRuntime](Solcore/ContractRuntime.lean) | Accounts, world state, host effects, calls, and transactions. | [ContractRuntime](docs/guide/contract-runtime.md) |
| [Abi](Solcore/Abi.lean) / [Core.Wire](Solcore/Core/Wire.lean) | ABI encoding and the JSON representation of Core. | [Foundations](docs/guide/foundations.md), [Core](docs/guide/core.md) |
| [Synthesis.Core](Solcore/Synthesis/Core.lean) | Checked program generation and shrinking for bounded execution profiles. | [Synthesis](docs/guide/synthesis.md) |
| [Test](Solcore/Test/) | Tests and reusable fixtures, registered in [Tests/Main.lean](Tests/Main.lean). | [Tests](docs/guide/tests.md) |

[Solcore.lean](Solcore.lean) provides the main import. The source-to-Core correspondence proofs
live under [SourceSemantics/CoreLowering](Solcore/SourceSemantics/CoreLowering.lean); their guide is
[Core lowering](docs/guide/core-lowering.md).

## Contributing

Definitions and proofs live under `Solcore/`. Put tests under `Solcore/Test/` and register them in
`Tests/Main.lean`. Run the build, tests and kernel check above before submitting changes.
[Workflow](docs/guide/workflow.md) lists the Lean checks, and
[Conventions](docs/guide/conventions.md) says where new code goes.

The [kernel check](scripts/check-kernel.mjs) scans protected source files and their project
imports. It rejects words such as `sorry`, `axiom`, `partial` and `native_decide` even in
comments. Use `--source-only` to run that scan before building. After `lake build`, the full
check also follows dependencies of built declarations. See the [proof rules](docs/guide/conventions.md#proof-rules)
for the allowed axioms and the exceptions for generated definitions.
