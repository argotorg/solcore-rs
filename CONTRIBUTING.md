# Contributing

## Before a pull request

README's [Build and test](README.md#build-and-test) has the two basic commands. Hosted CI also
runs these on every pull request:

```sh
cargo fmt --all -- --check
cargo clippy --workspace --all-targets --all-features --locked -- -D warnings
RUSTDOCFLAGS="-D warnings" cargo doc --workspace --all-features --no-deps --locked
```

A `.sol` file under `std`, `tests/e2e`, `fuzz/corpus`, `playground/src/examples` or a crate's
`tests` must be in the form [`solcore-fmt`](README.md#formatting-solcore) gives it. A parser test
checks them and prints the command for a file that is not.

[`docs/diagnostics.md`](docs/diagnostics.md) is generated. After adding or changing a
diagnostic, run `python3 scripts/error-index.py`.

## Changes that reach the Lean part

[`lean/`](lean/) holds a second frontend, an evaluator and the library that proofs of contracts
use, and [`std/proofs`](std/proofs/) holds the proofs of std's laws. They read std's `.sol`
files and the SAIL documents the compiler writes, so a change of either can break them.

Two hosted checks run on every pull request. Each names the command that brings its file up to
date:

- `python3 -B lean/scripts/standard-modules.py` compares the Lean frontend's tables of std's
  modules with `std/`.
- `python3 -B lean/scripts/document-hashes.py` compares the hashes the Lean tests state with
  the documents in `crates/driver/tests/fixtures/sail`.

The hosted Lean job builds the library and runs its tests. It runs when a pull request changes
`lean/`, a `.sol` file under `std/` or one of those documents.

No hosted job checks std's proofs, the proof projects under `examples` and `tests/proofs`, or
the evaluator against the recorded EVM runs. Run them after a change of a `.sol` file under
`std/`, of what the compiler writes into a SAIL document, or of `tests/e2e`:

- std's proofs and the proof projects:
  [Checking std's proofs](lean/docs/guide/workflow.md#checking-stds-proofs).
- The evaluator: `bash lean/scripts/check-evaluator.sh`, described in
  [EVALUATOR-PARITY.md](lean/Solcore/Prove/EVALUATOR-PARITY.md). It stops when a source or a
  document differs from the checked-in record, and the same page says how to record again.

From a clean checkout the library build, the proof check and the evaluator check take about
two and a half hours on four cores with 16 GB of memory.
