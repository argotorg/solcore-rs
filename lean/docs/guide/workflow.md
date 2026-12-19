# Workflow

Run the following commands from `lean/` unless indicated otherwise. README's
[Build and test](../../README.md#build-and-test) section has the three basic commands.

## Requirements

- Lean and Lake at the version in [`lean-toolchain`](../../lean-toolchain).
- Node.js, for the kernel check.
- Python 3.11 or later, for the scripts.
- For the compiler and std proofs, use this repository's Rust toolchain.
- The differential tests have their own reference compiler and use Anvil and, for Yul, solc.
  `python3 scripts/prepare-semantic-tools.py --plan` prints the versions they need.

## While you work

- **Build what you touched.**
  - `lake build Solcore.Core.Safety` builds one module and what it imports.
  - `lake build Solcore.Core` builds an area through its umbrella.
  - `lake build` builds the whole library, every module under `Solcore/`.
- **Expect long rebuilds after changes low in the stack.**
  - A change to Syntax, Core or TypeSystem rebuilds nearly everything above it.
  - A full build takes about half an hour on a ten-core machine.
  - Batch such changes, and build the whole library at the end.
- **Run the tests.**
  - `lake test` builds and runs the test driver `solcore-tests`
    ([`Tests/Main.lean`](../../Tests/Main.lean)).
  - [Tests](tests.md) says how the tests are organized.
- **Executables.**
  - Each case tool and runner of the differential tests is a `lean_exe` in
    [`lakefile.lean`](../../lakefile.lean).
  - `lake build <name>` builds one of them.

## Before you commit

The nested [semantic workflow](../../.github/workflows/semantic.yml) records the following
checks. GitHub runs workflows from the repository's top-level `.github/workflows/`.

```sh
node scripts/check-kernel.mjs --source-only
for test in scripts/test-semantic-*.py scripts/test-prepare-semantic-tools.py \
    scripts/test-export-rust-*.py; do
  python3 "$test"
done
git diff --check
lake build
node scripts/check-kernel.mjs
lake test
```

Use `--source-only` for the textual scan before building. The full
[kernel policy](conventions.md#proof-rules) also inspects the dependencies of built
declarations. The [project check](#proofs-in-a-contract-project) below replays the modules
of a proof project after its own build.

Keep each commit to one logical change with its verification. Do not mix an unrelated proof change
into a change to the differential harness.

## Checking std's proofs

Build the compiler at the [repository root](../../../) with `cargo build --locked -p solcore-driver`.
From `lean/`, run `lake build` and `scripts/check-std-proofs.sh`. This runs the
[proof checks](../../../scripts/check-proofs.sh) against [std's laws](../../../std/proofs/),
the ERC20 examples, the tutorial and the proof tests. Set `SOLCORE` to use another binary.
The wrapper uses this tree's std and Lean package. Pass `--clean` to require a clean checkout.
When changing the proof interface, adapt the callers in the same change.
Use `python3 scripts/standard-workspace.py --check` to compare the full-source std copy and its manifest.

## Proofs in a contract project

After a successful build, `solcore prove` runs
[`scripts/check-project-proofs.lean`](../../scripts/check-project-proofs.lean) from the
package Lake resolved. The driver supplies the absolute path of `lean/` beside the selected
std as `SOLCORE_LEAN`. To select a different package, set that variable and pass
`--allow-unpinned-solcore-lean`. The manifest must still agree and the checker must pass.
To repeat just this check after building the unmodified [template](../../../examples/template/),
run the following command from its `proofs/` directory. First export `SOLCORE_LEAN` as the
absolute path printed by the driver.

```sh
lake env lean -j1 --run "$SOLCORE_LEAN/scripts/check-project-proofs.lean" v1 Main.lean .solcore/Sol/Main.lean
```

Build and pass every project proof file and generated loader by path, including files that
nothing imports and files outside the default targets. The caller supplies the complete list.
Std's copied package supplies imports. When std itself is the root, pass its proofs and
the loader for `SolStd.Std`.

The script runs `lake query --no-build --json` once with a `:olean` target for each path.
Lake must return an up-to-date build product for every file. For example, the suffix
`Sol/Main.olean` gives the name `Sol.Main` if Lean finds that same file under that name.
Each file must have exactly one such name, and each name may occur only once. The part of
the path before that suffix is the library directory. The script rejects any unlisted
direct or transitive import whose `.olean` lies in one of these directories. It cannot
detect an omitted file that no listed module imports.

The checker reads one module at a time. Like Lean's own checker, it starts with the
`.olean` file. If `.olean.server` exists, it includes that part and looks for
`.olean.private` too. The first part lists the imports. The last available part supplies
the declarations to check and count. Keep all the parts of a `module` build together.
Without the private part the checker can miss proofs.

The checker loads the direct and transitive imports once per target and uses that
environment for both dependency checks and replay. After a successful check it releases
the imports, then the target's parts in reverse order.

For every stored theorem, including private and generated ones, the only allowed axioms
are Lean's `propext` and `Quot.sound` from `Init.Core` and `Classical.choice` from
`Init.Prelude`. The checker follows dependencies in statements, proofs and definitions,
looking up each name in the module's own declarations first, then in its imports.
It rejects dependencies marked unsafe or partial by the kernel. An unused axiom with a
fresh name is allowed. An opaque logical definition can still have a different executable
implementation. The check gives no guarantee about that implementation.

Replay checks the module's declarations against its built imports with kernel checking on.
It skips unsafe and partial declarations, but the script checks all names for clashes with
imports. Only two theorems with matching signatures can share a name. When replay reuses
an imported theorem, the script checks the local proof under another name and counts it once.
Replay checks the stored result of elaboration, so a valid proof built with
`debug.skipKernelTC` can pass. Keep the separate source and declaration checks for
`Solcore/Prove` described above.

On success the only line on standard output is `solcore-proofs-v1 N T`, where `N` counts
modules and `T` counts theorems. The first failed check stops the script with exit code 1
and a `project proofs:` diagnostic on standard error. A module failure names the module
and path. Resolution can fail before a module is known. A missing or wrong protocol version,
an empty file list or a Lean version other than 4.33.1 gives exit code 2.

`scripts/check-project.sh` runs the script on its fixture project: on the files that pass, and
on files it must refuse.

## When you touch the differential tests

- **Prepare and verify the tools.**
  - `python3 scripts/prepare-semantic-tools.py --prepare` rebuilds stale tools from the pinned
    checkouts under `.upstream/`, which Git ignores.
  - It fetches only with `--allow-network`, which a fresh checkout needs once.
  - `--verify` is a read-only readiness check.
- **Validate the corpora you changed.**
  - `Tests/scripts/test-semantic-*-corpus.py` check fixed corpora with the native tools, without an
    EVM.
  - For example, for the loop corpus:
    `python3 Tests/scripts/test-semantic-corpus.py --manifest scripts/semantic-loop-corpus.json`.
- **Check the fixtures** with `python3 scripts/semantic-fixtures.py --check`.
- **Run the other harnesses.** The semantic workflow lists only some `scripts/test-*.py` files. The other checks include
  the source-to-Rust harnesses (`test-source-*-rust.py`), which run Lean's source semantics against the
  Rust compiler.
- **Run suites.** `scripts/semantic-suite.py` runs the fixed and random suites. See
  [`scripts/SEMANTIC_CI.md`](../../scripts/SEMANTIC_CI.md) and
  [Differential testing](differential-testing.md).

## Refactoring without changing declarations

The tools in [`scripts/refactor/`](../../scripts/refactor/) check that a change moves declarations
and changes nothing else.

- **`snapshot.py take OUT.jsonl`** writes one record per constant of the built library:
  - its name and kind;
  - hashes of its type and, except for theorems, its value;
  - its flags: simp sets, instance priority, reducibility and others.

  The record notes the defining module, but `diff` ignores it. `take` refuses to run on a stale
  build.
- **`snapshot.py diff A.jsonl B.jsonl [--renames FILE]`** exits non-zero on any added, removed or
  changed declaration. Take a snapshot before the change, and require an empty diff after it.
- **`leanmerge.py`** merges and moves modules (`merge`, `move`), reports import structure
  (`graph`) and estimates name clashes (`clashes`).
- **`leansplit.py`** splits a module.
- **`lake env lean --run scripts/refactor/PrintConst.lean <Module> <Name>…`** prints the type and
  value of each named constant, which helps to read a diff.

The Python tools print their usage with `--help`. `leanmerge.py` and `leansplit.py` record each
move in `.refactor/moves.tsv`, or in the file given with `--moves`. Git ignores `.refactor/`, so
these records stay local.

Lean realizes equation lemmas lazily, so a pure move can change the module that an `.eq_1` lemma
is recorded in. That is one reason the diff ignores modules.

## Local records

- **`questions.md`** is ignored by Git. Keep local uncertainties and suspected upstream defects in
  it.
- **Confirmed regressions and public limitations** go into tracked tests and docs.
- **Temporary files.** Delete temporary proof checks and logs once their results are recorded.
- **Build outputs.** Never edit Lake's build outputs by hand.
