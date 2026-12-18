# Building a project's proofs

`solcore prove` writes a SAIL document and a Lean module for each library of the project
under `proofs/.solcore/Sol/`. std's own document and loader are in the project's copy of
[`std/proofs`](../../../../std/proofs), `proofs/.solcore/StdProofs/`, as `SolStd/Std.lean`.

```lean
import Solcore.Prove.Project.Load

solcore_load_project Sol.Std from "std.sail.json" hash "…"
```

```lean
import Solcore.Prove.Project.Load
import SolStd.Std

solcore_load_project Sol.Main from "main.sail.json" hash "…"
```

A library's loader imports its one dependency's loader, `SolStd.Std` for std and
`Sol.<Dependency>` otherwise; with no dependency it imports none.
`Solcore.Prove.Project.Load` brings in the prelude and wraps the ordinary loader with
regeneration guidance. The ordinary loader checks the document's format and hash and the
dependency's name and hash. It accepts at most one dependency.

`solcore_load_project` states `<NS>.faultCatalog` for an admitted program.
A refusal leaves the program available and reports the first failing body and
form. Replay the diagnostic with `#solcore_admission Sol.Main`. For a custom
source layout, use `#solcore_admission Sol.Main from "../src"` with the root
of the reported library's source files, relative to the Lean file.

The project's lakefile requires `solcore-lean` and `StdProofs`. Its `Sol` library uses
`srcDir = ".solcore"` and `globs = ["Sol.+"]`, so every generated module is importable
without a `Sol.lean` root. For the files and their checks, see
[`examples/template`](../../../../examples/template), [`crates/driver/src/prove.rs`](../../../../crates/driver/src/prove.rs) and [`scripts/check-proofs.sh`](../../../../scripts/check-proofs.sh).
[The local project check](../../../scripts/check-project.sh) exercises the loader over the tactic tests' fixture
library.

A new document hash changes its generated `.lean` text, so Lake rebuilds that
module and its importers. Updating `src/main.sol` alone leaves Lake's inputs
unchanged until `solcore prove` regenerates them. Direct JSON edits are invisible
to Lake, and an edited body with its original header can pass the loader's hash
comparison even on a fresh build. The generator's existing byte comparison
repairs stray edits on regeneration. For a standalone check, compare a digest
of the entire JSON file on each build as a tracked input or preflight. Checking
only the JSON header cannot catch body edits. The loader does not make that check.
