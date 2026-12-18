# Building a project's proofs

`solcore prove` writes a SAIL document and a Lean module for each reachable project library
under `proofs/.solcore/Sol/`. The project's copy of [`std/proofs`](../../../../std/proofs)
holds std's document and loader in `proofs/.solcore/StdProofs/.solcore/SolStd/` as
`std.sail.json` and `Std.lean`.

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
[The local project check](../../../scripts/check-project.sh) exercises both the loader and the
[project proof checker](../../../scripts/check-project-proofs.lean) over the tactic tests'
fixture library. After Lake builds the files, the driver passes the project's proof files
and generated loaders to that checker. The copied std package supplies imports. Run
`solcore prove` in std to check its own theorems and replay its modules.

Changing a contract source alone leaves Lake's inputs unchanged until `solcore prove`
regenerates the documents and loaders. The template and std lakefiles declare the JSON
documents as inputs of their loader libraries. When the loader reads a document, it compares
the header hash with the one in the generated Lean file and
[recomputes the digest](../Load/Digest.lean) over the document without its `hash` member.
This catches a changed body under an old hash. Someone who changes both the document and
the loader can supply a new hash, so the check cannot establish who wrote the document.
