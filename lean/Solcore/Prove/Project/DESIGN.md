# Building a project's proofs

`solcore prove` writes a K document and a Lean module for each library under
`proofs/.solcore/Sol/`. For the fixture, it writes `Std.lean` and `Main.lean` as follows.

```lean
import Solcore.Prove.Project.Load
import Solcore.Prove.Std

solcore_check_std hash "cace2bc8913dd7f2192549cd1f656987347e9acba551463d421f322c790ac0f0"
```

```lean
import Solcore.Prove.Project.Load
import Sol.Std

solcore_load_project Sol.Main from "main.k.json" hash "1a8fe76be806f3e7fd93ca02e6a713a6ec7d0554314ab76b4ba4e5f2245c3dbe"
```

For another library, substitute its module segment, document filename and hash,
and import `Sol.<Dependency>` when the document has a dependency. For zero
dependencies, omit that import. `Solcore.Prove.Project.Load` brings in the
prelude and wraps the ordinary loader with regeneration guidance. The ordinary
loader checks the document's format and hash and the dependency's name and hash.
It accepts at most one dependency.

`solcore_check_std` reads the hash of `Sol.Std` in the loader's imported `libraries`
extension and reports both hashes on mismatch. It never reads the project's
`std.k.json` or registers a second std. `Solcore.Prove.Std` is the stable module
for the shipped std and its future laws. For now it imports the load-only test
module `Solcore.Prove.Load.Test.Std`. After LOAD lands, move the std document to
`Solcore/Prove/Std/std.k.json` and its load to `Solcore/Prove/Std.lean`, then have
the loader tests import `Solcore.Prove.Std`. The generated imports stay the same.

The PoC `proofs/lakefile.toml` has a local `[[require]]` on `solcore-lean`, with
`path` relative to `proofs/`. The `Main` library owns the user's `Main.lean` in
`proofs/`. A separate `Sol` library uses `srcDir = ".solcore"` and `globs = ["Sol.+"]`
so all generated modules are importable without a `Sol.lean` root. Both are default
targets so even a generated module the proofs never import is checked. The
project's `lean-toolchain` matches solcore-lean's `leanprover/lean4:v4.33.1` pin.

A new document hash changes its generated `.lean` text, so Lake rebuilds that
module and its importers. Updating `src/main.sol` alone leaves Lake's inputs
unchanged until `solcore prove` regenerates them. Direct JSON edits are invisible
to Lake, and an edited body with its original header can pass the loader's hash
comparison even on a fresh build. The generator's existing byte comparison
repairs stray edits on regeneration. For a standalone check, compare a digest
of the entire JSON file on each build as a tracked input or preflight. Checking
only the JSON header cannot catch body edits. This PoC leaves that check out.
