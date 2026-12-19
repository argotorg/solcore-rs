# Proof project template

1. Copy this directory to start a project. The tutorial [`docs/proving.md`](../../docs/proving.md)
   walks through one.
2. Use [the Lean package](../../lean/) beside the compiler's [std](../../std/).
   Match `proofs/lean-toolchain` to `std/proofs/lean-toolchain`.
3. Run `solcore prove` from the project root.

`solcore prove` writes the project's loaders to `proofs/.solcore/Sol/`, copies the compiler's
`std/proofs` to `proofs/.solcore/StdProofs/` (std's loader `SolStd.Std` and std's laws), and
runs `lake build`. The first build of `StdProofs` takes a while. For direct `lake build` in a
copied project's `proofs/`, set `SOLCORE_LEAN` to the absolute path of the same package.

To use a different package, set `SOLCORE_LEAN` and pass `--allow-unpinned-solcore-lean`.
If `proofs/lake-manifest.json` still names the old path, remove that generated file.
The resolved package's `scripts/check-project-proofs.lean` must still pass.

Run `solcore prove` again for the full check. It replays the project's
modules and loaders through Lean's kernel and fails if a project theorem depends on an axiom
other than `propext`, `Classical.choice` or `Quot.sound`.

Put your proofs in `proofs/Main.lean` and under `proofs/Main/` so they belong to the lakefile's
`Main` library. Even a proof file that nothing imports must build and pass the check.
Keep the directory `proofs/Main/` while it is empty: Lake reads it to list the library's modules.
`solcore prove --no-build` writes the files without running Lake or the proof check.
