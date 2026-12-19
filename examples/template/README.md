# Proof project template

1. Copy this directory to start a project. The tutorial [`docs/proving.md`](../../docs/proving.md)
   walks through one.
2. Set `SOLCORE_LEAN` to the absolute path of a clean solcore-lean checkout at the commit in
   the compiler's `std/proofs/solcore-lean.commit`. Match `proofs/lean-toolchain` to the
   compiler's `std/proofs/lean-toolchain`. With `--allow-unpinned-solcore-lean` you can use
   another checkout, but its `scripts/check-project-proofs.lean` must still pass.
3. Run `solcore prove` from the project root.

`solcore prove` writes the project's loaders to `proofs/.solcore/Sol/`, copies the compiler's
`std/proofs` to `proofs/.solcore/StdProofs/` (std's loader `SolStd.Std` and std's laws), and
runs `lake build`. The first build of `StdProofs` takes a while. You can use `lake build` in
`proofs/` while editing. Run `solcore prove` again for the full check. It replays the project's
modules and loaders through Lean's kernel and fails if a project theorem depends on an axiom
other than `propext`, `Classical.choice` or `Quot.sound`.

Put your proofs in `proofs/Main.lean` and under `proofs/Main/` so they belong to the lakefile's
`Main` library. Even a proof file that nothing imports must build and pass the check.
`solcore prove --no-build` writes the files without running Lake or the proof check.
