# Proof project template

1. Copy this directory to start a project. The tutorial [`docs/proving.md`](../../docs/proving.md)
   walks through one.
2. Set `SOLCORE_LEAN` to your solcore-lean checkout (an absolute path), at the commit in the
   compiler's `std/proofs/solcore-lean.commit`. `proofs/lean-toolchain` must be the compiler's
   `std/proofs/lean-toolchain`. `solcore prove` checks both: it fails unless the checkout is a
   clean git checkout at that commit, or `--allow-unpinned-solcore-lean` is given.
3. Run `solcore prove` from the project root.

`solcore prove` writes the project's loaders to `proofs/.solcore/Sol/`, copies the compiler's
`std/proofs` to `proofs/.solcore/StdProofs/` (std's loader `SolStd.Std` and std's laws), and
runs `lake build`. The first build of `StdProofs` takes a while. After changing only Lean
proofs, run `lake build` in `proofs/`.

Put your proofs in `proofs/Main.lean` and under `proofs/Main/`: `solcore prove` fails, naming
the file, when Lake did not check a `.lean` file of `proofs/` (outside `.lake` and `.solcore`),
and Lake knows only the modules of the lakefile's libraries.
