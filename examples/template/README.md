# Proof project template

1. Copy this directory to start a project. The tutorial [`docs/proving.md`](../../docs/proving.md)
   walks through one.
2. Set `SOLCORE_LEAN` to your solcore-lean checkout (an absolute path), at the commit in the
   compiler's `std/proofs/solcore-lean.commit`. `proofs/lean-toolchain` must be the compiler's
   `std/proofs/lean-toolchain`; `solcore prove` checks it.
3. Run `solcore prove` from the project root.

`solcore prove` writes the project's loaders to `proofs/.solcore/Sol/`, copies the compiler's
`std/proofs` to `proofs/.solcore/StdProofs/` (std's loader `SolStd.Std` and std's laws), and
runs `lake build`. The first build of `StdProofs` takes a while. After changing only Lean
proofs, run `lake build` in `proofs/`.
