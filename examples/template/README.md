# Proof project template

1. Copy this directory to start a project.
2. In `proofs/lakefile.toml`, set the `solcore-lean` path to your solcore-lean checkout,
   relative to `proofs/`. `proofs/lean-toolchain` must be the compiler's
   `std/proofs/lean-toolchain`; `solcore prove` checks it.
3. Run `solcore prove` from the project root.

`solcore prove` writes the project's loaders to `proofs/.solcore/Sol/`, copies the compiler's
`std/proofs` to `proofs/.solcore/StdProofs/` (std's loader and laws), and runs `lake build`.
The first build of `StdProofs` takes a minute or two. After changing only Lean proofs, run
`lake build` in `proofs/`.

For each library in `solcore.toml`'s `[libraries]`, add its module (`Sol.<Name>`) to the
`Sol` library's `globs`; `solcore prove` names a missing one.
