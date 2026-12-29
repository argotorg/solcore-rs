# Solcore proof project

1. Start a project with `solcore new my-project` or run `solcore init` in an existing directory.
2. Use Lean and Lake at the version in `proofs/lean-toolchain`.
   Keep the Lean library in `lean/` beside std.
3. Run `solcore prove` from the project root.

`solcore prove` writes the project's loaders to `proofs/.solcore/Sol/`, copies the compiler's
`std/proofs` to `proofs/.solcore/StdProofs/` (std's loader `SolStd.Std` and std's laws), and
runs `lake build`. With a native archive and the pinned toolchain installed, the first check
usually takes well under a minute. From a clean source checkout, allow about twenty minutes
to build the Lean library and std's proofs. For direct `lake build` in
`proofs/`, pass the absolute path printed by `solcore prove` as `SOLCORE_LEAN`.
If `proofs/lake-manifest.json` names a different path, remove it and rerun `solcore prove`.

Run `solcore prove` again for the full check. It replays the project's
modules and loaders through Lean's kernel and fails if a project theorem depends on an axiom
other than `propext`, `Classical.choice` or `Quot.sound`.

Put your proofs in `proofs/Main.lean` and under `proofs/Main/` so they belong to the lakefile's
`Main` library. Even a proof file that nothing imports must build and pass the check.
Keep the directory `proofs/Main/` while it is empty: Lake reads it to list the library's modules.
`solcore prove --no-build` writes the files without running Lake or the proof check.
