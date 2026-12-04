# Solcore proof project

Copy `project/` to your project and set `proofs/lakefile.toml`'s `path` relative to
`proofs/`. Use the Lean toolchain pinned by that solcore-lean checkout and a compiler
with matching std. With a compiler that emits the project loader format, run
`solcore prove` from the project root to generate `proofs/.solcore/Sol/` and build
`proofs/Main.lean`. After changing Lean proofs alone, run `lake build` in `proofs/`.
