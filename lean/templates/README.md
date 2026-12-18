# Solcore proof project templates

Use [the SAIL project template](../../examples/template/) for `solcore prove`.
[The proof check](../../scripts/check-proofs.sh) builds the [ERC20 examples](../../examples/)
with the [Lean package](../).

`source-project/` uses stable loaders in `proofs/Sol/`. When copying the project, point the
local dependency in `proofs/lakefile.lean` at this `lean/` directory and run `lake build` in `proofs/`. `Sol/Std.lean` imports
`SolcoreSource.Published`, std checked by solcore-lean and published as `Sol.Std`;
`Sol/Main.lean` checks the project's `src/main.sol` over it and publishes it as `Sol.Main`.
