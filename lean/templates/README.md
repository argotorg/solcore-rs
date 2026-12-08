# Solcore proof project templates

The template for a project over `solcore prove`'s SAIL documents is in solcore-rs:
`examples/template`, beside the two ERC20 projects in `examples/`. solcore-rs's
`scripts/check-proofs.sh` builds them against a solcore-lean checkout.

`source-project/` uses stable loaders in `proofs/Sol/`. Set the local dependency in
`proofs/lakefile.lean` and run `lake build` in `proofs/`. The native checker resolves
the shipped std interfaces and currently reports signature errors on full std.
