# Tutorial example

The project [`docs/proving.md`](../../docs/proving.md) walks through: `Vault`, a capped deposit
box (`src/main.sol`), with each method's outcomes (`proofs/Vault/Methods.lean`), an invariant over
`deposit` and `withdraw` (`proofs/Vault/Invariant.lean`) and entry theorems
(`proofs/Vault/Entry.lean`).

From this directory, with `SOLCORE_LEAN` naming your solcore-lean checkout, run `solcore prove`.
`scripts/check-proofs.sh` builds it from a clean copy and checks that the tutorial quotes it
exactly: change the two together.
