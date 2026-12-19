# Tutorial example

The project [`docs/proving.md`](../../docs/proving.md) walks through: `Vault`, a capped deposit
box (`src/main.sol`), with each method's outcomes (`proofs/Vault/Methods.lean`), an invariant over
`deposit` and `withdraw` (`proofs/Vault/Invariant.lean`) and entry theorems
(`proofs/Vault/Entry.lean`).

Run `solcore prove` here with the checkout's compiler. It selects [the Lean package](../../lean/).
[The proof check](../../scripts/check-proofs.sh) builds it from a clean copy and checks that the tutorial quotes it
exactly: change the two together.
