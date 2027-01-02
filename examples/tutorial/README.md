# Tutorial example

The project [`docs/proving.md`](../../docs/proving.md) walks through: `Vault`, a capped deposit
box (`src/main.sol`), with laws and results of each method (`proofs/Vault/Methods.lean`), an
invariant over `deposit` and `withdraw` by any caller that the constructor's body establishes
(`proofs/Vault/Invariant.lean`), entry theorems (`proofs/Vault/Entry.lean`) and the withdrawal's
outcomes from `solcore_outcomes` (`proofs/Vault/Outcomes.lean`). `proofs/Vault/Calls.lean` proves
that the total stays within the cap through any number of calls.

Run `solcore prove` here to check the project with [the Lean library](../../lean/) beside std.
[The proof check](../../scripts/check-proofs.sh) builds it from a clean copy and checks that the tutorial quotes it
exactly: change the two together.
