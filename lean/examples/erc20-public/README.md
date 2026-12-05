# Public MiniERC20 proofs

This variant of [the upstream example](../erc20) also exposes `mint`, `transferFrom`
and `approve` through the runtime dispatcher. Run `solcore prove` here with a compiler
whose std matches this checkout. Import `Main` for the method and every-run theorems.

The project carries its own copy of the method proofs so it builds independently
against its own `Sol.Main`. [The proof check](../../scripts/check-poc.sh) compares the proof sources across
both projects. [Surface.lean](proofs/Main/Surface.lean) checks the public ABI and runtime entry.

Import `Main.Entry` for `MiniERC20.ERC20.certificate` and `Main.EntryGuards` for the
every-run revert theorems for missed selectors, payment, truncated heads, and dirty addresses.
