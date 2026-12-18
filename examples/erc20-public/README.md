# Public MiniERC20 proofs

This variant of [the upstream example](../erc20) also exposes `mint`, `transferFrom`
and `approve` through the runtime dispatcher. Run `solcore prove` here with this
checkout's compiler and [Lean package](../../lean/). Import `Main` for the method and every-run
theorems.

The project carries its own copy of the method proofs so it builds independently
against its own `Sol.Main`. [The proof check](../../scripts/check-proofs.sh) compares the proof sources across
both projects. [Surface.lean](proofs/Main/Surface.lean) checks the public ABI and runtime entry.

Import `Main.Entry` for `MiniERC20.ERC20.certificate` and `Main.EntryGuards` for the
every-run revert theorems for missed selectors, payment, truncated heads, and dirty addresses.

Import `Main.Runtime` for the every-run theorems at the public runtime entry.
They cover approve, mint, both successful transfers, the insufficient-balance revert
and run. With exact ABI calldata and zero call value, each successful theorem gives
the return bytes and the method’s storage and scratch state after the ABI output writes.
[Runtime.lean](proofs/Main/Runtime.lean) shows how to lift a method proof with `solcore_entry`.
