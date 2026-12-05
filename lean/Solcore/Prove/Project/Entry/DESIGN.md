# Runtime dispatch

Import `Solcore.Prove.Project.Entry` and use
`solcore_prepare_entry Sol.Main.main.MiniERC20.contract as ERC20`.
`ERC20.certificate` relates the loaded runtime to an ordered list of methods.
Each row carries the actual descriptor, global callback, selected `ExecMethod`
body and closed dictionary. Signature leaves and products prove the selector
at that specialization. The command handles unit, address, uint256, bool and
their right-associated products in argument signatures.

`Certificate.hit` takes a row position and its four calldata bytes. It rules
out every earlier row and lifts a terminal law for the selected method from
`enter s` to the runtime. The command specializes this law at each position, for example
`ERC20.Methods.approve.selected`. `Certificate.miss` delegates short or unmatched
calldata to the fallback. Both take a calldata length representable by an EVM
word. Each method’s `from_doExec` accepts a terminal law at its actual ABI call
and takes a zero-value premise for a nonpayable method. `Certificate.frame` and
`Certificate.revertsExact` in `Project.Entry.Observation` use the loaded fault
catalog to lift the witnessed runtime revert to every derivation.

The fallback callback is checked against the metadata field when present,
then the source function named `fallback`, then std's default. This also
covers a writer that records a user fallback only in the typed runtime and
source-function table.

Import `Solcore.Prove.Project.Entry.Command` to lift a prepared method theorem.

```lean
solcore_entry_frame approve_returns using approve_framed
solcore_entry ERC20["approve"] using approve_returns as approve_entry
-- In a handwritten entry theorem
--   by solcore_dispatch ERC20["approve"] using approve_returns
```

The frame equation preserves incoming source cells across the callback. The command
checks the callback against the certified row, specializes the method at `entryMemory s`,
and uses the loaded fault catalog for every-run agreement. The statement keeps the
method hypotheses and adds exact ABI calldata, zero value for nonpayable methods and
a 160-bit bound per address argument. Success specifies the encoded bytes and the full
post-encoding EVM state. Revert specifies the exact bytes.

The checked input/output shapes are `() → uint256`, `() → address`, `uint256 → ()`,
`address → ()`, `(address, uint256) → bool` and `(address, address, uint256) → bool`.
Use `solcore_entry_premise` for a lemma transporting a method premise across the memory
guard, and `solcore_entry_memory` for free-pointer simplifications. If room cannot be
derived from the callback’s final state, the generated theorem takes `OutputSpace`
there (32 bytes for unit, 64 for a word).
