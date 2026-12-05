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
