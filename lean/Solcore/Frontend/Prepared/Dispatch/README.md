# The prepared contract runtime

Use `Dispatch.Bindings.native` with the full-source member scopes and the plans from
`visibleABIPlans`. `surface` gives the contract row and its source-ordered external
ABI. `publicNames` lists identities across the requested contracts in section order.
A written private `main` supplies the effective entry directly.

Install the heads from `marker` and `runtimeSignature` before checking their bodies.
`runtimeBody` passes each method callback, followed by the fallback, to instance
selection in the caller's visible catalog. The emitted `RunContract.exec` call uses
std's calldata and payment checks.
`abiPosition` retains individual argument and result boundaries. A tuple in one
such position reports `tupleABI` until the pinned std supplies its adapter.

Run `python3 scripts/check-dispatch.py` with `SOLCORE` set to the pinned compiler.
The comparison checks the generated fragment with std and the written callbacks
held fixed, then executes both entries from the same initial state.
