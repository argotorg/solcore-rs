# The prepared contract runtime

Use `Dispatch.Bindings.native` with the full-source member scopes and the plans from
`visibleABIPlans`. `surface` gives the contract row and its source-ordered external
ABI. `publicNames` lists identities across the requested contracts in section order.
A written private `main` supplies the effective entry directly.

Install the heads from `marker` and `runtimeSignature` before checking their
bodies. `runtimeBody` passes each method callback, followed by the fallback, to
instance selection in the caller's visible catalog. A method with an adapter is
passed as its adapter, whose tuple and `()` positions are `TupleValue<t>`. The
adapter's body names `TupleValue`, so the contract's module must see std's under
that name. The emitted `RunContract.exec` call uses std's calldata and payment
checks. `abiPosition` retains individual argument and result boundaries and gives
each one the Rust compiler's signature text and JSON ABI entry. A tuple is an ABI
tuple whose last element continues its fields, `TupleValue<t>` publishes the fields
of `t`, and a data type with derived ABI evidence is spelled as `MethodFields`
spells it, as one tuple when it has a single constructor.

Run `python3 scripts/check-dispatch.py` from `lean/`. Set `SOLCORE` to override `../target/debug/solcore`.
The comparison checks the generated fragment with std and the written callbacks
held fixed, then executes both entries from the same initial state.
