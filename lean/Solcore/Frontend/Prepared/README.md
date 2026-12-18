# Prepared source declarations

`Prepared.prepareModule` gives a parsed module stable keys, source origins and
ordered heads before name resolution. `Dispatch.withAdapters` puts a dispatch
adapter before each contract's runtime for every public method with a tuple or
`()` argument or result. `Module.withGenerics` adds eligible `Generic` method
plans under the ADT's binders. `Module.withDerivedAbi` adds the ABI
implementations the compiler derives beside them; `DerivedAbi.impl` writes each
one as syntax for the ordinary checker. Apply the three, in that order, wherever
declaration IDs are taken from the prepared module. `Module.checkBodies` visits the written
and generated obligations, each derived ABI implementation's methods included. The full-source
checks take the derived implementations into the program (`FullSource.Derived.derived`) and check
their bodies with the written ones.

In the full-source profile, call `Contract.surface` on the workspace environment
for each contract. Pass that scope's signatures to `Surface.checkMembers`,
or use `Contract.check` for a standalone strict check. `Module.checkWritten`
also uses the overlay in this profile. `Surface.publicSignatures` gives the
publisher qualified member names with the same declaration IDs.

A contract without a written `main` has a generated runtime among its members.
Its body is the dispatcher, checked by `Contract.checkDispatcher`: each public
position's external ABI, the dispatch name types' `SigString` implementations,
and the `RunContract.exec` goal over the method descriptors, selected in the
contract's catalog.

Field references call `StorageSize.size` on the right-nested prefix ending in
unit. Indexed writes bind the computed place once. The constructor checks
initializer assignments in field order in contract scope, then checks its
written body with its parameters in scope. Each initializer root retains its
field's source origin. Mapping initializers are rejected after alias resolution.

The contract head carries the effective runtime key. A zero-argument `main`
is the runtime at either visibility. `Module.publicMembers` independently lists
the written public methods, including a public runtime. At both visibilities
each public method or fallback beside the runtime is diagnosed at its source.

From `lean/`, run `bash scripts/check-prepared.sh` for declaration plans.
`python3 Tests/ContractMembers/compare.py` compares member bodies and whole-state observations
and prints any remaining refusals. Both commands use `target/debug/solcore` under `SOLCORE_RS`
(default `..`). Set `SOLCORE` to select a different executable.
