# Runtime dispatch

`Prepare.lean` is the generic part of preparing a contract's runtime entry. From a loaded
contract it recovers a prepared method's selected definition, specialization and callee
dictionary (`selected`, `directCall`), prepares that body (`prepare`), and reconstructs the
constructor argument at the runtime's call of the entry trait's `exec` (`rootArgument`, which
takes the trait's id).

The entry certificate and its commands (`solcore_prepare_entry`, `solcore_entry`,
`solcore_dispatch` and the others) are std's and use std's ABI laws. They are in
[`std/proofs/StdProofs/Entry*`](../../../../../std/proofs/StdProofs/Entry).
