# Prepared source declarations

Import `Solcore.Frontend.Prepared` and call `Prepared.prepareModule` on a parsed
`ProgramModule`. The result keeps the written file, an ordered table of heads,
and source anchors. A generated reference looks up its `Key` in this table.
`Module.declarationId?` assigns native identities before body resolution.

`FieldPlace.offsetType` forms the argument of `StorageSize.size` in the field's
defining scope. Once the type and impl signatures are resolved, call
`Module.withGenerics` with the prelude sum identity. The generated method plans
use declaration-owned parameters and ordered match arms. `Module.checkBodies`
visits the source and generated body obligations in that complete environment.
`Module.checkWritten` runs the native checker on an ordinary function, fallback,
or explicit initializer whose syntax the checker supports.

Executable field operations, runtime dispatch and deployment consume the body
recipes in later elaboration. A field initializer and a contract-local runtime
`main` have distinct pending-decision diagnostics.

After building the module, run `python3 Tests/Prepared/compare.py` with
`SOLCORE` pointing to the checkout's driver under `target/debug`. The test
reads the original source and compares the plans with the checked-in SAIL
documents.
