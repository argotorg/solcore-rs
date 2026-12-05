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
or explicit constructor with an empty generated prefix.

`Body.initializer` orders the field assignments before the optional constructor
body. Resolve each field type, then use `FieldAssignment.assignment` to obtain
the ordinary assignment, its origin, its field-reference key and its contract
scope. A whole-mapping initializer stops at preparation or type resolution.
Executable stores and deployment consume these recipes in later elaboration.

`Head.contract` carries the effective runtime key. A private zero-argument
`main` supplies the runtime. A public method or fallback beside it produces
a diagnostic at that member with a secondary location at `main`. A public
`main` by itself awaits a decision on its method row.

Run `bash scripts/check-prepared.sh` with `SOLCORE` pointing to the checkout's
driver under `target/debug` to compare the plans with the SAIL documents.
