import SolStd.Std
import Solcore.Prove.Determinism.Checks

/-! What a file needs to lift a law's `Returns` or `Reverts` to every run of the body from std's
entry (`Returns.atEntry`, `Reverts.atEntryExact`), the `_every` theorems. `open AtEntry` gives:

- the form admission that admits faults (`FormAdmission.withFaults`), as a scoped instance;
- `std`, the loaded std program, as a scoped notation;
- `catalog`, std's fault catalog.

Several files declare these locally (`local instance …Admission`, `local notation "std"`,
`private abbrev catalog`); a file opens `AtEntry` when it drops its own. -/

namespace Solcore.Prove.StdLaws.AtEntry
open Determinism

scoped instance stdAdmission : FormAdmission := .withFaults

scoped notation "std" => Sol.Std.program

/-- std's fault catalog, which `Returns.atEntry` and `Reverts.atEntryExact` take. -/
abbrev catalog := Sol.Std.faultCatalog

end Solcore.Prove.StdLaws.AtEntry
