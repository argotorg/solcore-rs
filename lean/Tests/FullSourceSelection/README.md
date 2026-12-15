The fixtures use the full-source signatures and evidence resolver. The extension checks
the dependency first and reuses its method definitions. Its retained native header and
the SAIL document's given select different implementations for the same call.

With `SOLCORE` set to the built compiler, run `python3 scripts/producer-comparison/run.py --case-file Tests/FullSourceSelection/cases.json`
to compare the executions. `python3 Tests/FullSourceSelection/check_rows.py` checks the
evidence rows emitted by the writer. `lake env lean --run Tests/FullSourceSelection/Survey.lean`
prints one JSON row per header error or std body. Add `--ordinary` for the ordinary body checker.
