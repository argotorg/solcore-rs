The fixtures use the full-source signatures and evidence resolver. The extension checks
the dependency first and reuses its method definitions. The native method's retained
header conflicts with the caller's evidence for the same goal, so method selection
fails. The document takes the header from the caller's premises and returns true.
The direct calls to via supply conflicting evidence in both orders. The native
evaluator refuses either order, and the reader rejects the repeated assumption.

From `lean/`, using `../target/debug/solcore` or the binary in `SOLCORE`, run `python3 scripts/producer-comparison/run.py --case-file Tests/FullSourceSelection/cases.json`
to compare the executions. `python3 Tests/FullSourceSelection/check_rows.py` checks the
evidence rows emitted by the writer. `lake env lean --run Tests/FullSourceSelection/Survey.lean`
prints one JSON row per header error or std body. Add `--ordinary` for the ordinary body checker.
