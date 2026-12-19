# Comparing source programs

Run these commands from `lean/`. `SOLCORE_RS` defaults to the [repository root](../../../).
`SOLCORE` overrides that directory's `target/debug/solcore`. The SAIL writer uses `std/` there
unless `--std-root` selects another directory. The std survey and native profiles that load
std sources use the same snapshot. The default `compiler` profile uses builtins.
`--replay` uses the recorded snapshot regardless of `--std-root`.

```sh
python3 scripts/producer-comparison/run.py --structure-std
python3 scripts/producer-comparison/run.py --check-observer
python3 scripts/producer-comparison/run.py --project path/to/src --source-entry main.sol
python3 scripts/producer-comparison/run.py
python3 scripts/producer-comparison/run.py --case dirty-word
python3 scripts/producer-comparison/run.py --replay .lake/producer-comparison/plant-storage.json
```

The structural command writes a body ledger and prints summaries by file and difference.
It compares qualified identities, typed graph edges, form operands, types, binders and ordered
requirements. Its named normalization erases source spans and numbers occurrences by a
deterministic traversal of the roots. The tag summary is a separate measure. The std survey
checks bodies under the heads the compiler profile can form. Project runs use the whole
native checker and the ordinary SAIL reader. Projects default to the compiler's builtin
profile. Use `--native-profile reachableStd` to supply the snapshot's std sources to the
existing reach-pruned loader. The `fullSource` profile also checks written bodies and
elaborates missing singleton initializers in both producers. Cases select a profile
with `nativeProfile`.

The `fullSourceBodies` test profile uses the full-source body checker, starting at the project
and following its source declarations and solved dictionaries through std's formable headers.
The operator and place cases are in `corpus/operators/cases.json`.

A case specifies its source directory, source entry, qualified function, type arguments,
ordered evidence, value arguments and initial frame. Calldata belongs to the frame.
The optional `seconds` budget bounds each execution worker. The seed identifies
the supplied concrete inputs. A replay carries the original source bytes, digests, inputs,
document identities and both observations. See [the corpus](corpus/cases.json) for examples.

State maps are recorded as changes from the common initial frame. The observer walks
recognized native update closures to their initial functions and reads values through the
final functions. Unknown representations produce an inconclusive result. `sailControl`
deliberately changes the frame after execution to test the observer. The theorem
`Solcore.Prove.Comparison.wholeState` gives the extensional criterion for comparing
complete footprints.

Written-body checks use the full-source profile and compare compiler diagnostics before
specialization. The fixture check compares primary and related byte ranges. Its ledger
records whether a body reached inference, final validation or only the written-source check.
A writer can accept the source and omit an individual SAIL body.

```sh
python3 scripts/producer-comparison/check-source-bodies.py
python3 scripts/producer-comparison/check-source-bodies.py --std
python3 scripts/producer-comparison/check-source-bodies.py --goldens
python3 scripts/producer-comparison/run.py --case-file Tests/ProducerComparison/corpus/source-checks/cases.json
python3 scripts/producer-comparison/run.py --case-file Tests/ProducerComparison/corpus/assembly-names/cases.json
```

The golden check compares each loaded body's assembly trees and captures across
profiles. The assembly cases record the upstream runtime expectation alongside
each producer's execution or the stage that stopped it.
