# Full-source workspace

`SolcoreSource.Std` reads `std/` against `StandardWorkspace.manifest`. Its
`.olean` caches the parsed modules and their resolved export interfaces. To
use an external copy, set `SOLCORE_SOURCE_STD_ROOT` when running Lake. Paths are
absolute or relative to the solcore-lean package root. The same manifest authenticates both copies.

`std/` is solcore-rs's `std` at the commit `scripts/std-proofs.commit` names, byte for byte:
`SOLCORE_RS=<solcore-rs checkout> scripts/standard-workspace.py --write` copies it and regenerates
the manifest after that commit moves, and the script without `--write` checks the copy.

The source-project template runs `solcore_load_project_source` with the
`sourceChecker` Lake plugin. Relative paths and raw file contents participate in
Lake's dependency trace. The loader retains successful native checker results in
`StandardWorkspace.checkedProjects`. Full std currently reaches the checker's
signature diagnostics. Checking a project suffix against an already checked std
and publishing proof constants remain integration work.
