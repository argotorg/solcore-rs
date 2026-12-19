# Full-source workspace

`SolcoreSource.Std` reads `std/` against `StandardWorkspace.manifest`. Its
`.olean` caches the parsed modules and their resolved export interfaces. To
use an external copy, set `SOLCORE_SOURCE_STD_ROOT` when running Lake. Paths are
absolute or relative to the solcore-lean package root. The same manifest authenticates both copies.

The `.sol` files in `std/` are a snapshot of [the compiler's std](../../std/). From `lean/`,
`python3 scripts/standard-workspace.py --check` compares both the snapshot and its manifest
with the compiler's working tree. Even a comment edit changes a file's digest.
Use `--write` to refresh them together, or `--commit REV` to read a committed version.

`SolcoreSource.Checked` checks that std on its own in the full-source profile,
entered at its root module `std` (`FullSourceChecking.checkEnvironment`), and keeps
the checked program in `StandardWorkspace.checkedStandards`. It is a library of its
own (`SolcoreSourceChecked`): it reads std only through `SolcoreSource.Std`'s module
file, so it is checked again only when that file, the checker or the plugin changes.

`SolcoreSource.Published` (library `SolcoreSourcePublished`) publishes the source prelude as
`Sol.Prelude` and that checked std as `Sol.Std` for proofs, without checking std again.

The source-project template imports `SolcoreSource.Published` and runs
`solcore_load_project_source` with the `sourceChecker` Lake plugin, then
`solcore_publish_project_source`, which publishes the checked project as proof constants over
`Sol.Std`. Relative paths
and raw file contents participate in Lake's dependency trace. The command adds the
project's modules after std's, forms the project's headers after std's catalog,
adds what the project's modules derive (dispatch name types and `Generic`
implementations), and checks the project's bodies and contract members only
(`FullSourceChecking.checkProject`). It keeps the project's part, with its checked
contracts and the source files it read, in `StandardWorkspace.checkedProjects`;
`StandardWorkspace.checkedProject?` reads the whole checked program. std's files as
read are `Standard.sources` (`StandardWorkspace.importedStandard?`). Checking publishes
no proof constants; publishing is the second command's.
