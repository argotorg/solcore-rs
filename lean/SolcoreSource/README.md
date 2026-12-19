# Full-source workspace

`SolcoreSource.Std` reads [std](../../std/) from `../std` relative to `lean/`.
Set `SOLCORE_SOURCE_STD_ROOT` to an absolute path or a path relative to `lean/`
to load another std. Lake tracks each `.sol` file by relative path and contents.
Both the loader and Lake skip `proofs/` and directories whose names start with a dot.
The loader reads files in path order and caches parsed modules and resolved export
interfaces in `SolcoreSource.Std`'s `.olean`.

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
