import Solcore.Frontend.StandardWorkspace.Command
import Solcore.Prove.Load.SourcePrelude
import Solcore.Prove.Load.SourcePrelude.Native

open Lean Elab Command Solcore.Frontend.StandardWorkspace

-- An independent small prefix exercises the successful checker-to-publisher boundary.
-- The full-source prelude's `Str` takes std's `string`.
run_cmd do
  let sources := [⟨"std.sol", "pragma solcore; export { id, string }; enum string {} \
    function id(x: word) returns (word) {return x;} "⟩]
  let standard ← IO.ofExcept ((prepareStandard sources).mapError reprStr)
  modifyEnv fun env => standardLibraries.addEntry env standard

solcore_check_source_std

-- Published over the source prelude, as `SolcoreSource.Published` publishes the shipped std, so
-- the template's `solcore_publish_project_source` publishes the project over it.
solcore_load_source_prelude Sol.Prelude
solcore_publish_source_std Sol.Std
