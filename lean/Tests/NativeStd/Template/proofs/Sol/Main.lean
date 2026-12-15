import Tests.NativeStd.Std

/-! The source template's project (`src/main.sol`, as `templates/source-project/src`), checked
after the checked std by `solcore_load_project_source` and published as `Sol.Main` over the
natively published `Sol.Std`.

Not in the default build. After `Tests/NativeStd/Std.lean`, run from the repository root:

```
mkdir -p .lake/native-std/Tests/NativeStd/Template/proofs/Sol
LEAN_PATH=.lake/native-std:$(lake env printenv LEAN_PATH) lake env lean \
  --load-dynlib=.lake/build/sourceChecker/solcore_x2dlean_Solcore_Frontend_StandardWorkspace_Command.dylib \
  -o .lake/native-std/Tests/NativeStd/Template/proofs/Sol/Main.olean Tests/NativeStd/Template/proofs/Sol/Main.lean
```
-/

open Lean Elab Command Solcore Frontend Prove Load

solcore_load_project_source Sol.Main from "../../src/main.sol"

run_cmd do
  let some std := (libraries.getState (← getEnv)).find? (·.namespaceName == `Sol.Std)
    | throwError "std is not published"
  let root := ((System.FilePath.mk (← getFileName)).parent.getD ".") / ".." / ".." / "src"
  let raw ← StandardWorkspace.readProject root (root / "main.sol")
  SourcePrelude.publishCheckedProject (mkIdent `Sol.Main) `Sol.Main std raw.mainSources

example : Sol.Main.main.identity.id.moduleId.library = .main := rfl
