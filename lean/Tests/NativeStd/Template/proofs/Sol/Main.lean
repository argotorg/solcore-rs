import SolcoreSource.Published

/-! The source template's loader (`templates/source-project/proofs/Sol`, its two files in one) over
a copy of its project (`src/main.sol`): checked after the checked std by
`solcore_load_project_source` and published as `Sol.Main` over `Sol.Std`.

Not in the default build. After `lake build SolcoreSourcePublished`, run from the repository root:

```
mkdir -p .lake/native-std/Tests/NativeStd/Template/proofs/Sol
lake env lean \
  --load-dynlib=.lake/build/sourceChecker/solcore_x2dlean_Solcore_Frontend_StandardWorkspace_Command.dylib \
  -o .lake/native-std/Tests/NativeStd/Template/proofs/Sol/Main.olean Tests/NativeStd/Template/proofs/Sol/Main.lean
```
-/

solcore_load_project_source Sol.Main from "../../src/main.sol"
solcore_publish_project_source Sol.Main

example : Sol.Main.main.identity.id.moduleId.library = .main := rfl
