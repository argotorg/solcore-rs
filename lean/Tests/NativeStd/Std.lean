import SolcoreSource.Checked
import Solcore.Prove.Load.SourcePrelude
import Solcore.Prove.Load.SourcePrelude.Native

/-! `SolcoreSource/std` as `SolcoreSource.Checked` checked it, published as `Sol.Std` over the
source prelude `Sol.NativePrelude`. std's bodies are not checked again.

The module is not in the default build. Run it from the repository root:

```
lake build SolcoreSourceChecked Solcore.Prove.Load.SourcePrelude.Native
mkdir -p .lake/native-std/Tests/NativeStd
lake env lean -o .lake/native-std/Tests/NativeStd/Std.olean Tests/NativeStd/Std.lean
```
-/

open Lean Elab Command Solcore Frontend Prove Load

solcore_load_source_prelude Sol.NativePrelude

run_cmd do
  let some base := (libraries.getState (← getEnv)).find? (·.namespaceName == `Sol.NativePrelude)
    | throwError "the source prelude is not loaded"
  -- The root `solcore_source_std` reads.
  let root := (← IO.getEnv "SOLCORE_SOURCE_STD_ROOT").getD "SolcoreSource/std"
  let files ← StandardWorkspace.readStandard ((← IO.currentDir) / root).toString
  SourcePrelude.publishCheckedStandard (mkIdent `Sol.Std) base files
