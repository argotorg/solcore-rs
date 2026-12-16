import SolcoreSource.Checked
import Solcore.Prove.Load.SourcePrelude
import Solcore.Prove.Load.SourcePrelude.Native

/-! `SolcoreSource/std` as `SolcoreSource.Checked` checked it, published as `Sol.Std` over the
source prelude under another name, `Sol.NativePrelude`, for comparisons that also load the SAIL
prelude. std's bodies are not checked again. A project on the native route imports
`SolcoreSource.Published` instead.

The module is not in the default build. Run it from the repository root:

```
lake build SolcoreSourceChecked Solcore.Prove.Load.SourcePrelude.Native
mkdir -p .lake/native-std/Tests/NativeStd
lake env lean -o .lake/native-std/Tests/NativeStd/Std.olean Tests/NativeStd/Std.lean
```
-/

solcore_load_source_prelude Sol.NativePrelude
solcore_publish_source_std Sol.Std
