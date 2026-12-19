import Tests.NativeStd.Template.proofs.Sol.Main

/-! The source template's proof over the natively published project: below the import, the text of
solcore-rs `examples/template/proofs/Main.lean`, which proves it over the SAIL load.

Not in the default build. After `Sol/Main.lean`, run from the repository root:

```
LEAN_PATH=.lake/native-std:$(lake env printenv LEAN_PATH) lake env lean \
  -o .lake/native-std/Tests/NativeStd/Template/proofs/Main.olean Tests/NativeStd/Template/proofs/Main.lean
```
-/

theorem identity_returns_word :
    Sol.Main.main.identity.signature.returnTypes = [.word] := rfl
