import Solcore.Prove.Load.Command

/-!
# Loading SAIL documents: the prelude, loaded

The loader's own library as `Sol.Prelude`: `sum` with `inl` and `inr`, and `invokable` with
one impl for each number of parameters (`Sol.Prelude.invokable2.invoke` is the method of the
impl at two). Every loaded program extends `Sol.Prelude.program`.
-/

solcore_load_prelude Sol.Prelude
