import Solcore.Prove.Load

/-! A function that has an adt's name, as std's `uint8(w)` has `uint8`'s, loads under that name
with `.function` after it: its constants are apart from the adt's, and a reference finds it by
its kind. The adt, the function and the bodies that use each load. -/

solcore_load Shared from "fixtures/planted-shared.sail.json"
  hash "139329bc5f414f08291bd0ec28f032d109732887630dc5904c331b912cd0e631"

/-- info: nothing is left out -/
#guard_msgs in
#solcore_left_out Shared

example : Shared.program.signatures.dataTypes =
    Sol.Prelude.program.signatures.dataTypes ++ [Shared.t.T.signature] := rfl
example : Shared.program.signatures.functions = Sol.Prelude.program.signatures.functions ++
    [Shared.t.T.function.signature, Shared.t.viaFunction.signature,
      Shared.t.viaConstructor.signature] := rfl
example : Shared.program.functions = Sol.Prelude.program.functions ++
    [Shared.t.T.function.definition, Shared.t.viaFunction.definition,
      Shared.t.viaConstructor.definition] := rfl

-- The function and the adt have identities of their own; the function's signature keeps the
-- source's name.
example : Shared.t.T.function.id ≠ Shared.t.T.id := by decide
example : Shared.t.T.function.signature.name = Shared.t.T.signature.name := rfl
example : Shared.names.map (·.1) =
    ["std:t.T", "std:t.T.function", "std:t.viaFunction", "std:t.viaConstructor"] := rfl

/-! A function that has a trait's name, as the function that makes an interface's handles has the
interface's, loads the same way under `.function`: the trait, its impl, the function and a body
that calls the trait's method on what the function makes. -/

solcore_load SharedTrait from "fixtures/planted-trait-shared.sail.json"
  hash "6c9c0395fc47f51f6a3f0e78e194521ebde51cec6a92d1b166bae7b646986284"

/-- info: nothing is left out -/
#guard_msgs in
#solcore_left_out SharedTrait

example : SharedTrait.names.map (·.1) =
    ["main:t.H", "main:t.I", "main:t.impl#I<H>", "main:t.I.function", "main:t.useBoth"] := rfl
example : SharedTrait.t.I.function.id ≠ SharedTrait.t.I.id := by decide
