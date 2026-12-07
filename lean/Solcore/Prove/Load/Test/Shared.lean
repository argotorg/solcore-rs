import Solcore.Prove.Load

/-! A function that has an adt's name, as std's `uint8(w)` has `uint8`'s, is left out with each
body that calls it. The adt, the other functions and their bodies load. -/

solcore_load Shared from "fixtures/planted-shared.sail.json"
  hash "139329bc5f414f08291bd0ec28f032d109732887630dc5904c331b912cd0e631"

/--
info: function std:t.T: an adt of the library has the same name
body std:t.viaFunction: a use of the function std:t.T, which is left out: an adt of the library has the same name
-/
#guard_msgs in
#solcore_left_out Shared

example : Shared.program.signatures.dataTypes =
    Sol.Prelude.program.signatures.dataTypes ++ [Shared.t.T.signature] := rfl
example : Shared.program.signatures.functions = Sol.Prelude.program.signatures.functions ++
    [Shared.t.viaFunction.signature, Shared.t.viaConstructor.signature] := rfl
example : Shared.program.functions =
    Sol.Prelude.program.functions ++ [Shared.t.viaConstructor.definition] := rfl
