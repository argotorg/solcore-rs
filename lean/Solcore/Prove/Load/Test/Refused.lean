import Solcore.Prove.Load

/-!
# Documents the command refuses, and small ones it loads

Planted documents and lines. A refused one is an error and adds nothing. The small ones show
a library on the prelude, a library on another, and a library that is neither std nor main.
-/

open Solcore.Frontend
open Solcore.Prove.Load
open Solcore.SourceSemantics

/-- error: fixtures/planted-format.k.json: the document's format is solcore.k/2, not solcore.k/1 -/
#guard_msgs in
solcore_load Planted from "fixtures/planted-format.k.json" hash "planted-format"

/--
error: the document's hash is 7d3c19062b23ba80f9b1e8572a6883d78c2bd719592609108f5f3aab135007bb
-/
#guard_msgs in
solcore_load Planted from "fixtures/std.k.json"
  hash "7d3c19062b23ba80f9b1e8572a6883d78c2bd719592609108f5f3aab135007bc"

/-- error: fixtures/planted-dangling.k.json: std:t.f: no definition is named std:t.missing -/
#guard_msgs in
solcore_load Planted from "fixtures/planted-dangling.k.json" hash "planted-dangling"

/-- error: fixtures/128minierc20.k.json: it depends on library std, which is not loaded -/
#guard_msgs in
solcore_load Planted from "fixtures/128minierc20.k.json"
  hash "f1bffed86c9050636cc384064b359a11d08779876d9135b58da0774cb6fca3d2"

/-- error: no library is loaded as Planted -/
#guard_msgs in
#solcore_left_out Planted

/-! The prelude is loaded once, by the loader, and no document takes its name. -/

/-- error: the prelude is already loaded -/
#guard_msgs in
solcore_load_prelude Again

/--
error: fixtures/planted-prelude.k.json: library prelude is the loader's own and is not loaded
from a document
-/
#guard_msgs in
solcore_load Again from "fixtures/planted-prelude.k.json" hash "planted-prelude"

/-! A small document loads under any namespace, on the prelude, and a second document of the
same library is refused. -/

solcore_load Planted from "fixtures/planted-small.k.json" hash "planted-small"

example : Planted.program = Sol.Prelude.program.extend Planted.own := rfl
example : Planted.own.signatures.functions = [Planted.t.f.signature, Planted.t.g.signature] := rfl
example : Planted.own.functions = [Planted.t.f.definition, Planted.t.g.definition] := rfl
example : Planted.program.functions = [Planted.t.f.definition, Planted.t.g.definition] := rfl
example : Planted.program.methods = Sol.Prelude.program.methods := rfl

/-- info: nothing is left out -/
#guard_msgs in
#solcore_left_out Planted

/-- error: fixtures/planted-dangling.k.json: library std is already loaded -/
#guard_msgs in
solcore_load Again from "fixtures/planted-dangling.k.json" hash "planted-dangling"

/-! A document written against another hash of the loaded library is refused; one written
against the loaded one loads on it. -/

/--
error: fixtures/planted-dependency.k.json: it was written against library std of hash 0000;
the one loaded has hash planted-small
-/
#guard_msgs in
solcore_load Planted.Main from "fixtures/planted-dependency.k.json" hash "planted-dependency"

solcore_load Planted.Main from "fixtures/planted-main.k.json" hash "planted-main"

example : Planted.Main.program = Planted.program.extend Planted.Main.own := rfl
example : Planted.program.Extends Planted.Main.program := Planted.Main.extends
example : Sol.Prelude.program.Extends Planted.Main.program :=
  Planted.extends.trans Planted.Main.extends
example : Planted.Main.program.signatures.functions =
    [Planted.t.f.signature, Planted.t.g.signature, Planted.Main.m.h.signature] := rfl
example : Planted.Main.m.h.id.moduleId ≠ Planted.t.f.id.moduleId := Planted.Main.module_ne

/-- main's own entry, at its position, is what a search of the program of the three
libraries finds. -/
example : Planted.Main.program.signatures.functions.find?
      (fun candidate => decide (candidate.id = Planted.Main.m.h.id)) =
    some Planted.Main.m.h.signature :=
  Planted.Main.sorted.function?_extend Planted.Main.apart
    (index := solcore_position% Planted.Main.m.h.signature) rfl

example : ProgramApart Planted.Main.module Planted.program := Planted.Main.apart
example : ProgramDistinct Planted.Main.program := Planted.Main.distinct

/-! A library that is neither std nor main has a module of its own name. Builtin evidence
of `invokable` at a function type is the prelude's impl of the type's parameter count, and a
function of more parameters than the prelude has impls for is refused with that reason. -/

solcore_load Planted.Lib from "fixtures/planted-invokable.k.json" hash "planted-invokable"

example : Planted.Lib.module = externalModule "lib" rfl := rfl
example : Planted.Lib.module ≠ Sol.Prelude.module := Planted.Lib.module_ne

/-- info: body lib:t.g9: invokable at a function of more than 8 parameters -/
#guard_msgs in
#solcore_left_out Planted.Lib

/-- `g2` passes `h2` to `f`, which asks for `invokable` of its parameter's type. -/
example : Planted.Lib.t.g2.requirements.map (·.evidence) =
    [.implementation (.byImpl
      ⟨.declaration Sol.Prelude.invokable.id,
        .function (.product (.constructor (.builtin .word)) (.constructor (.builtin .word)))
          (.constructor (.builtin .word)),
        [.product (.constructor (.builtin .word)) (.constructor (.builtin .word)),
          .constructor (.builtin .word)]⟩
      (.declaration Sol.Prelude.invokable2.id) [])] := rfl

/-- The impl the evidence names is found in the library's program, where the prelude's
entries come first. -/
example : Planted.Lib.program.signatures.implementation? Sol.Prelude.invokable2.id =
    some Sol.Prelude.invokable2.signature :=
  Planted.Lib.extends.implementation?
    (Sol.Prelude.sorted.implementation?
      (index := solcore_position% Sol.Prelude.invokable2.signature) rfl)
