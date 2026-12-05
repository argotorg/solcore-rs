import Solcore.Prove.Load

/-!
# Documents the command refuses, and small ones it loads

Planted documents and lines. A refused one is an error and adds nothing. The small ones show
a library on the prelude, a library on another, and a library that is neither std nor main.
-/

open Solcore.Frontend
open Solcore.Prove.Load
open Solcore.SourceSemantics

/-- error: fixtures/planted-format.sail.json: the document's format is solcore.sail/2, not solcore.sail/1 -/
#guard_msgs in
solcore_load Planted from "fixtures/planted-format.sail.json" hash "planted-format"

/--
error: the document's hash is 8d4bc183679b81843d1073acefc27399b54077f0749d4590f6fc0d470d83fd74
-/
#guard_msgs in
solcore_load Planted from "../../Std/std.sail.json"
  hash "8d4bc183679b81843d1073acefc27399b54077f0749d4590f6fc0d470d83fd70"

/-- error: fixtures/planted-dangling.sail.json: std:t.f: no definition is named std:t.missing -/
#guard_msgs in
solcore_load Planted from "fixtures/planted-dangling.sail.json" hash "planted-dangling"

/-- error: fixtures/128minierc20.sail.json: it depends on library std, which is not loaded -/
#guard_msgs in
solcore_load Planted from "fixtures/128minierc20.sail.json"
  hash "3dda22c301598d30bdbc1f504dda000564b6c82a3dc44c45cc43f62c7ff56b15"

/-- error: no library is loaded as Planted -/
#guard_msgs in
#solcore_left_out Planted

/-! The prelude is loaded once, by the loader, and no document takes its name. -/

/-- error: the prelude is already loaded -/
#guard_msgs in
solcore_load_prelude Again

/--
error: fixtures/planted-prelude.sail.json: library prelude is the loader's own and is not loaded
from a document
-/
#guard_msgs in
solcore_load Again from "fixtures/planted-prelude.sail.json" hash "planted-prelude"

/-! A small document loads under any namespace, on the prelude, and a second document of the
same library is refused. -/

solcore_load Planted from "fixtures/planted-small.sail.json" hash "planted-small"

example : Planted.program = Sol.Prelude.program.extend Planted.own := rfl
example : Planted.own.signatures.functions = [Planted.t.f.signature, Planted.t.g.signature] := rfl
example : Planted.own.functions = [Planted.t.f.definition, Planted.t.g.definition] := rfl
example : Planted.program.functions = [Planted.t.f.definition, Planted.t.g.definition] := rfl
example : Planted.program.methods = Sol.Prelude.program.methods := rfl

/-- info: nothing is left out -/
#guard_msgs in
#solcore_left_out Planted

/-- error: fixtures/planted-dangling.sail.json: library std is already loaded -/
#guard_msgs in
solcore_load Again from "fixtures/planted-dangling.sail.json" hash "planted-dangling"

/-! A document written against another hash of the loaded library is refused; one written
against the loaded one loads on it. -/

/--
error: fixtures/planted-dependency.sail.json: it was written against library std of hash 0000;
the one loaded has hash planted-small
-/
#guard_msgs in
solcore_load Planted.Main from "fixtures/planted-dependency.sail.json" hash "planted-dependency"

solcore_load Planted.Main from "fixtures/planted-main.sail.json" hash "planted-main"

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

solcore_load Planted.Lib from "fixtures/planted-invokable.sail.json" hash "planted-invokable"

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

/-! Superclasses, a struct's field and intrinsics, on a planted library. The traits are
`Top` over `Mid` over `Base`; `Top`'s impl at `word` comes first in the document, before the
impl its `supers` name. -/

solcore_load Planted.Sup from "fixtures/planted-supers.sail.json" hash "planted-supers"

/--
info: impl sup:t.impl#Top<S>: superclass evidence refused by the writer: it depends on the use
body sup:t.fieldOfTwo: a field of a data type that does not have exactly one constructor
body sup:t.lit: an intrinsic of the compiler, without a body
body sup:t.useLit: a use of an intrinsic of the compiler that has no body
body sup:t.useRefused: a use of sup:t.impl#Top<S>, which is left out
-/
#guard_msgs in
#solcore_left_out Planted.Sup

/-- The closed list follows a superclass's superclass. -/
example : Planted.Sup.t.useTop.signature.scheme.predicates.map (·.trait) =
    [.declaration Planted.Sup.t.Top.id, .declaration Planted.Sup.t.Mid.id,
      .declaration Planted.Sup.t.Base.id] := rfl

/-- `super` of `super` of an assumption is the assumption of that superclass. -/
example : Planted.Sup.t.useTop.requirements.map (·.evidence) =
    [.assumption
      ⟨.declaration Planted.Sup.t.Base.id, .parameter ⟨Planted.Sup.t.useTop.id, 0⟩, []⟩] := rfl

/-- A use at `word` states evidence of `Top` alone. The evidence by `Top`'s impl holds
`Mid`'s, which holds `Base`'s, and the rows of the two added assumptions are its parts. -/
example : Planted.Sup.t.callTop.requirements.map (·.evidence) =
    let word : Solcore.TypeSystem.Ty := .constructor (.builtin .word)
    let base : TypedTraitResolution.Evidence :=
      .byImpl ⟨.declaration Planted.Sup.t.Base.id, word, []⟩
        (.declaration Planted.Sup.t.«impl#Base<word>».id) []
    let mid : TypedTraitResolution.Evidence :=
      .byImpl ⟨.declaration Planted.Sup.t.Mid.id, word, []⟩
        (.declaration Planted.Sup.t.«impl#Mid<word>».id) [base]
    [.implementation (.byImpl ⟨.declaration Planted.Sup.t.Top.id, word, []⟩
        (.declaration Planted.Sup.t.«impl#Top<word>».id) [mid]),
      .implementation mid, .implementation base] := rfl

/-- The field `b` of the struct `S` is its member 1. -/
example : ∃ node, Planted.Sup.t.field.source.lookupExpression?
      ⟨⟨Planted.Sup.t.field.id, 1⟩⟩ = some node ∧
    node.form = .member ⟨⟨Planted.Sup.t.field.id, 2⟩⟩ "b" 1 :=
  ⟨_, Planted.Sup.t.field.numbered.lookupExpression? (index := 1) rfl, rfl⟩
