import Solcore.Prove.Load

/-!
# Documents the command refuses

Planted documents and lines; each is an error and adds nothing. What needs a loaded library
(a dependency at another hash, a library loaded twice) is in `Loaded.lean`.
-/

/-- error: fixtures/planted-format.k.json: the document's format is solcore.k/2, not solcore.k/1 -/
#guard_msgs in
solcore_load Planted from "fixtures/planted-format.k.json" hash "planted-format"

/--
error: the document's hash is 611109e5b6bbe05fb50d10d9323561318a46af19af8761e32bda24f063d30e72
-/
#guard_msgs in
solcore_load Planted from "fixtures/std.k.json"
  hash "611109e5b6bbe05fb50d10d9323561318a46af19af8761e32bda24f063d30e73"

/-- error: fixtures/planted-dangling.k.json: std:t.f: no definition is named std:t.missing -/
#guard_msgs in
solcore_load Planted from "fixtures/planted-dangling.k.json" hash "planted-dangling"

/-- error: fixtures/erc20.k.json: it depends on library std, which is not loaded -/
#guard_msgs in
solcore_load Planted from "fixtures/erc20.k.json"
  hash "42bfd6480d9b52b2a5b8ba7f384e675b2cb131e30e46494387e42a91c2dab43a"

/-- error: no library is loaded as Planted -/
#guard_msgs in
#solcore_left_out Planted

/-! A small document loads under any namespace, and a second document of the same library is
refused. -/

solcore_load Planted from "fixtures/planted-small.k.json" hash "planted-small"

example : Planted.program.signatures.functions = [Planted.t.f.signature, Planted.t.g.signature] :=
  rfl

example : Planted.program.functions = [Planted.t.f.definition, Planted.t.g.definition] := rfl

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
example : Planted.Main.program.signatures.functions =
    [Planted.t.f.signature, Planted.t.g.signature, Planted.Main.m.h.signature] := rfl
example : Planted.Main.m.h.id.moduleId ≠ Planted.t.f.id.moduleId := Planted.Main.module_ne
