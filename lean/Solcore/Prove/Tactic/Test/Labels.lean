import Solcore.Prove.Tactic.Test.Library

/-! Literal patterns at a program's type (labels), on the tactic tests' std.

`fixtures/labels/label.sol` is the source, module `label` of the library `labels`;
`fixtures/labels.sol` only imports it. A label `case n` at a type with an `Int` impl is the
pattern of the value that impl's `fromInteger(n)` returns, run once at load from the fixed label
state (`Dynamic.labelHeap`). Matching compares against that pattern only, so:

- `onU` and `onI` match `uint256` and `int8` against `1` and `127`.
- `onT`'s `case 1` is `Tenths(10)`. `Tenths`'s `Same` is coarser than its structure:
  `Tenths(11)` and `Tenths(10)` are the same, yet `Tenths(11)` misses the label.
- `Bit`'s `fromInteger` takes `0` to `Zero` and everything above to `One`, so `onBitTwice`'s
  `case 2` repeats `case 1`: it is accepted and never selected.
- `onName`'s label is `Name("label")`, which has a string: no pattern value, so the body is
  left out.
- The Rust compiler refuses a label at a type parameter (`SC0260`) because its value would depend
  on the type argument. The loader leaves such a body out, as checked on an edited document holding
  `isOne`, a match of a `t: Int` against `1`.
- A label whose `fromInteger` reaches `fail`, out of range, is checked on an edited document:
  `onI`'s `127` as `200`, as the Rust compiler writes `case 200`.

To regenerate, run the Rust compiler in `fixtures/`:
`solcore --std-root base --lib labels=labels --emit-sail -o OUT labels.sol`; copy
`OUT/labels.sail.json` to `labels.sail.json` and update the hash below. -/

solcore_load_project Sol.TestLabel from "fixtures/labels.sail.json"
  hash "c0611041dfa3d40cc03ba2dcf6a8db24b2cf4e28534e592af5c845412163515a"

/--
info: body labels:label.onName: the label 1 at labels:label.Name: its value is no pattern value: no constructor, pair, word, integer or bool
-/
#guard_msgs in
#solcore_left_out Sol.TestLabel

namespace Solcore.Prove.Tactic.Test.Labels
open Fixture Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word)

solcore_prepare Sol.TestLabel.label.onU.definition as OnU
solcore_prepare Sol.TestLabel.label.onI.definition as OnI
solcore_prepare Sol.TestLabel.label.onT.definition as OnT
solcore_prepare Sol.TestLabel.label.onBit.definition as OnBit
solcore_prepare Sol.TestLabel.label.onBitTwice.definition as OnBitTwice
solcore_prepare Sol.TestLabel.label.divWord.definition as DivWord
solcore_prepare Sol.TestLabel.label.«impl#Same<Tenths>».same.definition as SameTenths

/-- The value of the field-less constructor `index` of the type `id`. -/
def enumValue (id : Resolved.DeclarationId) (index : Nat) : Value :=
  .constructed ⟨⟨id, index⟩, [], [], TypeSystem.Ty.nominal id []⟩ []

/-- A value of `Bit`: `Zero` is constructor 0 and `One` constructor 1. -/
local notation "bitValue" => enumValue Sol.TestLabel.label.Bit.id

section
open Tactic
variable {p : Program} (ext : Sol.TestLabel.program.Extends p)
include ext

theorem onU_hit (h : Heap) :
    CallOutcome (applyFunction p OnU.instantiation []
      [nominalWord Sol.TestLabel.label.uint256.id (Word.ofNatModulo 1)]) h
      (.ok (.word (Word.ofNatModulo 11))) h.evm := by
  solcore_run OnU [nominalWord]

theorem onU_miss (h : Heap) :
    CallOutcome (applyFunction p OnU.instantiation []
      [nominalWord Sol.TestLabel.label.uint256.id (Word.ofNatModulo 2)]) h
      (.ok (.word (Word.ofNatModulo 0))) h.evm := by
  solcore_run OnU [nominalWord]

theorem onI_hit (h : Heap) :
    CallOutcome (applyFunction p OnI.instantiation []
      [nominalWord Sol.TestStd.std.int8.id (Word.ofNatModulo 127)]) h
      (.ok (.word (Word.ofNatModulo 1))) h.evm := by
  solcore_run OnI [nominalWord]

theorem onI_miss (h : Heap) :
    CallOutcome (applyFunction p OnI.instantiation []
      [nominalWord Sol.TestStd.std.int8.id (Word.ofNatModulo 126)]) h
      (.ok (.word (Word.ofNatModulo 0))) h.evm := by
  solcore_run OnI [nominalWord]

theorem onT_hit (h : Heap) :
    CallOutcome (applyFunction p OnT.instantiation []
      [nominalWord Sol.TestLabel.label.Tenths.id (Word.ofNatModulo 10)]) h
      (.ok (.word (Word.ofNatModulo 1))) h.evm := by
  solcore_run OnT [nominalWord]

/-- `Tenths(11)` is `Same` as `Tenths(10)` (`sameTenths_coarse`), but misses the label. -/
theorem onT_miss (h : Heap) :
    CallOutcome (applyFunction p OnT.instantiation []
      [nominalWord Sol.TestLabel.label.Tenths.id (Word.ofNatModulo 11)]) h
      (.ok (.word (Word.ofNatModulo 0))) h.evm := by
  solcore_run OnT [nominalWord]

theorem onBit_zero (h : Heap) :
    CallOutcome (applyFunction p OnBit.instantiation [] [bitValue 0]) h
      (.ok (.word (Word.ofNatModulo 0))) h.evm := by
  solcore_run OnBit [enumValue]

theorem onBit_one (h : Heap) :
    CallOutcome (applyFunction p OnBit.instantiation [] [bitValue 1]) h
      (.ok (.word (Word.ofNatModulo 1))) h.evm := by
  solcore_run OnBit [enumValue]

/-- `One` selects `case 1`: the redundant `case 2` is never selected. -/
theorem onBitTwice_one (h : Heap) :
    CallOutcome (applyFunction p OnBitTwice.instantiation [] [bitValue 1]) h
      (.ok (.word (Word.ofNatModulo 1))) h.evm := by
  solcore_run OnBitTwice [enumValue]

theorem onBitTwice_zero (h : Heap) :
    CallOutcome (applyFunction p OnBitTwice.instantiation [] [bitValue 0]) h
      (.ok (.word (Word.ofNatModulo 0))) h.evm := by
  solcore_run OnBitTwice [enumValue]

theorem divWord_law (a b : Word) (h : Heap) :
    CallOutcome (applyFunction p DivWord.instantiation [] [.word a, .word b]) h
      (.ok (.word (Evm.div a b h.evm))) h.evm := by
  solcore_opcode DivWord fuel 0

/-- `Tenths`'s `Same` compares tenths: `Tenths(11)` and `Tenths(10)` are the same. -/
theorem sameTenths_coarse (s : Evm.State) :
    Returns p (SameTenths.body p) SameTenths.evidence
      [nominalWord Sol.TestLabel.label.Tenths.id (Word.ofNatModulo 11),
        nominalWord Sol.TestLabel.label.Tenths.id (Word.ofNatModulo 10)] s (.bool true) s := by
  have law := divWord_law ext
  have d11 (t : Evm.State) : Evm.div (Word.ofNatModulo 11) (Word.ofNatModulo 10) t = Word.ofNatModulo 1 :=
    rfl
  have d10 (t : Evm.State) : Evm.div (Word.ofNatModulo 10) (Word.ofNatModulo 10) t = Word.ofNatModulo 1 :=
    rfl
  have e11 (t : Evm.State) : Evm.eq (Word.ofNatModulo 1) (Word.ofNatModulo 1) t = Word.ofNatModulo 1 :=
    rfl
  solcore_run SameTenths [nominalWord, d11, d10, e11]

end

open Lean in
/-- The fixture's document with `edit` applied, loaded on the prelude and the fixture's std; the
reason each body named by `name` is left out. -/
def editedLeftOut (edit : String → String) (name : String) : IO (List String) := do
  let read (file : String) : IO Json := do
    IO.ofExcept (Json.parse (← IO.FS.readFile ("Solcore/Prove/Tactic/Test/fixtures/" ++ file)))
  let run {α} (action : Load.D α) : IO α :=
    IO.ofExcept (action.mapError fun | .bad s | .form s => s)
  let own (lib : Load.Library) : Program :=
    ⟨lib.ownSignatures, lib.definitions.toList.map Prod.snd, lib.methods.toList.map Prod.snd⟩
  let pre ← run Load.readPrelude
  let std ← run (Load.readLibraryWithLabels (own pre) (some pre) (← read "base.sail.json"))
  let text ← IO.FS.readFile "Solcore/Prove/Tactic/Test/fixtures/labels.sail.json"
  let labels ← IO.ofExcept (Json.parse (edit text))
  let lib ← run (Load.readLibraryWithLabels ((own pre).extend (own std)) (some std) labels)
  return (lib.leftOut.toList.filter (·.name == name)).map (·.reason)

-- With `onI`'s label changed from `127` to `200`, `int8`'s `fromInteger` reaches `fail`'s assembly.
-- The Rust compiler does not evaluate it at compile time, so the loader leaves out the body.
/--
info: ["the label 200 at std:std.int8: its fromInteger is not evaluated at compile time: an assembly expression statement"]
-/
#guard_msgs in
#eval editedLeftOut (·.replace "\"int\":\"127\",\"via\"" "\"int\":\"200\",\"via\"") "labels:label.onI"

/-- `isOne<t>(x: t) where t: Int`, added after the document's last function. The Rust compiler
rejects its match of `x` against `1` (`SC0260`). -/
def isOneFunction : String :=
  r#"{"name":"labels:label.isOne","origin":{"source":{"module":["label"]}},"typeParams":["t"],"preds":[{"trait":{"builtin":"Int"},"main":{"var":0},"args":[]}],"params":[{"name":"x","ty":{"var":0},"comptime":false}],"ret":{"builtin":"word"},"body":[{"k":"match","scrutinees":[{"k":"param","index":0,"name":"x","ty":{"var":0}}],"arms":[{"pats":[{"k":"lit","int":"1","via":{"given":0},"ty":{"var":0}}],"body":[{"k":"return","value":{"k":"lit","int":"1","ty":{"builtin":"word"}}}]},{"pats":[{"k":"wild","ty":{"var":0}}],"body":[{"k":"return","value":{"k":"lit","int":"0","ty":{"builtin":"word"}}}]}]}]}"#

-- `isOne`'s label is at a type parameter: its value would depend on the type argument.
/--
info: ["the label 1 at a type parameter: its value depends on the type argument, so it is no compile-time constant"]
-/
#guard_msgs in
#eval editedLeftOut (·.replace "\n ],\n \"contracts\"" (",\n  " ++ isOneFunction ++ "\n ],\n \"contracts\""))
  "labels:label.isOne"

#solcore_check_axioms onU_hit onU_miss onI_hit onI_miss onT_hit onT_miss onBit_zero onBit_one
  onBitTwice_one onBitTwice_zero divWord_law sameTenths_coarse

end Solcore.Prove.Tactic.Test.Labels
