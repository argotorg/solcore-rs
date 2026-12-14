import Solcore.Prove.Tactic.Test.Library

/-! Negative labels, on the tactic tests' std.

`fixtures/negatives/label.sol` is the source, module `label` of the library `negatives`;
`fixtures/negatives.sol` only imports it. It is `evidence/y14/negative_label.sol` on this std.

- `sign`'s labels `-1`, `-128` and `0` are at `int8`: each is the pattern of `int8`'s
  `fromInteger` of the literal, a word in two's complement (`-1` is `2^256 - 1`).
- `allOnes`'s label `-1` is at `word`: the word `2^256 - 1`.

Each label has a hit and a miss. The arguments are words: an `int8` argument written
`Word.ofIntModulo (-1)` is the same value, but `solcore_run` does not decide its equality with the
label's word numeral, so such a law does not close.

To regenerate, run a compiler that reads `case -N` (solcore-rs d7d2bdb6 or later) in
`fixtures/`: `solcore --std-root base --lib negatives=negatives --emit-sail -o OUT negatives.sol`;
copy `OUT/negatives.sail.json` to `negatives.sail.json` and update the hash below. -/

solcore_load_project Sol.TestNegative from "fixtures/negatives.sail.json"
  hash "ad82955b46fd01ffd6627044196d58926228c7a4a8dc3ee1c7ced20f97ac32e9"

namespace Solcore.Prove.Tactic.Test.Negatives
open Fixture Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word)

solcore_prepare Sol.TestNegative.label.sign.definition as Sign
solcore_prepare Sol.TestNegative.label.allOnes.definition as AllOnes

/-- An `int8` of the word `n`: a negative `i` is the word `2 ^ 256 + i`, in two's complement. -/
local notation "int8Value" n => nominalWord Sol.TestStd.std.int8.id (Word.ofNatModulo n)

section
open Tactic
variable {p : Program} (ext : Sol.TestNegative.program.Extends p)
include ext

theorem sign_minusOne (h : Heap) :
    CallOutcome (applyFunction p Sign.instantiation [] [int8Value (2 ^ 256 - 1)]) h
      (.ok (.word (Word.ofNatModulo 1))) h.evm := by
  solcore_run Sign [nominalWord]

theorem sign_minus128 (h : Heap) :
    CallOutcome (applyFunction p Sign.instantiation [] [int8Value (2 ^ 256 - 128)]) h
      (.ok (.word (Word.ofNatModulo 2))) h.evm := by
  solcore_run Sign [nominalWord]

theorem sign_zero (h : Heap) :
    CallOutcome (applyFunction p Sign.instantiation [] [int8Value 0]) h
      (.ok (.word (Word.ofNatModulo 3))) h.evm := by
  solcore_run Sign [nominalWord]

/-- `-2` misses `-1`, `-127` misses `-128`, and `1` (`-1`'s magnitude) misses all three. -/
theorem sign_minusTwo (h : Heap) :
    CallOutcome (applyFunction p Sign.instantiation [] [int8Value (2 ^ 256 - 2)]) h
      (.ok (.word (Word.ofNatModulo 0))) h.evm := by
  solcore_run Sign [nominalWord]

theorem sign_minus127 (h : Heap) :
    CallOutcome (applyFunction p Sign.instantiation [] [int8Value (2 ^ 256 - 127)]) h
      (.ok (.word (Word.ofNatModulo 0))) h.evm := by
  solcore_run Sign [nominalWord]

theorem sign_one (h : Heap) :
    CallOutcome (applyFunction p Sign.instantiation [] [int8Value 1]) h
      (.ok (.word (Word.ofNatModulo 0))) h.evm := by
  solcore_run Sign [nominalWord]

theorem allOnes_hit (h : Heap) :
    CallOutcome (applyFunction p AllOnes.instantiation [] [.word (Word.ofNatModulo (2 ^ 256 - 1))]) h
      (.ok (.word (Word.ofNatModulo 1))) h.evm := by
  solcore_run AllOnes

theorem allOnes_miss (h : Heap) :
    CallOutcome (applyFunction p AllOnes.instantiation [] [.word (Word.ofNatModulo (2 ^ 256 - 2))]) h
      (.ok (.word (Word.ofNatModulo 0))) h.evm := by
  solcore_run AllOnes

end

#solcore_check_axioms sign_minusOne sign_minus128 sign_zero sign_minusTwo sign_minus127 sign_one
  allOnes_hit allOnes_miss

end Solcore.Prove.Tactic.Test.Negatives
