import Solcore.Prove.Tactic.Test.Library

/-! Callee laws that `solcore_run` takes in the forms a user writes, on the tactic tests' std.

`fixtures/runs/run.sol` is the source, module `run` of the library `runs`; `fixtures/runs.sol`
only imports it.

- `middle_of` takes its callee's run as a premise over a heap open in its cells,
  `∀ cells, CallOutcome … ⟨cells, h.evm⟩ (.ok v) σ`, with `v` and `σ` left to the premise (the
  form of std-e2e's `L.Lookup.law`). `outer_law` runs `outer` with it and `inner`'s law alone:
  the run discharges the premise by running `inner` (`solcore_premise`).
- `readTag_law` and `readHolder_law` state their argument's type as `Ty.nominal id []` and
  `Ty.nominal id [Ty.unit]`. The run spells types in constructor form, and takes the laws in
  that spelling, so `callReadTag` and `callReadHolder` run with them.

To regenerate, run the Rust compiler in `fixtures/`:
`solcore --std-root base --lib runs=runs --emit-sail -o OUT runs.sol`; copy `OUT/runs.sail.json`
to `runs.sail.json` and update the hash below. -/

solcore_load_project Sol.TestRun from "fixtures/runs.sail.json"
  hash "c5aebe0754f3d843fa3c1d031a81994ac73e4de5468ffda21fcc38e7e61c7f6c"

namespace Solcore.Prove.Tactic.Test.Runs
open Fixture Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word)

solcore_prepare Sol.TestRun.run.inner.definition as Inner
solcore_prepare Sol.TestRun.run.middle.definition as Middle
solcore_prepare Sol.TestRun.run.outer.definition as Outer
solcore_prepare Sol.TestRun.run.readTag.definition as ReadTag
solcore_prepare Sol.TestRun.run.callReadTag.definition as CallReadTag
solcore_prepare Sol.TestRun.run.readHolder.definition as ReadHolder
solcore_prepare Sol.TestRun.run.callReadHolder.definition as CallReadHolder

abbrev Clean (x : Word) : Prop := x.shiftRight (Word.ofNatModulo 160) = Word.zero
theorem clean_of_zero (x : Word) (zero : x = Word.zero) : Clean x := by subst zero; decide

section
variable {p : Program} (ext : Sol.TestRun.program.Extends p)
include ext

theorem inner_law (x : Word) (h : Heap) :
    CallOutcome (applyFunction p Inner.instantiation [] [.word x]) h
      (.ok (.word (Evm.eq x x h.evm))) h.evm := by
  solcore_run Inner

theorem middle_of (x : Word) (h : Heap) (v : Value) (σ : Evm.State)
    (inner : ∀ cells : List Cell,
      CallOutcome (applyFunction p Inner.instantiation [] [.word x]) ⟨cells, h.evm⟩ (.ok v) σ) :
    CallOutcome (applyFunction p Middle.instantiation [] [.word x]) h (.ok v) σ := by
  solcore_run Middle

theorem outer_law (x : Word) (h : Heap) :
    CallOutcome (applyFunction p Outer.instantiation [] [.word x]) h
      (.ok (.word (Evm.eq x x h.evm))) h.evm := by
  solcore_run Outer [middle_of ext, inner_law ext]

/-! A fact decides the folded condition in a callee's law and retains its equation. -/

section
variable (x : Word) (h : Heap)
  (inner : ∀ k : Heap, CallOutcome (applyFunction p Inner.instantiation [] [.word x]) k
    (if Clean x then .ok (.word x) else .ok (.word Word.zero)) k.evm)
include inner

example (clean : Clean x) :
    CallOutcome (applyFunction p Middle.instantiation [] [.word x]) h (.ok (.word x)) h.evm := by
  solcore_run Middle [clean]

example (dirty : ¬ Clean x) :
    CallOutcome (applyFunction p Middle.instantiation [] [.word x]) h (.ok (.word Word.zero)) h.evm := by
  solcore_run Middle [dirty]

end

example (x y : Word) (both : Clean x ∧ Clean y) :
    decide (Clean x) = true ∧ x.shiftRight (Word.ofNatModulo 160) = Word.zero := by
  solcore_step Inner in p [both.1]

/-! Each part of a fact under `∧` and `∀` decides its folded condition too. -/

example (x y : Word) (both : Clean x ∧ Clean y) :
    decide (Clean x) = true ∧ decide (Clean y) = true := by
  solcore_step Inner in p [both]

example (x : Word) (all : ∀ w : Word, Clean w) : decide (Clean x) = true := by
  solcore_step Inner in p [all]

example (x : Word) (zero : x = Word.zero) : decide (Clean x) = true := by
  solcore_step Inner in p [clean_of_zero]

/-! A step that cannot decide a goal leaves it open, whether the goal is a conjunction of
conditions or a single equation between shifts. -/

example (x y : Word) (cx : Clean x) (cy : Clean y) :
    decide (Clean x) = true ∧ decide (Clean y) = true := by
  solcore_step Inner in p
  exact ⟨cx, cy⟩

example (x y : Word) (cx : Clean x) (cy : Clean y) :
    decide (x.shiftRight (Word.ofNatModulo 160) = Word.zero) = true ∧
      decide (y.shiftRight (Word.ofNatModulo 160) = Word.zero) = true := by
  solcore_step Inner in p
  exact ⟨cx, cy⟩

example (x y : Word) (cx : Clean x) (cy : Clean y) :
    decide (x.shiftRight (Word.ofNatModulo 160) = y.shiftRight (Word.ofNatModulo 160)) = true := by
  solcore_step Inner in p
  exact Eq.trans cx (Eq.symm cy)

-- After `simp` removes `decide`, unfolding `Evm.shr` closes the equation.
example (x distance : Word) (s : Evm.State) :
    decide (Evm.shr distance x s = x.shiftRight distance) = true := by
  solcore_step Inner in p

theorem readTag_law (w : Word) (h : Heap) :
    CallOutcome (applyFunction p ReadTag.instantiation []
      [.constructed ⟨⟨Sol.TestRun.run.tag.id, 0⟩, [], [.word], TypeSystem.Ty.nominal Sol.TestRun.run.tag.id []⟩
        [.word w]]) h (.ok (.word w)) h.evm := by
  solcore_run ReadTag

theorem callReadTag_law (w : Word) (h : Heap) :
    CallOutcome (applyFunction p CallReadTag.instantiation [] [.word w]) h (.ok (.word w)) h.evm := by
  solcore_run CallReadTag [readTag_law ext]

theorem readHolder_law (w : Word) (h : Heap) :
    CallOutcome (applyFunction p ReadHolder.instantiation []
      [.constructed ⟨⟨Sol.TestRun.run.holder.id, 0⟩, [(⟨Sol.TestRun.run.holder.id, 0⟩, TypeSystem.Ty.unit)],
        [.word], TypeSystem.Ty.nominal Sol.TestRun.run.holder.id [TypeSystem.Ty.unit]⟩ [.word w]]) h
      (.ok (.word w)) h.evm := by
  solcore_run ReadHolder

theorem callReadHolder_law (w : Word) (h : Heap) :
    CallOutcome (applyFunction p CallReadHolder.instantiation [] [.word w]) h (.ok (.word w)) h.evm := by
  solcore_run CallReadHolder [readHolder_law ext]

end

#solcore_check_axioms inner_law middle_of outer_law readTag_law callReadTag_law readHolder_law
  callReadHolder_law

end Solcore.Prove.Tactic.Test.Runs
