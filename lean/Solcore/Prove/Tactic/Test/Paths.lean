import Solcore.Prove.Tactic.Test.Fixture

/-! `solcore_outcomes` on the tactic tests' std: the paths of `check` and `both`, each split on
a `bool` parameter (`check`'s false path states `check_false` of `Fixture.lean`, and `both`'s
paths the values `both_law` of `Pure.lean` gives); the refusal of a loop; the bound on steps; and
`EntriesApart` and `solcore_apart` on a hash the test leaves abstract. -/

namespace Solcore.Prove.Tactic.Test.Paths
open Fixture Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word)

solcore_outcomes Check
solcore_outcomes Both

section
variable {p : Program} (ext : Sol.TestStd.program.Extends p)
include ext

/-- `check_false`, from the path where the condition is `false`. -/
example (msg : Word) (h : Heap) :
    CallOutcome (applyFunction p Check.instantiation [] [.bool false, .word msg]) h
      (.error (.fault (.halted (.revert (Evm.wordBytes msg))))) (messageState msg h.evm) :=
  Check.reverts_1_law ext false msg h rfl

/-- At `true`, `check` returns and leaves the state as it was. -/
example (msg : Word) (s : Evm.State) :
    Returns p (Check.body p) [] [.bool true, .word msg] s .unit s :=
  Check.returns ext true msg s rfl

/-- `both(false, y)` is `false`; `both(true, y)` is `y`. -/
example (y : Bool) (s : Evm.State) :
    Returns p (Both.body p) [] [.bool false, .bool y] s (.bool false) s :=
  Both.returns_1 ext false y s rfl

example (y : Bool) (s : Evm.State) :
    Returns p (Both.body p) [] [.bool true, .bool y] s (.bool y) s :=
  Both.returns_2 ext true y s rfl

end

/-- A derived final state opens by name in the file that derives it, as a definition written by
hand does: `rw` and `simp only` find its equation. -/
example (c : Bool) (msg : Word) (s : Evm.State) : Check.final s c msg = s := by
  rw [Check.final]

example (x y : Bool) (s : Evm.State) : Both.final_2 s x y = s := by
  simp only [Both.final_2]

-- The bound on steps over all paths: `both` takes more than two.
/-- error: solcore_outcomes: more than 2 steps over all paths -/
#guard_msgs (substring := true) in
set_option solcore.outcomes.maxSteps 2 in
solcore_outcomes Both

-- A loop is not split: the run stops at it.
/-- error: solcore_outcomes: the run stops at a term with no condition to split on -/
#guard_msgs (substring := true) in
solcore_outcomes Clear

/-! `EntriesApart` on an abstract hash. -/

section
variable (hash : Word → Word → Word) (a b : Word)

example (apart : EntriesApart hash 3 [(Word.ofNatModulo 2, a)]) :
    hash (Word.ofNatModulo 2) a ≠ Word.ofNatModulo 1 := by
  solcore_apart

example (apart : EntriesApart hash 3 [(Word.ofNatModulo 2, a), (Word.ofNatModulo 3, b)]) :
    hash (Word.ofNatModulo 2) a ≠ hash (Word.ofNatModulo 3) b := by
  solcore_apart

example (differ : a ≠ b) (apart : EntriesApart hash 3 [(Word.ofNatModulo 2, a), (Word.ofNatModulo 2, b)]) :
    hash (Word.ofNatModulo 2) a ≠ hash (Word.ofNatModulo 2) b := by
  solcore_apart

example (apart : EntriesApart hash 3 [(Word.ofNatModulo 2, a), (Word.ofNatModulo 3, b)]) :
    EntriesApart hash 3 [(Word.ofNatModulo 3, b)] :=
  apart.mono fun _ mem => by simp_all

-- A premise whose entries are a variable: the tactic says what it needs.
/-- error: solcore_apart: the premise `apart` does not write out its entries -/
#guard_msgs (substring := true) in
example (xs : List (Word × Word)) (apart : EntriesApart hash 3 xs) (mem : (b, a) ∈ xs) :
    hash b a ≠ Word.ofNatModulo 1 := by
  solcore_apart

end

end Solcore.Prove.Tactic.Test.Paths
