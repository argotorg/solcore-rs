import Solcore.Prove.Tactic.Test.Fixture

/-! `solcore_outcomes` on the tactic tests' std: the paths of `check` and `both`, each split on
a `bool` parameter (`check`'s false path states `check_false` of `Fixture.lean`, and `both`'s
paths the values `both_law` of `Pure.lean` gives); the stops at a loop, at a call without a law
and at a `match` over a value not in constructor form; the bound on steps; parameter forms; and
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

-- The bound on steps over all paths: `both` takes more than two.
/-- error: solcore_outcomes: more than 2 steps over all paths -/
#guard_msgs (substring := true) in
set_option solcore.outcomes.maxSteps 2 in
solcore_outcomes Both

-- A loop is not split: the run stops at it.
/--
error: solcore_outcomes: the run stops at a term with no condition to split on
A run does not go through a loop. To go on, prove the loop's law and rewrite by it (docs/proving.md, section 10):
  solcore_loop Clear as L
Set `solcore.outcomes.stopTerm` to `true` to see the whole term.
-/
#guard_msgs in
solcore_outcomes Clear

/-- error: solcore_outcomes: the run stops at a term with no condition to split on -/
#guard_msgs (substring := true) in
set_option solcore.outcomes.stopTerm true in
solcore_outcomes Clear

/--
error: solcore_outcomes: the run stops at a term with no condition to split on
The report reached its heartbeat limit (`solcore.runReport.maxHeartbeats`).
-/
#guard_msgs (substring := true) in
set_option solcore.runReport.maxHeartbeats 0 in
solcore_outcomes Clear

-- `isSame` calls `differ`, whose law is in `Pure.lean`.
/--
error: solcore_outcomes: the run stops at a term with no condition to split on
The run applied no law to this call:
  applyFunction p IsSame.instantiation1
-/
#guard_msgs (substring := true) in
solcore_outcomes Sol.TestMain.main.isSame.definition as IsSame

-- A `match` over a value that is not in constructor form: here the form of `box<word>` is a
-- definition the run does not open.
def closedBox (w : Word) : Value := .word w

solcore_prepare Sol.TestStd.std.unbox.definition as Unbox at [.word]
solcore_parameter_form TypeSystem.Ty.nominal Sol.TestStd.std.box.id [.word] => closedBox

/--
error: solcore_outcomes: the run stops at a term with no condition to split on
The run does not reduce a `match`: this part of what it matches on is not in constructor form:
  closedBox x
To go on, pass a fact that puts it in constructor form with `using [...]`.
Set `solcore.outcomes.stopTerm` to `true` to see the whole term.
-/
#guard_msgs in
solcore_outcomes Unbox

-- A name that is no constant, a definition, and a theorem whose right side has another form.
/-- error: Unknown constant `noSuchFact` -/
#guard_msgs in
solcore_parameter_form TypeSystem.Ty.word => Value.word with noSuchFact

/-- error: expected a theorem whose conclusion is an equation with right side `Value.word w` -/
#guard_msgs in
solcore_parameter_form TypeSystem.Ty.word => Value.word with messageState

/-- error: expected a theorem whose conclusion is an equation with right side `Value.word w` -/
#guard_msgs in
solcore_parameter_form TypeSystem.Ty.word => Value.word with storeMessage

-- A registered fact can still be passed explicitly.
solcore_data slotForm : Word → Value := slotValue

theorem slot_constructed (w : Word) :
    Value.constructed ⟨⟨Sol.TestStd.std.slot.id, 0⟩, [], [.word], slotTy⟩ [.word w] = slotForm w :=
  rfl

solcore_parameter_form slotTy => slotForm with slot_constructed
solcore_outcomes Flip using [slot_constructed]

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
