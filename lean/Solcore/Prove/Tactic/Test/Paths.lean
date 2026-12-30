import Solcore.Prove.Tactic.Test.Fixture

/-! `solcore_outcomes` on the tactic tests' std: the paths of `check` and `both`, each split on
a `bool` parameter (`check`'s false path states `check_false` of `Fixture.lean`, and `both`'s
paths the values `both_law` of `Pure.lean` gives); the stops at a loop, at a call without a law
and at a `match` over a value not in constructor form; the bound on steps; parameter forms; and
`EntriesApart` and `solcore_apart` on a hash the test leaves abstract. A premise in `assuming` decides
`both`'s split or supplies the instance the law of `put` needs. -/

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

-- A premise must give a proposition at the initial state, with no holes.
solcore_prepare Sol.TestStd.std.both.definition as BothTrue

/-- error: Type mismatch -/
#guard_msgs (substring := true) in
solcore_outcomes BothTrue assuming [True]

-- The heap the run will introduce is out of scope here.
/-- error: Unknown identifier `h` -/
#guard_msgs (substring := true) in
solcore_outcomes BothTrue assuming [fun _ => (Heap.evm h).memorySize = 0]

/-- error: solcore_outcomes: the premise has an unassigned part -/
#guard_msgs (substring := true) in
solcore_outcomes BothTrue assuming [fun _ => _]

-- The premise names the first parameter and leaves just one of the two paths.
/-- info: 1 paths in -/
#guard_msgs (substring := true) in
solcore_outcomes? BothTrue assuming [fun _ => x = true]

example {p : Program} (ext : Sol.TestStd.program.Extends p) (x y : Bool) (s : Evm.State)
    (first : x = true) : Returns p (BothTrue.body p) [] [.bool x, .bool y] s (.bool y) s :=
  BothTrue.returns ext x y s first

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

-- An assembly block is not run: the report names the tactic that runs one.
/--
error: solcore_outcomes: the run stops at a term with no condition to split on
A run does not go through an assembly block. To go on, state the law of the function that holds the block and prove it with `solcore_opcode`, which runs its assembly blocks with `n` steps of Yul fuel and takes facts as a run does (docs/proving.md, section 12):
  solcore_opcode Sstore fuel n [facts]
Set `solcore.outcomes.stopTerm` to `true` to see the whole term.
-/
#guard_msgs in
solcore_outcomes Sstore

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

-- `putAt` calls `put`, whose law here takes an instance on the state it starts in.
class Ready (s : Evm.State) : Prop where
  empty : s.memorySize = 0

@[solcore_law] theorem putSlot_ready {p : Program} (ext : Sol.TestStd.program.Extends p)
    (k v : Word) (h : Heap) [Ready h.evm] :
    CallOutcome (invokeBody p (PutSlot.body p) [] [slotValue k, .word v]) h (.ok .unit)
      (Evm.sstore k v h.evm) := by
  solcore_run PutSlot [nominalWord]

/--
Solcore.Prove.Tactic.Test.Paths.putSlot_ready:
    an instance of Ready h.evm
-/
#guard_msgs (substring := true) in
solcore_outcomes PutAt

/--
To go on, pass what the law needs. A proved fact goes in `using [...]`. A premise on the state the body starts in, which this report writes `h.evm`, goes in `assuming [fun s => ...]`, and so does an instance.
Set `solcore.outcomes.stopTerm` to `true` to see the whole term.
-/
#guard_msgs (substring := true) in
solcore_outcomes PutAt

solcore_outcomes Sol.TestStd.std.putAt.definition as Write assuming [fun s => Ready s]
  at [slotTy] with evidenceDictionary [implEvidence Sol.TestStd.std.«impl#Put<slot>».signature [] []]

example {p : Program} (ext : Sol.TestStd.program.Extends p) (k v : Word) (s : Evm.State)
    (ready : Ready s) :
    Returns p (Write.body p) Write.evidence [slotForm k, .word v] s .unit (Evm.sstore k v s) :=
  Write.returns ext k v s ready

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
