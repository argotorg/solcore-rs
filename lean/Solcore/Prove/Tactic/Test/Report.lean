import Solcore.Prove.Tactic.Test.Library
import Solcore.Prove.Tactic.Test.Storage
import Solcore.Prove.Tactic.Test.Runs

/-! The report of a stopped run (`Tactic/Report.lean`), one kind at a time, on the fixture's bodies,
and the cases where it must say nothing. Most `example`s fail on purpose: `#guard_msgs` checks the
report and drops the error, and a failing `example` adds no constant. -/

namespace Solcore.Prove.Tactic.Test.Report
open Fixture Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word)

solcore_prepare Sol.TestMain.main.isSame.definition as IsSame
solcore_prepare Sol.TestStd.std.unbox.definition as Unbox at [.word]

section
variable {p : Program} (ext : Sol.TestStd.program.Extends p)
include ext

/-! A condition the run did not decide: at an `if`, at a `match` on a word's labels, and in a
law's result. -/

/--
info: solcore_run Checked stopped at the `if` (std.sol, source statement 1 of checked).
The run did not decide its condition with the facts it had:
  n < lo
To go on, pass it or its negation as a fact, in this form; for both cases:
  by_cases c : n < lo <;> solcore_run Checked [c]
-/
#guard_msgs (info, drop error) in
example (n lo hi : Int) (h : Heap) :
    CallOutcome (applyFunction p Checked.instantiation [] [.integer n, .integer lo, .integer hi]) h
      (.ok (.word (Word.ofIntModulo n))) h.evm := by
  solcore_run Checked

/--
info: solcore_run Checked stopped at the `if` (std.sol, source statement 1 of checked).
The run did not decide its condition with the facts it had:
  n < lo
To go on, pass the hypothesis `lower` as a fact.
-/
#guard_msgs (info, drop error) in
example (n lo hi : Int) (h : Heap) (lower : ¬ n < lo) :
    CallOutcome (applyFunction p Checked.instantiation [] [.integer n, .integer lo, .integer hi]) h
      (.ok (.word (Word.ofIntModulo n))) h.evm := by
  solcore_run Checked

/-! The fact states the unfolded equation of a folded condition. -/

/--
info: solcore_step Checked stopped at a condition; the report did not find where in the body it is.
The run did not decide this condition with the facts it had:
  Runs.Clean x
The run has `clean` among its facts but does not decide this condition. To go on, state `clean` in the form shown.
-/
#guard_msgs (info, drop error) in
example (x : Word) (h : Heap) (a b : EvalM Value)
    (clean : x.shiftRight (Word.ofNatModulo 160) = Word.zero) :
    EvalM.outcome (if Runs.Clean x then a else b) h = none ∧ True := by
  solcore_step Checked in p [clean]

/--
info: solcore_run Nonzero stopped at the `match`; the report did not find its place, and the earliest part of the body the goal names is (std.sol, source statement 1 of nonzero).
The run did not decide which case it takes, which depends on:
  w = Word.zero
To go on, pass it or its negation as a fact, in this form; for both cases:
  by_cases c : w = Word.zero <;> solcore_run Nonzero [c]
-/
#guard_msgs (info, drop error) in
example (w : Word) (h : Heap) :
    CallOutcome (applyFunction p Nonzero.instantiation [] [.word w]) h
      (.ok (.bool (decide (w ≠ Word.zero)))) h.evm := by
  solcore_run Nonzero

/--
info: solcore_run Int8FromInteger stopped at a condition; the report did not find where in the body it is.
The run did not decide this condition with the facts it had:
  -128 ≤ n ∧ n ≤ 127
To go on, pass it or its negation as a fact, in this form; for both cases:
  by_cases c : -128 ≤ n ∧ n ≤ 127 <;> solcore_run Int8FromInteger [nominalWord, c]
-/
#guard_msgs (info, drop error) in
example (n : Int) (h : Heap)
    (guarded : ∀ k : Heap, CallOutcome (applyFunction p Checked.instantiation []
      [.integer n, .integer (-128), .integer 127]) k
      (if -128 ≤ n ∧ n ≤ 127 then .ok (.word (Word.ofIntModulo n))
        else .error (.refused (.failed "range"))) k.evm) :
    CallOutcome (invokeBody p (Int8FromInteger.body p) [] [.integer n]) h
      (.ok (nominalWord Sol.TestStd.std.int8.id (Word.ofIntModulo n))) h.evm := by
  solcore_run Int8FromInteger [nominalWord]

/-! The case split's name is one the context does not hold. -/

/--
info: solcore_run Checked stopped at the `if` (std.sol, source statement 2 of checked).
The run did not decide its condition with the facts it had:
  hi < n
To go on, pass it or its negation as a fact, in this form; for both cases:
  by_cases c1 : hi < n <;> solcore_run Checked [Int.not_lt.mpr c, c1]
-/
#guard_msgs (info, drop error) in
example (n lo hi : Int) (h : Heap) (c : lo ≤ n) :
    CallOutcome (applyFunction p Checked.instantiation [] [.integer n, .integer lo, .integer hi]) h
      (.ok (.word (Word.ofIntModulo n))) h.evm := by
  solcore_run Checked [Int.not_lt.mpr c]

/-! A `Reverts` statement, and an outcome on the right of its equation. -/

/--
info: solcore_run Checked stopped at the `if` (std.sol, source statement 1 of checked).
The run did not decide its condition with the facts it had:
  n < lo
To go on, pass it or its negation as a fact, in this form; for both cases:
  by_cases c : n < lo <;> solcore_run Checked [c]
-/
#guard_msgs (info, drop error) in
example (n lo hi : Int) (s : Evm.State) (bs : Evm.Bytes) :
    Reverts p (Checked.body p) [] [.integer n, .integer lo, .integer hi] s bs := by
  solcore_run Checked

/--
info: solcore_run Checked stopped at the `if` (std.sol, source statement 1 of checked).
The run did not decide its condition with the facts it had:
  n < lo
To go on, pass it or its negation as a fact, in this form; for both cases:
  by_cases c : n < lo <;> solcore_run Checked [c]
-/
#guard_msgs (info, drop error) in
example (n lo hi : Int) (h : Heap) (answer : Option (Except Stop Value × Heap)) :
    answer = (applyFunction p Checked.instantiation []
      [.integer n, .integer lo, .integer hi]).outcome h := by
  solcore_run Checked

/-! A call: with registered laws whose premises are not shown. -/

/--
info: solcore_run Int8FromInteger stopped at a call to `checked`; the body writes one call to `checked` (std.sol, source statement 1 of impl#Int<int8>.fromInteger).
The run applied no law to this call:
  applyFunction p Int8FromInteger.instantiation1 [] [Value.integer n, Value.integer (-128), Value.integer 127]
These laws tagged `@[solcore_law]` have a left side that matches it, and the run applies one only when it shows what the law needs. Under each, what the report did not find among the hypotheses:
  Solcore.Prove.Tactic.Test.Library.checked_law:
    -128 ≤ n
    n ≤ 127
  Solcore.Prove.Tactic.Test.Library.checked_overflow:
    n < -128 ∨ 127 < n
To go on, pass what the case you prove needs as facts, in this form.
-/
#guard_msgs (info, drop error) in
example (n : Int) (h : Heap) :
    CallOutcome (invokeBody p (Int8FromInteger.body p) [] [.integer n]) h
      (.ok (nominalWord Sol.TestStd.std.int8.id (Word.ofIntModulo n))) h.evm := by
  solcore_run Int8FromInteger [nominalWord]

/-! A callee passed as a value. -/

/--
info: solcore_run Relay stopped at a call of a value; the report did not find where in the body it is.
The callee is the value
  fn
and the run applied no law to this call. To go on, state its run as a premise, a `CallOutcome` of
  invokeBody p (Relay.method1 p) [] [Value.global fn, Value.word x]
pass a premise that gives it with what that premise needs, or use `solcore_obtain_call` (docs/proving.md, section 12, says what it needs).
-/
#guard_msgs (info, drop error) in
example (fn : GlobalFunction) (x v : Word) (h : Heap) :
    CallOutcome (applyFunction p Relay.instantiation Relay.evidence [.global fn, .word x]) h
      (.ok (.word v)) h.evm := by
  solcore_run Relay

/-! A scrutinee that is not a constructor value. -/

/--
info: solcore_run Unbox stopped at the `match`; the report did not find its place, and the earliest part of the body the goal names is (std.sol, source statement 1 of unbox).
It does not reduce: this part of what it matches on is not in constructor form:
  v
To go on, state it in constructor form in the statement, or split it before the run (`cases` on it).
-/
#guard_msgs (info, drop error) in
example (v : Value) (h : Heap) :
    CallOutcome (applyFunction p Unbox.instantiation [] [v]) h (.ok v) h.evm := by
  solcore_run Unbox

/-! A loop. -/

/--
info: solcore_run Clear stopped at the loop (std.sol, source statement 2 of clear).
A run does not go through a loop. To go on, prove the loop's law and rewrite by it (docs/proving.md, section 10):
  solcore_loop Clear as L
-/
#guard_msgs (info, drop error) in
example (start count : Word) (h : Heap) :
    CallOutcome (applyFunction p Clear.instantiation [] [.word start, .word count]) h (.ok .unit)
      h.evm := by
  solcore_run Clear

/-! An assembly block: a run does not go through one, and `solcore_opcode` does. -/

/--
info: solcore_run Sstore stopped at an assembly block; the report did not find where in the body it is.
A run does not go through an assembly block. To go on, state the law of the function that holds the block and prove it with `solcore_opcode`, which runs its assembly blocks with `n` steps of Yul fuel and takes facts as a run does (docs/proving.md, section 12):
  solcore_opcode Sstore fuel n [facts]
-/
#guard_msgs (info, drop error) in
example (k v : Word) (h : Heap) :
    CallOutcome (applyFunction p Sstore.instantiation [] [.word k, .word v]) h (.ok .unit)
      (Evm.sstore k v h.evm) := by
  solcore_run Sstore

example (k v : Word) (h : Heap) :
    CallOutcome (applyFunction p Sstore.instantiation [] [.word k, .word v]) h (.ok .unit)
      (Evm.sstore k v h.evm) := by
  solcore_opcode (maxSteps := 100000) Sstore fuel 0

/-! The end of the run: another outcome than the statement's. -/

/--
info: solcore_run Check left a goal that holds `False`: with the facts in scope, the statement does not hold (the body runs to another value, a revert or a form the evaluator does not cover, or a part of the statement is false). Compare the statement with the body.
-/
#guard_msgs (info, drop error) in
example (msg : Word) (h : Heap) :
    CallOutcome (applyFunction p Check.instantiation [] [.bool false, .word msg]) h (.ok .unit)
      h.evm := by
  solcore_run Check

/-! A storage read past a write, in goals stated for `solcore_step` (a run of `writes` without one
of its slot facts leaves a goal too large for a test): with no hypothesis on the two slots, and
with one the run's rules do not use. -/

/--
info: solcore_step Checked ran to the end: the goal shows no part of the body still to run. What is left of the statement:
  f (if (Evm.sstore k v s).storage j = Word.zero then a else b) = c
It reads slot
  j
past a write at slot
  k
and the report found no hypothesis that says whether the two differ. To go on, pass one of these as a fact, the first in this direction:
  j ≠ k
  j = k
To go on, pass the definitions your statement uses and the facts that close what is left, or correct the statement.
-/
#guard_msgs (info, drop error) in
example (f : Word → Word) (k j v a b c : Word) (s : Evm.State) :
    f (if (Evm.sstore k v s).storage j = Word.zero then a else b) = c ∧ True := by
  solcore_step Checked in p

/--
info: solcore_step Checked ran to the end: the goal shows no part of the body still to run. What is left of the statement:
  f (if (Evm.sstore k v s).storage j = Word.zero then a else b) = c
It reads slot
  j
past a write at slot
  k
and the read stays in the goal, though the hypothesis `apart` says how the two meet: the rules the run used do not read past the write with it.
To go on, pass the definitions your statement uses and the facts that close what is left, or correct the statement.
-/
#guard_msgs (info, drop error) in
example (f : Word → Word) (k j v a b c : Word) (s : Evm.State) (apart : j ≠ k) :
    f (if (Evm.sstore k v s).storage j = Word.zero then a else b) = c ∧ True := by
  solcore_step Checked in p [apart]

/-! A goal with no call of the prepared body: `solcore_run`'s own error, and no report; with the
report off, the same error; and a body equal to `Checked`'s under another name, at other
evidence. -/

/--
error: solcore_run Nonzero: the rewrite by the equation of the body prepared as Nonzero found no call of it, at its prepared type arguments and evidence, in the goal; the first `EvalM.outcome` in the goal is of
  applyFunction p Check.instantiation [] [Value.bool false, Value.word msg]
-/
#guard_msgs in
example (msg : Word) (h : Heap) :
    CallOutcome (applyFunction p Check.instantiation [] [.bool false, .word msg]) h (.ok .unit)
      h.evm := by
  solcore_run Nonzero

/--
error: solcore_run Nonzero: the rewrite by the equation of the body prepared as Nonzero found no call of it, at its prepared type arguments and evidence, in the goal; the first `EvalM.outcome` in the goal is of
  applyFunction p Check.instantiation [] [Value.bool false, Value.word msg]
-/
#guard_msgs in
set_option linter.solcore.runReport false in
example (msg : Word) (h : Heap) :
    CallOutcome (applyFunction p Check.instantiation [] [.bool false, .word msg]) h (.ok .unit)
      h.evm := by
  solcore_run Nonzero

/--
error: solcore_run Checked: the rewrite by the equation of the body prepared as Checked found no call of it, at its prepared type arguments and evidence, in the goal; the first `EvalM.outcome` in the goal is of
  invokeBody p (sb p) e [Value.integer n, Value.integer lo, Value.integer hi]
-/
#guard_msgs in
example (sb : Program → BodyInstance) (_same : sb = Checked.body) (e : EvidenceEnvironment)
    (n lo hi : Int) (h : Heap) :
    CallOutcome (invokeBody p (sb p) e [.integer n, .integer lo, .integer hi]) h
      (.ok (.word (Word.ofIntModulo n))) h.evm := by
  solcore_run Checked

/-! Nothing is reported: with the report off, for a run stopped on purpose and continued, and
for a goal that was a sibling of the run's. -/

#guard_msgs (info, drop error) in
set_option linter.solcore.runReport false in
example (n lo hi : Int) (h : Heap) :
    CallOutcome (applyFunction p Checked.instantiation [] [.integer n, .integer lo, .integer hi]) h
      (.ok (.word (Word.ofIntModulo n))) h.evm := by
  solcore_run Checked

#guard_msgs in
example (n lo hi : Int) (h : Heap) (lower : lo ≤ n) (upper : n ≤ hi) :
    CallOutcome (applyFunction p Checked.instantiation [] [.integer n, .integer lo, .integer hi]) h
      (.ok (.word (Word.ofIntModulo n))) h.evm := by
  solcore_run Checked
  solcore_step Checked in p [Int.not_lt.mpr lower, Int.not_lt.mpr upper]

#guard_msgs (info, drop error) in
example (msg : Word) (h : Heap) :
    CallOutcome (applyFunction p Check.instantiation [] [.bool true, .word msg]) h
      (.ok .unit) h.evm ∧ False := by
  constructor
  solcore_run Check

/-! A run continued by a later run that stops too: only the later one is reported. Two runs on
sibling goals: both are. -/

/--
info: solcore_step Checked stopped at the `if` (std.sol, source statement 2 of checked).
The run did not decide its condition with the facts it had:
  hi < n
To go on, pass it or its negation as a fact, in this form; for both cases:
  by_cases c : hi < n <;> solcore_step Checked in p [Int.not_lt.mpr lower, c]
-/
#guard_msgs (info, drop error) in
example (n lo hi : Int) (h : Heap) (lower : lo ≤ n) :
    CallOutcome (applyFunction p Checked.instantiation [] [.integer n, .integer lo, .integer hi]) h
      (.ok (.word (Word.ofIntModulo n))) h.evm := by
  solcore_run Checked
  solcore_step Checked in p [Int.not_lt.mpr lower]

/--
info: solcore_run Checked stopped at the `if` (std.sol, source statement 1 of checked).
The run did not decide its condition with the facts it had:
  n < lo
To go on, pass it or its negation as a fact, in this form; for both cases:
  by_cases c : n < lo <;> solcore_run Checked [c]
---
info: solcore_run Nonzero stopped at the `match`; the report did not find its place, and the earliest part of the body the goal names is (std.sol, source statement 1 of nonzero).
The run did not decide which case it takes, which depends on:
  w = Word.zero
To go on, pass it or its negation as a fact, in this form; for both cases:
  by_cases c : w = Word.zero <;> solcore_run Nonzero [c]
-/
#guard_msgs (info, drop error) in
example (n lo hi : Int) (w : Word) (h : Heap) :
    CallOutcome (applyFunction p Checked.instantiation [] [.integer n, .integer lo, .integer hi]) h
      (.ok (.word (Word.ofIntModulo n))) h.evm ∧
    CallOutcome (applyFunction p Nonzero.instantiation [] [.word w]) h
      (.ok (.bool (decide (w ≠ Word.zero)))) h.evm := by
  constructor
  solcore_run Checked
  rotate_left
  solcore_run Nonzero

/-! Past the budget, the report says only that. -/

/--
info: solcore_run Checked stopped; the reports of this command read goals within a fixed amount of work (`solcore.runReport.maxHeartbeats`), and this one needs more, so it says nothing about where or why.
-/
#guard_msgs (info, drop error) in
set_option solcore.runReport.maxHeartbeats 1 in
example (n lo hi : Int) (h : Heap) :
    CallOutcome (applyFunction p Checked.instantiation [] [.integer n, .integer lo, .integer hi]) h
      (.ok (.word (Word.ofIntModulo n))) h.evm := by
  solcore_run Checked

end

section
variable {q : Program} (ext : Sol.TestMain.program.Extends q)
include ext

/-! A call no law gives. -/

/--
info: solcore_run IsSame stopped at a call to `differ`; the report did not find where in the body it is.
The run applied no law to this call:
  applyFunction q IsSame.instantiation1
    [({ trait := ProgramTraitId.declaration Sol.TestStd.std.Same.id,
          subject := TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.builtin TypeSystem.BuiltinType.word),
          arguments := [] },
        TraitEvidence.implementation
          { trait := ProgramTraitId.declaration Sol.TestStd.std.Same.id,
            subject := TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.builtin TypeSystem.BuiltinType.word),
            arguments := [] }
          (ProgramImplId.declaration Sol.TestStd.std.«impl#Same<word>».id) [])]
    [Value.word x, Value.word y]
The report found no law tagged `@[solcore_law]` whose left side matches it. To go on, give the call a law, as a fact or tagged `@[solcore_law]`. Its body is `Sol.TestStd.std.differ.definition`: `solcore_prepare Sol.TestStd.std.differ.definition as F` prepares it, with `at [...]` and `with evidenceDictionary [...]` when it takes type arguments or evidence (`Tactic/Prepare/Command.lean`), and `solcore_run F` proves a `CallOutcome` law of it when the calls it makes have laws.
-/
#guard_msgs (info, drop error) in
example (x y : Word) (h : Heap) :
    CallOutcome (applyFunction q IsSame.instantiation [] [.word x, .word y]) h (.ok (.bool true))
      h.evm := by
  solcore_run IsSame

end

class MemorySize (s : Evm.State) (n : outParam Nat) : Prop where
  size : s.memorySize = n

section
variable {p : Program} (ext : Sol.TestRun.program.Extends p)
include ext

/-! The end of the run: part of the statement left. -/

/--
info: solcore_run Runs.Inner ran to the end: the goal shows no part of the body still to run. What is left of the statement:
  Evm.eq x x h.evm = Word.zero
To go on, pass the definitions your statement uses and the facts that close what is left, or correct the statement.
-/
#guard_msgs (info, drop error) in
example (x : Word) (h : Heap) :
    CallOutcome (applyFunction p Runs.Inner.instantiation [] [.word x]) h (.ok (.word Word.zero))
      h.evm := by
  solcore_run Runs.Inner

/-! The instance sought for `inner` shows the undetermined argument. With the instance,
only the inequality at the size it gives is left. -/

@[solcore_law] theorem inner_of_size (x : Word) (h : Heap) {n : Nat} [MemorySize h.evm n]
    (_room : 1 ≤ n) :
    CallOutcome (applyFunction p Runs.Inner.instantiation [] [.word x]) h
      (.ok (.word (Evm.eq x x h.evm))) h.evm :=
  Runs.inner_law ext x h

/--
Solcore.Prove.Tactic.Test.Report.inner_of_size:
    an instance of MemorySize h.evm ?n
    1 ≤ ?n
To go on, pass what the case you prove needs as facts, in this form. An instance comes from a hypothesis of the theorem, written in `[...]`.
-/
#guard_msgs (info, drop error, substring := true) in
example (x : Word) (h : Heap) :
    CallOutcome (applyFunction p Runs.Middle.instantiation [] [.word x]) h
      (.ok (.word (Evm.eq x x h.evm))) h.evm := by
  solcore_run Runs.Middle

/--
Solcore.Prove.Tactic.Test.Report.inner_of_size:
    1 ≤ 0
To go on, pass what the case you prove needs as facts, in this form.
-/
#guard_msgs (info, drop error, substring := true) in
example (x : Word) (h : Heap) [MemorySize h.evm 0] :
    CallOutcome (applyFunction p Runs.Middle.instantiation [] [.word x]) h
      (.ok (.word (Evm.eq x x h.evm))) h.evm := by
  solcore_run Runs.Middle

end

/-! `solcore_law_command` registers a command for a body only when the command and the body exist
and the body has no other command. -/

/--
error: no command solcore_no_such_command
-/
#guard_msgs in
solcore_law_command "solcore_no_such_command" for Sol.TestStd "std.differ"

/--
error: no command if
-/
#guard_msgs in
solcore_law_command "if" for Sol.TestStd "std.differ"

/--
error: Sol.TestStd has no body std.no_such_body
-/
#guard_msgs in
solcore_law_command "solcore_prepare" for Sol.TestStd "std.no_such_body"

/--
error: Sol.TestStd has no body unrelated:std.differ
-/
#guard_msgs in
solcore_law_command "solcore_prepare" for Sol.TestStd "unrelated:std.differ"

/-! `differ`'s law comes from `solcore_prepare` at its type argument and evidence, then
`solcore_run`; registered, a report on a call to it names the command. -/

solcore_law_command "solcore_prepare" for Sol.TestStd "std.differ"

/--
error: std.differ of Sol.TestStd is registered with the command solcore_prepare
-/
#guard_msgs in
solcore_law_command "solcore_loop" for Sol.TestStd "std.differ"

section
variable {q : Program} (ext : Sol.TestMain.program.Extends q)
include ext

/--
info: solcore_run IsSame stopped at a call to `differ`; the report did not find where in the body it is.
The run applied no law to this call:
  applyFunction q IsSame.instantiation1
    [({ trait := ProgramTraitId.declaration Sol.TestStd.std.Same.id,
          subject := TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.builtin TypeSystem.BuiltinType.word),
          arguments := [] },
        TraitEvidence.implementation
          { trait := ProgramTraitId.declaration Sol.TestStd.std.Same.id,
            subject := TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.builtin TypeSystem.BuiltinType.word),
            arguments := [] }
          (ProgramImplId.declaration Sol.TestStd.std.«impl#Same<word>».id) [])]
    [Value.word x, Value.word y]
The report found no law tagged `@[solcore_law]` whose left side matches it. To go on, give the call a law, as a fact or tagged `@[solcore_law]`. Its body is `Sol.TestStd.std.differ.definition`: `solcore_prepare Sol.TestStd.std.differ.definition as F` prepares it, with `at [...]` and `with evidenceDictionary [...]` when it takes type arguments or evidence (`Tactic/Prepare/Command.lean`), and `solcore_run F` proves a `CallOutcome` law of it when the calls it makes have laws.
`solcore_law_command` registers `solcore_prepare` as the command toward this body's law; std/proofs/README.md says what std's commands prove and what each needs first.
-/
#guard_msgs (info, drop error) in
example (x y : Word) (h : Heap) :
    CallOutcome (applyFunction q IsSame.instantiation [] [.word x, .word y]) h (.ok (.bool true))
      h.evm := by
  solcore_run IsSame

end

end Solcore.Prove.Tactic.Test.Report
