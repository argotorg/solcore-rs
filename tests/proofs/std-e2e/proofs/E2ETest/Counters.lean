import StdProofs
import Sol.Main

/-! The counters of `tests/e2e`: `121counter`, `122counters` and `123stackAndStorage` (the modules
`counter`, `counters` and `stack_and_storage` of `Sol.Main`), each a `run()` that adds to `word`
fields in storage and returns the sum as a `uint256`, proved with std's laws of word storage and
word arithmetic. `stack_and_storage`'s run assigns a local declared without a value; its first
write is at the heap's own length, which `solcore_run`'s equations reach only with
`writeValue?_fresh_zero` among the facts. `120basicCounter` is not in the project: its `Num.add` at
`word` is `std`'s generic `Num<$0>.add`, which has a law at `uint256` only. -/

namespace Solcore.Prove.E2ETest.Counters
open StdLaws SourceSemantics Dynamic Eval
open Core (Word)

solcore_field Sol.Main.counter.Counter.contract["counter"] as CounterField, counterSlot
solcore_prepare Sol.Main.counter.Counter.contract["run"] as CounterRun
solcore_field Sol.Main.counters.Counter.contract["counter1"] as Counters1, counters1Slot
solcore_field Sol.Main.counters.Counter.contract["counter3"] as Counters3, counters3Slot
solcore_prepare Sol.Main.counters.Counter.contract["run"] as CountersRun
solcore_field Sol.Main.stack_and_storage.Counter.contract["counter1"] as Stack1, stack1Slot
solcore_field Sol.Main.stack_and_storage.Counter.contract["counter3"] as Stack3, stack3Slot
solcore_prepare Sol.Main.stack_and_storage.Counter.contract["run"] as StackRun

section
variable {p : Program} (ext : Sol.Main.program.Extends p)
include ext

theorem counter_run (s : Evm.State) :
    Returns p (CounterRun.body p) [] [] s (uintValue ((s.storage counterSlot).add (Word.ofNatModulo 1)))
      (Evm.sstore counterSlot ((s.storage counterSlot).add (Word.ofNatModulo 1)) s) := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run CounterRun [uint_constructed]

theorem counters_run (s : Evm.State) :
    Returns p (CountersRun.body p) [] [] s
      (uintValue (((s.storage counters1Slot).add (Word.ofNatModulo 1)).add
        ((s.storage counters3Slot).add (Word.ofNatModulo 2))))
      (Evm.sstore counters3Slot ((s.storage counters3Slot).add (Word.ofNatModulo 2))
        (Evm.sstore counters1Slot ((s.storage counters1Slot).add (Word.ofNatModulo 1)) s)) := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run CountersRun [uint_constructed]

theorem stackAndStorage_run (s : Evm.State) :
    Returns p (StackRun.body p) [] [] s
      (uintValue (((s.storage stack1Slot).add (Word.ofNatModulo 1)).add
        ((s.storage stack3Slot).add (Word.ofNatModulo 2))))
      (Evm.sstore stack3Slot ((s.storage stack3Slot).add (Word.ofNatModulo 2))
        (Evm.sstore stack1Slot ((s.storage stack1Slot).add (Word.ofNatModulo 1)) s)) := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run StackRun [uint_constructed, writeValue?_fresh_zero]
end
end Solcore.Prove.E2ETest.Counters
