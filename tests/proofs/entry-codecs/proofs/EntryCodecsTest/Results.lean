import EntryCodecsTest.Methods
import StdProofs.Entry

/-! The entry theorems of `Results` in `src/main.sol`, whose methods return several words: a
transaction calling each method returns the bytes of its result words in order, and the guard
supplies the room for each encoding. `wrapped` returns a single tuple, through the compiler's
adapter. -/

open Solcore Solcore.Prove

namespace EntryCodecsTest
open StdLaws StdLaws.Entry SourceSemantics Dynamic Eval
open Core (Word)

solcore_prepare_entry Sol.Main.main.Results.contract as ResultsEntry

solcore_entry_frame two_returns using two_law
solcore_entry ResultsEntry["two"] using two_returns as two_entry
solcore_entry_frame triple_returns using triple_law
solcore_entry ResultsEntry["triple"] using triple_returns as triple_entry
solcore_entry_frame exchange_returns using exchange_law
solcore_entry ResultsEntry["exchange"] using exchange_returns as exchange_entry
solcore_entry_frame wrappedAdapter_returns using wrappedAdapter_law
solcore_entry ResultsEntry["wrapped"] using wrappedAdapter_returns as wrapped_entry

-- An empty head needs only the length word, even at the end of memory.
example (s : Evm.State) (room : OutputSpace 32 s) :
    resultBytes (UnitEnc.run ()) UnitEnc.width s = [] :=
  (WritesWords.result (UnitEnc.writes ()) UnitEnc.width rfl s room).2

example : ∀ (x y : Word) (s : Evm.State),
    s.call.calldata = callBytes ResultsEntry.Methods.two.word [x, y] → Evm.callvalue s = Word.zero →
    EntryOutputs Sol.Main.program (ResultsEntry.Runtime.body Sol.Main.program) [] [] s
      (Evm.wordBytes x ++ Evm.wordBytes y)
      (ResultsEntry.Methods.two.Codec.Output.final (x, y) (entryMemory s)) :=
  two_entry

example : ∀ (a : Word) (b : Bool) (c : Word) (s : Evm.State),
    s.call.calldata = callBytes ResultsEntry.Methods.triple.word [a, flagWord b, c] →
    Evm.callvalue s = Word.zero → AddressClean a → U8Clean c →
    EntryOutputs Sol.Main.program (ResultsEntry.Runtime.body Sol.Main.program) [] [] s
      (Evm.wordBytes a ++ Evm.wordBytes (flagWord b) ++ Evm.wordBytes (c.bitAnd u8Max))
      (ResultsEntry.Methods.triple.Codec.Output.final (a, b, c) (entryMemory s)) :=
  triple_entry

example (s : Evm.State) (fits : s.call.calldata.length < Core.wordModulus)
    (header : s.call.calldata.take 4 = ResultsEntry.Methods.triple.wire) (zero : Evm.callvalue s = Word.zero)
    (full : 100 ≤ s.call.calldata.length) (clean0 : AddressClean (wordAt s 4))
    (clean1 : BoolClean (wordAt s 36)) (clean2 : U8Clean (wordAt s 68)) :
    EntryOutputs Sol.Main.program (ResultsEntry.Runtime.body Sol.Main.program) [] [] s
      (Evm.wordBytes (wordAt s 4) ++ Evm.wordBytes (flagWord (decide (wordAt s 36 ≠ Word.zero))) ++
        Evm.wordBytes ((wordAt s 68).bitAnd u8Max))
      (ResultsEntry.Methods.triple.Codec.Output.final
        (wordAt s 4, decide (wordAt s 36 ≠ Word.zero), wordAt s 68) (entryMemory s)) :=
  triple_entry.reads s fits header zero full clean0 clean1 clean2

example : ∀ (x : Word) (s : Evm.State),
    s.call.calldata = callBytes ResultsEntry.Methods.exchange.word [x] → Evm.callvalue s = Word.zero →
    EntryOutputs Sol.Main.program (ResultsEntry.Runtime.body Sol.Main.program) [] [] s
      (Evm.wordBytes ((entryMemory s).storage savedSlot) ++ Evm.wordBytes x)
      (ResultsEntry.Methods.exchange.Codec.Output.final ((entryMemory s).storage savedSlot, x)
        (Evm.sstore savedSlot x (entryMemory s))) :=
  exchange_entry

/-- The returned words are the old and new values, and the field holds the new one. -/
example (x : Word) (s : Evm.State) (wire : s.call.calldata = callBytes ResultsEntry.Methods.exchange.word [x])
    (zero : Evm.callvalue s = Word.zero) :
    ∃ final, EntryOutputs Sol.Main.program (ResultsEntry.Runtime.body Sol.Main.program) [] [] s
      (Evm.wordBytes (s.storage savedSlot) ++ Evm.wordBytes x) final ∧ final.storage savedSlot = x := by
  have run := exchange_entry x s wire zero
  rw [storage_entryMemory] at run
  refine ⟨_, run, ?_⟩
  rw [ResultsEntry.Methods.exchange.Codec.Output.storage_final, storage_same]

example : ∀ (x y : Word) (s : Evm.State),
    s.call.calldata = callBytes ResultsEntry.Methods.wrapped.word [x, y] → Evm.callvalue s = Word.zero →
    EntryOutputs Sol.Main.program (ResultsEntry.Runtime.body Sol.Main.program) [] [] s
      (Evm.wordBytes y ++ Evm.wordBytes x)
      (ResultsEntry.Methods.wrapped.Codec.Output.final (y, x) (entryMemory s)) :=
  wrapped_entry

end EntryCodecsTest
