import EntryCodecsTest.Methods
import StdProofs.Entry

/-! The entry theorems of the contracts in `src/main.sol` whose methods return one word: a
transaction calling each method returns the method's result, encoded, given calldata whose words
std's decoder takes. `Rejects` states what a word it does not take does. `Results` has the
methods that return several words, `StringArgument` one that also takes a string. -/

open Solcore Solcore.Prove

namespace EntryCodecsTest
open StdLaws StdLaws.Entry SourceSemantics Dynamic Eval
open Core (Word)

solcore_prepare_entry Sol.Main.main.Words.contract as WordsEntry
solcore_prepare_entry Sol.Main.main.UnsignedWidths.contract as UnsignedEntry
solcore_prepare_entry Sol.Main.main.SignedWidths.contract as SignedEntry
solcore_prepare_entry Sol.Main.main.Mixed.contract as MixedEntry

solcore_entry_frame flag_returns using flag_law
solcore_entry WordsEntry["flag"] using flag_returns as flag_entry
solcore_entry_frame flag_true_returns using flag_true_law
solcore_entry WordsEntry["flag"] using flag_true_returns as flag_true_entry
solcore_entry_frame b4_returns using b4_law
solcore_entry WordsEntry["b4"] using b4_returns as b4_entry
solcore_entry_frame b32_returns using b32_law
solcore_entry WordsEntry["b32"] using b32_returns as b32_entry
solcore_entry_frame u8_returns using u8_law
solcore_entry UnsignedEntry["u8"] using u8_returns as u8_entry
solcore_entry_frame u16_returns using u16_law
solcore_entry UnsignedEntry["u16"] using u16_returns as u16_entry
solcore_entry_frame u32_returns using u32_law
solcore_entry UnsignedEntry["u32"] using u32_returns as u32_entry
solcore_entry_frame u64_returns using u64_law
solcore_entry UnsignedEntry["u64"] using u64_returns as u64_entry
solcore_entry_frame u128_returns using u128_law
solcore_entry UnsignedEntry["u128"] using u128_returns as u128_entry
solcore_entry_frame i8_returns using i8_law
solcore_entry SignedEntry["i8"] using i8_returns as i8_entry
solcore_entry_frame i16_returns using i16_law
solcore_entry SignedEntry["i16"] using i16_returns as i16_entry
solcore_entry_frame i32_returns using i32_law
solcore_entry SignedEntry["i32"] using i32_returns as i32_entry
solcore_entry_frame i64_returns using i64_law
solcore_entry SignedEntry["i64"] using i64_returns as i64_entry
solcore_entry_frame i128_returns using i128_law
solcore_entry SignedEntry["i128"] using i128_returns as i128_entry
solcore_entry_frame i256_returns using i256_law
solcore_entry WordsEntry["i256"] using i256_returns as i256_entry
solcore_entry_frame who_returns using who_law
solcore_entry WordsEntry["who"] using who_returns as who_entry
solcore_entry_frame mixed_returns using mixed_law
solcore_entry MixedEntry["mixed"] using mixed_returns as mixed_entry
solcore_entry_frame six_returns using six_law
solcore_entry MixedEntry["six"] using six_returns as six_entry
solcore_entry_frame pairAdapter_returns using pairAdapter_law
solcore_entry MixedEntry["pair"] using pairAdapter_returns as pair_entry

/-! Some of the statements above, at their full types: an unsigned and a signed width, `bytes4`,
six arguments and the tuple parameter. -/

example : ∀ (w : Word) (s : Evm.State),
    s.call.calldata = callBytes UnsignedEntry.Methods.u8.word [w] → Evm.callvalue s = Word.zero →
    U8Clean w →
    EntryOutputs Sol.Main.program (UnsignedEntry.Runtime.body Sol.Main.program) [] [] s
      (Evm.wordBytes (w.bitAnd u8Max)) (wordEncoded (entryMemory s) (w.bitAnd u8Max)) :=
  u8_entry

example : ∀ (w : Word) (s : Evm.State),
    s.call.calldata = callBytes SignedEntry.Methods.i16.word [w] → Evm.callvalue s = Word.zero →
    I16Clean w →
    EntryOutputs Sol.Main.program (SignedEntry.Runtime.body Sol.Main.program) [] [] s
      (Evm.wordBytes ((Word.ofNatModulo 1).signExtend w))
      (wordEncoded (entryMemory s) ((Word.ofNatModulo 1).signExtend w)) :=
  i16_entry

example : ∀ (w : Word) (s : Evm.State),
    s.call.calldata = callBytes WordsEntry.Methods.b4.word [bytes4Wire w] →
    Evm.callvalue s = Word.zero → Bytes4Clean w →
    EntryOutputs Sol.Main.program (WordsEntry.Runtime.body Sol.Main.program) [] [] s
      (Evm.wordBytes (bytes4Wire w)) (wordEncoded (entryMemory s) (bytes4Wire w)) :=
  b4_entry

/-- The first four bytes of the padded word give the `bytes4` argument. -/
example (s : Evm.State) (fits : s.call.calldata.length < Core.wordModulus)
    (header : s.call.calldata.take 4 = WordsEntry.Methods.b4.wire) (zero : Evm.callvalue s = Word.zero)
    (full : 36 ≤ s.call.calldata.length) (clean0 : Bytes4Padded (wordAt s 4)) :
    EntryOutputs Sol.Main.program (WordsEntry.Runtime.body Sol.Main.program) [] [] s
      (Evm.wordBytes (bytes4Wire ((wordAt s 4).shiftRight (Word.ofNatModulo 224))))
      (wordEncoded (entryMemory s) (bytes4Wire ((wordAt s 4).shiftRight (Word.ofNatModulo 224)))) :=
  b4_entry.reads (s := s) (fits := fits) (header := header) (zero := zero) (full := full) (clean0 := clean0)

/-- A `bool` argument is whether its word is not zero. -/
example (s : Evm.State) (fits : s.call.calldata.length < Core.wordModulus)
    (header : s.call.calldata.take 4 = WordsEntry.Methods.flag.wire) (zero : Evm.callvalue s = Word.zero)
    (full : 36 ≤ s.call.calldata.length) (clean0 : BoolClean (wordAt s 4)) :
    EntryOutputs Sol.Main.program (WordsEntry.Runtime.body Sol.Main.program) [] [] s
      (Evm.wordBytes (flagWord (decide (wordAt s 4 ≠ Word.zero))))
      (wordEncoded (entryMemory s) (flagWord (decide (wordAt s 4 ≠ Word.zero)))) :=
  flag_entry.reads s fits header zero full clean0

/-- Six arguments: each checked word has its premise `clean<k>`, and the `uint256` has none. -/
example (s : Evm.State) (fits : s.call.calldata.length < Core.wordModulus)
    (header : s.call.calldata.take 4 = MixedEntry.Methods.six.wire) (zero : Evm.callvalue s = Word.zero)
    (full : 196 ≤ s.call.calldata.length) (clean0 : BoolClean (wordAt s 4))
    (clean1 : U8Clean (wordAt s 36)) (clean2 : AddressClean (wordAt s 68))
    (clean3 : Bytes4Padded (wordAt s 100)) (clean4 : I64Clean (wordAt s 132)) :
    EntryOutputs Sol.Main.program (MixedEntry.Runtime.body Sol.Main.program) [] [] s
      (Evm.wordBytes ((Word.ofNatModulo 7).signExtend (wordAt s 132)))
      (wordEncoded (entryMemory s) ((Word.ofNatModulo 7).signExtend (wordAt s 132))) :=
  six_entry.reads (s := s) (fits := fits) (header := header) (zero := zero) (full := full)
    (clean0 := clean0) (clean1 := clean1) (clean2 := clean2) (clean3 := clean3) (clean4 := clean4)

/-- A method theorem at a constant argument gives the theorem at exact calldata. -/
example : ∀ (s : Evm.State),
    s.call.calldata = callBytes WordsEntry.Methods.flag.word [flagWord true] → Evm.callvalue s = Word.zero →
    EntryOutputs Sol.Main.program (WordsEntry.Runtime.body Sol.Main.program) [] [] s
      (Evm.wordBytes (flagWord true)) (wordEncoded (entryMemory s) (flagWord true)) :=
  flag_true_entry

-- `reads` puts the words read for a method theorem's argument variables. A theorem at a constant
-- has none, and a tuple parameter is not a row of separate words: neither gets `reads`.
run_cmd
  let env ← Lean.getEnv
  for name in [``flag_entry, ``six_entry] do
    unless env.contains (name ++ `reads) do throwError "{name}.reads is missing"
  for name in [``flag_true_entry, ``pair_entry] do
    if env.contains (name ++ `reads) then throwError "{name}.reads was not expected"

example : ∀ (a : Bool) (b c d e f : Word) (s : Evm.State),
    s.call.calldata = callBytes MixedEntry.Methods.six.word [flagWord a, b, c, bytes4Wire d, e, f] →
    Evm.callvalue s = Word.zero → U8Clean b → AddressClean c → Bytes4Clean d → I64Clean e →
    EntryOutputs Sol.Main.program (MixedEntry.Runtime.body Sol.Main.program) [] [] s
      (Evm.wordBytes ((Word.ofNatModulo 7).signExtend e))
      (wordEncoded (entryMemory s) ((Word.ofNatModulo 7).signExtend e)) :=
  six_entry

example : ∀ (a : Bool) (w : Word) (s : Evm.State),
    s.call.calldata = callBytes MixedEntry.Methods.pair.word [flagWord a, w] →
    Evm.callvalue s = Word.zero → U8Clean w →
    EntryOutputs Sol.Main.program (MixedEntry.Runtime.body Sol.Main.program) [] [] s
      (Evm.wordBytes (w.bitAnd u8Max)) (wordEncoded (entryMemory s) (w.bitAnd u8Max)) :=
  pair_entry

end EntryCodecsTest
