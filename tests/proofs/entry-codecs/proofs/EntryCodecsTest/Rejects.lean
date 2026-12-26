import EntryCodecsTest.Entry

/-! Short calldata and malformed argument words on rows of separate one-word arguments. At zero
value, a call with the method's selector and an incomplete head reverts with `truncatedSelector`.
With the whole head, the first word std's decoder rejects decides the error.
A `bool` above 1 gives `dirtyBool`, a `bytes4` with bits below its four bytes `dirtyBytes4`, a
width's word out of range `dirtyInteger`, and an `address` above 160 bits `dirtyAddressSelector`. -/

open Solcore Solcore.Prove

namespace EntryCodecsTest
open StdLaws StdLaws.Entry SourceSemantics Dynamic Eval
open Core (Word)

solcore_entry_rejects WordsEntry["b32"] short as b32_rejects_short
solcore_entry_rejects MixedEntry["six"] short as six_rejects_short

solcore_entry_rejects WordsEntry["flag"] at 0 as flag_rejects
solcore_entry_rejects WordsEntry["b4"] at 0 as b4_rejects
solcore_entry_rejects UnsignedEntry["u8"] at 0 as u8_rejects
solcore_entry_rejects UnsignedEntry["u16"] at 0 as u16_rejects
solcore_entry_rejects UnsignedEntry["u32"] at 0 as u32_rejects
solcore_entry_rejects UnsignedEntry["u64"] at 0 as u64_rejects
solcore_entry_rejects UnsignedEntry["u128"] at 0 as u128_rejects
solcore_entry_rejects SignedEntry["i8"] at 0 as i8_rejects
solcore_entry_rejects SignedEntry["i16"] at 0 as i16_rejects
solcore_entry_rejects SignedEntry["i32"] at 0 as i32_rejects
solcore_entry_rejects SignedEntry["i64"] at 0 as i64_rejects
solcore_entry_rejects SignedEntry["i128"] at 0 as i128_rejects
solcore_entry_rejects WordsEntry["who"] at 0 as who_rejects
solcore_entry_rejects MixedEntry["mixed"] at 0 as mixed_rejects_flag
solcore_entry_rejects MixedEntry["mixed"] at 2 as mixed_rejects_int16
solcore_entry_rejects MixedEntry["six"] at 0 as six_rejects_flag
solcore_entry_rejects MixedEntry["six"] at 1 as six_rejects_uint8
solcore_entry_rejects MixedEntry["six"] at 2 as six_rejects_address
solcore_entry_rejects MixedEntry["six"] at 3 as six_rejects_bytes4
solcore_entry_rejects MixedEntry["six"] at 4 as six_rejects_int64

/-- error: the argument 1 of mixed is of type uint256: std's decoder takes every word of it, so none is malformed -/
#guard_msgs in
solcore_entry_rejects MixedEntry["mixed"] at 1 as mixed_rejects_uint256

/-- error: mixed takes 3 arguments: there is no argument 5 -/
#guard_msgs in
solcore_entry_rejects MixedEntry["mixed"] at 5 as mixed_rejects_none

/-- error: the argument 0 of b32 is of type bytes32: std's decoder takes every word of it, so none is malformed -/
#guard_msgs in
solcore_entry_rejects WordsEntry["b32"] at 0 as b32_rejects

/-- error: the argument 0 of i256 is of type int256: std's decoder takes every word of it, so none is malformed -/
#guard_msgs in
solcore_entry_rejects WordsEntry["i256"] at 0 as i256_rejects

/-- error: pair takes a tuple or a dynamic value: `solcore_entry_rejects` takes rows of one-word arguments -/
#guard_msgs in
solcore_entry_rejects MixedEntry["pair"] at 0 as pair_rejects

/-- error: pair takes a tuple or a dynamic value: `solcore_entry_rejects` takes rows of one-word arguments -/
#guard_msgs in
solcore_entry_rejects MixedEntry["pair"] short as pair_rejects_short

/-! Some of the statements above at their full types. The short case takes no word checks.
With the whole head, every word after the rejected argument is free. -/

example : ∀ (s : Evm.State), s.call.calldata.length < Core.wordModulus →
    s.call.calldata.take 4 = MixedEntry.Methods.six.wire → Evm.callvalue s = Word.zero →
    s.call.calldata.length < 196 →
    EntryRevertsExact Sol.Main.program (MixedEntry.Runtime.body Sol.Main.program) [] [] s
      (errorBytes truncatedSelector) :=
  six_rejects_short

example : ∀ (s : Evm.State), s.call.calldata.length < Core.wordModulus →
    s.call.calldata.take 4 = WordsEntry.Methods.b4.wire → Evm.callvalue s = Word.zero →
    36 ≤ s.call.calldata.length → ¬ Bytes4Padded (wordAt s 4) →
    EntryRevertsExact Sol.Main.program (WordsEntry.Runtime.body Sol.Main.program) [] [] s
      (errorBytes dirtyBytes4) :=
  b4_rejects

example : ∀ (s : Evm.State), s.call.calldata.length < Core.wordModulus →
    s.call.calldata.take 4 = WordsEntry.Methods.who.wire → Evm.callvalue s = Word.zero →
    36 ≤ s.call.calldata.length → ¬ AddressClean (wordAt s 4) →
    EntryRevertsExact Sol.Main.program (WordsEntry.Runtime.body Sol.Main.program) [] [] s
      (errorBytes dirtyAddressSelector) :=
  who_rejects

example : ∀ (s : Evm.State), s.call.calldata.length < Core.wordModulus →
    s.call.calldata.take 4 = MixedEntry.Methods.six.wire → Evm.callvalue s = Word.zero →
    196 ≤ s.call.calldata.length → BoolClean (wordAt s 4) → U8Clean (wordAt s 36) →
    AddressClean (wordAt s 68) → Bytes4Padded (wordAt s 100) → ¬ I64Clean (wordAt s 132) →
    EntryRevertsExact Sol.Main.program (MixedEntry.Runtime.body Sol.Main.program) [] [] s
      (errorBytes dirtyInteger) :=
  six_rejects_int64

end EntryCodecsTest
