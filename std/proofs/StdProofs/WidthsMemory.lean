import StdProofs.ABI.MemoryReader
import StdProofs.Signed

/-! The unsigned and signed widths' `decode` at the memory reader `MemoryWordReader`, one line
per width; their calldata `decode` is `Unsigned`'s and `Signed`'s. The decoded word is the word at
`ptr + off`, checked by the width's constructor (`intN(w)`, `uintN(w)`): a dirty word reverts with
`DirtyHigherBitsForInteger()`. `int256` checks nothing. -/

namespace Solcore.Prove.StdLaws

solcore_abi_memory_word_decode Sol.Std.unsigned.uint8 as U8DecodeMemory giving u8Value checking U8Clean
  named u8DecodeMemory_law
solcore_abi_memory_word_decode Sol.Std.unsigned.uint16 as U16DecodeMemory giving u16Value checking U16Clean
  named u16DecodeMemory_law
solcore_abi_memory_word_decode Sol.Std.unsigned.uint32 as U32DecodeMemory giving u32Value checking U32Clean
  named u32DecodeMemory_law
solcore_abi_memory_word_decode Sol.Std.unsigned.uint64 as U64DecodeMemory giving u64Value checking U64Clean
  named u64DecodeMemory_law
solcore_abi_memory_word_decode Sol.Std.unsigned.uint128 as U128DecodeMemory giving u128Value checking U128Clean
  named u128DecodeMemory_law
solcore_abi_memory_word_decode Sol.Std.signed.int8 as I8DecodeMemory giving i8Value checking I8Clean
  named i8DecodeMemory_law
solcore_abi_memory_word_decode Sol.Std.signed.int16 as I16DecodeMemory giving i16Value checking I16Clean
  named i16DecodeMemory_law
solcore_abi_memory_word_decode Sol.Std.signed.int32 as I32DecodeMemory giving i32Value checking I32Clean
  named i32DecodeMemory_law
solcore_abi_memory_word_decode Sol.Std.signed.int64 as I64DecodeMemory giving i64Value checking I64Clean
  named i64DecodeMemory_law
solcore_abi_memory_word_decode Sol.Std.signed.int128 as I128DecodeMemory giving i128Value checking I128Clean
  named i128DecodeMemory_law
solcore_abi_memory_word_decode Sol.Std.signed.int256 as I256DecodeMemory giving int256Value
  named i256DecodeMemory_law

end Solcore.Prove.StdLaws
