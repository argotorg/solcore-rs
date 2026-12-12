import StdProofs

/-! The laws that `Unsigned`'s and `Signed`'s width commands generate. A command builds each name
from the width and a suffix, so the names and statements appear nowhere in std's proofs: this file
shows them. Each law of `uint16` and `int16` is `#check`ed below, so its statement shows in an
editor and in the build log; the other widths' laws are the same with the width's own value,
bound and mask. The lists at the end name every width's laws: a ``` ``name ``` literal does not
elaborate when its constant is missing, so the build checks that each exists.

- `solcore_unsigned_base N`: `uNOf_law`, `uNRep_law`, `uNAdd_law`.
- `solcore_unsigned N`: the other impls; through `solcore_word_struct_laws` the struct laws
  (`Static` to `Copy`), and through `solcore_shifts_by` the four laws `ShiftByUN.…`.
- `solcore_unsigned_shifts N`: `<<` and `>>` by each shift-amount type (`Shl…`, `Shr…`).
- `solcore_signed_base N`: `iNOf_law`, `iNRep_law`, `iNAbs_law` (below `int256`).
- `solcore_signed N`: the other impls, the shifts and the struct laws, and below `int256` the
  wrapping operations (`UAdd` to `UMod`). -/

namespace Solcore.Prove.StdProofsTest.TWidths
open Lean Solcore.Prove.StdLaws

/-! ### Each law at `uint16` -/

#check @u16Of_law
#check @u16Rep_law
#check @u16Add_law
#check @u16Abs_law
#check @u16Sub_law
#check @u16Mul_law
#check @u16Div_law
#check @u16Mod_law
#check @u16UDiv_law
#check @u16UMod_law
#check @u16And_law
#check @u16Or_law
#check @u16Xor_law
#check @u16UAdd_law
#check @u16USub_law
#check @u16UMul_law
#check @u16Not_law
#check @u16Amount_law
#check @u16Eq_law
#check @u16Gt_law
#check @u16Min_law
#check @u16MaxVal_law
#check @u16Static_law
#check @u16Into_law
#check @u16Decode_law
#check @u16Size_law
#check @u16TypeLoad_law
#check @u16TypeStore_law
#check @u16Write_law
#check @u16Store_law
#check @u16Load_law
#check @u16Copy_law
#check @u16ShlWord_law
#check @u16ShrWord_law
#check @u16ShlUint_law
#check @u16ShrUint_law
#check @u16ShlU8_law
#check @u16ShrU8_law
#check @u16ShlU16_law
#check @u16ShrU16_law
#check @u16ShlU32_law
#check @u16ShrU32_law
#check @u16ShlU64_law
#check @u16ShrU64_law
#check @u16ShlU128_law
#check @u16ShrU128_law
#check @ShiftByU16.WordShl.law
#check @ShiftByU16.WordShr.law
#check @ShiftByU16.UintShl.law
#check @ShiftByU16.UintShr.law

/-! ### Each law at `int16` -/

#check @i16Of_law
#check @i16Rep_law
#check @i16Abs_law
#check @i16Add_law
#check @i16Sub_law
#check @i16Mul_law
#check @i16Div_law
#check @i16Mod_law
#check @i16And_law
#check @i16Or_law
#check @i16Xor_law
#check @i16Not_law
#check @i16ShlWord_law
#check @i16ShrWord_law
#check @i16ShlUint_law
#check @i16ShrUint_law
#check @i16ShlU8_law
#check @i16ShrU8_law
#check @i16ShlU16_law
#check @i16ShrU16_law
#check @i16ShlU32_law
#check @i16ShrU32_law
#check @i16ShlU64_law
#check @i16ShrU64_law
#check @i16ShlU128_law
#check @i16ShrU128_law
#check @i16Eq_law
#check @i16Gt_law
#check @i16Min_law
#check @i16Max_law
#check @i16Static_law
#check @i16Into_law
#check @i16Decode_law
#check @i16Size_law
#check @i16TypeLoad_law
#check @i16TypeStore_law
#check @i16Write_law
#check @i16Store_law
#check @i16Load_law
#check @i16Copy_law
#check @i16UAdd_law
#check @i16USub_law
#check @i16UMul_law
#check @i16UDiv_law
#check @i16UMod_law

/-! ### Every width's laws, by name -/

/-- `uint8`. -/
example : List Name := [
  ``u8Of_law, ``u8Rep_law, ``u8Add_law, ``u8Abs_law, ``u8Sub_law, ``u8Mul_law, ``u8Div_law,
  ``u8Mod_law, ``u8UDiv_law, ``u8UMod_law, ``u8And_law, ``u8Or_law, ``u8Xor_law, ``u8UAdd_law,
  ``u8USub_law, ``u8UMul_law, ``u8Not_law, ``u8Amount_law, ``u8Eq_law, ``u8Gt_law, ``u8Min_law,
  ``u8MaxVal_law, ``u8Static_law, ``u8Into_law, ``u8Decode_law, ``u8Size_law, ``u8TypeLoad_law,
  ``u8TypeStore_law, ``u8Write_law, ``u8Store_law, ``u8Load_law, ``u8Copy_law, ``u8ShlWord_law,
  ``u8ShrWord_law, ``u8ShlUint_law, ``u8ShrUint_law, ``u8ShlU8_law, ``u8ShrU8_law, ``u8ShlU16_law,
  ``u8ShrU16_law, ``u8ShlU32_law, ``u8ShrU32_law, ``u8ShlU64_law, ``u8ShrU64_law, ``u8ShlU128_law,
  ``u8ShrU128_law, ``ShiftByU8.WordShl.law, ``ShiftByU8.WordShr.law, ``ShiftByU8.UintShl.law,
  ``ShiftByU8.UintShr.law]

/-- `uint16`. -/
example : List Name := [
  ``u16Of_law, ``u16Rep_law, ``u16Add_law, ``u16Abs_law, ``u16Sub_law, ``u16Mul_law, ``u16Div_law,
  ``u16Mod_law, ``u16UDiv_law, ``u16UMod_law, ``u16And_law, ``u16Or_law, ``u16Xor_law,
  ``u16UAdd_law, ``u16USub_law, ``u16UMul_law, ``u16Not_law, ``u16Amount_law, ``u16Eq_law,
  ``u16Gt_law, ``u16Min_law, ``u16MaxVal_law, ``u16Static_law, ``u16Into_law, ``u16Decode_law,
  ``u16Size_law, ``u16TypeLoad_law, ``u16TypeStore_law, ``u16Write_law, ``u16Store_law,
  ``u16Load_law, ``u16Copy_law, ``u16ShlWord_law, ``u16ShrWord_law, ``u16ShlUint_law,
  ``u16ShrUint_law, ``u16ShlU8_law, ``u16ShrU8_law, ``u16ShlU16_law, ``u16ShrU16_law,
  ``u16ShlU32_law, ``u16ShrU32_law, ``u16ShlU64_law, ``u16ShrU64_law, ``u16ShlU128_law,
  ``u16ShrU128_law, ``ShiftByU16.WordShl.law, ``ShiftByU16.WordShr.law, ``ShiftByU16.UintShl.law,
  ``ShiftByU16.UintShr.law]

/-- `uint32`. -/
example : List Name := [
  ``u32Of_law, ``u32Rep_law, ``u32Add_law, ``u32Abs_law, ``u32Sub_law, ``u32Mul_law, ``u32Div_law,
  ``u32Mod_law, ``u32UDiv_law, ``u32UMod_law, ``u32And_law, ``u32Or_law, ``u32Xor_law,
  ``u32UAdd_law, ``u32USub_law, ``u32UMul_law, ``u32Not_law, ``u32Amount_law, ``u32Eq_law,
  ``u32Gt_law, ``u32Min_law, ``u32MaxVal_law, ``u32Static_law, ``u32Into_law, ``u32Decode_law,
  ``u32Size_law, ``u32TypeLoad_law, ``u32TypeStore_law, ``u32Write_law, ``u32Store_law,
  ``u32Load_law, ``u32Copy_law, ``u32ShlWord_law, ``u32ShrWord_law, ``u32ShlUint_law,
  ``u32ShrUint_law, ``u32ShlU8_law, ``u32ShrU8_law, ``u32ShlU16_law, ``u32ShrU16_law,
  ``u32ShlU32_law, ``u32ShrU32_law, ``u32ShlU64_law, ``u32ShrU64_law, ``u32ShlU128_law,
  ``u32ShrU128_law, ``ShiftByU32.WordShl.law, ``ShiftByU32.WordShr.law, ``ShiftByU32.UintShl.law,
  ``ShiftByU32.UintShr.law]

/-- `uint64`. -/
example : List Name := [
  ``u64Of_law, ``u64Rep_law, ``u64Add_law, ``u64Abs_law, ``u64Sub_law, ``u64Mul_law, ``u64Div_law,
  ``u64Mod_law, ``u64UDiv_law, ``u64UMod_law, ``u64And_law, ``u64Or_law, ``u64Xor_law,
  ``u64UAdd_law, ``u64USub_law, ``u64UMul_law, ``u64Not_law, ``u64Amount_law, ``u64Eq_law,
  ``u64Gt_law, ``u64Min_law, ``u64MaxVal_law, ``u64Static_law, ``u64Into_law, ``u64Decode_law,
  ``u64Size_law, ``u64TypeLoad_law, ``u64TypeStore_law, ``u64Write_law, ``u64Store_law,
  ``u64Load_law, ``u64Copy_law, ``u64ShlWord_law, ``u64ShrWord_law, ``u64ShlUint_law,
  ``u64ShrUint_law, ``u64ShlU8_law, ``u64ShrU8_law, ``u64ShlU16_law, ``u64ShrU16_law,
  ``u64ShlU32_law, ``u64ShrU32_law, ``u64ShlU64_law, ``u64ShrU64_law, ``u64ShlU128_law,
  ``u64ShrU128_law, ``ShiftByU64.WordShl.law, ``ShiftByU64.WordShr.law, ``ShiftByU64.UintShl.law,
  ``ShiftByU64.UintShr.law]

/-- `uint128`. -/
example : List Name := [
  ``u128Of_law, ``u128Rep_law, ``u128Add_law, ``u128Abs_law, ``u128Sub_law, ``u128Mul_law,
  ``u128Div_law, ``u128Mod_law, ``u128UDiv_law, ``u128UMod_law, ``u128And_law, ``u128Or_law,
  ``u128Xor_law, ``u128UAdd_law, ``u128USub_law, ``u128UMul_law, ``u128Not_law, ``u128Amount_law,
  ``u128Eq_law, ``u128Gt_law, ``u128Min_law, ``u128MaxVal_law, ``u128Static_law, ``u128Into_law,
  ``u128Decode_law, ``u128Size_law, ``u128TypeLoad_law, ``u128TypeStore_law, ``u128Write_law,
  ``u128Store_law, ``u128Load_law, ``u128Copy_law, ``u128ShlWord_law, ``u128ShrWord_law,
  ``u128ShlUint_law, ``u128ShrUint_law, ``u128ShlU8_law, ``u128ShrU8_law, ``u128ShlU16_law,
  ``u128ShrU16_law, ``u128ShlU32_law, ``u128ShrU32_law, ``u128ShlU64_law, ``u128ShrU64_law,
  ``u128ShlU128_law, ``u128ShrU128_law, ``ShiftByU128.WordShl.law, ``ShiftByU128.WordShr.law,
  ``ShiftByU128.UintShl.law, ``ShiftByU128.UintShr.law]

/-- `int8`. -/
example : List Name := [
  ``i8Of_law, ``i8Rep_law, ``i8Abs_law, ``i8Add_law, ``i8Sub_law, ``i8Mul_law, ``i8Div_law,
  ``i8Mod_law, ``i8And_law, ``i8Or_law, ``i8Xor_law, ``i8Not_law, ``i8ShlWord_law, ``i8ShrWord_law,
  ``i8ShlUint_law, ``i8ShrUint_law, ``i8ShlU8_law, ``i8ShrU8_law, ``i8ShlU16_law, ``i8ShrU16_law,
  ``i8ShlU32_law, ``i8ShrU32_law, ``i8ShlU64_law, ``i8ShrU64_law, ``i8ShlU128_law, ``i8ShrU128_law,
  ``i8Eq_law, ``i8Gt_law, ``i8Min_law, ``i8Max_law, ``i8Static_law, ``i8Into_law, ``i8Decode_law,
  ``i8Size_law, ``i8TypeLoad_law, ``i8TypeStore_law, ``i8Write_law, ``i8Store_law, ``i8Load_law,
  ``i8Copy_law, ``i8UAdd_law, ``i8USub_law, ``i8UMul_law, ``i8UDiv_law, ``i8UMod_law]

/-- `int16`. -/
example : List Name := [
  ``i16Of_law, ``i16Rep_law, ``i16Abs_law, ``i16Add_law, ``i16Sub_law, ``i16Mul_law, ``i16Div_law,
  ``i16Mod_law, ``i16And_law, ``i16Or_law, ``i16Xor_law, ``i16Not_law, ``i16ShlWord_law,
  ``i16ShrWord_law, ``i16ShlUint_law, ``i16ShrUint_law, ``i16ShlU8_law, ``i16ShrU8_law,
  ``i16ShlU16_law, ``i16ShrU16_law, ``i16ShlU32_law, ``i16ShrU32_law, ``i16ShlU64_law,
  ``i16ShrU64_law, ``i16ShlU128_law, ``i16ShrU128_law, ``i16Eq_law, ``i16Gt_law, ``i16Min_law,
  ``i16Max_law, ``i16Static_law, ``i16Into_law, ``i16Decode_law, ``i16Size_law, ``i16TypeLoad_law,
  ``i16TypeStore_law, ``i16Write_law, ``i16Store_law, ``i16Load_law, ``i16Copy_law, ``i16UAdd_law,
  ``i16USub_law, ``i16UMul_law, ``i16UDiv_law, ``i16UMod_law]

/-- `int32`. -/
example : List Name := [
  ``i32Of_law, ``i32Rep_law, ``i32Abs_law, ``i32Add_law, ``i32Sub_law, ``i32Mul_law, ``i32Div_law,
  ``i32Mod_law, ``i32And_law, ``i32Or_law, ``i32Xor_law, ``i32Not_law, ``i32ShlWord_law,
  ``i32ShrWord_law, ``i32ShlUint_law, ``i32ShrUint_law, ``i32ShlU8_law, ``i32ShrU8_law,
  ``i32ShlU16_law, ``i32ShrU16_law, ``i32ShlU32_law, ``i32ShrU32_law, ``i32ShlU64_law,
  ``i32ShrU64_law, ``i32ShlU128_law, ``i32ShrU128_law, ``i32Eq_law, ``i32Gt_law, ``i32Min_law,
  ``i32Max_law, ``i32Static_law, ``i32Into_law, ``i32Decode_law, ``i32Size_law, ``i32TypeLoad_law,
  ``i32TypeStore_law, ``i32Write_law, ``i32Store_law, ``i32Load_law, ``i32Copy_law, ``i32UAdd_law,
  ``i32USub_law, ``i32UMul_law, ``i32UDiv_law, ``i32UMod_law]

/-- `int64`. -/
example : List Name := [
  ``i64Of_law, ``i64Rep_law, ``i64Abs_law, ``i64Add_law, ``i64Sub_law, ``i64Mul_law, ``i64Div_law,
  ``i64Mod_law, ``i64And_law, ``i64Or_law, ``i64Xor_law, ``i64Not_law, ``i64ShlWord_law,
  ``i64ShrWord_law, ``i64ShlUint_law, ``i64ShrUint_law, ``i64ShlU8_law, ``i64ShrU8_law,
  ``i64ShlU16_law, ``i64ShrU16_law, ``i64ShlU32_law, ``i64ShrU32_law, ``i64ShlU64_law,
  ``i64ShrU64_law, ``i64ShlU128_law, ``i64ShrU128_law, ``i64Eq_law, ``i64Gt_law, ``i64Min_law,
  ``i64Max_law, ``i64Static_law, ``i64Into_law, ``i64Decode_law, ``i64Size_law, ``i64TypeLoad_law,
  ``i64TypeStore_law, ``i64Write_law, ``i64Store_law, ``i64Load_law, ``i64Copy_law, ``i64UAdd_law,
  ``i64USub_law, ``i64UMul_law, ``i64UDiv_law, ``i64UMod_law]

/-- `int128`. -/
example : List Name := [
  ``i128Of_law, ``i128Rep_law, ``i128Abs_law, ``i128Add_law, ``i128Sub_law, ``i128Mul_law,
  ``i128Div_law, ``i128Mod_law, ``i128And_law, ``i128Or_law, ``i128Xor_law, ``i128Not_law,
  ``i128ShlWord_law, ``i128ShrWord_law, ``i128ShlUint_law, ``i128ShrUint_law, ``i128ShlU8_law,
  ``i128ShrU8_law, ``i128ShlU16_law, ``i128ShrU16_law, ``i128ShlU32_law, ``i128ShrU32_law,
  ``i128ShlU64_law, ``i128ShrU64_law, ``i128ShlU128_law, ``i128ShrU128_law, ``i128Eq_law,
  ``i128Gt_law, ``i128Min_law, ``i128Max_law, ``i128Static_law, ``i128Into_law, ``i128Decode_law,
  ``i128Size_law, ``i128TypeLoad_law, ``i128TypeStore_law, ``i128Write_law, ``i128Store_law,
  ``i128Load_law, ``i128Copy_law, ``i128UAdd_law, ``i128USub_law, ``i128UMul_law, ``i128UDiv_law,
  ``i128UMod_law]

/-- `int256`. -/
example : List Name := [
  ``i256Add_law, ``i256Sub_law, ``i256Mul_law, ``i256Div_law, ``i256Mod_law, ``i256And_law,
  ``i256Or_law, ``i256Xor_law, ``i256Not_law, ``i256ShlWord_law, ``i256ShrWord_law,
  ``i256ShlUint_law, ``i256ShrUint_law, ``i256ShlU8_law, ``i256ShrU8_law, ``i256ShlU16_law,
  ``i256ShrU16_law, ``i256ShlU32_law, ``i256ShrU32_law, ``i256ShlU64_law, ``i256ShrU64_law,
  ``i256ShlU128_law, ``i256ShrU128_law, ``i256Eq_law, ``i256Gt_law, ``i256Min_law, ``i256Max_law,
  ``i256Static_law, ``i256Into_law, ``i256Decode_law, ``i256Size_law, ``i256TypeLoad_law,
  ``i256TypeStore_law, ``i256Write_law, ``i256Store_law, ``i256Load_law, ``i256Copy_law]

end Solcore.Prove.StdProofsTest.TWidths
