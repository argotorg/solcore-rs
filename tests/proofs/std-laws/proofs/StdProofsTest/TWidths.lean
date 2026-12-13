import StdProofs

/-! The laws that `Unsigned`'s and `Signed`'s width commands generate. A command builds each name
from the width and a suffix, so the names and statements appear nowhere in std's proofs: this file
shows them. Each law of `uint16` and `int16` is `#check`ed below, so its statement shows in an
editor and in the build log; the other widths' laws are the same with the width's own value,
bound and mask. The lists at the end name every width's laws: a ``` ``name ``` literal does not
elaborate when its constant is missing, so the build checks that each exists.

- `solcore_unsigned_base N`: `UNOf.law`, `UNRep.law`, `UNAdd.law`.
- `solcore_unsigned N`: the other impls; through `solcore_word_struct_laws` the struct laws
  (`Static` to `Copy`), and through `solcore_shifts_by` the four laws `ShiftByUN.…`.
- `solcore_unsigned_shifts N`: `<<` and `>>` by each shift-amount type (`Shl…`, `Shr…`).
- `solcore_signed_base N`: `INOf.law`, `INRep.law`, `INAbs.law` (below `int256`).
- `solcore_signed N`: the other impls, the shifts and the struct laws, and below `int256` the
  wrapping operations (`UAdd` to `UMod`). -/

namespace Solcore.Prove.StdProofsTest.TWidths
open Lean Solcore.Prove.StdLaws

/-! ### Each law at `uint16` -/

#check @U16Of.law
#check @U16Rep.law
#check @U16Add.law
#check @U16Abs.law
#check @U16Sub.law
#check @U16Mul.law
#check @U16Div.law
#check @U16Mod.law
#check @U16UDiv.law
#check @U16UMod.law
#check @U16And.law
#check @U16Or.law
#check @U16Xor.law
#check @U16UAdd.law
#check @U16USub.law
#check @U16UMul.law
#check @U16Not.law
#check @U16Amount.law
#check @U16Eq.law
#check @U16Gt.law
#check @U16Min.law
#check @U16MaxVal.law
#check @U16Static.law
#check @U16Into.law
#check @U16Decode.law
#check @U16Size.law
#check @U16TypeLoad.law
#check @U16TypeStore.law
#check @U16Write.law
#check @U16Store.law
#check @U16Load.law
#check @U16Copy.law
#check @U16ShlWord.law
#check @U16ShrWord.law
#check @U16ShlUint.law
#check @U16ShrUint.law
#check @U16ShlU8.law
#check @U16ShrU8.law
#check @U16ShlU16.law
#check @U16ShrU16.law
#check @U16ShlU32.law
#check @U16ShrU32.law
#check @U16ShlU64.law
#check @U16ShrU64.law
#check @U16ShlU128.law
#check @U16ShrU128.law
#check @ShiftByU16.WordShl.law
#check @ShiftByU16.WordShr.law
#check @ShiftByU16.UintShl.law
#check @ShiftByU16.UintShr.law

/-! ### Each law at `int16` -/

#check @I16Of.law
#check @I16Rep.law
#check @I16Abs.law
#check @I16Add.law
#check @I16Sub.law
#check @I16Mul.law
#check @I16Div.law
#check @I16Mod.law
#check @I16And.law
#check @I16Or.law
#check @I16Xor.law
#check @I16Not.law
#check @I16ShlWord.law
#check @I16ShrWord.law
#check @I16ShlUint.law
#check @I16ShrUint.law
#check @I16ShlU8.law
#check @I16ShrU8.law
#check @I16ShlU16.law
#check @I16ShrU16.law
#check @I16ShlU32.law
#check @I16ShrU32.law
#check @I16ShlU64.law
#check @I16ShrU64.law
#check @I16ShlU128.law
#check @I16ShrU128.law
#check @I16Eq.law
#check @I16Gt.law
#check @I16Min.law
#check @I16Max.law
#check @I16Static.law
#check @I16Into.law
#check @I16Decode.law
#check @I16Size.law
#check @I16TypeLoad.law
#check @I16TypeStore.law
#check @I16Write.law
#check @I16Store.law
#check @I16Load.law
#check @I16Copy.law
#check @I16UAdd.law
#check @I16USub.law
#check @I16UMul.law
#check @I16UDiv.law
#check @I16UMod.law

/-! ### Every width's laws, by name -/

/-- `uint8`. -/
example : List Name := [
  ``U8Of.law, ``U8Rep.law, ``U8Add.law, ``U8Abs.law, ``U8Sub.law, ``U8Mul.law, ``U8Div.law,
  ``U8Mod.law, ``U8UDiv.law, ``U8UMod.law, ``U8And.law, ``U8Or.law, ``U8Xor.law, ``U8UAdd.law,
  ``U8USub.law, ``U8UMul.law, ``U8Not.law, ``U8Amount.law, ``U8Eq.law, ``U8Gt.law, ``U8Min.law,
  ``U8MaxVal.law, ``U8Static.law, ``U8Into.law, ``U8Decode.law, ``U8Size.law, ``U8TypeLoad.law,
  ``U8TypeStore.law, ``U8Write.law, ``U8Store.law, ``U8Load.law, ``U8Copy.law, ``U8ShlWord.law,
  ``U8ShrWord.law, ``U8ShlUint.law, ``U8ShrUint.law, ``U8ShlU8.law, ``U8ShrU8.law, ``U8ShlU16.law,
  ``U8ShrU16.law, ``U8ShlU32.law, ``U8ShrU32.law, ``U8ShlU64.law, ``U8ShrU64.law, ``U8ShlU128.law,
  ``U8ShrU128.law, ``ShiftByU8.WordShl.law, ``ShiftByU8.WordShr.law, ``ShiftByU8.UintShl.law,
  ``ShiftByU8.UintShr.law]

/-- `uint16`. -/
example : List Name := [
  ``U16Of.law, ``U16Rep.law, ``U16Add.law, ``U16Abs.law, ``U16Sub.law, ``U16Mul.law, ``U16Div.law,
  ``U16Mod.law, ``U16UDiv.law, ``U16UMod.law, ``U16And.law, ``U16Or.law, ``U16Xor.law,
  ``U16UAdd.law, ``U16USub.law, ``U16UMul.law, ``U16Not.law, ``U16Amount.law, ``U16Eq.law,
  ``U16Gt.law, ``U16Min.law, ``U16MaxVal.law, ``U16Static.law, ``U16Into.law, ``U16Decode.law,
  ``U16Size.law, ``U16TypeLoad.law, ``U16TypeStore.law, ``U16Write.law, ``U16Store.law,
  ``U16Load.law, ``U16Copy.law, ``U16ShlWord.law, ``U16ShrWord.law, ``U16ShlUint.law,
  ``U16ShrUint.law, ``U16ShlU8.law, ``U16ShrU8.law, ``U16ShlU16.law, ``U16ShrU16.law,
  ``U16ShlU32.law, ``U16ShrU32.law, ``U16ShlU64.law, ``U16ShrU64.law, ``U16ShlU128.law,
  ``U16ShrU128.law, ``ShiftByU16.WordShl.law, ``ShiftByU16.WordShr.law, ``ShiftByU16.UintShl.law,
  ``ShiftByU16.UintShr.law]

/-- `uint32`. -/
example : List Name := [
  ``U32Of.law, ``U32Rep.law, ``U32Add.law, ``U32Abs.law, ``U32Sub.law, ``U32Mul.law, ``U32Div.law,
  ``U32Mod.law, ``U32UDiv.law, ``U32UMod.law, ``U32And.law, ``U32Or.law, ``U32Xor.law,
  ``U32UAdd.law, ``U32USub.law, ``U32UMul.law, ``U32Not.law, ``U32Amount.law, ``U32Eq.law,
  ``U32Gt.law, ``U32Min.law, ``U32MaxVal.law, ``U32Static.law, ``U32Into.law, ``U32Decode.law,
  ``U32Size.law, ``U32TypeLoad.law, ``U32TypeStore.law, ``U32Write.law, ``U32Store.law,
  ``U32Load.law, ``U32Copy.law, ``U32ShlWord.law, ``U32ShrWord.law, ``U32ShlUint.law,
  ``U32ShrUint.law, ``U32ShlU8.law, ``U32ShrU8.law, ``U32ShlU16.law, ``U32ShrU16.law,
  ``U32ShlU32.law, ``U32ShrU32.law, ``U32ShlU64.law, ``U32ShrU64.law, ``U32ShlU128.law,
  ``U32ShrU128.law, ``ShiftByU32.WordShl.law, ``ShiftByU32.WordShr.law, ``ShiftByU32.UintShl.law,
  ``ShiftByU32.UintShr.law]

/-- `uint64`. -/
example : List Name := [
  ``U64Of.law, ``U64Rep.law, ``U64Add.law, ``U64Abs.law, ``U64Sub.law, ``U64Mul.law, ``U64Div.law,
  ``U64Mod.law, ``U64UDiv.law, ``U64UMod.law, ``U64And.law, ``U64Or.law, ``U64Xor.law,
  ``U64UAdd.law, ``U64USub.law, ``U64UMul.law, ``U64Not.law, ``U64Amount.law, ``U64Eq.law,
  ``U64Gt.law, ``U64Min.law, ``U64MaxVal.law, ``U64Static.law, ``U64Into.law, ``U64Decode.law,
  ``U64Size.law, ``U64TypeLoad.law, ``U64TypeStore.law, ``U64Write.law, ``U64Store.law,
  ``U64Load.law, ``U64Copy.law, ``U64ShlWord.law, ``U64ShrWord.law, ``U64ShlUint.law,
  ``U64ShrUint.law, ``U64ShlU8.law, ``U64ShrU8.law, ``U64ShlU16.law, ``U64ShrU16.law,
  ``U64ShlU32.law, ``U64ShrU32.law, ``U64ShlU64.law, ``U64ShrU64.law, ``U64ShlU128.law,
  ``U64ShrU128.law, ``ShiftByU64.WordShl.law, ``ShiftByU64.WordShr.law, ``ShiftByU64.UintShl.law,
  ``ShiftByU64.UintShr.law]

/-- `uint128`. -/
example : List Name := [
  ``U128Of.law, ``U128Rep.law, ``U128Add.law, ``U128Abs.law, ``U128Sub.law, ``U128Mul.law,
  ``U128Div.law, ``U128Mod.law, ``U128UDiv.law, ``U128UMod.law, ``U128And.law, ``U128Or.law,
  ``U128Xor.law, ``U128UAdd.law, ``U128USub.law, ``U128UMul.law, ``U128Not.law, ``U128Amount.law,
  ``U128Eq.law, ``U128Gt.law, ``U128Min.law, ``U128MaxVal.law, ``U128Static.law, ``U128Into.law,
  ``U128Decode.law, ``U128Size.law, ``U128TypeLoad.law, ``U128TypeStore.law, ``U128Write.law,
  ``U128Store.law, ``U128Load.law, ``U128Copy.law, ``U128ShlWord.law, ``U128ShrWord.law,
  ``U128ShlUint.law, ``U128ShrUint.law, ``U128ShlU8.law, ``U128ShrU8.law, ``U128ShlU16.law,
  ``U128ShrU16.law, ``U128ShlU32.law, ``U128ShrU32.law, ``U128ShlU64.law, ``U128ShrU64.law,
  ``U128ShlU128.law, ``U128ShrU128.law, ``ShiftByU128.WordShl.law, ``ShiftByU128.WordShr.law,
  ``ShiftByU128.UintShl.law, ``ShiftByU128.UintShr.law]

/-- `int8`. -/
example : List Name := [
  ``I8Of.law, ``I8Rep.law, ``I8Abs.law, ``I8Add.law, ``I8Sub.law, ``I8Mul.law, ``I8Div.law,
  ``I8Mod.law, ``I8And.law, ``I8Or.law, ``I8Xor.law, ``I8Not.law, ``I8ShlWord.law, ``I8ShrWord.law,
  ``I8ShlUint.law, ``I8ShrUint.law, ``I8ShlU8.law, ``I8ShrU8.law, ``I8ShlU16.law, ``I8ShrU16.law,
  ``I8ShlU32.law, ``I8ShrU32.law, ``I8ShlU64.law, ``I8ShrU64.law, ``I8ShlU128.law, ``I8ShrU128.law,
  ``I8Eq.law, ``I8Gt.law, ``I8Min.law, ``I8Max.law, ``I8Static.law, ``I8Into.law, ``I8Decode.law,
  ``I8Size.law, ``I8TypeLoad.law, ``I8TypeStore.law, ``I8Write.law, ``I8Store.law, ``I8Load.law,
  ``I8Copy.law, ``I8UAdd.law, ``I8USub.law, ``I8UMul.law, ``I8UDiv.law, ``I8UMod.law]

/-- `int16`. -/
example : List Name := [
  ``I16Of.law, ``I16Rep.law, ``I16Abs.law, ``I16Add.law, ``I16Sub.law, ``I16Mul.law, ``I16Div.law,
  ``I16Mod.law, ``I16And.law, ``I16Or.law, ``I16Xor.law, ``I16Not.law, ``I16ShlWord.law,
  ``I16ShrWord.law, ``I16ShlUint.law, ``I16ShrUint.law, ``I16ShlU8.law, ``I16ShrU8.law,
  ``I16ShlU16.law, ``I16ShrU16.law, ``I16ShlU32.law, ``I16ShrU32.law, ``I16ShlU64.law,
  ``I16ShrU64.law, ``I16ShlU128.law, ``I16ShrU128.law, ``I16Eq.law, ``I16Gt.law, ``I16Min.law,
  ``I16Max.law, ``I16Static.law, ``I16Into.law, ``I16Decode.law, ``I16Size.law, ``I16TypeLoad.law,
  ``I16TypeStore.law, ``I16Write.law, ``I16Store.law, ``I16Load.law, ``I16Copy.law, ``I16UAdd.law,
  ``I16USub.law, ``I16UMul.law, ``I16UDiv.law, ``I16UMod.law]

/-- `int32`. -/
example : List Name := [
  ``I32Of.law, ``I32Rep.law, ``I32Abs.law, ``I32Add.law, ``I32Sub.law, ``I32Mul.law, ``I32Div.law,
  ``I32Mod.law, ``I32And.law, ``I32Or.law, ``I32Xor.law, ``I32Not.law, ``I32ShlWord.law,
  ``I32ShrWord.law, ``I32ShlUint.law, ``I32ShrUint.law, ``I32ShlU8.law, ``I32ShrU8.law,
  ``I32ShlU16.law, ``I32ShrU16.law, ``I32ShlU32.law, ``I32ShrU32.law, ``I32ShlU64.law,
  ``I32ShrU64.law, ``I32ShlU128.law, ``I32ShrU128.law, ``I32Eq.law, ``I32Gt.law, ``I32Min.law,
  ``I32Max.law, ``I32Static.law, ``I32Into.law, ``I32Decode.law, ``I32Size.law, ``I32TypeLoad.law,
  ``I32TypeStore.law, ``I32Write.law, ``I32Store.law, ``I32Load.law, ``I32Copy.law, ``I32UAdd.law,
  ``I32USub.law, ``I32UMul.law, ``I32UDiv.law, ``I32UMod.law]

/-- `int64`. -/
example : List Name := [
  ``I64Of.law, ``I64Rep.law, ``I64Abs.law, ``I64Add.law, ``I64Sub.law, ``I64Mul.law, ``I64Div.law,
  ``I64Mod.law, ``I64And.law, ``I64Or.law, ``I64Xor.law, ``I64Not.law, ``I64ShlWord.law,
  ``I64ShrWord.law, ``I64ShlUint.law, ``I64ShrUint.law, ``I64ShlU8.law, ``I64ShrU8.law,
  ``I64ShlU16.law, ``I64ShrU16.law, ``I64ShlU32.law, ``I64ShrU32.law, ``I64ShlU64.law,
  ``I64ShrU64.law, ``I64ShlU128.law, ``I64ShrU128.law, ``I64Eq.law, ``I64Gt.law, ``I64Min.law,
  ``I64Max.law, ``I64Static.law, ``I64Into.law, ``I64Decode.law, ``I64Size.law, ``I64TypeLoad.law,
  ``I64TypeStore.law, ``I64Write.law, ``I64Store.law, ``I64Load.law, ``I64Copy.law, ``I64UAdd.law,
  ``I64USub.law, ``I64UMul.law, ``I64UDiv.law, ``I64UMod.law]

/-- `int128`. -/
example : List Name := [
  ``I128Of.law, ``I128Rep.law, ``I128Abs.law, ``I128Add.law, ``I128Sub.law, ``I128Mul.law,
  ``I128Div.law, ``I128Mod.law, ``I128And.law, ``I128Or.law, ``I128Xor.law, ``I128Not.law,
  ``I128ShlWord.law, ``I128ShrWord.law, ``I128ShlUint.law, ``I128ShrUint.law, ``I128ShlU8.law,
  ``I128ShrU8.law, ``I128ShlU16.law, ``I128ShrU16.law, ``I128ShlU32.law, ``I128ShrU32.law,
  ``I128ShlU64.law, ``I128ShrU64.law, ``I128ShlU128.law, ``I128ShrU128.law, ``I128Eq.law,
  ``I128Gt.law, ``I128Min.law, ``I128Max.law, ``I128Static.law, ``I128Into.law, ``I128Decode.law,
  ``I128Size.law, ``I128TypeLoad.law, ``I128TypeStore.law, ``I128Write.law, ``I128Store.law,
  ``I128Load.law, ``I128Copy.law, ``I128UAdd.law, ``I128USub.law, ``I128UMul.law, ``I128UDiv.law,
  ``I128UMod.law]

/-- `int256`. -/
example : List Name := [
  ``I256Add.law, ``I256Sub.law, ``I256Mul.law, ``I256Div.law, ``I256Mod.law, ``I256And.law,
  ``I256Or.law, ``I256Xor.law, ``I256Not.law, ``I256ShlWord.law, ``I256ShrWord.law,
  ``I256ShlUint.law, ``I256ShrUint.law, ``I256ShlU8.law, ``I256ShrU8.law, ``I256ShlU16.law,
  ``I256ShrU16.law, ``I256ShlU32.law, ``I256ShrU32.law, ``I256ShlU64.law, ``I256ShrU64.law,
  ``I256ShlU128.law, ``I256ShrU128.law, ``I256Eq.law, ``I256Gt.law, ``I256Min.law, ``I256Max.law,
  ``I256Static.law, ``I256Into.law, ``I256Decode.law, ``I256Size.law, ``I256TypeLoad.law,
  ``I256TypeStore.law, ``I256Write.law, ``I256Store.law, ``I256Load.law, ``I256Copy.law]

end Solcore.Prove.StdProofsTest.TWidths
