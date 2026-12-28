import StdProofs
import Sol.Main

/-! dispatch's spellings at composite shapes, with a name type of `Sol.Main`'s `ownable`: two
methods' selectors, whose arguments are a tuple and a calldata array, and a sum and a memory array
of tuples, checked against the keccak of their signatures (`cast keccak`); the method's own
`SigString`; and the `Generic` laws of dispatch's data types at the contract's types, from
`solcore_generic` and from the laws at every type argument. -/

namespace Solcore.Prove.StdProofsTest.Dispatch
open StdLaws StdLaws.Entry SourceSemantics Dynamic Eval
open Core (Word)

local notation "nonPayable" => TypeSystem.Ty.nominal Sol.Std.dispatch.NonPayable.id []

solcore_sig_leaf Sol.Main.ownable.«impl#SigString<DispatchNameTy_Ownable_changeOwner>» as ChangeOwner
  in Sol.Main.program := "changeOwner"

-- `changeOwner((address,uint256),uint256[])`: a `TupleValue` and a calldata array.
solcore_fields_pair FieldsAddress FieldsUint as FieldsAddressUint
solcore_fields_tuple FieldsAddressUint as FieldsTupleAddressUint
solcore_fields_calldata_array ElementUint as FieldsUintArray
solcore_fields_pair FieldsTupleAddressUint FieldsUintArray as TupleArrayArgs
solcore_selector ChangeOwner TupleArrayArgs as TupleArraySelector in Sol.Main.program
  at [nonPayable, .unit, .function (TupleArrayArgs.member).goal.subject .unit]

example : ChangeOwner.bytes ++ [40] ++ TupleArrayArgs.bytes ++ [41] =
    "changeOwner((address,uint256),uint256[])".toUTF8.data.toList := by decide +kernel

theorem tupleArray_hash :
    Evm.hashBytes (ChangeOwner.bytes ++ [40] ++ TupleArrayArgs.bytes ++ [41]) =
      Word.ofNatModulo 0xf7447c3cb1bd4f492bf0b4455b488bf71a508603d7d14330482f4ac7aba62892 := by
  rw [Tactic.Keccak.hashBytes_eq]
  decide +kernel

theorem tupleArray_word : methodSelector ChangeOwner.bytes TupleArrayArgs.bytes = Word.ofNatModulo 0xf7447c3c := by
  rw [methodSelector, tupleArray_hash]
  rfl

-- `changeOwner(sum(address,bool),(bytes32,bool)[])`: a sum and a memory array of pairs.
solcore_fields_sum FieldsAddress FieldsBool as FieldsSumAddressBool
solcore_element_pair FieldsBytes32 FieldsBool as ElementBytes32Bool
solcore_fields_memory_array ElementBytes32Bool as FieldsPairArray
solcore_fields_pair FieldsSumAddressBool FieldsPairArray as SumArrayArgs
solcore_selector ChangeOwner SumArrayArgs as SumArraySelector in Sol.Main.program
  at [nonPayable, .unit, .function (SumArrayArgs.member).goal.subject .unit]

theorem sumArray_hash :
    Evm.hashBytes (ChangeOwner.bytes ++ [40] ++ SumArrayArgs.bytes ++ [41]) =
      Word.ofNatModulo 0x02f5f77de59f5df65bb593cd1277a8ebc76a6d7d3e3da44563f8d11d2018dfe7 := by
  rw [Tactic.Keccak.hashBytes_eq]
  decide +kernel

theorem sumArray_word : methodSelector ChangeOwner.bytes SumArrayArgs.bytes = Word.ofNatModulo 0x02f5f77d := by
  rw [methodSelector, sumArray_hash]
  rfl

-- `changeOwner((address,uint256),uint256)`: a pair in the head is one nested tuple.
solcore_element_pair FieldsAddress FieldsUint as ElementAddressUint
solcore_fields_pair ElementAddressUint FieldsUint as NestedHeadArgs
solcore_selector ChangeOwner NestedHeadArgs as NestedHeadSelector in Sol.Main.program
  at [nonPayable, .unit, .function (NestedHeadArgs.member).goal.subject .unit]

theorem nestedHead_hash :
    Evm.hashBytes (ChangeOwner.bytes ++ [40] ++ NestedHeadArgs.bytes ++ [41]) =
      Word.ofNatModulo 0x14d45a45caeb5f1442b297373f52a8653acf360a66155d82a69e929d7441fb02 := by
  rw [Tactic.Keccak.hashBytes_eq]
  decide +kernel

theorem nestedHead_word : methodSelector ChangeOwner.bytes NestedHeadArgs.bytes = Word.ofNatModulo 0x14d45a45 := by
  rw [methodSelector, nestedHead_hash]
  rfl

-- The method's own `SigString` spells the same signature.
solcore_sig_method ChangeOwner TupleArrayArgs SigUnit as ChangeOwnerMethod in Sol.Main.program
  at [nonPayable, .function (TupleArrayArgs.member).goal.subject .unit]

example : ChangeOwnerMethod.bytes = "changeOwner((address,uint256),uint256[])".toUTF8.data.toList := by
  decide +kernel

-- `SigString` of nested shapes: a tuple holding a sum and a memory array of pairs, and an array of
-- calldata arrays.
solcore_sig_sum SigAddress SigMemString as SigSumAddressString
solcore_type_pair SigBytes4 SigBool as TypeStrBytes4Bool
solcore_sig_memory_array TypeStrBytes4Bool as SigPairArray
solcore_sig_pair SigSumAddressString SigPairArray as SigSumAndArray
solcore_sig_tuple SigSumAndArray as SigTupleSumAndArray
solcore_type_leaf SigUintCalldataArray as TypeStrUintArray
solcore_sig_calldata_array TypeStrUintArray as SigUintArrayArray

example : SigTupleSumAndArray.bytes = "(sum(address,string),(bytes4,bool)[])".toUTF8.data.toList := by
  decide +kernel
example : SigUintArrayArray.bytes = "uint256[][]".toUTF8.data.toList := by decide +kernel

-- `Generic` at the contract's types: a `Method` named by `changeOwner`, and a `Contract` holding it.
solcore_generic Sol.Std.dispatch.Method
  at [(ChangeOwner.member).goal.subject, nonPayable, addressTy, .unit, .function addressTy .unit]
  as ChangeOwnerGeneric in Sol.Main.program
solcore_generic Sol.Std.dispatch.Contract
  at [TypeSystem.Ty.nominal Sol.Std.dispatch.Method.id
        [(ChangeOwner.member).goal.subject, nonPayable, addressTy, .unit, .function addressTy .unit],
      TypeSystem.Ty.nominal Sol.Std.dispatch.Fallback.id [nonPayable, .unit, .unit, .function .unit .unit]]
  as ContractGeneric in Sol.Main.program
solcore_generic Sol.Std.dispatch.TupleValue at [.product addressTy uintTy] as TupleGeneric in Sol.Main.program

/-- `from` then `to` gives back a method's value. -/
example {p : Program} (ext : Sol.Main.program.Extends p) (n pay a r fn : Value) (h : Heap) :
    CallOutcome (invokeBody p (ChangeOwnerGeneric.From.body p) ChangeOwnerGeneric.From.evidence
        [ChangeOwnerGeneric.C n pay a r fn]) h
      (.ok (.product n (.product pay (.product a (.product r fn))))) h.evm ∧
    CallOutcome (invokeBody p (ChangeOwnerGeneric.To.body p) ChangeOwnerGeneric.To.evidence
        [.product n (.product pay (.product a (.product r fn)))]) h
      (.ok (ChangeOwnerGeneric.C n pay a r fn)) h.evm :=
  ⟨ChangeOwnerGeneric.From.law ext n pay a r fn h, ChangeOwnerGeneric.To.law ext n pay a r fn h⟩

/-- The laws at every type argument apply at the contract's own types, over `Sol.Main`'s extensions. -/
example {p : Program} (ext : Sol.Main.program.Extends p) (n pay a r fn : Value) (fb : Value) (h : Heap) :
    let name := (ChangeOwner.member).goal.subject
    let methodTy := TypeSystem.Ty.nominal Sol.Std.dispatch.Method.id [name, nonPayable, addressTy, .unit, .function addressTy .unit]
    let fallbackTy := TypeSystem.Ty.nominal Sol.Std.dispatch.Fallback.id [nonPayable, .unit, .unit, .function .unit .unit]
    let m := methodValue name nonPayable addressTy .unit (.function addressTy .unit) n pay a r fn
    CallOutcome (invokeBody p (contractFromBody p methodTy fallbackTy) [] [contractValue methodTy fallbackTy m fb]) h
      (.ok (.product m fb)) h.evm ∧
    CallOutcome (invokeBody p (methodFromBody p name nonPayable addressTy .unit (.function addressTy .unit)) [] [m]) h
      (.ok (.product n (.product pay (.product a (.product r fn))))) h.evm := by
  obtain ⟨tail, rfl⟩ := Tactic.exists_tail ext
  exact ⟨contractFrom_law (by solcore_extension) _ _ rfl rfl _ _ h,
    methodFrom_law (by solcore_extension) _ _ _ _ _ rfl rfl _ _ _ _ _ h⟩

#print axioms TupleArraySelector.law
#print axioms SumArraySelector.law
#print axioms tupleArray_word
#print axioms sumArray_word
#print axioms ChangeOwnerMethod.law
#print axioms SigUintArrayArray.Call.law
#print axioms ContractGeneric.To.law
#print axioms TupleGeneric.From.law

end Solcore.Prove.StdProofsTest.Dispatch
