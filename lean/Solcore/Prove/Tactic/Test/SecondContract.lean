import Solcore.Prove.Std.Laws

-- An independently loaded contract using the public std library.
solcore_load Sol.Ownable from "../../Load/Test/fixtures/ownable.sail.json"
  hash "1e6a75e0652ffc6529d307c433161a2e44ac047d46be4845266575c7c5116100"

namespace Solcore.Prove.Tactic.Test.SecondContract
open StdLaws SourceSemantics Dynamic Eval

solcore_field Sol.Ownable.main.Ownable.contract["owner"] as Owner, ownerSlot
solcore_prepare Sol.Ownable.main.Ownable.contract["getOwner"] as GetOwner

theorem getOwner_returns {p : Program} (ext : Sol.Ownable.program.Extends p) (s : Evm.State) :
    Returns p (GetOwner.body p) [] [] s (addressValue (s.storage ownerSlot)) s := by
  solcore_run GetOwner

#print axioms getOwner_returns

-- A key type declared by this document is admitted in the extended catalog.
solcore_size_mapping (.nominal Sol.Ownable.main.DispatchNameTy_Ownable_getOwner.id []) .word
  as LocalKeyMap in Sol.Ownable.program
#print axioms LocalKeyMap.law

-- The name dictionary comes from this contract and composes with std's empty argument signature.
solcore_sig_leaf Sol.Ownable.main.«impl#SigString<DispatchNameTy_Ownable_getOwner>» as OwnerName
  in Sol.Ownable.program := "getOwner"
solcore_selector OwnerName SigUnit as OwnerSelector in Sol.Ownable.program at
  [TypeSystem.Ty.nominal Sol.Std.dispatch.NonPayable.id [], addressTy, .function .unit addressTy]

#guard (methodSelector OwnerName.bytes SigUnit.bytes).val == 0x893d20e8
#print axioms OwnerSelector.law
end Solcore.Prove.Tactic.Test.SecondContract
