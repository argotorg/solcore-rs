import Solcore.Prove.Std.Laws

-- An independently loaded contract using the public std library.
solcore_load Sol.Ownable from "../../Load/Test/fixtures/ownable.k.json"
  hash "f615afe147779dc69876a8b220550b2687ad275ba1157d77d1e7024abf0ba59a"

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
end Solcore.Prove.Tactic.Test.SecondContract
