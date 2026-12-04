import Solcore.Prove.Load.Test.Main
import Solcore.Prove.Std.Laws

namespace Solcore.Prove.Tactic.ERC20
export StdLaws (addressValue uintValue hashMemory mapSlot AddFits SubFits)

solcore_prepare Sol.Main.main.caller.definition as Caller
solcore_prepare Sol.Main.main.MiniERC20.contract["approve"] as Approve

end Solcore.Prove.Tactic.ERC20
