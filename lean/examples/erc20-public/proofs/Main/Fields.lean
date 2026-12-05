import Sol.Main
import Solcore.Prove.Std.Laws

open Solcore Solcore.Prove

namespace MiniERC20
solcore_field Sol.Main.main.MiniERC20.contract["owner"] as Owner, ownerSlot
solcore_field Sol.Main.main.MiniERC20.contract["totalSupply"] as Supply, supplySlot
solcore_field Sol.Main.main.MiniERC20.contract["balances"] as Balances, balancesSlot
solcore_field Sol.Main.main.MiniERC20.contract["allowance"] as Allowance, allowancesSlot

end MiniERC20
