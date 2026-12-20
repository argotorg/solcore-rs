import StdProofs
import Sol.Main

/-! The ERC20 example's contract (`src/minierc20.sol`). `solcore_outcomes` does not derive
`transferFrom`, whose results the example proves by hand. Checked here: the contract's premise
from `solcore_apart`, and the slot facts the example's `Main/Transfer.lean` takes as premises,
each proved from it. -/

open Solcore Solcore.Prove

namespace MiniERC20
open StdLaws
open Core (Word)

solcore_field Sol.Main.minierc20.MiniERC20.contract["balances"] as Balances, balancesSlot
solcore_field Sol.Main.minierc20.MiniERC20.contract["allowance"] as Allowance, allowancesSlot

solcore_apart Sol.Main.minierc20.MiniERC20.contract as Apart

/-! The example's slots, as `Main/State.lean` has them. -/

def allowanceSlot (owner spender : Word) : Word := mapSlot (mapSlot allowancesSlot owner) spender
def balanceSlot (account : Word) := mapSlot balancesSlot account

/-- `transferFrom_holder`'s and `transferFrom_allowed`'s `slots`: two accounts' balances, when the
accounts differ. -/
example (src dst : Word) (differ : src ≠ dst)
    (apart : Apart [(balancesSlot, src), (balancesSlot, dst)]) :
    balanceSlot src ≠ balanceSlot dst := by
  unfold balanceSlot
  solcore_apart

/-- `transferFrom_allowed`'s `sourceKey`: an allowance and a balance. -/
example (src caller : Word)
    (apart : Apart [(allowancesSlot, src), (mapSlot allowancesSlot src, caller), (balancesSlot, src)]) :
    allowanceSlot src caller ≠ balanceSlot src := by
  unfold allowanceSlot balanceSlot
  solcore_apart

/-- `transferFrom_allowed`'s `destKey`. -/
example (src dst caller : Word)
    (apart : Apart [(allowancesSlot, src), (mapSlot allowancesSlot src, caller), (balancesSlot, dst)]) :
    allowanceSlot src caller ≠ balanceSlot dst := by
  unfold allowanceSlot balanceSlot
  solcore_apart

end MiniERC20
