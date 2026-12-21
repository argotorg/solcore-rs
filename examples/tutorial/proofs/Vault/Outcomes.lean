import Vault.Methods

/-! The withdrawal's outcomes, derived by `solcore_outcomes` from the body `Methods.lean`
prepares, and `withdraw_low` of `Methods.lean` again, from the derived result. -/

open Solcore Solcore.Prove

namespace Vault
open StdLaws SourceSemantics
open Core (Word)

solcore_apart Sol.Main.main.Vault.contract as Apart
solcore_outcomes Withdraw apart Apart

/-- `withdraw_low`: the derived result's condition is `¬amount ≤ depositOf s (Evm.caller s)`. -/
example {p : Program} (ext : Sol.Main.program.Extends p) (amount : Word) (s : Evm.State)
    (low : depositOf s (Evm.caller s) < amount) :
    Reverts p (Withdraw.body p) [] [uintValue amount] s (errorBytes insufficientDeposit) :=
  Withdraw.reverts_1 ext amount s (Fin.not_le.mpr low)

end Vault
