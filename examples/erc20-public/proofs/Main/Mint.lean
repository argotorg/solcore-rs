import Main.State

open Solcore Solcore.Prove

namespace MiniERC20
open StdLaws SourceSemantics Dynamic Eval
open Core (Word)

solcore_prepare Sol.Main.main.MiniERC20.contract["mint"] as Mint

variable {p : SourceSemantics.Program} (ext : Sol.Main.program.Extends p)
include ext

/-- With `o = owner s`, the prototype postcondition is
`balanceOf final o = (balanceOf s o).add amount ∧ totalSupply final = (totalSupply s).add amount`.
The loaded method also returns unit and leaves its last hash arguments in scratch memory. -/
theorem mint_returns (amount : Word) (s : Evm.State) (clean : AddressClean (owner s))
    (slots : balanceSlot (owner s) ≠ supplySlot)
    (bal : AddFits (balanceOf s (owner s)) amount) (supply : AddFits (totalSupply s) amount) :
    Returns p (Mint.body p) [] [uintValue amount] s .unit (afterMint s amount) := by
  apply returns_of_outcome
  intro h start
  subst s
  have distinct := Ne.symm slots
  simp only [balanceOf, balanceSlot, owner, totalSupply] at bal supply distinct clean
  solcore_run Mint [afterMint, balanceSlot, balanceOf, owner, totalSupply, StdLaws.checkedResult, checkedState,
    guardedResult, guardedState, AddressClean, clean, bal, supply]

end MiniERC20
