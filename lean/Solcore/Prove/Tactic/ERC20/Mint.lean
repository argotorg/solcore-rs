import Solcore.Prove.Tactic.ERC20.State
import Solcore.Prove.Tactic.ERC20.Assembly

namespace Solcore.Prove.Tactic.ERC20
open StdLaws SourceSemantics Dynamic Eval
open Core (Word)

solcore_prepare Sol.Main.main.MiniERC20.contract["mint"] as Mint

variable {p : SourceSemantics.Program} (ext : Sol.Main.program.Extends p)
include ext

@[solcore_law] theorem mint_law (amount : Word) (h : Heap)
    (slots : balanceSlot (owner h.evm) ≠ supplySlot)
    (bal : AddFits (balanceOf h.evm (owner h.evm)) amount)
    (supply : AddFits (totalSupply h.evm) amount) :
    CallOutcome (applyFunction p Mint.instantiation [] [uintValue amount]) h (.ok .unit) (afterMint h.evm amount) := by
  have distinct := Ne.symm slots
  simp only [balanceOf, balanceSlot, owner, totalSupply] at bal supply distinct
  solcore_run Mint [afterMint, balanceSlot, balanceOf, owner, totalSupply, StdLaws.checkedResult, checkedState, bal, supply]

theorem AssumingAssembly.mint_returns (_ops : AssemblyLaws p) (amount : Word) (s : Evm.State) (slots : balanceSlot (owner s) ≠ supplySlot)
    (bal : AddFits (balanceOf s (owner s)) amount) (supply : AddFits (totalSupply s) amount) :
    Returns p (Mint.body p) [] [uintValue amount] s .unit (afterMint s amount) := by
  apply returns_of_outcome
  intro h start
  subst s
  have run := mint_law ext amount h slots bal supply
  rw [applyFunction_of_instance (Mint.instance_eq p ext)] at run
  exact ⟨_, run, rfl⟩


/-- With `o = owner s`, the prototype postcondition is
`balanceOf final o = (balanceOf s o).add amount ∧ totalSupply final = (totalSupply s).add amount`.
The loaded method also returns unit and leaves its last hash arguments in scratch memory. -/
theorem mint_returns (amount : Word) (s : Evm.State) (slots : balanceSlot (owner s) ≠ supplySlot)
    (bal : AddFits (balanceOf s (owner s)) amount) (supply : AddFits (totalSupply s) amount) :
    Returns p (Mint.body p) [] [uintValue amount] s .unit (afterMint s amount) :=
  AssumingAssembly.mint_returns ext (AssemblyLaws.of_extends ext) amount s slots bal supply

end Solcore.Prove.Tactic.ERC20
