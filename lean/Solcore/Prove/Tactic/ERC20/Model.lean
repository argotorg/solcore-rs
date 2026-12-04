import Solcore.Prove.Tactic.ERC20.Fields
import Solcore.Prove.Tactic.ERC20.Prepared

namespace Solcore.Prove.Tactic.ERC20
open StdLaws Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word)

def allowanceSlot (owner spender : Word) : Word :=
  mapSlot (mapSlot allowancesSlot owner) spender

/-- The six field positions are determined by the loaded size methods. The allowance mapping
starts at slot five. Both mapping lookups use the first 64 bytes of scratch memory. -/
def afterApprove (s : Evm.State) (owner spender amount : Word) : Evm.State :=
  Evm.sstore (allowanceSlot owner spender) amount
    (hashMemory (mapSlot allowancesSlot owner) spender
      (hashMemory allowancesSlot owner s))

/-- Assembly interface retained for the conditional approve theorem.
The std library supplies the four opcode fields. -/
structure ApproveAssembly (p : SourceSemantics.Program) : Prop where
  caller : ∀ h : Heap, CallOutcome (applyFunction p Caller.instantiation [] []) h
    (.ok (addressValue (Evm.caller h.evm))) h.evm
  add : AddLaw p
  mstore : MStoreLaw p
  keccak256 : KeccakLaw p
  sstore : SStoreLaw p

attribute [solcore_law] ApproveAssembly.caller

end Solcore.Prove.Tactic.ERC20
