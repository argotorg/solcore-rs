import Solcore.Prove.Tactic.Test.Fixture

/-! Storage over the fixture: the assembly reads and writes, an impl method that matches its
constructor argument, and a generic function that reaches it through its dictionary. -/
namespace Solcore.Prove.Tactic.Test.Storage
open Fixture SourceSemantics Dynamic Eval
open Core (Word)

variable {p : Program} (ext : Sol.TestStd.program.Extends p)
include ext

theorem sload_returns (k : Word) (s : Evm.State) :
    Returns p (Sload.body p) [] [.word k] s (.word (s.storage k)) s := by solcore_result Sload

theorem sstore_returns (k v : Word) (s : Evm.State) :
    Returns p (Sstore.body p) [] [.word k, .word v] s .unit (Evm.sstore k v s) := by solcore_result Sstore

theorem putSlot_returns (k v : Word) (s : Evm.State) :
    Returns p (PutSlot.body p) [] [slotValue k, .word v] s .unit (Evm.sstore k v s) := by
  solcore_result PutSlot

-- Run directly on `Returns`: the generic body calls the impl method's registered law.
theorem putAt_returns (k v : Word) (s : Evm.State) :
    Returns p (PutAt.body p) PutAt.evidence [slotValue k, .word v] s .unit (Evm.sstore k v s) := by
  solcore_run PutAt

#print axioms sload_law
#print axioms sstore_law
#print axioms putSlot_law
#print axioms sload_returns
#print axioms sstore_returns
#print axioms putSlot_returns
#print axioms putAt_returns

end Solcore.Prove.Tactic.Test.Storage
