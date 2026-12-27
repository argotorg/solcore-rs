import StdProofs
import Sol.Main

/-! `Delegation` indexes a mapping from `address` to `address`, types std's proofs have no mapping
laws at. A run stops at the index and its report names the command that proves them; after that
command the outcomes of both methods are derived. -/

open Solcore Solcore.Prove

namespace Delegation
open StdLaws SourceSemantics Dynamic Eval
open Core (Word)

solcore_field Sol.Main.delegation.Delegation.contract["delegateOf"] as Delegates, delegatesSlot
solcore_apart Sol.Main.delegation.Delegation.contract as Apart

/--
error: solcore_outcomes: the run stops at a term with no condition to split on
The run applied no law to this call:
  applyFunction p Read.instantiation2
-/
#guard_msgs (substring := true) in
solcore_outcomes Sol.Main.delegation.Delegation.contract["delegateOf"] as Read

/-- `solcore_law_command` registers `solcore_mapping` as the command toward the called method's law -/
#guard_msgs (substring := true) in
solcore_outcomes Sol.Main.delegation.Delegation.contract["setDelegate"] as Write

solcore_mapping addressTy addressTy using RepAddress.member RepAddress.encode as DelegatesMap

solcore_outcomes Sol.Main.delegation.Delegation.contract["delegateOf"] as DelegateOf
solcore_outcomes Sol.Main.delegation.Delegation.contract["setDelegate"] as SetDelegate

example {p : Program} (ext : Sol.Main.program.Extends p) (who : Word) (s : Evm.State)
    (clean : AddressClean (s.storage (mapSlot delegatesSlot who))) :
    Returns p (DelegateOf.body p) [] [addressValue who] s
      (addressValue (s.storage (mapSlot delegatesSlot who))) (DelegateOf.final s who) :=
  DelegateOf.returns ext who s clean

example {p : Program} (ext : Sol.Main.program.Extends p) (to : Word) (s : Evm.State) :
    Returns p (SetDelegate.body p) [] [addressValue to] s .unit (SetDelegate.final s to) :=
  SetDelegate.returns ext to s

end Delegation
