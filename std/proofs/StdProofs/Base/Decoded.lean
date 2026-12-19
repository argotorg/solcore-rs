import StdProofs.ABI.Decode

/-! A decoder's `Option` result as the outcome of the run: `decodedResult` and `decodedState` on
`some` (the value, the state unchanged) and on `none` (the dirty-address fault). A proof that splits
on the decoded `Option` rewrites with these instead of unfolding the two definitions. -/

namespace Solcore.Prove.StdLaws
open SourceSemantics Dynamic

@[simp] theorem decodedResult_some (v : Value) : decodedResult (some v) = .ok v := rfl

@[simp] theorem decodedResult_none :
    decodedResult none = selectorFault dirtyAddressSelector := rfl

@[simp] theorem decodedState_some (v : Value) (s : Evm.State) : decodedState (some v) s = s := rfl

@[simp] theorem decodedState_none (s : Evm.State) :
    decodedState none s = selectorState dirtyAddressSelector s := rfl

end Solcore.Prove.StdLaws
