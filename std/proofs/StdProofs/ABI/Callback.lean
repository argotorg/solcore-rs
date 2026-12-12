import StdProofs.Values
import Solcore.Prove.Tactic.Callback

/-! The prelude's `invokable0` to `invokable3` `invoke` at the selected codecs' types: `ForwardN.call`
says the call to a global callback through `invoke` ends as the callback does (`CallFrom`).
`ABI/Selected` uses them after `do_exec` has decoded the arguments. -/

namespace Solcore.Prove.StdLaws
open Tactic Frontend SourceInference SourceSemantics Dynamic Eval

solcore_prepare Sol.Prelude.invokable0.invoke.definition as Forward0 in Sol.Std.program at [uintTy]
solcore_prepare Sol.Prelude.invokable1.invoke.definition as Forward1 in Sol.Std.program at [uintTy,.unit]
solcore_prepare Sol.Prelude.invokable2.invoke.definition as Forward2 in Sol.Std.program at [addressTy,uintTy,.bool]
solcore_prepare Sol.Prelude.invokable3.invoke.definition as Forward3 in Sol.Std.program at [addressTy,addressTy,uintTy,.bool]

solcore_prepare Sol.Prelude.invokable0.invoke.definition as Forward0Address in Sol.Std.program at [addressTy]
solcore_prepare Sol.Prelude.invokable1.invoke.definition as ForwardAddressUnit in Sol.Std.program at [addressTy,.unit]

variable {p : Program} (ext : Sol.Std.program.Extends p)
include ext

local macro "forward_global " F:ident cb:ident : tactic =>
  `(tactic|
    (intro cells prior
     solcore_run $F:ident
     solcore_obtain_call $cb preserving prior as ⟨r, k, eqn, post⟩
     rw [eqn]
     cases r <;> exact ⟨_,_,rfl,post⟩))

theorem Forward0.call (fn : GlobalFunction) (s : Evm.State) (post : Except Stop Value → Heap → Prop)
    {saved : List Cell} (cb : CallFrom saved (applyFunction p fn.instantiation fn.evidence []) s post) :
    CallFrom saved (invokeBody p (Forward0.body p) [] [.global fn,.unit]) s post := by forward_global Forward0 cb

theorem Forward1.call (fn : GlobalFunction) (x : Value) (s : Evm.State) (post : Except Stop Value → Heap → Prop)
    {saved : List Cell} (cb : CallFrom saved (applyFunction p fn.instantiation fn.evidence [x]) s post) :
    CallFrom saved (invokeBody p (Forward1.body p) [] [.global fn,x]) s post := by forward_global Forward1 cb

theorem Forward0Address.call (fn : GlobalFunction) (s : Evm.State) (post : Except Stop Value → Heap → Prop)
    {saved : List Cell} (cb : CallFrom saved (applyFunction p fn.instantiation fn.evidence []) s post) :
    CallFrom saved (invokeBody p (Forward0Address.body p) [] [.global fn,.unit]) s post := by forward_global Forward0Address cb

theorem ForwardAddressUnit.call (fn : GlobalFunction) (x : Value) (s : Evm.State) (post : Except Stop Value → Heap → Prop)
    {saved : List Cell} (cb : CallFrom saved (applyFunction p fn.instantiation fn.evidence [x]) s post) :
    CallFrom saved (invokeBody p (ForwardAddressUnit.body p) [] [.global fn,x]) s post := by forward_global ForwardAddressUnit cb

theorem Forward2.call (fn : GlobalFunction) (x y : Value) (s : Evm.State) (post : Except Stop Value → Heap → Prop)
    {saved : List Cell} (cb : CallFrom saved (applyFunction p fn.instantiation fn.evidence [x,y]) s post) :
    CallFrom saved (invokeBody p (Forward2.body p) [] [.global fn,.product x y]) s post := by forward_global Forward2 cb

theorem Forward3.call (fn : GlobalFunction) (x y z : Value) (s : Evm.State) (post : Except Stop Value → Heap → Prop)
    {saved : List Cell} (cb : CallFrom saved (applyFunction p fn.instantiation fn.evidence [x,y,z]) s post) :
    CallFrom saved (invokeBody p (Forward3.body p) [] [.global fn,.product x (.product y z)]) s post := by forward_global Forward3 cb

end Solcore.Prove.StdLaws

