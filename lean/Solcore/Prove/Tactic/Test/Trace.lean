import Solcore.Prove.Tactic.Test.Fixture
import Solcore.Prove.Tactic.Trace

/-! `solcore_trace` on the fixture's generic bodies, at every type argument: `unbox` matches
`box(y)` and returns `y`, `first` matches `(x, _)` and returns `x`. The laws name no document
id: the premises are the checks that do not reduce at a type variable, as one `StaticChecks` or
as the evaluator's own statements. -/

namespace Solcore.Prove.Tactic.Test.Trace
open Fixture Frontend SourceInference SourceSemantics Dynamic Eval Tactic

solcore_data unboxBody : Program → TypeSystem.Ty → BodyInstance := fun p a =>
  functionBodyInstance p Sol.TestStd.std.unbox.definition (instantiate Sol.TestStd.std.unbox.signature [a])
solcore_data firstBody : Program → TypeSystem.Ty → TypeSystem.Ty → BodyInstance := fun p a b =>
  functionBodyInstance p Sol.TestStd.std.first.definition (instantiate Sol.TestStd.std.first.signature [a, b])

-- `box(v)` at `box<a>`.
solcore_data boxed : TypeSystem.Ty → Value → Value := fun a v =>
  .constructed ⟨⟨Sol.TestStd.std.box.id, 0⟩, [(⟨Sol.TestStd.std.box.id, 0⟩, a)], [a],
    TypeSystem.Ty.nominal Sol.TestStd.std.box.id [a]⟩ [v]

variable {p : Program} (ext : Sol.TestStd.program.Extends p)
include ext

/-- `unbox` returns the boxed value at every type whose checks hold. -/
theorem unbox_law (a : TypeSystem.Ty) (checks : StaticChecks (unboxBody p a)) (v : Value) (h : Heap) :
    CallOutcome (invokeBody p (unboxBody p a) [] [boxed a v]) h (.ok v) h.evm := by
  solcore_trace [boxed]

/-- `first` returns a pair's first component at every pair of types whose checks hold. -/
theorem first_law (a b : TypeSystem.Ty) (checks : StaticChecks (firstBody p a b)) (x y : Value) (h : Heap) :
    CallOutcome (invokeBody p (firstBody p a b) [] [.product x y]) h (.ok x) h.evm := by
  solcore_trace

/-- A check may also be the evaluator's own statement, here the inputs' as an `isSome`. -/
example (a b : TypeSystem.Ty)
    (inputs : (extendBinders? (firstBody p a b).source.owner (firstBody p a b).context
      (firstBody p a b).source.inputs).isSome = true)
    (checks : StaticChecks (firstBody p a b)) (x y : Value) (h : Heap) :
    CallOutcome (invokeBody p (firstBody p a b) [] [.product x y]) h (.ok x) h.evm := by
  solcore_trace

/-- At a closed type the checks reduce, so the law applies by `rfl`. -/
example (v : Value) (h : Heap) :
    CallOutcome (invokeBody p (unboxBody p .word) [] [boxed .word v]) h (.ok v) h.evm := by
  obtain ⟨tail, rfl⟩ := Tactic.exists_tail ext
  exact unbox_law ext .word rfl v h

#print axioms unbox_law
#print axioms first_law

end Solcore.Prove.Tactic.Test.Trace
