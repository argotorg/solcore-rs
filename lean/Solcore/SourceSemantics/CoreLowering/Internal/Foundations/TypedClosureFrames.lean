import Solcore.SourceSemantics.Dynamic.Evaluation

/-!
# Typed closure frames

A closure frame with the static validity of the closure's code. Applying a
closure needs only `ClosureFrame`; the compiler's proofs follow a closure's
body through its static typing, so they carry the code's validity beside the
frame, taken from value typing (`ValueHasType.closure`) or from the receipt
that formed the closure.
-/

namespace Solcore.SourceSemantics.Dynamic

open Frontend
open Frontend.SourceInference
open TypeSystem

/-- A closure frame with the static validity of the closure's code, in the
field order the frame had when it held the code. -/
structure TypedClosureFrame (program : Program) (function : Closure) : Prop where
  signatures : function.context.signatures = program.signatures
  owner : function.context.currentDeclaration = some function.source.owner
  code : ClosureCodeValid function.context function
  requirements : RequirementIdsUnique function.context
  evidence_covers : function.evidence.Covers function.context

variable {program : Program} {function : Closure}

/-- The frame an application of the closure needs. -/
theorem TypedClosureFrame.toFrame (frame : TypedClosureFrame program function) :
    ClosureFrame program function :=
  ⟨frame.signatures, frame.owner, frame.requirements, frame.evidence_covers⟩

/-- A typed frame serves where a rule takes the frame. -/
instance : Coe (TypedClosureFrame program function) (ClosureFrame program function) :=
  ⟨TypedClosureFrame.toFrame⟩

/-- A frame together with the closure's code validity. -/
theorem ClosureFrame.typed (frame : ClosureFrame program function)
    (code : ClosureCodeValid function.context function) : TypedClosureFrame program function :=
  ⟨frame.signatures, frame.owner, code, frame.requirements, frame.evidence_covers⟩

/-- A frame of a closure that has a function type: value typing carries the
code's validity. -/
theorem ClosureFrame.typedOfValue (frame : ClosureFrame program function)
    {context : SourceSemantics.Context} {heap : Heap} {parameter result : TypeSystem.Ty}
    (typed : ValueHasType context heap (.closure function) (.function parameter result)) :
    TypedClosureFrame program function :=
  frame.typed typed.closure_function_inv.2.2.2.1

end Solcore.SourceSemantics.Dynamic
