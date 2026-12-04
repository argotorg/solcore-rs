import Solcore.Prove.Tactic.ERC20.Scalar

/-! The recursive pair sizes compute the concrete slot of the allowance field. -/
namespace Solcore.Prove.Tactic.ERC20

open Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word)

variable {p : SourceSemantics.Program} (ext : Sol.Std.program.Extends p)
include ext

variable (add : AddLaw p)
include add

@[solcore_law] theorem size1_law (proxy : Value) (h : Heap) :
    CallOutcome (invokeBody p (Size1.body p) Size1.evidence [proxy]) h
      (.ok (.word (Word.ofNatModulo 1))) h.evm := by
  solcore_run Size1

@[solcore_law] theorem size2_law (proxy : Value) (h : Heap) :
    CallOutcome (invokeBody p (Size2.body p) Size2.evidence [proxy]) h
      (.ok (.word (Word.ofNatModulo 2))) h.evm := by
  solcore_run Size2

@[solcore_law] theorem size3_law (proxy : Value) (h : Heap) :
    CallOutcome (invokeBody p (Size3.body p) Size3.evidence [proxy]) h
      (.ok (.word (Word.ofNatModulo 3))) h.evm := by
  solcore_run Size3

@[solcore_law] theorem size4_law (proxy : Value) (h : Heap) :
    CallOutcome (invokeBody p (Size4.body p) Size4.evidence [proxy]) h
      (.ok (.word (Word.ofNatModulo 4))) h.evm := by
  solcore_run Size4

@[solcore_law] theorem size5_law (proxy : Value) (h : Heap) :
    CallOutcome (invokeBody p (Size5.body p) Size5.evidence [proxy]) h
      (.ok (.word (Word.ofNatModulo 5))) h.evm := by
  solcore_run Size5

omit ext in
@[solcore_law] theorem allowance_ref_law (main : Sol.Main.program.Extends p) (h : Heap) :
    CallOutcome (applyFunction p Allowance.instantiation [] []) h
      (.ok (storedAt mappingTy(mappingTy(uintTy)) (Word.ofNatModulo 5))) h.evm := by
  have std := Sol.Main.extends.trans main
  solcore_run Allowance

end Solcore.Prove.Tactic.ERC20
