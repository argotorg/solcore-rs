import Solcore.Prove.Load.Test.Std
import Solcore.Prove.Tactic

open Solcore Solcore.Prove Solcore.Prove.Eval Solcore.Frontend Solcore.Frontend.SourceInference
open Solcore.SourceSemantics Solcore.SourceSemantics.Dynamic

/-! The generic memory implementation initializes a proxy, then calls its premise. -/
namespace Solcore.Prove.Tactic.Test.Dictionary

solcore_prepare Sol.Std.std.«impl#ABIAttribs<bool>».isStatic.definition as BoolStatic
solcore_prepare Sol.Std.std.«impl#ABIAttribs<memory($0)>».isStatic.definition as MemoryStatic
  at [.bool] with [(⟨.declaration Sol.Std.std.ABIAttribs.id, .bool, []⟩,
    .implementation ⟨.declaration Sol.Std.std.ABIAttribs.id, .bool, []⟩
      (.declaration Sol.Std.std.«impl#ABIAttribs<bool>».id) [])]

variable {p : SourceSemantics.Program} (ext : Sol.Std.program.Extends p)
include ext

@[solcore_law] theorem bool_static_law (arg : Value) (h : Heap) :
    (invokeBody p (BoolStatic.body p) [] [arg]).outcome h =
      some (.ok (.bool true), {h with cells := h.cells ++
        [⟨TypeSystem.Ty.nominal Sol.Std.std.Proxy.id [.bool], some arg, none⟩]}) := by
  solcore_run BoolStatic

theorem bool_static_returns (arg : Value) (s : Evm.State) :
    Returns p (BoolStatic.body p) [] [arg] s (.bool true) s := by
  solcore_result BoolStatic

theorem memory_static_returns (arg : Value) (s : Evm.State) :
    Returns p (MemoryStatic.body p) MemoryStatic.evidence [arg] s (.bool true) s := by
  solcore_run MemoryStatic

#print axioms bool_static_law
#print axioms bool_static_returns
#print axioms memory_static_returns

end Solcore.Prove.Tactic.Test.Dictionary
