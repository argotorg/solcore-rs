import StdProofs.Values

/-! `bool`'s `isStatic` (`bool_static_law`) and `memory<bool>`'s (`memory_static_returns`), by
`solcore_run`. `ABI/Heads`' `bool` node leaves its `isStatic` law to this file. -/

namespace Solcore.Prove.StdLaws
open Tactic Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word)

solcore_prepare Sol.Std.std.«impl#ABIAttribs<bool>».isStatic.definition as BoolStatic
solcore_prepare Sol.Std.std.«impl#ABIAttribs<memory($0)>».isStatic.definition as MemoryStatic
  at [.bool] with [(⟨.declaration Sol.Std.std.ABIAttribs.id, .bool, []⟩,
    .implementation ⟨.declaration Sol.Std.std.ABIAttribs.id, .bool, []⟩
      (.declaration Sol.Std.std.«impl#ABIAttribs<bool>».id) [])]

variable {p : SourceSemantics.Program} (ext : Sol.Std.program.Extends p)
include ext

@[solcore_law] theorem bool_static_law (arg : Value) (h : Heap) :
    CallOutcome (invokeBody p (BoolStatic.body p) [] [arg]) h (.ok (.bool true)) h.evm := by
  solcore_run BoolStatic

theorem bool_static_returns (arg : Value) (s : Evm.State) :
    Returns p (BoolStatic.body p) [] [arg] s (.bool true) s := by
  solcore_project BoolStatic

theorem memory_static_returns (arg : Value) (s : Evm.State) :
    Returns p (MemoryStatic.body p) MemoryStatic.evidence [arg] s (.bool true) s := by
  solcore_run MemoryStatic

end Solcore.Prove.StdLaws
