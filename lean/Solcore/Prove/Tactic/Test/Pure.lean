import Solcore.Prove.Load.Test.Std
import Solcore.Prove.Tactic

/-! Loaded boolean negation and integer inequality through two callee laws. -/
namespace Solcore.Prove.Tactic.Test.Pure

open Solcore Solcore.Prove Solcore.Prove.Eval Solcore.Frontend Solcore.Frontend.SourceInference
open Solcore.SourceSemantics Solcore.SourceSemantics.Dynamic

solcore_prepare Sol.Std.std.not.definition as NotB
solcore_prepare Sol.Std.std.tobool.definition as ToBool
solcore_prepare Sol.Std.std.«impl#Eq<integer>».eq.definition as EqInt
solcore_prepare Sol.Std.std.ne.definition as NeInt at [.integer]
  with [(⟨.declaration Sol.Std.std.Eq.id, .integer, []⟩,
    .implementation ⟨.declaration Sol.Std.std.Eq.id, .integer, []⟩
      (.declaration Sol.Std.std.«impl#Eq<integer>».id) [])]

variable {p : SourceSemantics.Program} (ext : Sol.Std.program.Extends p)
include ext

@[solcore_law] theorem not_law (b : Bool) (h : Heap) :
    CallOutcome (applyFunction p NotB.instantiation [] [.bool b]) h (.ok (.bool (!b))) h.evm := by
  cases b <;> solcore_run NotB

@[solcore_law] theorem tobool_law (w : Core.Word) (h : Heap) :
    CallOutcome (applyFunction p ToBool.instantiation [] [.word w]) h
      (.ok (.bool (decide (w ≠ Core.Word.zero)))) h.evm := by
  by_cases zero : w = Core.Word.zero <;> solcore_run ToBool [zero]

@[solcore_law] theorem eq_law (a b : Int) (h : Heap) :
    CallOutcome (invokeBody p (EqInt.body p) [] [.integer a, .integer b]) h (.ok (.bool (decide (a = b)))) h.evm := by
  solcore_run EqInt

@[solcore_law] theorem ne_law (a b : Int) (h : Heap) :
    CallOutcome (applyFunction p NeInt.instantiation NeInt.evidence [.integer a, .integer b]) h
      (.ok (.bool (!decide (a = b)))) h.evm := by
  solcore_run NeInt

theorem not_returns (b : Bool) (s : Evm.State) :
    Returns p (NotB.body p) [] [.bool b] s (.bool (!b)) s := by
  solcore_result NotB

theorem tobool_returns (w : Core.Word) (s : Evm.State) :
    Returns p (ToBool.body p) [] [.word w] s (.bool (decide (w ≠ Core.Word.zero))) s := by
  solcore_result ToBool

theorem eq_returns (a b : Int) (s : Evm.State) :
    Returns p (EqInt.body p) [] [.integer a, .integer b] s (.bool (decide (a = b))) s := by
  solcore_result EqInt

theorem ne_returns (a b : Int) (s : Evm.State) :
    Returns p (NeInt.body p) NeInt.evidence [.integer a, .integer b] s
      (.bool (decide (a ≠ b))) s := by
  solcore_result NeInt

omit ext in
example (b : Bool) (s : Evm.State) :
    Returns Sol.Std.program (NotB.body Sol.Std.program) [] [.bool b] s (.bool (!b)) s := by
  solcore_result NotB

#print axioms not_law
#print axioms tobool_law
#print axioms eq_law
#print axioms ne_law
#print axioms not_returns
#print axioms tobool_returns
#print axioms eq_returns
#print axioms ne_returns

end Solcore.Prove.Tactic.Test.Pure
