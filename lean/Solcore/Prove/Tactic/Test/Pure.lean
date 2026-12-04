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

private abbrev cell (ty : TypeSystem.Ty) (v : Value) : Cell := ⟨ty, some v, none⟩

variable {p : SourceSemantics.Program} (ext : Sol.Std.program.Extends p)
include ext

@[solcore_law] theorem not_law (b : Bool) (h : Heap) :
    (applyFunction p NotB.instantiation [] [.bool b]).outcome h =
      some (.ok (.bool (!b)), { h with cells := h.cells ++ [cell .bool (.bool b), cell .bool (.bool b)] }) := by
  cases b <;> solcore_run NotB

@[solcore_law] theorem eq_law (a b : Int) (h : Heap) :
    (invokeBody p (EqInt.body p) [] [.integer a, .integer b]).outcome h =
      some (.ok (.bool (decide (a = b))), { h with cells := h.cells ++
        [cell .integer (.integer a), cell .integer (.integer b)] }) := by
  solcore_run EqInt

@[solcore_law] theorem ne_law (a b : Int) (h : Heap) :
    (applyFunction p NeInt.instantiation NeInt.evidence [.integer a, .integer b]).outcome h =
      some (.ok (.bool (!decide (a = b))), { h with cells := h.cells ++
        [cell .integer (.integer a), cell .integer (.integer b), cell .integer (.integer a),
         cell .integer (.integer b), cell .bool (.bool (decide (a = b))), cell .bool (.bool (decide (a = b)))] }) := by
  solcore_run NeInt

theorem not_returns (b : Bool) (s : Evm.State) :
    Returns p (NotB.body p) [] [.bool b] s (.bool (!b)) s := by
  solcore_result NotB

theorem tobool_returns (w : Core.Word) (s : Evm.State) :
    Returns p (ToBool.body p) [] [.word w] s (.bool (decide (w ≠ Core.Word.zero))) s := by
  by_cases zero : w = Core.Word.zero <;> solcore_run ToBool [zero]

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
#print axioms eq_law
#print axioms ne_law
#print axioms not_returns
#print axioms tobool_returns
#print axioms eq_returns
#print axioms ne_returns

end Solcore.Prove.Tactic.Test.Pure
