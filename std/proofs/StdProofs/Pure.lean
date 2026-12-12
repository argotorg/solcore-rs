import StdProofs.Values
import StdProofs.Frame
import StdProofs.Base.AtEntry

/-! The booleans and integers of `std` that touch no state: `not`, `or`, `tobool`, and `==`, `!=`
at `integer`. `and` is in `Conversion` and `frombool` in `Comparison`. -/
namespace Solcore.Prove.StdLaws
open Tactic Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word)

solcore_prepare Sol.Std.std.not.definition as NotB
solcore_prepare Sol.Std.std.or.definition as OrB
solcore_prepare Sol.Std.std.tobool.definition as ToBool
solcore_prepare Sol.Std.std.«impl#Eq<integer>».eq.definition as EqInt
solcore_prepare Sol.Std.std.ne.definition as NeInt at [.integer]
  with [(⟨.declaration Sol.Std.std.Eq.id, .integer, []⟩,
    .implementation ⟨.declaration Sol.Std.std.Eq.id, .integer, []⟩
      (.declaration Sol.Std.std.«impl#Eq<integer>».id) [])]

section
variable {p : SourceSemantics.Program} (ext : Sol.Std.program.Extends p)
include ext

@[solcore_law] theorem not_law (b : Bool) (h : Heap) :
    CallOutcome (applyFunction p NotB.instantiation [] [.bool b]) h (.ok (.bool (!b))) h.evm := by
  cases b <;> solcore_run NotB

@[solcore_law] theorem or_law (x y : Bool) (h : Heap) :
    CallOutcome (applyFunction p OrB.instantiation [] [.bool x, .bool y]) h (.ok (.bool (x || y))) h.evm := by
  cases x <;> cases y <;> solcore_run OrB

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
  solcore_project NotB

theorem or_returns (x y : Bool) (s : Evm.State) :
    Returns p (OrB.body p) [] [.bool x, .bool y] s (.bool (x || y)) s := by
  solcore_project OrB

theorem tobool_returns (w : Core.Word) (s : Evm.State) :
    Returns p (ToBool.body p) [] [.word w] s (.bool (decide (w ≠ Core.Word.zero))) s := by
  solcore_project ToBool

theorem eq_returns (a b : Int) (s : Evm.State) :
    Returns p (EqInt.body p) [] [.integer a, .integer b] s (.bool (decide (a = b))) s := by
  solcore_project EqInt

theorem ne_returns (a b : Int) (s : Evm.State) :
    Returns p (NeInt.body p) NeInt.evidence [.integer a, .integer b] s
      (.bool (decide (a ≠ b))) s := by
  solcore_project NeInt
end

open Determinism AtEntry

/-- Every run of `not(b)` returns `!b` and leaves the state as it was. -/
theorem not_every (b : Bool) (s : Evm.State) :
    EntryReturns std (NotB.body std) [] [.bool b] s (.bool (!b)) s :=
  Returns.atEntry catalog (std_function_frame NotB) rfl (not_returns (.refl _) b s)

/-- Every run of `or(x, y)` returns `x || y` and leaves the state as it was. -/
theorem or_every (x y : Bool) (s : Evm.State) :
    EntryReturns std (OrB.body std) [] [.bool x, .bool y] s (.bool (x || y)) s :=
  Returns.atEntry catalog (std_function_frame OrB) rfl (or_returns (.refl _) x y s)

/-- Every run of `tobool(w)` returns whether `w` is not zero. -/
theorem tobool_every (w : Word) (s : Evm.State) :
    EntryReturns std (ToBool.body std) [] [.word w] s (.bool (decide (w ≠ Word.zero))) s :=
  Returns.atEntry catalog (std_function_frame ToBool) rfl (tobool_returns (.refl _) w s)

end Solcore.Prove.StdLaws
