import Solcore.Prove.Tactic

/-! The simp rules must also match operand types in the loader's constructor form. -/
namespace Solcore.Prove.Tactic.Test.Operators

open SourceSemantics.Dynamic Eval

example (a b : Core.Word) :
    binaryValue? (some .word) .add (.word a) (.word b) = some (.word (a.add b)) := by
  simp [solcore_eval]

example (a b : Int) :
    binaryValue? (some .integer) .add (.integer a) (.integer b) = some (.integer (a + b)) := by
  simp [solcore_eval]

example (a : Bool) : unaryValue? (some .bool) .logicalNot (.bool a) = some (.bool (!a)) := by
  simp [solcore_eval]

example : binaryValue? (some .unit) .equal .unit .unit = some (.bool true) := by
  simp [solcore_eval]

example (t : TypeSystem.FixedInteger) (a b : Core.Word) :
    binaryValue? (some (.fixed t)) .equal (.word a) (.word b) = some (.bool (decide (a = b))) := by
  simp [solcore_eval]

example (a b : Core.Word) :
    builtinValue? (.wordOpcode .add) [.word a, .word b] = some (.word (a.add b)) := by
  simp [solcore_eval]

end Solcore.Prove.Tactic.Test.Operators
