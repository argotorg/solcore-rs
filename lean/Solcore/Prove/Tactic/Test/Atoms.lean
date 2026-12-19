import Solcore.Prove.Tactic
import Solcore.Prove.Tactic.Callback

/-! A file importing the tactics can bind the words their syntax uses after a command's or
tactic's name (`solcore_obtain_call w preserving prior as …`): such atoms are non-reserved. -/
namespace Solcore.Prove.Tactic.Test.Atoms

example (preserving : Nat) : Nat := preserving

end Solcore.Prove.Tactic.Test.Atoms
