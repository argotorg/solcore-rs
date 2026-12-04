import Solcore.Prove.Eval.Monad
import Solcore.Prove.Eval.Evidence
import Solcore.Prove.Eval.Static
import Solcore.Prove.Eval.Primitive
import Solcore.Prove.Eval.Expression

/-!
# The evaluator of the source semantics

A function that runs the source semantics, and the theorem that what it returns is a
derivation of the declarative judgments. `Eval/DESIGN.md` has the design.
-/
