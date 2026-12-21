import Solcore.Prove.Eval.Monad
import Solcore.Prove.Eval.Evidence
import Solcore.Prove.Eval.Static
import Solcore.Prove.Eval.Primitive
import Solcore.Prove.Eval.Pattern
import Solcore.Prove.Eval.SignatureEquality
import Solcore.Prove.Eval.Method
import Solcore.Prove.Eval.Expression
import Solcore.Prove.Eval.Statement
import Solcore.Prove.Eval.Evaluator
import Solcore.Prove.Eval.Soundness
import Solcore.Prove.Eval.Labels

/-!
# The evaluator of the source semantics

A function that runs the source semantics, and the theorem that what it returns is a
derivation of the declarative judgments. `Eval/DESIGN.md` has the design.
-/
