import StdProofs.Frame

/-! `rval(x)` returns `RVA.acc(x)`. std has no `RVA` instance, so `rval`'s law is a command that
a project runs at its own instance: `solcore_rval A at a, b as N in P` prepares `rval` at `[a, b]`
in the project's program `P`, with the instance's evidence `A.member`, and proves `N.law`:
`rval(x)` has the outcome that the instance's `acc(x)` (`A.body`, `A.evidence`) has, whether it
returns or stops. tests/proofs/std-laws runs it at its type `Box` (`StdProofsTest/Rval.lean`). -/

namespace Solcore.Prove.StdLaws
open Lean Elab Command
open Tactic SourceSemantics Dynamic Eval

syntax "solcore_rval " ident " at " term ", " term " as " ident " in " ident : command

elab_rules : command
  | `(solcore_rval $acc:ident at $a, $b as $n:ident in $prog:ident) => do
    let part (x : Ident) (s : Name) := mkIdentFrom x (x.getId ++ s)
    elabCommand (← `(solcore_prepare Sol.Std.std.rval.definition as $n in $prog at [$a, $b]
      with evidenceDictionary [$(part acc `member)]))
    elabCommand (← `(
      /-- `rval(x)` has the outcome of the instance's `acc(x)`. -/
      theorem $(part n `law) {p : Program} (_ext : $(part prog `Extends) p) (x : Value) (h : Heap)
          (result : Except Stop Value) (σ : Evm.State)
          (acc : ∀ cells : List Cell, CallOutcome (invokeBody p ($(part acc `body) p) $(part acc `evidence) [x])
            ⟨cells, h.evm⟩ result σ) :
          CallOutcome (invokeBody p ($(part n `body) p) $(part n `evidence) [x]) h result σ := by
        cases result <;> solcore_run $n:ident))

solcore_law_command "solcore_rval" for Sol.Std "std.rval"

end Solcore.Prove.StdLaws
