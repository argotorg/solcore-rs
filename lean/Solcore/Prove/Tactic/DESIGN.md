# Proofs over loaded code

## Preparing a body

`solcore_prepare F.definition as A` specializes a loaded function or method on demand.
Use `at [types]` for its type parameters (implementation parameters first) and
`with dictionary` for closed evidence. Both default to `[]`. An optional
`in Sol.Main.program` chooses the base for an inherited definition. Prepare an assembly
signature with `solcore_prepare F.signature as A` to obtain its call instantiation.

The command generates the body, parameters, contexts after binders, positional node lookups
and equations for direct calls, dictionary dispatch and match selection. A position
together with the loader's numbering proof establishes each lookup. Closed computations
reduce in the kernel. Checks on a symbolic program suffix transport to every extension of
the base. Preparing one specialization leaves all the others for their callers to request.

## Writing a law

Write `CallOutcome (applyFunction p A.instantiation dict args) h result state` for a
function, and use `invokeBody p (A.body p) dict args` for an impl method. Register it with
`@[solcore_law]`. A law preserves the caller's cells as a prefix. Its suffix
`freshCells call h` denotes the cells this particular run allocated. The caller can read
its own prefix and allocate after the suffix without knowing its length or contents.
The callee proves the equation by exhibiting its own suffix with `callOutcome_of_append`.
This interface applies to calls that preserve pre-existing cells. A function that mutates a
location supplied by its caller will need a law describing that write.

`solcore_run A [facts]` opens the selected body once. It uses `[solcore_eval]` for its
equations, evaluates the first action of a bind before its continuation, and rewrites
calls with registered laws or local hypotheses. Supply the base extension proof in scope.
Use `cases` or `by_cases` for input-dependent branches. `solcore_result A` projects a
proved law without opening the body again. Outcome equations compose at both call
boundaries and feed evaluator soundness directly. The WP instance is available for
Hoare clients. The proof path uses Lean's stable simplifier.

`Returns p body dict args s v t` gives a successful derivation returning `v` and leaving
state `t`, for every heap at `s`. `Reverts p body dict args s bytes` gives a fault with
those bytes. Both retain the terminating evaluator result for determinism. `Returns.every`
adds agreement of all successes and exclusion of faults. `Reverts.noSuccess` needs only
success–fault exclusion. DET can supply those premises once, leaving user theorems intact.

## ERC20 and the remaining interfaces

Import `Solcore.Prove.Tactic.ERC20.Approve` for `approve_returns`. It gives the entire
final EVM state, including the two mapping hashes' memory writes. Its five assembly
premises are the fields of `ApproveAssembly p`. `ERC20.Assembly` extends that record to
`AssemblyLaws p` for the remaining methods. Proving those fields for the loaded assembly
will instantiate the same method theorem. `revertData?` needs the halted-revert case when
SEM adds it. The remaining contract proofs need arithmetic, branching and storage laws.

LOAD's node-term accessor and indexed method lookup can replace the local traversal and
prefix reduction. EVAL's direct-call and indexed dispatch equations can replace the local
call-boundary lemma and selection proofs. For a loop, rewrite `evalLoop_round`, simplify
one round and apply the induction hypothesis. A dedicated loop tactic awaits a loaded
example with an invariant.
