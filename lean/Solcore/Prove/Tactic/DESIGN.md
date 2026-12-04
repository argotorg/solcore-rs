# Proofs over loaded code

Import `Solcore.Prove.Tactic`. Use `solcore_prepare F.definition as A` for one loaded
function or impl method. Supply `at [types]` and `with dictionary` for a specialization,
and optionally `in Sol.Main.program` for its base. A signature alone prepares the call
identity. `solcore_prepare C.contract["approve"] as A` reads the source-function table
and provides `A.sourceFunction` beside the usual instance and body facts.

Preparation uses the loader's node terms and numbering, shares contexts after binders,
and checks direct calls, dictionary dispatch and match selection. At a method call,
the loader's positional certificate identifies the entry in every extension. The evaluator's
selection equations check the ledger row, substitution and dictionary at that entry.
An explicit base without a loaded index can use a kernel-checked lookup in its prefix.

## Writing a law

State `CallOutcome (applyFunction p A.instantiation dict args) h result state` for a
function, or use `invokeBody p (A.body p) dict args` for an impl method. Register it
with `@[solcore_law]`. The initial cells remain a prefix. The suffix `freshCells call h`
belongs to that run, so adding a local in a callee leaves its callers' proofs intact.
A function that writes to a location supplied by its caller needs a law describing that write.

`solcore_run A [facts]` opens the prepared body once. The `solcore_eval` simp set runs
the evaluator forward through binds with registered laws or local hypotheses. Use
`by_cases` for a value-dependent branch. For a source loop, rewrite `evalLoop_round`
and apply the invariant to the remaining rounds. `solcore_result A` projects a proved law
to `Returns` or `Reverts`. Outcome equations compose directly with evaluator soundness.
The WP instance is available to Hoare proofs.

`solcore_opcode A at 0 [step]` also runs the loaded Yul block. Straight-line wrappers
use zero fuel. Supply an EVM transition when the result depends on a memory range.
A completed block writes its word locals back. A halt preserves the cells and carries
the halt's EVM state. A Yul loop or function call needs enough fuel and a proof of its
symbolic run when simplification cannot determine it.

## Contract theorems

Import `Solcore.Prove.Tactic.ERC20.Every` for the five MiniERC20 theorems and their
external-entry forms. The twelve std laws in `ERC20.StdAssembly` require only a std
extension. `AssemblyLaws.of_extends` supplies them and the loaded contract's `caller`
and `myrevert`. The five `AssumingAssembly` lemmas accept the same interfaces explicitly.

`Returns` and `Reverts` quantify over every entering heap with the specified EVM state.
`Returns.atEntry` and `Reverts.atEntry` use determinism at external entry. For MiniERC20
the checked catalog, frame and argument admissions are supplied once. `EntryReturns`
provides `exists_run`, `every` and `noFault`. `EntryReverts` provides `exists_run` and
`noSuccess`. Both use the method exclusion laws of the program. The `Tactic.Every`
façade also exports the eliminators for an arbitrary admitted heap and for complete
final-heap equality.

`afterApprove`, `afterMint`, `afterTransfer` and `afterAllowed` describe storage and
scratch memory. Field positions come from the loaded contract. Its accessor laws prove
the offsets computed by the actual size methods. `AddFits` and `SubFits` capture checked
arithmetic. The std opcode, representation, size, comparison, arithmetic, panic, storage
and mapping laws can move to `Solcore/Prove/Std`. The field layout, state functions and
method bodies belong to this contract.
