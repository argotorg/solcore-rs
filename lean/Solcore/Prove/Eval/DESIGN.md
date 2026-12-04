# The evaluator of the source semantics: design

`Solcore/Prove/Eval` holds a function that runs the source semantics, and the theorem that
what it returns is a derivation of the declarative judgments of
`Solcore/SourceSemantics/Dynamic`. Meaning stays with the judgments; the function is a way to
find derivations for a concrete program.

## Type

```lean
inductive Stop where
  | fault (reason : Dynamic.SemanticFault)  -- a fault of the semantics, with a theorem
  | refused (why : Refusal)                 -- no claim: a check failed, or a form is not covered

abbrev EvalM := ExceptT Stop (StateT Dynamic.Heap Option)
-- EvalM α = Heap → Option (Except Stop α × Heap); `none` is a run that does not end

structure Frame where  -- the indices of the judgments, apart from the heap
  program : Program
  context : Context
  evidence : Dynamic.EvidenceEnvironment
  source : TypedSource
  environment : Dynamic.Environment

evalExpression  : Frame → ExpressionId → EvalM Dynamic.Value
evalExpressions : Frame → List ExpressionId → EvalM (List Dynamic.Value)
-- L4b: statements (returning the final context and the control outcome), callables, bodies
```

The theorems have no premise about the program:

```lean
evalExpression f id heap = some (.ok value, after) →
  ExpressionEvaluates f.program f.context f.evidence f.source f.environment heap id value after
evalExpression f id heap = some (.error (.fault reason), after) →   -- L4b
  ExpressionFaults f.program f.context f.evidence f.source f.environment heap id reason after
```

A fault keeps its heap, as the fault judgments do, which is why `ExceptT` is outside `StateT`.

## How the premises of the rules are met

The function checks every premise of the rule it applies at the point where it applies it, so
a result needs no fact about the whole program. A loaded program has no `ProgramWellFormed`
(re-checking in Lean is outside the PoC), so the design does not lean on typing or on
preservation.

**Computed** (a function, with `f … = some x → Relation … x`): the node of an id
(`TypedSource.lookupExpression?`, which exists), a local's location and cell, heap reads,
writes and allocation, literal values (`numericLiteralValue?` and its soundness exist),
`ValuesPack`, `ValueAt`, the primitive operators at the operand's static type, primitive
coercions, capture copies, pattern matching, the `owned` prefix of a requirement layout, the
context after a binder, a body's instance (the substituted source, context and result type),
an implementation head's substitution (found by matching, then tested), evidence closure,
and the callee's dictionary.

**Tested** (a `Bool`, with `test … = true → Premise`): `OrdinaryRequirementLayout` (list
equality); membership and names in the signatures; `DeclarationInstantiation.Valid` and
`DataConstructorInstantiation.Valid` (find the signature, compare, `Exact`, and the range's
types through the existing `validateTypeWellScoped`); `BinderExtends` and `MonoBindersExtend`
(freshness, and `validateSchemeWellFormed`); `RequirementIdsUnique`; and the validity of
evidence. That last one is new work: `EvidenceValid` is decided by matching a rule's head
against the goal and testing the result, and it gives `RequirementProves`,
`RequirementProducesEvidence` and `EvidenceEnvironment.Covers`. Integer literals already
need it (their rule asks that the builtin `Int` is proved at the literal's type), so its
first version is in L4a.

**Proved once**: nothing, for soundness. The tests above are closed terms once the function,
its instantiation and the program are fixed, so the place where they are paid is the
unfolding fact of each function that L5 makes: each test is evaluated there once and does
not appear in the fact. For that, a node's static tests are functions of the context and the
node alone, separate from the recursion, and they run before the node's children, so a
child's fault finds the parent's layout already established.

## Is the relation deterministic

It is not proved in the repository. The parts are: lookup, reads, literals, the primitive
operators, coercions, packing, copies (`functional` lemmas) and many `excludes` lemmas
between a success and a fault. Three premises leave a choice in the rules as written:
the origin of each entry of a callee's dictionary (`AssembledFrom`: the caller's entry or
any subtree of a root with that goal), the split of a direct call's coercions
(`DirectCallProducesEvidence`), and the substitution of a generalized local's use
(`LocalSchemeRuntimeInstantiation`). Under typing they are presumably unique (coherence),
but that needs `ProgramWellFormed`. The function takes the first candidate that passes.

## Is soundness enough

Yes for a theorem of the form "from this state the call returns `r` in that state", or
"faults with this reason": such a theorem is the existence of a derivation, and soundness
gives one from a run. The PoC's five theorems have this form.

Soundness does not give "every run of the call satisfies P" or "the call cannot return
anything else": those quantify over all derivations. They would follow from determinism of
the relation, or from completeness of the function (every derivation is found), which
implies it. Completeness needs the three choices above to be unique, so it needs typing; it
is a package of the size of L4b and is not needed for the PoC.

## Faults

A fault is positive evidence in the semantics (184 rules), so the function returns
`Stop.fault` only where a fault rule's premises have been established, and the second
theorem turns it into the fault judgment. Everything else that stops a run is
`Stop.refused` with a reason, about which nothing is claimed: a failed test, a form not
covered yet. A fault of a callee or of a subexpression travels through the monad; each
enclosing rule's own premises are already tested at that point. L4a proves the success
theorem; the fault theorem is L4b, over the same function.

## Fuel or `partial_fixpoint`

`partial_fixpoint`. A node's children are ids looked up in a table, so even the pure
fragment is not structurally recursive. Tried in a scratch file against this build
(Lean 4.33.1): a mutual definition in `ExceptT Stop (StateT Heap Option)` is accepted; it
gives the unfolding equations and `fixpoint_induct`; the admissibility of "every run that
ends satisfies P" is a ten-line lemma from `admissible_pi`, `admissible_apply` and
`Option.admissible_eq_some`; no axiom beyond the three standard ones; and `Std.Do.WPMonad
EvalM` is found, which `mvcgen` needs.

Why not fuel: laws and unfolding facts would carry a fuel bound, and composing them needs
monotonicity in fuel everywhere. The equations of `partial_fixpoint` have no fuel, which is
the proof style of the prototype. What is lost: the kernel cannot run the function
(`decide` and `rfl` do not unfold it), so a ground run inside a proof goes through the
equations by `simp`, as a user's proof does; `#eval` and `native_decide` run it compiled.

## How a proof unfolds the evaluator

The three recursive functions are each one line: a step function (`expressionStep`,
`formStep`, `expressionsStep`) applied to the others. The step functions are ordinary
definitions with a monotonicity lemma each, so `fixpoint_induct` states its cases over them
and the soundness of a step is one lemma.

The equations of the fixpoint itself rewrite under binders without end, so a proof uses
equations that fire on known data only: `evalExpression_of_lookup` at a node's lookup fact,
`evalForm_*` at a form's constructor, `evalExpressions_nil` and `_cons`. With those, the
facts of the program by `rfl` and the monad laws, `simp` turns a run into its result.
Where a step reads the heap, `EvalM.outcome_*` run the action forward from a heap that may
be a variable, and a hypothesis about a cell rewrites the read.

An operator on values is rewritten by a law at its operand type (`binaryValue? (some .word)
.add (.word a) (.word b) = some (.word (a.add b))`, by `rfl`) and not by unfolding
`binaryValue?`, whose matches are large.

## Risks

1. **Size of the recursion.** About 25 mutually recursive functions for 120 success and 184
   fault rules; the repository's own inductions over these judgments need a million
   heartbeats. Kept thin by moving tests and primitive steps into helpers with their own
   lemmas, and by growing the block in stages.
2. **Evidence is the bulk of L4b**: method selection, dictionaries, `Covers`, and the
   negative premise of a primitive coercion (no source `coerce` is selected), which needs
   selection to be complete for failure.
3. **Generic bodies.** The source and the context of a call are the definition's under the
   instantiation's substitution, so tests and unfolding facts are per instantiation; a law
   stated for every instantiation cannot evaluate them and must take them as premises.
4. **Term size in `simp`.** Program, context and source occur in every call; they must be
   the loader's constants with lookup and test facts by `rfl` (L3a, L5).
5. **The heap only grows**: every binder is a cell that is never freed, at a location that
   is the heap's length. Users' statements should speak of the result and the EVM state, and
   L5 needs `simp` lemmas for reads after appends at a symbolic length.
6. **No decidable equality on `Context` and `Value`**: a closure's frame (`ClosureFrame`)
   and a generalized local's context fields need field-wise tests.
7. **`mvcgen` warns that it is experimental**, and warnings are errors here; L5 has to
   silence it where it is used.
8. **L1 and L2 change `Heap` and add rules** while this lane works on main's; the proofs
   here are repaired when they are merged (L4c).
