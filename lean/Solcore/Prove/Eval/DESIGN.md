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
evalStatement   : Frame → StatementId → EvalM (Context × Dynamic.ControlOutcome)
evalStatements, evalFunctionStatements : Frame → List StatementId → EvalM (Context × …)
evalLoop        : Frame → ExpressionId → List ForItemForm → List StatementId →
                    EvalM (Context × Dynamic.ControlOutcome)
invokeBody      : Program → BodyInstance → EvidenceEnvironment → List Value → EvalM Value
applyFunction   : Program → DeclarationInstantiation → EvidenceEnvironment → List Value →
                    EvalM Value
applyValue      : Program → Dynamic.Value → List Dynamic.Value → EvalM Dynamic.Value
```

The theorems have no premise about the program. For each function there is one for a run
that returns and one for a run that faults:

```lean
(evalExpression f id).Returns heap value after →
  ExpressionEvaluates f.program f.context f.evidence f.source f.environment heap id value after
(evalExpression f id).Faults heap reason after →
  ExpressionFaults f.program f.context f.evidence f.source f.environment heap id reason after
(invokeBody program inst evidence arguments).Returns heap result after →
  BodyInvokes program inst evidence heap arguments result after
(invokeBody program inst evidence arguments).Faults heap reason after →
  BodyFaults program inst evidence heap arguments reason after
```

and likewise `StatementExecutes` and `StatementFaults`, `StatementsExecute` and
`StatementsFault`, `FunctionStatementsExecute` and `FunctionStatementsFault`,
`ForLoopExecutes` and `ForLoopFaults` for `evalLoop`, and
`CallableApplies` and `CallableFaults` at `.global` for `applyFunction`, and at a function's
value or a builtin's for `applyValue`.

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
the callee's dictionary, and the body that a method call selects with its dictionary.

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
but that needs `ProgramWellFormed`. The function takes the first candidate that passes, and
each such choice is a named helper: `originate?` for an entry's origin (the first subtree of
the first root that proves the goal, else the caller's entry), `matchPremises` for the
replacement of an implementation's parameter that its head does not name (the first premise
whose predicate names it), `findRequirement?`, `lookupEvidence?` and the `find…?` lookups of
a program's lists for the first item with an identity.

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
enclosing rule's own premises are already tested at that point.

Both theorems are one induction: `EvalM.Sound action success failure` says that a run of
`action` that returns satisfies `success` and one that faults satisfies `failure`, and
`fixpoint_induct` is applied to the conjunction over the eight functions.

The forms covered so far fault of their own in two places. A binary operator on values that
has no result faults with `Panic(code)` where `binaryPanic?` gives a code (overflow, division
by zero), and is refused otherwise (`applyBinary`); a builtin function likewise through
`builtinFault?` (`applyBuiltin`). The other fault rules of these forms are those that pass a
fault up, and each is proved. A condition that is not a Boolean is refused, in an `if` and in
a loop, where the semantics has a fault.

## Method calls

`selectMethod?` gives the body instance and the dictionary that a method call runs, and
`selectMethod?_sound` gives `MethodSelected` from its result. In order:

1. the call's first owned requirement is produced against the caller's dictionary, which
   closes it; the result must be an implementation node of a declaration;
2. `methodEntry?` finds that implementation, its trait, the method of the call's name and
   the method's definition;
3. `implementationSubstitution?` matches the implementation's head against the goal, and
   its `where` predicates against the goals of the evidence's premises for a parameter that
   the head does not name, and tests the result (`ImplementationHeadDetermines`);
4. the method's own requirements are produced (`produceEnvironment?`) under that
   substitution extended by the call's type arguments, and `assemble?` builds the callee's
   dictionary from the closed evidence and theirs (`AssembledFrom`), an entry for each
   assumption of the method;
5. `entryAccepted` tests what the rule asks of the entry and of the substitution, and
   `evidenceCovers` tests the dictionary against the instance's context.

The instance is `methodBodyInstance program entry substitution`: the definition's source,
context and result type under the substitution, as for a function. A method's body runs
through `invokeBody` like any body, so the fixpoint has no case of its own for methods.

An indirect call evaluates its callee to a value and applies it with `applyValue`: a
function's value runs its body, a builtin's is applied, and any other value, or a call with
argument coercions, is refused.

## Loops

`evalLoop` is a loop after the initializer of its header: a round is the condition, the
body, the post items, and the loop again, under one frame; what the post items bind is
dropped, as in `ForLoopExecutes`. The items of a header (`forItemsStep`) are a `let`, an
expression and `=` to a local, and are not part of the fixpoint: they recurse on the list.
`while` is the same loop without post items, and its two judgments follow from the
`for` loop's (`whileExecutes_of_forLoop`, `whileFaults_of_forLoop`). `break` and `continue`
are the outcomes that the loop reads from its body.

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

The eight recursive functions are each one line: a step function (`expressionStep`,
`formStep`, `expressionsStep`, `statementStep`, `statementsStep`, `functionStatementsStep`,
`loopStep`, `bodyStep`) applied to the others. The step functions are ordinary definitions
with a monotonicity lemma each, so `fixpoint_induct` states its cases over them and the
soundness of a step is one lemma.

The equations of the fixpoint itself rewrite under binders without end, so a proof uses
equations that fire on known data only: `evalExpression_of_lookup` and
`evalStatement_of_lookup` at a node's lookup fact, `evalForm_*` and `evalStatementForm_*` at
a form's constructor, `evalExpressions_*`, `evalStatements_*` and
`evalFunctionStatements_*` at a list's constructor, `evalForm_directCall` and
`evalForm_methodCall` at the facts of a call, `evalForm_indirectCall` at a call of a value,
and `invokeBody_of_facts` at the facts of a body. An equation that takes a fact is
stated at a frame written by its parts, so that the fact alone fixes where it fires. With
those, the facts of the program by `rfl` and the monad laws, `simp` turns a run into its
outcome: `EvalM.outcome_*` run an action forward from a heap that may be a variable.

A run allocates a cell for every binder, so the heap of a goal is
`{ heap with cells := heap.cells ++ fresh }` and a local's location is
`⟨heap.cells.length + offset⟩`; `readCell?_fresh` reads it. The source of a body is never
unfolded in `simp` (the equations would stop matching): what a proof needs of it is a fact.

An operator on values is rewritten by a law at its operand type (`binaryValue? (some .word)
.add (.word a) (.word b) = some (.word (a.add b))`, by `rfl`) and not by unfolding
`binaryValue?`, whose matches are large.

A call is rewritten by the callee's own outcome theorem, stated for every heap and for the
argument values as variables, so a body is unfolded once however many callers it has.
`Test/Statements.lean` is the pattern.

A loop is proved by induction on the rounds that are left, for any values in the cells it
writes. `evalLoop_round` is one round, and a proof rewrites with it once (`rw`); as a `simp`
lemma it would unfold the loop in its own right side without end. `simp` then runs the round
to the loop at its end, which the induction hypothesis rewrites. Writes to a cell that the
run allocated go through `writeValue?_fresh`. A round of a body without `let` and `match`
allocates nothing, so the heap keeps its shape; with them it grows by their cells every
round, and the statement has to say so. `Test/Loops.lean` is the pattern.

A generic body is unfolded at an instance, whose source is the definition's under a
substitution. The source is written as a function of the types that stand for the
parameters, so that the instance's source is that function at the arguments, by `rfl`; where
it is not, `lookupExpression?_applyTypedSource` and `lookupStatement?_applyTypedSource` give
a lookup in the instance from the lookup in the definition. `Test/Methods.lean` has both: a
method of a generic implementation that calls a method of its premise, and a function that
calls it.

## The statement at a function, and what the loader supplies

A user's theorem at a function is `BodyInvokes program inst evidence before arguments result
after`, or `BodyFaults` with a reason, where `inst` is the body's instance. It is proved as
`(invokeBody program inst evidence arguments).outcome before = some (.ok result, after)` by
unfolding, and `invokeBody_invokes` or `invokeBody_faults` gives the judgment.
`applyFunction` starts from the instantiation and gives `CallableApplies` at `.global`, the
form that a caller's rule asks. `invoke?` runs a body on closed arguments and keeps the
derivation of its result or of its fault.

The loader gives constants, so that no large term is repeated: the program, each body's
source, each instantiation, each instance (`functionBodyInstance program definition
instantiation`), the context after the parameters and after each `let`, and the cases of each
`match`. And these facts, each by `rfl`:

- `functionInstance? program instantiation = some inst`, `inst.source = source`,
  `inst.resultType = …`, `evidenceCovers inst.context evidence = true`;
- `statementRoots? source.roots = some […]`, `source.inputs = […]`,
  `extendBinders? source.owner inst.context source.inputs = some context`;
- `source.lookupExpression? id = some node` and `source.lookupStatement? id = some node` for
  every node;
- for a direct call: `directCallee calleeNode instantiation = true`,
  `declarationInstantiationValid context instantiation = true`,
  `produceEnvironment? context evidence owned instantiation.predicates = some calleeEvidence`;
- for a method call: `selectMethod? program context evidence method typeArguments owned =
  some (inst, calleeEvidence)`, with `inst` a constant for `methodBodyInstance program entry
  substitution` and the facts of a body about it;
- for a `let`: `extendBinder? source.owner context binder = some context'`;
- for a `match` and each shape of value it meets: `selectCase? context value cases default =
  some selection`.

## Risks

1. **Size of the recursion.** 120 success and 184 fault rules; the repository's own
   inductions over these judgments need a million heartbeats. Kept thin by moving tests and
   primitive steps into helpers with their own lemmas, by keeping frames as ordinary
   arguments so that few functions are mutually recursive, and by growing the block in
   stages.
2. **Evidence**: the negative premise of a primitive coercion (no source `coerce` is
   selected) needs selection to be complete for failure.
3. **Generic bodies.** The source and the context of a call are the definition's under the
   instantiation's substitution, so tests and unfolding facts are per instantiation; a law
   stated for every instantiation cannot evaluate them and must take them as premises.
4. **Term size in `simp`.** Program, context and source occur in every call; they must be
   the loader's constants with lookup and test facts by `rfl` (L3a, L5).
5. **The heap only grows**: every binder is a cell that is never freed, at a location that
   is the heap's length, and a loop's body allocates its binders again every round. Users'
   statements should speak of the result and the EVM state; the cells that a run leaves are
   in the statement that `simp` proves, and L5 has to hide them.
6. **No decidable equality on `Context` and `Value`**: a closure's frame (`ClosureFrame`)
   and a generalized local's context fields need field-wise tests.
7. **`mvcgen` warns that it is experimental**, and warnings are errors here; L5 has to
   silence it where it is used.
8. **L1 and L2 change `Heap` and add rules** while this lane works on main's; the proofs
   here are repaired when they are merged (L4c).
