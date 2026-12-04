# Determinism of the source semantics

## Decision for the first deliverable

**Stop the unconditional theorem. A compiler-accepted program has two source-level results for one fixed invocation.** At commit `98cbdb9a4`, `Scratch/Dispatch.lean` loads, checks and compiles the following program with `main` as the seed. It constructs two `BodyInvokes` derivations for the same body of `main`, caller evidence, initial heap `{}` and argument `[.word Core.Word.zero]`. One returns `.bool false`, the other `.bool true`.

```solidity
pragma solcore;
pragma no-patterson-condition;
trait Flag<A> { function flag(x: A) returns (bool); }
default impl<A> Flag<A> { function flag(x: A) returns (bool) { return false; } }
impl Flag<word> { function flag(x: word) returns (bool) { return true; } }
trait Probe<A> { function probe(x: A) returns (bool); }
impl<A> Probe<A> where A: Flag {
  function probe(x: A) returns (bool) { return flag(x); }
}
function main(x: word) returns (bool) { return probe(x); }
```

The retained proof of `Probe<word>` contains the ordinary `Flag<word>` implementation as a direct premise. The fixed caller dictionary has one entry, the default implementation of `Flag<word>`. This entry is valid under `Traits.lean`, `EvidenceValid.implementation`, and the dictionary covers `main`'s empty assumptions. `Dynamic/Evidence.lean`, `EvidenceEntryOriginates.caller` and `.root`, both supply the sole entry required by `probe`. `EvidenceEnvironment.AssembledFrom.cons` accepts either. Each selected dictionary covers the same callee context. Inside `probe`, closing the assumption for `flag` uses that entry. `Dynamic/Evaluation.lean`, `MethodSelected.intro`, `ExpressionFormEvaluates.methodCall` and `BodyInvokes.returned` give the two booleans. Even a method that merely returns a lambda can expose its dictionary in the returned `Value`. Equality of complete values matters here.

The companion's `#guard compilation.isOk` exercises `SourceCompiler.compileChecked`. `#guard disagreement` exercises two proof-producing functions on that same `Program.ofChecked`. `Disagreement` indexes both proof fields by the same body, dictionary, heap and argument. The argument has the declared type. The extra caller entry establishes a defect in the advertised **body relation** on an accepted program. Ambiguity from an empty caller dictionary created by the ordinary closed-entry driver is an open question here. `Dynamic/Program.lean`, `ProgramEntryValid.evidence_covers` permits extras, while `ProgramEvaluates.run` also requires staging admission. The experiment does not construct that admission.

There are independent failures. `Scratch/Counterexamples.lean` proves that for **every** `Program`, externally supplied code with duplicate occurrence IDs can return either boolean, a unique-occurrence mapping read can both succeed and fault, and a phantom local-scheme variable can change a returned closure. It also proves that the current evaluator can return zero where a literal faults in an uncovered frame, that a raw direct call can both succeed and fault in a covered frame, and that two faults can have different reasons **and** final heaps. A nonvacuous condition on `Program` alone cannot quantify over arbitrary `TypedSource`, context, heap and higher-order arguments and fix these examples. In reach on the current definitions is an at-most-one success and success–fault exclusion for checked catalogs and frames. The checked example `chosen` in `Prove/Eval/Test/Frontend.lean` passes the stronger program test. The built-in resolution catalog also passes the disjoint-head test. For a particular evaluator success this gives existence, equality with every successful derivation, and absence of every fault. A nonterminating computation or an input without any derivation is outside this implication.

## Inventory at this revision

In the following tables and audit, success constructor names refer to `Solcore/SourceSemantics/Dynamic/Evaluation.lean`, fault constructor names to `Solcore/SourceSemantics/Dynamic/Fault.lean`. `Form` in the audit means `ExpressionFormEvaluates` or `ExpressionFormFaults` in the indicated column. Other filenames under `Dynamic/` or `CoreLowering/` are relative to `Solcore/SourceSemantics/`. The appendix lists the constructors counted. Counts are direct constructors, excluding lemmas, eliminators and auxiliary premises.

| Success judgment in `Dynamic/Evaluation.lean` | Rules | Fault judgment in `Dynamic/Fault.lean` | Rules |
|---|---:|---|---:|
| `ExpressionEvaluates` | 2 | `ExpressionFaults` | 5 |
| `ExpressionFormEvaluates` | 35 | `ExpressionFormFaults` | 65 |
| `ExpressionsEvaluate` | 2 | `ExpressionsFault` | 2 |
| `SourceProjectionsEvaluate` | 3 | `SourceProjectionsFault` | 3 |
| `SourcePlaceResolves` | 2 | `SourcePlaceFaults` | 11 |
| `SourcePlaceAssignment` | 1 | `SourcePlaceAssignmentFaults` | 5 |
| `SourcePlaceSnapshotUpdate` | 1 | `SourcePlaceBitNotFaults` | 3 |
| `UnaryOperationApplies` | 2 | `UnaryOperationFaults` | 3 |
| `BinaryOperationApplies` | 2 | `BinaryOperationFaults` | 4 |
| `CoercionStepExecutes` | 2 | `CoercionStepFaults` | 3 |
| `CoercionPathExecutes` | 2 | `CoercionPathFaults` | 2 |
| `CallableApplies` | 4 | `CallableFaults` | 11 |
| `BodyInvokes` | 2 | `BodyFaults` | 3 |
| `StatementExecutes` | 19 | `StatementFaults` | 19 |
| `StatementsExecute` | 3 | `StatementsFault` | 2 |
| `FunctionStatementsExecute` | 5 | `FunctionStatementsFault` | 4 |
| `ForItemExecutes` | 6 | `ForItemFaults` | 5 |
| `ForItemsExecute` | 2 | `ForItemsFault` | 2 |
| `WhileExecutes` | 5 | `WhileFaults` | 5 |
| `ForLoopExecutes` | 5 | `ForLoopFaults` | 7 |
| **20 mutually defined relations per block** | **105** | | **164** |

`Dynamic/Value.lean` defines the concrete `SemanticFault` used by all 20 fault judgments. Parameters on leaf operations and fault tokens in lowering interfaces are separate. The 120 successes, 184 faults and generic fault type described in the brief or evaluator design do not describe these two blocks at this revision.

| Additional fault judgments, observations and diagnostics | File | Rules |
|---|---|---|
| `EvidenceClosureFaults`, `EvidenceClosuresFault`, `RequirementUnavailable`, `RequirementListFaults`, `RequirementsFault` | `Dynamic/Fault.lean` | 2 each |
| `ConstructorMetadataFaults`, `PatternMalformed`, `MatchCasesPatternFault` | `Dynamic/Fault.lean` | 5, 2, 2 |
| `ExpressionAbsentIn`, `StatementAbsentIn`, `Environment.Unbound`, `CellMissingAt`, `EvidenceEnvironment.Unbound`, `ValueIndexMissing` | `Dynamic/Fault.lean` | 3, 3, 2, 2, 2, 2 |
| `ValuesFirstTypeMismatch`, `TypesFirstMismatch`, `UnaryPrimitiveOperandInvalid`, `BinaryPrimitiveOperandsInvalid`, `BinaryLeftOperandInvalid`, `AssignmentOperandsInvalid`, `AssignmentOperandsPanic`, `PrimitiveCoercionInputInvalid` | `Dynamic/Fault.lean` | 2, 2, 2, 3, 2, 2, 1, 2 |
| `ProjectionsFaults` | `Dynamic/Place.lean` | 4 |
| `ViewOutOfBounds` | `Dynamic/Evaluation.lean` | 3 |
| `MappingAbsent`, `PatternInstructionDoesNotMatch`, `PatternInstructionsDoNotMatch`, `PatternDoesNotMatch` | `Dynamic/Primitive.lean` | 2, then one constructor each |
| `BinaryPrimitivePanics`, `FixedBinaryPanics`, `BinaryValuePanics`, `BuiltinFaults` | `Dynamic/Primitive.lean` | 2, 3, 2, 2 |
| `GeneralizedInitializerMalformed`, `GeneralizedInitializerUnsupported` | `Dynamic/GeneralizedClosure.lean` | 7, 1 structure constructor |
| `RuntimeBoundaryAccepts`, `RuntimeBoundaryRejects` | `Dynamic/Fault.lean` | 4, 9 |
| `ExpressionEvaluatesOutcome`, `RuntimeExpressionEvaluatesOutcome`, `StatementExecutesOutcome`, `StatementsExecuteOutcome`, `FunctionStatementsExecuteOutcome` | `Dynamic/Fault.lean` | 2, 3, 2, 2, 2 |
| `ProgramEvaluates`, `ProgramFaults`, `ProgramOutcome` | `Dynamic/Program.lean` | 1, 1, 2. `ClosedProgramEvaluates` specializes the initial heap. |

`ExpressionMissing`, `StatementMissing`, `Heap.Dangling`, `RequirementMissing`, `FunctionSignatureMissing`, `FunctionBodyMissing` and `ConstructorCatalogMissing` in `Dynamic/Fault.lean` are definitions. The outcome wrappers inject separate judgments. `ControlOutcome.fault` exists in `Dynamic/Value.lean`. The success statement block has no constructor introducing that control as an initial result. An auxiliary induction can exclude that tag from successful statement execution. `RuntimeExpressionEvaluatesOutcome.stagingViolation` deliberately turns a semantic success rejected by the residualization boundary into an observed failure. To lift the result to that wrapper, use `RuntimeBoundaryAccepts.excludes_rejection` and test the returned value. Ordinary `ExpressionFaults` describes a different observation.

Supporting judgments in `Dynamic/Evaluation.lean` include `FunctionInstantiates`, `TraitMethodInstantiates`, `MethodSelected`, `FromIntegerMethodSelected` and `DirectCallProducesEvidence` (one each), `StatementRoots` and `BindersAllocate` (two each), `AssignmentValueApplies` (16), `CompoundAssignmentApplies` (13), `BitNotSnapshot` and `BitNotAssignmentApplies` (two each), `TerminalControl` (four), `NewArrayDefault` (three), `ViewLength`, `ViewReads` and `ViewCopies` (two each), `SliceBounds` (four), and callback-based `MatchBranchExecutes` (three). `ClosureFrame` has one structure constructor. The method/closure evidence helpers are identified at their respective choices below.

### Lemmas to reuse

A source scan of declared theorem/lemma names containing the lowercase strings `functional` and `excludes` found **103 and 80** respectively under `Solcore/SourceSemantics`. The counts include private proofs. Searching just these strings misses injectivity, structural equality and catalog theorems under other names.

| Group | Existing coverage | Work remaining |
|---|---|---|
| `Dynamic/Primitive.lean` (19 functional, 9 excludes) | Literals, signed/resolved constructions, short circuit, strict primitive and fixed-width operations and panic codes, builtins, primitive coercion steps/paths, first-match mapping lookup/insert/update, `ValuesPack.functional`. `ValuesPack.injective_of_length_eq` recovers the input vector at fixed arity. `ShortCircuits.excludes_right_operand`, `BinaryValuePanics.excludes_value`, `BuiltinFaults.excludes_applies`, `MappingAbsent.excludes_lookup`, pattern instruction exclusions. | Source-dispatched operations invoke arbitrary bodies. Packing in reverse needs the explicit length. Pattern bindings, prefix consumption and whole-arm selection need joint uniqueness. |
| `Dynamic/Heap.lean` (4 functional), `Dynamic/Place.lean` (8 functional, 2 excludes) | Environment first match, cell lookup and heap reads, `EnvironmentCopies.functional`, `ValueAt`, `ValuesReplaceAt`, `RootInitialValue`, `ProjectionsRead`, `ProjectionsUpdate`, replacements and conditional `ProjectionsEvaluate.functional`/`PlaceResolves.functional`, `ProjectionsFaults.excludes_read`/`.excludes_update`. | Prove public writes, ordinary/generalized allocation, binder lists and write-transaction equality, including all heap fields. The place theorems take expression/leaf functionality. Supplying unconditional expression functionality to prove itself would be circular. See also the private `writes_functional` in `CoreLowering/Internal/Protected/StatePlaceAssignments.lean` and `allocations_same` in `CoreLowering/Internal/Statements/GenericAssignments.lean`. |
| Rest of `Dynamic/` (9 functional) | `Evidence.lean` first-match lookup, `Typing.lean` defaults, `Value.lean` runtime type, `Control.lean` static control shape, `Preservation.lean` 3 binder-extension results, `WholeLanguagePreservation.lean` 2 private operator-name facts. `Preservation.lean`, `MonoBindersExtend.bodyTypes_eq` also fixes the output types. | No evaluation proof for two dynamic derivations. Heap/context typing and control preservation allow many distinct values and heaps. |
| `Dynamic/Fault.lean` (23 excludes), `Dynamic/Internal/PatternCompleteness.lean` (2 excludes) | Absence versus membership/lookup/read, closure versus evidence failure, produced requirements versus unavailable ones with unique IDs, invalid operands versus application/panic, runtime boundary, missing expression, typed pattern results. | `SourcePlaceResolves.excludes_projection_fault` handles structural traversal immediately after a place resolves. Comparing a success with an arbitrary propagated fault still requires the mutual induction. In particular an unavailable assumption is compatible with a static proof in an uncovered frame. |
| `Binders.lean` (1 functional), `Traits.lean` (4), `Staging/` (6), static `Internal/` (6 excludes) | `MonoBindersExtend.functional` at fixed input types, `Traits.lean`’s `Forall₂.functional` and retained evidence representations, materialization and staging call-guard diagnostics, compiled-scope and generalization exclusions. | None makes arbitrary valid closed evidence for the same goal identical. |
| `CoreLowering/` (52 functional, 38 excludes) | Restricted compiler/source correspondence, prepared expressions/places, evidence and substitutions, private heap/layout facts. In particular `Internal/Callable/CallEvidence.lean`, `CallableEvidenceEnvironment.closes_functional`, `.closes_spine_functional` and `CallableCallRequirementLayouts.direct_agrees`. See also `Internal/Callable/CoercionSourceSelection.lean`, `CallableCoercionSelectionIdentity.Catalog.of_checked` and the surrounding namespace’s `determines_functional`, `requirement_functional`, `body_eq`, and `Internal/Foundations/MethodIdentity.lean`, `RecursiveMethodOriginIdentity.assembled_functional`, `.requirements_functional`, `.RootsProduced.functional`, `.same_from_origins`, and `RecursiveMethodDictionaryIdentity.ordered_functional`, `.same_coherent`. | These results assume unique ledger rows, a catalog, specific compiler receipts or coherence of the reached origins. Existing operator selection fixes the method's own type arguments to `[]`. Extract common statements for general `MethodSelected` and `FromIntegerMethodSelected`. Avoid importing the complete lowering pipeline into source dynamics. |

## Where the rules admit a choice

I treated the program, source, context, both caller dictionaries where indexed, environment, initial heap, syntax or operation, and explicit arguments as inputs. For a sequence the final context is an output. I followed each constructor in the appendix from its inputs through its positive and negative premises, then compared constructors with unifiable conclusions. Equality below is equality of Lean data, including hidden dictionary entries, the final lexical environment where returned, and the whole heap. Equality of proofs of a proposition is already available by proof irrelevance.

### Identity and evidence

1. **Source occurrences.** `WellFormed.lean`, `ContainsExpression` and `ContainsStatement`, are membership plus an ID equation. `ExpressionEvaluates.intro`, `.generalizedLocal`, all `StatementExecutes` forms, `FunctionStatementsExecute.tailExpression`/`.singleton`, `Form.directCall`, the match scrutinee occurrences, and their fault counterparts select a member. `Dynamic/GeneralizedClosure.lean`, `GeneralizedClosureCaptures.directLambda`, selects another member at the initializer. Two rows with the same ID and identical contents are harmless. Two expression rows with the same ID returning `true` and `false` give different results for every program (`Counterexamples.duplicate`). The same construction exchanges statement bodies. **Use a check** `decide (nodeOccurrenceIds source).Nodup` and use `lookupExpression?_complete`/`lookupStatement?_complete` and `Option.some.inj`. Apply this to each definition and to actual code supplied outside the program. Ordinary environment and dictionary lookup use first match (`Dynamic/Heap.lean`, `Environment.LooksUp.head/tail`, and `Dynamic/Evidence.lean`, `EvidenceEnvironment.LooksUp.head/tail`), so duplicate environment keys by themselves are fine.

2. **Solved requirements.** `Requirements.lean`, `ContainsRequirement`/`RequirementProves`, `Dynamic/Evidence.lean`, `RequirementProducesEvidence.intro`, and `Dynamic/Fault.lean`, `RequirementUnavailable.evidence`, choose a ledger member with that ID. Two different rows can retain the default and ordinary proofs of the same predicate, give different predicates for a method call, or give one closable proof and one unavailable assumption. In particular `RequirementUnavailable.evidence` does not require the competing ledger row to pass `SolvedRequirementValid`. The resulting `.global` dictionary, selected body, or success–fault result can change. **Check** `decide (c.solvedRequirements.map (·.id)).Nodup` in each definition and externally supplied context. Equal duplicate rows could be accepted by comparing rows, but `RequirementIdsUnique` is already the hypothesis of the exclusion lemmas. Once the row is fixed, representation and closure fix the tree and ordered dictionary pointwise, including repeated goals. The proofs inside `SolvedRequirementValid`, `EvidenceValid`, `Forall₂` and `Covers` do not choose a replacement data value.

3. **Definitions, dispatch names and head parameters.** `FunctionInstantiates.intro` chooses a function definition by `definition.body.owner`. Duplicating that owner with bodies `return true` and `return false` can change `CallableApplies.global`. Its separately chosen function signature contributes only the already fixed declaration ID. In `Dynamic/Evidence.lean`, `EvidenceSelectsMethod.source`, and in `MethodSelected.intro`, `TraitMethodInstantiates.intro` and `FromIntegerMethodSelected.intro`, the implementation ID, trait ID, method name inside the implementation and method definition ID are matched by membership. Duplicates can select different source, assumptions or return types. `Form.methodCall` and `Form.methodCallBody` leave `traitName` free. A unique primary requirement fixes its goal, and that goal's trait ID fixes the catalog entry and its name. The retained syntactic trait is relevant to typing, but equality between two such selections only requires both to identify the same trait. `dispatchPredicates` in `Program.lean` itself uses `find?` for the trait-method profile. `UnaryTraitDispatch` and `BinaryTraitDispatch` have a fixed pair of names for each operator.

   `ImplementationHeadDetermines` orders the keys of the rigid substitution and checks exactness and the instantiated head. An unused parameter in `impl<A> T<word>` can be set to `bool` or `word`. A result annotation, body allocation type or premise using `A` distinguishes them. This is a forged catalog example. For a parameter occurring in the head, structural injectivity fixes its replacement even if it occurs several times. The call's own method arguments are recorded and `methodInstantiation` is a function. **Check** duplicate-free function body owners, method definition IDs, trait and implementation IDs, method names per implementation, and occurrence of every implementation parameter in its head. `programOK` below does exactly this for selection. Use `CallableCoercionSelectionIdentity.determines_functional` for the rigid map. Range checks, signature membership for `DeclarationInstantiation.Valid`, constructor validity and `TraitMethodInstantiates` on already fixed inputs add proofs only. For constructor metadata *faults*, `UniqueConstructorCatalogEntry.unique` is already a premise. No new global uniqueness check on all constructor signatures is needed for this comparison.

4. **Origin of a method dictionary.** `MethodSelected.intro.callee_assembled` uses the primary tree and the trees of the dispatched requirements. `FromIntegerMethodSelected.intro.callee_assembled` uses just the primary tree. These selections feed `Form.methodCall`, `.fromIntegerLiteralMethod`, `UnaryOperationApplies.method`, `BinaryOperationApplies.method`, `CoercionStepExecutes.method` and their fault cases. `EvidenceEntryOriginates.root` permits *any* matching subtree, including the root itself. It can conflict with a caller entry, a different root, or a sibling. `AssembledFrom` fixes length, order, goals and multiplicities, while leaving each tree as data. In particular `Covers` validates first-match entries. One must establish agreement even for a later entry with the same goal when proving full dictionary equality. The accepted example above rules out a general proof of independence.

   **Preferred proof when applicable.** If the goal list is empty, inversion gives `[]`. Otherwise enumerate the caller's first match and every matching node of the fixed finite roots. Require that all origins for each demanded goal give equal `TraitEvidence`. Then apply `RecursiveMethodOriginIdentity.assembled_functional`. Comparing finite trees is decidable (see `Dispatch.treeEq`). This check costs a traversal of the origins per goal plus structural comparisons. It can be recorded for an actual reached call. It is a check of *that call*, since arbitrary externally supplied dictionaries are independent of the program.

   **A sufficient program check.** `emptyMethodGoals p.signatures || coherentRules p.signatures.resolutionRules` in the companion. The first disjunct checks the trait header, implementation and implementation-method predicates which actually contribute to `methodAssumptions`, and also suffices for builtin `Int`. The second treats rigid parameters and flexible variables as wildcards and requires every two heads to clash in trait, arity, or at a definite type constructor. Every variable or parameter used by a rule must occur in its head. This is finite pairwise syntactic comparison including compiler-provided rules. To prove it sound, invert `Traits.lean`, `EvidenceValid.implementation` and `ImplHeadInstantiates.intro`. Disjoint heads fix the rule, head occurrence fixes the simultaneous substitution's actions and hence the premise goals, then induct on the finite evidence tree and premise list. Closed evidence has no assumption base case. Reached caller origins are valid by `EvidenceEnvironment.Valid`, which is also the first conjunct of `Covers`. Roots are valid by `RequirementProducesEvidence.intro.closed_valid`. Subtree validity descends through `Forall₂`. This avoids assuming validity for the invisible tail merely from `Covers`. This check rejects the overlapping `Flag` heads in the example, where `Probe` has a nonempty assumption list. It can also reject harmless overlaps. No termination or completeness theorem for trait search is required.

   **For the full language, replace the two `callee_assembled` premises.** Give the selected implementation's direct premise at position `j` to its `j`th implementation assumption. Give each method assumption the evidence designated by its declared/dispatched predicate position, accounting for renaming of method parameters. Give each trait-header predicate its authenticated retained selection, in declaration order. Require equality of the output dictionary to these three lists zipped with the instantiated goals. Keep `callee_covers`. For builtin `Int` the trait-header part is empty. Use its selected primary implementation premises and designated method premises, or reject a missing required position. If the IR lacks a position for a trait-header proof or a declared predicate's projection, retain the compiler's selected proof/index as metadata and validate its goal and origin. The input must fix the position and tree used by the rule. `Frontend/SourceCompilationPlan.lean`, `operatorMethodRuntimeEvidence`/`coercionMethodRuntimeEvidence`, combine `traitEvidence ++ method.implementationPremises ++ method.declaredPremises`. Their trait-header code resolves concrete goals at specialization. Validate compatibility of the proposed source receipt with that procedure, including explicit method type arguments and `fromInteger`, before changing the rules. Re-running global resolution for *all* entries can discard explicitly supplied evidence. Caller-first would deliberately select `false` in the example. A project decision about the observable meaning of dictionaries is needed. Keeping the broad relation and limiting universal theorems to agreeing origins is also consistent.

5. **Direct-call layout.** `DirectCallProducesEvidence.intro` chooses a decomposition `coercions = selected ++ contextual` and a contiguous `signatureRequirements` between their flattened IDs. `Form.directCall` and `Form.directApply` use the resulting dictionary. Multiple cuts can be harmless. Empty signature predicates force every producing dictionary to be `[]`. An empty coercion path fixes the middle to the entire requirements list. If all occurrence IDs in `requirements` are distinct, the middle is exactly the original list filtered to remove the coercion IDs. Thus any two producing cuts have the same ordered middle, even when the cuts differ. Within a fixed middle, unique ledger rows imply pointwise equal produced evidence. `OrdinaryRequirementLayout` has only a single unknown prefix and a fixed suffix. Right cancellation already fixes `owned` for every ordinary form.

   `Counterexamples.directCuts` checks the following layout given the two row productions. A forged direct-call layout has one edge with IDs `[a]`, two predicates `[P,P]`, and requirements `[a,b,a]`. Cutting before or after the edge gives `[a,b]` or `[b,a]`. If distinct ledger rows `a,b` retain the ordinary and default proofs of `P`, the dictionary lists and their first matches differ. The edge need not be executable to derive the **raw** layout. The compiler rejects duplicate call requirements in `Frontend/SourceCompilationPlan.lean`, `exactDirectCallRequirementIds`, then uses a singleton deduplicated structural candidate or a singleton predicate-matched candidate. `Prove/Eval/Expression.lean`, `formStep`, currently refuses calls and generalized-local reads are refused at `evalLocal`. The phrase “first candidate” in `Prove/Eval/DESIGN.md` describes a proposed evaluator policy. Compiler acceptance actually rejects ambiguous candidate lists. **Prefer** discharging `Nodup` on each loaded direct-call node and proving middle independence. Another sufficient Bool, `uniqueMiddles node := (structuralCandidates node).eraseDups.length ≤ 1` interpreted with `decide`, enumerates the `k+1` cuts, checks the exact flattened prefixes/suffixes and prescribed middle length, deduplicates middles, and tests for at most one. For `r` attached IDs, `k` edges and `c` IDs across those edges, a straightforward list implementation takes `O((k+1)(r+c+k))` work to generate candidates, plus up to `O(k²r)` for list-based deduplication. No change in success semantics needed on compiler output. The fault layout issue below is separate.

6. **Generalized local use.** `ExpressionEvaluates.generalizedLocal`, `ExpressionFaults.generalizedLocalRequirement`/`.generalizedLocalCoercion`, `Dynamic/Evidence.lean`, `LocalSchemeRuntimeSelection` and `LocalSchemeRuntimeInstantiation`, existentially select a flexible substitution. `Instantiation.lean`, `ExactSubstitution`, constrains the *permutation* of its domain. Reordering distinct keys leaves lookup unchanged and is harmless. `Scratch/Counterexamples.lean`, `phantom`, proves that a supplied descriptor can observe the choice. Its binder is `∀α. unit`, empty requirements and descriptor result annotation `α`. The same occurrence returns closures with `.bool` and `.word` annotations. Both substitutions have an exact domain and a well-formed range. `Types.lean`, `SchemeWellFormed`, alone does not require occurrence. The generalized read never asks for `SchemeGeneralizes` or that the supplied descriptor was allocated by the compiler.

   **Prefer equality of actions plus a check.** Check `b.scheme.quantified.all (b.scheme.body.freeVariables.contains ·)`. From equal instantiated result types, equality at each occurrence determines the two lookups. Exactness gives `none` off the domain. With a unique ledger, the same proof can be extended to a variable seen only in a use-site predicate by comparing that row's fixed predicate. A variable absent everywhere one will substitute is harmless too, but the actual caller evidence, closure parameters, result, whole retained source and context are among those places. `CoreLowering/Internal/Callable/AppliedViews.lean`, `CallableClosedSchemeSubstitutionAgreement.lookup_eq_of_closed_match` and `.runtime_instantiation_lookup_eq`, establish the closed-matcher version. Generalize the occurrence argument and reuse `CallableFlexibleSubstitutionAgreement.instantiate_congr`. Also transport `produced ++ evidence.applySubstitution substitution` through lookup equality, not just the displayed result type. Check the binder at its origin in every static generalized initializer and in every supplied generalized cell. `Frontend/SourceInference/TypedIR.lean`, `TypedBinder.applySubstitution`, masks the binder’s own quantified variables before descending. A failed check is grounds for narrowing this theorem, not for silently defaulting a phantom variable. No rule edit recommended.

7. **Free higher-order inputs.** `SourcePlaceAssignment.intro` and `SourcePlaceSnapshotUpdate.intro` accept arbitrary propositional leaf relations. At an ordinary writable root, `fun _ _ _ => True` or `fun _ _ => True` admits both `true` and `false` as replacements. The results and cells differ. Require single-valuedness on the leaf inputs (`combineUnique` or `LeafModificationFunctional`). The corresponding fault judgments are specialized to the real compound operator and bit-not. Even a single-valued custom relation can succeed on operands the real operator faults on. Pair faults only for `CompoundAssignmentApplies target.type op` and `BitNotAssignmentApplies target.type`. `Evaluation.lean`, `MatchBranchExecutes.arm`/`.default`, also takes an arbitrary `ExecuteStatements` callback. If exported separately, assume its determinism for fixed inputs. The mutual statement rules themselves run actual `StatementsExecute`. These are mathematical inputs, so no program test or change of language is appropriate.

### Success and fault can overlap

| Success and fault rules | Fixed input and effect | Recommendation |
|---|---|---|
| `Form.indexFound` / `.indexDefault` and `Form.indexKeyType` | In `Counterexamples.wrongKey`, a local contains `mapping word word []`, the key is `.bool true`, and all node IDs are unique. The same expression returns `.word 0` by absence plus `DefaultValue.word` and faults with `.typeMismatch .word .bool`, at the same heap. A stored ill-typed key can also make `.indexFound` apply. The fault compares **runtime** types. | For raw inputs add `ValueRuntimeTypeMatches key keyType` to **both** success constructors after key evaluation. This agrees with the existing key diagnostic and the typed-mapping intention. Alternatively prove the guard at every reached read, or exclude these forms in the first check. Static node annotations alone say nothing about an arbitrary supplied heap. Mapping reads are already single-valued on the success side. |
| `Form.integerLiteral` / `.fromIntegerLiteralBuiltin` and `Form.integerRequirement` / `.fromIntegerRequirement` | `Dynamic/Primitive.lean`, `ResolvedIntegerLiteralConstructs.word` and its integer, fixed and signed cases, require `RequirementProves`. They do not close the retained evidence in the runtime dictionary. Give the unique row for `Int word` the evidence `assumption (Int word)`, put the predicate in the context assumptions and pass `[]`. `Counterexamples.uncoveredLiteral` **proves that the current `evalExpression` returns word zero** on decimal `0`, gives the corresponding `ExpressionEvaluates`, and derives `ExpressionFaults (.unsatisfiedRequirement 0)` on the identical input. This is a fabricated frame with a missing assumption, independent of the program. | On admitted frames, use `RequirementProves.produces_of_covers` in `Dynamic/Evidence.lean` and `RequirementProducesEvidence.excludes_unavailable` in `Dynamic/Fault.lean`. Keep `Covers` and unique rows in the public theorem. If raw exclusion is the language contract, additionally require `RequirementProducesEvidence` for the literal's own goal in those two success rules and make `Prove/Eval/Expression.lean`, `evalIntegerLiteral`, establish it. |
| `CoercionStepExecutes.primitive` and `CoercionStepFaults.requirement` | The negative `no_source_method` guards `CoercionStepExecutes.method` correctly. The primitive case checks `Dynamic/Primitive.lean`, `CoercionApplies.intro`, with static `CoercionStepValid`. A usable primitive edge may have its `Coerce` assumption in the context and no runtime evidence to close it. | Same `Covers` bridge, this time for the entire `RequirementSequenceProves` of the edge. To support all raw frames instead, add production of the ordered environment for all edge requirements and their `CoercionStepValid` predicates to `.primitive`. No change recommended for covered frames. |
| `Form.directCall` and `Form.directRequirements` | The former uses the signature middle of `DirectCallProducesEvidence.intro`. The latter applies `RequirementsFault` to **the entire** occurrence list zipped from its front with `instantiation.predicates`. `RequirementsFault.head` needs an unavailable ID and a predicate cons, with no equation between them. Take one selected coercion with unavailable ID `a`, a signature with one available ID `b`, and requirements `[a,b]`. A callable accepting its arguments and evidence for `b` can succeed as a *raw form* while the fault reports `a`. `Counterexamples.wrongDirectSegment` proves this raw success and fault with a unique ledger, `Covers`, and distinct occurrence requirement IDs. The enclosing `ExpressionEvaluates.intro` also executes the output coercions. The witness concerns the raw form only. | Factor the structural cut into a helper returning the signature IDs. Both constructors should use the same uniquely determined middle, with `RequirementsProduceEnvironment` or `RequirementsFault` on that middle. Evaluate selected/contextual output edges at the existing output-path boundary. An unchanged-rules check permits empty predicates or an empty output path. A more permissive per-call proof additionally establishes closure of the unpaired prefix IDs. For a successful *whole occurrence* on a covered frame, every completed output edge gives evidence availability, which may discharge this last obligation. |

These are separate from proof multiplicity. A sound evaluator's successful run already suffices to disprove the unrestricted evaluator corollary in the literal example. `ProgramWellFormed p` would not impose coverage on a separately supplied `Frame`.

### What two fault derivations can say

**In general only that some fault is derivable. Neither the reason nor the heap is unique.** `Counterexamples.competingFaults` uses unique occurrences. An indirect call has a Boolean callee, one argument that allocates an empty word array, and recorded arity zero. `Form.indirectNotCallable` returns `.notCallable` at the initial heap. `Form.indirectSourceArity` evaluates the argument and returns `.argumentArityMismatch 0 1` with one more cell. One can also let arities agree and reach `Form.indirectApply`/`CallableFaults.notCallable` after the allocation, retaining the same reason at two different heaps. Constant program, frame, heap and occurrence throughout. The first pair is machine-checked. The equal-reason variant follows by inspection.

| Competing fault rules in `Dynamic/Fault.lean` | Why they overlap, and what to do |
|---|---|
| `Form.indirectNotCallable`, `.indirectSourceArity`, `.indirectArgumentCoercion`, `.indirectApply` | The last three omit the `CallableValue callable` prerequisite that `.indirectArguments` already has. If the language needs one diagnostic, add that guard to all three. The early failure then wins before argument side effects. For exclusion against a success, inversion of `CallableApplies` already proves the callee is callable. |
| `Form.directCalleeMissing`, `.directRequirements`, `.directApply` | The later two omit the successful callee-node prefix. With a missing callee they can still examine arguments/requirements or a fixed `.global`, and report a different later fault. If prioritizing, require an existing matching declaration-reference node, with the same empty callee requirements/coercions as `Form.directCall`, before these later rules. Give `.directArguments` the same full prefix if exact agreement with success admission is wanted. Its existing `callee_contains` already excludes a missing callee. Decide separately whether invalid static metadata is a fault or a stuck term. |
| `Form.constructorMetadata` vs `.constructorArgument`, `ConstructorMetadataFaults.owner`, `.payloadArity`, `.payloadType`, `.resultType` | Metadata is inspected at the initial heap independently of the child derivation. Malformed metadata and a faulting argument give competing reasons and possibly different heaps. A unique constructor row can have a bad owner, a wrong number of payloads, a mismatching common-prefix type and an incorrect result type at once. `TypesFirstMismatch` orders positions within one list only. If ordering is required, inspect metadata before arguments and require no metadata fault for `.constructorArgument`. Require owner agreement before payload arity, owner and exact length before payload type, and absence of all earlier mismatches before result type. `.missing` already excludes a unique entry. Valid metadata in `Form.constructor` excludes each metadata fault by `UniqueConstructorCatalogEntry.unique`. |
| `Form.arraySliceBoundType` | Picks *any* non-word member of the evaluated bounds. With two present bounds `.bool true` and `.unit`, either runtime type can be reported at the same heap. For a canonical reason, replace membership with `bounds = prefix ++ value :: suffix` and `prefix.Forall WordValue` (equivalently, every preceding value is a word). `Form.arraySliceOutOfBounds` can have two proofs of its disjunction, both yield `panic 0x32`. |
| `CoercionStepFaults.requirement` vs `.primitiveInput` | An unavailable ID and a noninteger input to an integer-to-word primitive edge can coexist. The latter rule requires absence of source selection but does not require successful requirement closure. Give the evidence check priority by requiring no `RequirementListFaults` on the edge before `.primitiveInput` (or positively successful production if malformed unreported rows should become stuck). |
| `SourcePlaceFaults.unbound`/`.dangling`/`.projectionExpression` vs `.elementPrefix`, `FunctionStatementsFault.singleton` vs `.tailExpression` | These can describe the same failing root or earlier index, or the same final semicolon-free expression. Prove equality of outputs by root lookup, prefix inversion and induction on the shared child if fault uniqueness is pursued. For places the ordinary projection evaluator has **no** element constructor. A prefix fault can occur before it would need one. `.elementIndex` requires an initialized prefix. |
| `CallableFaults.globalSignatureMissing` vs `.globalBodyMissing`, `.globalArity` vs `.globalBody` with `BodyFaults.arity`, `StatementFaults.polymorphicLet` / `ForItemFaults.polymorphicLet`, `GeneralizedInitializerMalformed` | Both missing-global rules report the same declaration at the incoming heap. With one instantiated body, both arity paths report the same counts/heap. Many malformed-initializer witnesses give the same unsupported-binder diagnostic. Eliminate proof-only multiplicity by inversion. Duplicate catalog rows, differing evidence and any ambiguous child can propagate the earlier substantive choices. |

I recommend retaining independent positive diagnostics for this deliverable and proving success–fault exclusion. If users need the exact fault returned by *every* run, the owner must choose evaluation/validation order and either revise these premises or expose a separate canonical diagnostic function with soundness into `…Faults`. A function that picks one permitted diagnostic gives existence only for the present fault relation. This D0 does not claim the outlined priorities are already a proof of fault–fault uniqueness.

### Remaining intermediate variables and cross-constructor comparisons

The appendix identifies the individual rules in each group. These comparisons explain why their other locally bound values, contexts, locations and heaps do not need additional program checks.

| Rules in `Dynamic/Evaluation.lean` and paired rules in `Dynamic/Fault.lean` | What fixes the next premise or separates the branches |
|---|---|
| `ExpressionEvaluates.intro`/`.generalizedLocal`, `Form.local`/`.localEmptyMapping`/`.lambda`/`.declaration`/`.builtinFunction`/`.builtinBoolean`/`.literal`, `ExpressionFaults.missing`/`.form`/`.coercion` and both generalized faults | Fix the occurrence, cancel the ordinary-layout suffix, then fix environment location and cell. The generalized field is `some` or `none`. Ordinary reads distinguish `some value`, an uninitialized mapping and another uninitialized type. Captures are determined by `EnvironmentCopies`. Literal spelling/target fixes the value. A declaration reference carries its **produced** dictionary. Proofs of signature validity do not affect the stored instantiation. Missing source IDs cannot have membership proofs. Use the raw-form result/heap before comparing the output path. |
| `Form.group`/`.tuple`/`.unary`/`.binaryShortCircuit`/`.binaryEvaluateRight`/`.conditionalTrue`/`.conditionalFalse`, `ExpressionsEvaluate.nil/cons`, `UnaryOperationApplies` and `BinaryOperationApplies`, the corresponding form, operation, head and tail faults | Left-to-right induction fixes the intermediate heap. `Dynamic/Primitive.lean`, `ShortCircuits` and `EvaluatesRightOperand`, are disjoint. A successful logical left guard excludes `BinaryLeftOperandInvalid`. True and false are disjoint. Primitive operations use `[]` requirements. Source selection requires a primary `::` tail. Fixed and unbounded arithmetic are separated by the static operand-type guard. Panics exclude application. `UnaryOperationFaults` omits the success judgment's `operandType`, so use the invalid-shape exclusion for *every* operand type. `Expressions.lean`, `SignedLiteralDenotes.nonnegative/negative`, supplies the integer to the source `fromInteger` method. Both alternatives fix the integer at the recorded magnitude, with signs separated by `Frontend/WordLiteral.lean`, `NumericLiteralDenotes.not_negative` and `NegativeLiteralDenotes.negative`. A literal-carrier proof from `ResolvedIntegerLiteralConstructs` contradicts the noncarrier guard of `Form.fromIntegerLiteralMethod`/`Form.fromIntegerBody`. |
| `Form.directCall`/`.builtinCall`/`.indirectCall`, all three call fault groups, `CallableApplies.builtin/global/closure/closureUnit`, `BodyInvokes.returned/unit` | The call-resolution tag separates the three forms. The builtin call does not evaluate its callee ID. In the indirect case `ValuesPack [] .unit` and `ValuesPack [.unit] .unit` illustrate why reverse packing alone is ambiguous. Both applications have the same `applied_arity`. Use `ValuesPack.injective_of_length_eq`. The form existentially binds invocation evidence. Builtins ignore it. A successful global or closure forces it to equal `function.evidence`. Compare at arbitrary invocation dictionaries internally, or prove normalization by callable shape. For the fault side the body/control rules also require equality, the shape/arity/missing diagnostics ignore the dictionary. `StatementRoots` and `BindersAllocate` in `Dynamic/Evaluation.lean`, `MonoBindersExtend` in `Binders.lean` and `EnvironmentCopies` in `Dynamic/Heap.lean` determine entry context, locations and heap. Parameter type outputs are the binder body types. `returned`, unit fallthrough and escaping break/continue are disjoint outcomes after comparing child statements. Builtin panic/word conversion faults have a fixed arity and well-shaped arguments, so do not collide with successful builtins or their type/arity checks. |
| `Form.constructor`/`.member`/`.proxy`/`.indexFound`/`.indexDefault`, related metadata/member/index faults | Constructor's output stores its fixed instantiation and evaluated arguments. Constructor catalog evidence appears only as a validity test. `ValueAt.functional` and absence exclude a competing member result. Mapping lookup is first equivalent key, absence excludes lookup, default construction at a type is functional. `ValueRuntimeType.functional` fixes the diagnostic type of a fixed value. The key-type fault still requires the repair above. |
| `Form.newArray`/`.arrayLength`/`.arrayIndex`/`.arrayLiteral`/`.arraySlice`/`.toArray`/`.elementRef`/`.memrefLoad`/`.memrefStore` and their fault prefixes | `NewArrayDefault.word/fixed/array` dispatch on disjoint element types. Allocation appends at the current length (including the shared empty nested array when applicable). Compare `ViewLength.array/slice`, `ViewReads.array/slice`, `ViewCopies.nil/cons`, `ValueAt` and `ValuesReplaceAt`. `SliceBounds.whole/suffix/prefix/range` is fixed by presence bits and the evaluated words. `ViewOutOfBounds.array/slice/inner` excludes reads by length and the strict inner-prefix guard. `newArrayLengthLimit` has complementary inequalities. Compare the **post-operand** heap for reads and writes. The rules allow stuck bad inputs. Uniqueness concerns pairs of completed derivations. |
| `SourceProjectionsEvaluate.nil/member/index`, `SourcePlaceResolves.intro/element` and both assignment `intro` rules, their projection, place and update faults | Flattening cannot consume `.element`. The last-element decomposition `leading ++ [.element index]` uniquely determines both parts. Compare the recursively resolved prefix, then index, then fresh read of the object. `Dynamic/Place.lean`, `RootInitialValue`, `ProjectionsRead`, `ProjectionsUpdate`, distinguish found/default, element/member and the snapshot. An uninitialized nonmapping root with a nonempty projected path has no successful read through `none`. Prove the cross-case with `.projectionExpression` by aligning evaluations **up to the first element**. A failure in an earlier ordinary index would already contradict the prefix success. On compound update, fault `.operands`/`.panic` checks the saved target snapshot after verifying the latest root path, while `.structuralUpdate` requires that latest traversal to fault. Prove `target.valueType = place.type` by inversion before comparing operators. |
| `StatementExecutes.letUninitialized/letInitialized/letInitializedGeneralized`, the `ForItemExecutes` analogues, and their let faults | Initializer option and empty vs nonempty quantifiers separate allocations. The direct-lambda capture uses the unique initializer occurrence. `Dynamic/GeneralizedClosure.lean`, `GeneralizedInitializerUnsupported` includes source uniqueness and structural malformation. Its cases contradict a successful canonical capture, even if several diagnose the same malformed binder. A generalized initializer is captured without evaluating it as an ordinary expression. |
| `StatementExecutes.matchArm/matchDefault/matchNoBranch`, `StatementFaults.matchScrutinee/matchPattern/matchArmBody/matchDefaultBody` | Allocate the hidden scrutinee cell using the unique scrutinee occurrence's type. In `Dynamic/Primitive.lean`, `PatternMatches.intro` and `PatternDoesNotMatch.intro` bind `rootArity`, fixed by `Dynamic/Preservation.lean`, `MatchPatternSourceRepresents.rootArity_unique`. `PatternInstructionMatches.tuple` fixes the vector by arity plus reverse packing. Simultaneously establish unique bindings and remainder for one instruction and a list, and matching implies `PatternInstructionSkips` to that remainder. `PatternInstructionDoesNotMatch.mismatch` then excludes a match. Its `consumes` and the source representation exclude `PatternMalformed.prefix/source`. `MatchCasesSelect.head/tail/default/noBranch` fixes the first arm and source-order bindings. `BindersExtend`/`BindersAllocate` fix the arm frame. |
| Remaining statement, statement-list, function-statement, for-item/list, while and for-loop rules in the appendix | ID lookup and form equality eliminate other forms. `restoreControl` is a function. `TerminalControl` excludes fallthrough. Compare **head** outcomes before continuing to the tail. For a one-statement function body the `singleton.not_tail` premise excludes `tailExpression`. For longer spines `cons/terminal` require at least two statements. Compare the condition, then body outcome, then post items, then the recursive iteration. `WhileExecutes`/`ForLoopExecutes` use distinct Boolean and control constructors for all five branches. The fault rules use the corresponding successfully executed prefixes. Unused inner final contexts of blocks/branches and the witnesses of fallthrough do not affect `restoreControl`. Tie the output context of `StatementsFault`/`FunctionStatementsFault`/`ForItemsFault` existentially when excluding a fault. |

## A computable first theorem on the unchanged semantics

The companion `Scratch/Statements.lean` defines two sufficient domains. `.successOnly` admits mapping reads and direct calls with distinct requirement IDs. `.withFaults` also proves exclusion for **raw forms**, which needs the stricter form and evidence checks below. A program-specific, reached-call proof can admit coherent dispatch in a catalog with overlapping defaults. The restrictions below can all be discharged without reconstructing `ProgramWellFormed`, a body typing derivation or staging.

| Predicate in the checked signatures | Exact test and cost |
|---|---|
| `sourceOK which s`, `formOK which n ids path`, `itemOK i` | Occurrence IDs are `Nodup`. For `.successOnly`, accept mapping reads. For a direct call with both predicates and coercions, require distinct IDs on the occurrence. For `.withFaults`, reject expression `.index` and reject direct calls combining nonempty predicates and output paths. For initialized let statements and for-header lets test that the binder type contains every quantified variable. Inspect both init and post headers. Other forms pass. This preserves array indexing and mapping-place operations. On lists, `decide Nodup` takes up to quadratic ID comparisons. Form scans are linear plus binder type/variable checks. |
| `definitionOK which b` | `sourceOK which b.source` and `Nodup (b.solvedRequirements.map (·.id))`. Shape and stable IDs survive specialization. Prove this for both rigid substitution and the scoped, flexible substitution used for generalized closures. |
| `programOK which p` | The catalog IDs, owner keys, names and parameter-occurrence tests in choice 3, `definitionOK` on every function and method body, and the empty-method-goals or disjoint-resolution-rules check in choice 4. It examines the compiler's retained data. Quadratic in the lengths of the lists checked by `Nodup`, linear scans for the empty-goal case, or `O(R² × H)` to compare pairs of `R` resolution heads of size at most `H`, in addition to computing free-variable/parameter lists and membership tests. List-based `freeVariables` collection and repeated membership may themselves be quadratic in term size. The loader can pay this cost once per concrete program. |
| `valueOK which v`, `heapOK which h` | Check code in every incoming closure, recursively in products, constructed payloads, array objects/slices and both sides of mapping entries. Check generalized descriptors' binders and code in every cell. Captures contain locations, so a scan never follows a pointer cycle. Cost is a traversal of the given data plus the cost of checking each encountered source. A shared source can be cached by the loader. This check addresses forged inputs directly without requiring values to have their declared types. |
| `contextOK p c`, `ready which p c d s h`, `opReady which p c d h` | Require equality of the **resolution-rule lists** of context and program and `RequirementIdsUnique c`. `ready` includes source and heap admission. `.successOnly` requires validity of visible dictionary entries. `.withFaults` requires `d.Covers c`. `opReady` omits the source check. Coverage means valid visible entries and a first-match entry for every assumption. For an executable sufficient check validate all entries with `Prove/Eval/Evidence.lean`, `evidenceValid`, and scan for each assumption (`Scratch/Dispatch.lean`, `coverage`). For a dictionary of size `D` and `A` assumptions this costs `O(AD)` lookup comparisons plus finite evidence-tree validation. Validation scans the catalog per implementation node and checks the actual head substitution. Rule-list equality in `contextOK` is discharged by construction in loader frames. |

A program, frame and heap are distinct indices in Lean. For example a `FunctionInstantiates.intro` yields a source from a checked definition, while a detached `BodyInstance` need not be cataloged. `ClosureFrame.signatures`, `.requirements` and `.evidence_covers` already give the context facts for calls of ordinary closures. `BodyInvokes.returned`/`.unit` have their own evidence coverage premise. These are the reasons that the public callable and body fields below have fewer explicit premises than the expression field. Generic updates only need a single-valued leaf operation for equality of their two final outputs. Any separate lemma that their final heaps still pass `heapOK` must also assume the custom operation preserves `valueOK`.

<details>
<summary>Executable admission checks from the Lean companion</summary>

```lean
import Solcore.Prove.Eval
import Solcore.Prove.Eval.Test.Frontend
import Solcore.SourceSemantics.Dynamic.Fault
import Solcore.SourceSemantics.Dynamic.Program

/- D0 theorem signatures. The only proposed proof is the family below. -/
namespace DetSurvey
open Solcore Solcore.Frontend Solcore.Frontend.SourceInference Solcore.SourceSemantics
open Solcore.SourceSemantics.Dynamic Solcore.Prove.Eval
abbrev Ctx := SourceSemantics.Context
abbrev Ty := TypeSystem.Ty

inductive Comparison where
  | successOnly
  | withFaults

-- A conservative disjointness test. Parameters of either head may be instantiated.
def apartTy : Ty → Ty → Bool
  | .parameter _, _ | _, .parameter _ | .variable _, _ | _, .variable _ => false
  | .constructor a, .constructor b => decide (a ≠ b)
  | .application a b, .application c d | .product a b, .product c d
  | .function a b, .function c d | .mapping a b, .mapping c d => apartTy a c || apartTy b d
  | .proxy a, .proxy b | .comptime a, .comptime b => apartTy a b
  | .error, .error => false
  | _, _ => true

def apartHeads (a b : ProgramImplRule) : Bool :=
  a.head.trait != b.head.trait || apartTy a.head.subject b.head.subject ||
    a.head.arguments.length != b.head.arguments.length ||
    (a.head.arguments.zip b.head.arguments).any (fun (x,y) => apartTy x y)

def coherentRules (rules : List ProgramImplRule) : Bool :=
  rules.all (fun r =>
    (implRuleParameters r).all ((TypedTraitResolution.predicateParameters r.head).contains ·) &&
    (implRuleVariables r).all ((TypedTraitResolution.predicateVariables r.head).contains ·)) &&
  decide (rules.Pairwise (fun a b => apartHeads a b = true))

#guard coherentRules ProgramSignatures.builtinResolutionRules

def binderOK (b : TypedBinder) : Bool := b.scheme.quantified.all (b.scheme.body.freeVariables.contains ·)

def itemOK : ForItemForm → Bool
  | .letDecl b (some _) => binderOK b
  | _ => true

def formOK (which : Comparison) (form : ExpressionForm) (ids : List RequirementId)
    (path : List CoercionStep) : Bool :=
  match form with
  | .index .. => match which with | .successOnly => true | .withFaults => false
  | .call _ _ (.declaration i) =>
    i.predicates.isEmpty || path.isEmpty ||
      match which with | .successOnly => decide ids.Nodup | .withFaults => false
  | _ => true

def nodeOK (which : Comparison) : Node → Bool
  | .expression n => formOK which n.form n.requirements n.coercions
  | .statement n =>
    match n.form with
    | .letDecl b (some _) => binderOK b
    | .forLoop init _ post _ => init.all itemOK && post.all itemOK
    | _ => true

def sourceOK (which : Comparison) (s : TypedSource) : Bool := decide (nodeOccurrenceIds s).Nodup && s.nodes.all (nodeOK which)

def definitionOK (which : Comparison) (d : BodyDefinition) : Bool :=
  sourceOK which d.source && decide (d.solvedRequirements.map (·.id)).Nodup

def emptyMethodGoals (sg : ProgramSignatures) : Bool :=
  sg.traits.all (·.wherePredicates.isEmpty) &&
  sg.implementations.all (fun i => i.wherePredicates.isEmpty && i.methods.all (·.wherePredicates.isEmpty))

def programOK (which : Comparison) (p : Program) : Bool :=
  let sg := p.signatures
  decide (p.functions.map (·.body.owner)).Nodup && decide (p.methods.map (·.id)).Nodup &&
  decide (sg.traits.map (·.id)).Nodup && decide (sg.implementations.map (·.id)).Nodup &&
  sg.implementations.all (fun i => decide (i.methods.map (·.name)).Nodup &&
    i.parameters.all ((TypedTraitResolution.predicateParameters i.head).contains ·)) &&
  p.functions.all (fun f => definitionOK which f.body) && p.methods.all (fun m => definitionOK which m.body) &&
  (emptyMethodGoals sg || coherentRules sg.resolutionRules)

#guard (Solcore.Prove.Eval.Test.Frontend.program?.map (programOK .withFaults)) == some true

-- Check code carried in external data too. A closure captures locations, so there
-- is no need to follow pointers (which could have cycles) from one cell to another.
mutual
  def valueOK (which : Comparison) (v : Value) : Bool :=
    match v with
    | .closure f => sourceOK which f.source
    | .product a b => valueOK which a && valueOK which b
    | .constructed _ xs | .arrayObject _ xs => valuesOK which xs
    | .arraySlice b _ _ => valueOK which b
    | .mapping _ _ xs => entriesOK which xs
    | _ => true
  termination_by sizeOf v
  def valuesOK (which : Comparison) (xs : List Value) : Bool :=
    match xs with
    | [] => true
    | v :: vs => valueOK which v && valuesOK which vs
  termination_by sizeOf xs
  def entriesOK (which : Comparison) (xs : List (Value × Value)) : Bool :=
    match xs with
    | [] => true
    | (k,v) :: rest => valueOK which k && valueOK which v && entriesOK which rest
  termination_by sizeOf xs
end

def heapOK (which : Comparison) (h : Heap) : Bool := h.cells.all fun cell =>
  cell.value.all (valueOK which) && cell.generalized.all (fun g => binderOK g.binder && sourceOK which g.source)

def contextOK (p : Program) (c : Ctx) : Prop :=
  c.signatures.resolutionRules = p.signatures.resolutionRules ∧ RequirementIdsUnique c

def evidenceOK (which : Comparison) (c : Ctx) (d : EvidenceEnvironment) : Prop :=
  match which with
  | .successOnly => d.Valid c.signatures.resolutionRules
  | .withFaults => d.Covers c

def ready (which : Comparison) (p : Program) (c : Ctx) (d : EvidenceEnvironment) (s : TypedSource) (h : Heap) : Prop :=
  contextOK p c ∧ evidenceOK which c d ∧ sourceOK which s = true ∧ heapOK which h = true

def opReady (which : Comparison) (p : Program) (c : Ctx) (d : EvidenceEnvironment) (h : Heap) : Prop :=
  contextOK p c ∧ evidenceOK which c d ∧ heapOK which h = true
```

</details>

### Lean statements

The following are the checked declarations in namespace `DetSurvey`, with the imports, open namespaces and executable predicates from `Scratch/Statements.lean`. `both` pairs a final context with the result, including an environment or control outcome as appropriate. `atFault` allows **any** final context of a fault. `Family.entry` is the additional entry-wrapper corollary. `sourceDeterminate` is the proposed D1–D5 theorem. Its declaration elaborates with a placeholder. The two evaluator implications typecheck with actual proofs from that declaration. In `.successOnly` each `resultFor` field reduces to `Unique`. In `.withFaults` it reduces to `Determines`. The functions used here are the existing `evalExpression` and an arbitrary future `EvalM` body action supplied with its soundness theorem.

```lean
def Unique {α : Type} (s : α → Heap → Prop) : Prop :=
  ∀ {x y a b}, s x a → s y b → x = y ∧ a = b

def Determines {α : Type} (s : α → Heap → Prop) (f : SemanticFault → Heap → Prop) : Prop :=
  Unique s ∧ ∀ {x a z b}, s x a → ¬ f z b

def resultFor {α : Type} (which : Comparison) (s : α → Heap → Prop) (f : SemanticFault → Heap → Prop) : Prop :=
  match which with
  | .successOnly => Unique s
  | .withFaults => Determines s f

def both {α : Type} (r : Ctx → α → Heap → Prop) (x : Ctx × α) := r x.1 x.2

def atFault (r : Ctx → SemanticFault → Heap → Prop) (z : SemanticFault) (h : Heap) : Prop :=
  ∃ context, r context z h

def combineUnique (r : Option Value → Value → Value → Prop) : Prop :=
  ∀ old rhs a b, r old rhs a → r old rhs b → a = b

structure Family (which : Comparison) (p : Program) : Prop where
  expression {c d s e h i} : ready which p c d s h →
    resultFor which (ExpressionEvaluates p c d s e h i) (ExpressionFaults p c d s e h i)
  form {c d s e h n ids path} : ready which p c d s h → formOK which n ids path = true →
    resultFor which (ExpressionFormEvaluates p c d s e h n ids path) (ExpressionFormFaults p c d s e h n ids path)
  expressions {c d s e h ids} : ready which p c d s h →
    resultFor which (ExpressionsEvaluate p c d s e h ids) (ExpressionsFault p c d s e h ids)
  projections {c d s e h path} : ready which p c d s h →
    resultFor which (SourceProjectionsEvaluate p c d s e h path) (SourceProjectionsFault p c d s e h path)
  place {c d s e h t} : ready which p c d s h →
    resultFor which (SourcePlaceResolves p c d s e h t) (SourcePlaceFaults p c d s e h t)
  assignment {c d s e h t rhs r} : ready which p c d s h → combineUnique r →
    Unique (SourcePlaceAssignment p c d s r e h t rhs)
  valueAssignment {c d s e h t rhs op} : ready which p c d s h →
    resultFor which (SourcePlaceAssignment p c d s (CompoundAssignmentApplies t.type op) e h t rhs)
      (SourcePlaceAssignmentFaults p c d s e h t op rhs)
  snapshot {c d s e h t r} : ready which p c d s h → LeafModificationFunctional r →
    Unique (SourcePlaceSnapshotUpdate p c d s r e h t)
  bitNot {c d s e h t} : ready which p c d s h →
    resultFor which (SourcePlaceSnapshotUpdate p c d s (BitNotAssignmentApplies t.type) e h t)
      (SourcePlaceBitNotFaults p c d s e h t)
  unary {c d h op ty ids v} : opReady which p c d h → valueOK which v = true →
    resultFor which (UnaryOperationApplies p c d h op ty ids v) (UnaryOperationFaults p c d h op ids v)
  binary {c d h op ty ids x y} : opReady which p c d h → valueOK which x = true → valueOK which y = true →
    resultFor which (BinaryOperationApplies p c d h op ty ids x y) (BinaryOperationFaults p c d h op ty ids x y)
  step {c d h edge v} : opReady which p c d h → valueOK which v = true →
    resultFor which (CoercionStepExecutes p c d h edge v) (CoercionStepFaults p c d h edge v)
  path {c d h edges v} : opReady which p c d h → valueOK which v = true →
    resultFor which (CoercionPathExecutes p c d h edges v) (CoercionPathFaults p c d h edges v)
  callable {c d inv h v args} : heapOK which h = true → valueOK which v = true → args.all (valueOK which) = true →
    resultFor which (CallableApplies p c d inv h v args) (CallableFaults p c d inv h v args)
  body {b : BodyInstance} {d h args} : contextOK p b.context → sourceOK which b.source = true →
    heapOK which h = true → args.all (valueOK which) = true →
    resultFor which (BodyInvokes p b d h args) (BodyFaults p b d h args)
  entry {entry : ProgramEntry} {h} : heapOK which h = true → entry.arguments.all (valueOK which) = true →
    resultFor which (ProgramEvaluates p entry h) (ProgramFaults p entry h)
  statement {c d s e h i} : ready which p c d s h →
    resultFor which (both (StatementExecutes p c d s e h i)) (StatementFaults p c d s e h i)
  statements {c d s e h ids} : ready which p c d s h →
    resultFor which (both (StatementsExecute p c d s e h ids)) (atFault (StatementsFault p c d s e h ids))
  functionStatements {c d s e h ids} : ready which p c d s h →
    resultFor which (both (FunctionStatementsExecute p c d s e h ids)) (atFault (FunctionStatementsFault p c d s e h ids))
  item {c d s e h i} : ready which p c d s h → itemOK i = true →
    resultFor which (both (ForItemExecutes p c d s e h i)) (ForItemFaults p c d s e h i)
  items {c d s e h is} : ready which p c d s h → is.all itemOK = true →
    resultFor which (both (ForItemsExecute p c d s e h is)) (atFault (ForItemsFault p c d s e h is))
  whileLoop {c d s e h i bodyIds} : ready which p c d s h →
    resultFor which (both (WhileExecutes p c d s e h i bodyIds)) (WhileFaults p c d s e h i bodyIds)
  forLoop {c d s e h i post bodyIds} : ready which p c d s h → post.all itemOK = true →
    resultFor which (both (ForLoopExecutes p c d s e h i post bodyIds)) (ForLoopFaults p c d s e h i post bodyIds)

set_option warn.sorry false in
theorem sourceDeterminate {which : Comparison} {p : Program}
    (checked : programOK which p = true) : Family which p := by sorry

theorem expressionFunctional {p c d s e h i}
    (checked : programOK .successOnly p = true) (input : ready .successOnly p c d s h) :
    Unique (ExpressionEvaluates p c d s e h i) := (sourceDeterminate checked).expression input

theorem everyEval {f : Frame} {id : ExpressionId} {h a : Heap} {v : Value}
    (checked : programOK .withFaults f.program = true) (input : ready .withFaults f.program f.context f.evidence f.source h)
    (run : (evalExpression f id).outcome h = some (.ok v, a)) :
    ExpressionEvaluates f.program f.context f.evidence f.source f.environment h id v a ∧
    (∀ {w b}, ExpressionEvaluates f.program f.context f.evidence f.source f.environment h id w b →
      w = v ∧ b = a) ∧
    ∀ {z b}, ¬ ExpressionFaults f.program f.context f.evidence f.source f.environment h id z b := by
  have witness := evalExpression_evaluates run
  obtain ⟨unique, exclusive⟩ := (sourceDeterminate checked).expression (e := f.environment) (i := id) input
  exact ⟨witness, fun other => unique other witness, exclusive witness⟩

-- The statement ready for a future evaluator of calls and bodies.
theorem everyBody {p : Program} {b : BodyInstance} {d : EvidenceEnvironment} {args : List Value}
    {h a : Heap} {v : Value} {action : EvalM Value}
    (sound : ∀ {w k}, action.outcome h = some (.ok w, k) → BodyInvokes p b d h args w k)
    (run : action.outcome h = some (.ok v, a)) (checked : programOK .withFaults p = true)
    (ctx : contextOK p b.context) (src : sourceOK .withFaults b.source = true)
    (hp : heapOK .withFaults h = true) (av : args.all (valueOK .withFaults) = true) :
    BodyInvokes p b d h args v a ∧
    (∀ {w k}, BodyInvokes p b d h args w k → w = v ∧ k = a) ∧
    ∀ {z k}, ¬ BodyFaults p b d h args z k := by
  have w := sound run
  obtain ⟨u, x⟩ := (sourceDeterminate checked).body (d := d) ctx src hp av
  exact ⟨w, fun other => u other w, x w⟩
end DetSurvey
```

## Impact of the possible rule edits

`Scratch/Impact.py --names --missing` reads resolved constructor references in the supplied `.ilean` index. It reports **files with uses of the resolved constructor** and prints every enclosing declaration or its source position. Coverage was 1,332 of 1,350 Lean files under `Solcore/`, `Tests/` and `Solcore.lean`. The other 18 are RustHull/RustParity test drivers. A source search found no uses of these rules there. Counts overlap between rows. The defining file is additional when it has no indexed use. Exact numbers of downstream compile failures are unverified. A wildcard eliminator may still elaborate, and a changed theorem statement can reach callers that never name a constructor. These are the migration counts supported by this checkout without changing the library or rebuilding it.

| Proposed changed premise(s) | Direct files / enclosing declarations or positions | Concrete migration |
|---|---:|---|
| `MethodSelected.intro` and `FromIntegerMethodSelected.intro`, role-specific assembly | 16 / 29 | `CallableCoercionSourceSelection.MethodCertificate.selects`, `TypedMethodSelected.selected`, `FromIntegerMethodSelected.certificate`, `MethodSelected.methodCertificateOfProfile`, `RecursiveMethodOriginIdentity.selected_assembly`, `RecursiveMethodDictionaryIdentity.selected_valid`, `WholeLanguagePreservation`'s `selected_covers`/`fromInteger_selected_covers`. A bridge from the new receipt to old `AssembledFrom` can discharge existing consumers where the trait-header origin satisfies that contract. Compiler construction sites must supply the designated entries. Adding retained header metadata has separate IR/serialization impact, not measured here. |
| `Form.indexFound`, `.indexDefault`, add matching runtime key type | 13 / 27 | `CompatibleExpressionIndices.index_intro` currently constructs either without a key-type premise. Its unrestricted old statement needs narrowing. Update the paired `index_inv`, `ExpressionFormEvaluates.preservesWith`, `ExpressionFormEvaluates.initialization_extends`, `preserveFormRec`, `SourceExecutionSize.ExpressionFormEvaluates.{has_size,sound}` and the indexed source fixtures listed by the script. |
| `Form.directRequirements`, check the signature middle | 2 / 3 | `NamedCallExpressions.source_inv`, `SourceExecutionSize.ExpressionFormFaults.{has_size,sound}`. If `DirectCallProducesEvidence.intro` itself changes shape to use the shared layout helper, its users span another (overlapping) 14 / 22, including `CallableCallRequirementLayouts.direct_produces`/`.direct_agrees`, `CallableCoercionRawNamedCallCertificates.source_dictionary` and `CellAwareInvocationAcceptedCallLifting.evidence_nil`. A projection lemma from the existing success rule leaves that constructor intact. |
| `Form.directRequirements` and `.directApply`, add callee prefix for ordered faults | 4 / 6 | Above plus `NamedCalls.Arguments.expression`, `NamedCalls.direct_nil`, `CallableCoercionRawNamedCallMeaning.raw_intro`. Including `.directArguments` in the prefix change leaves the same 4 / 6 direct reference count. |
| `Form.integerLiteral`, `.fromIntegerLiteralBuiltin`, require closed evidence for unrestricted frames | 24 / 38 | `Prove/Eval/Expression.lean`, `formStep_sound`, plus `CompatibleExpressionLiterals.Literal.evaluates_with_evidence`, `NumericLiteralEvidenceReceipts.{word_raw,integer_raw,fixed_raw}`, dynamic preservation and source-trace fixtures. The present successful evaluator action can accept an uncovered assumption, so its implementation or public soundness contract must change along with these constructors. |
| `CoercionStepExecutes.primitive`, require closed edge evidence | 6 / 7 | `CallableCoercionSourcePathMeaning.step_preserves`, `CallablePreparedOperatorSourceMeaning.path_preserves_source`, `CoercionStepExecutes.initialization_extends`, `preserveStepRec`, the two size theorems and a coercion fixture. |
| `Form.indirectSourceArity`, `.indirectArgumentCoercion`, `.indirectApply`, require callable shape | 2 / 3 | Fault `has_size`/`sound` and `Staging.CallBoundary.Executes.semanticFault_plain`. |
| `ConstructorMetadataFaults.owner/payloadArity/payloadType/resultType`, `Form.constructorArgument`, order checks | 2 / 5 | `CompatibleExpressionConstructors.{constructor_intro,constructor_inv,metadata_fault_excluded}` and the two size theorems. |
| `Form.arraySliceBoundType`, choose first bad bound | 2 / 3 | Fault `has_size`/`sound` and staging erasure's `array_result_plain`. |
| `CoercionStepFaults.primitiveInput`, give unavailable evidence priority | 3 / 4 | `CallableCoercionSourcePathMeaning.step_fault_preserves`, `CallablePreparedOperatorSourceMeaning.path_preserves_source`, and both coercion-fault size theorems. |

**Owner decisions.** (1) Choose the source meaning of method evidence where defaults overlap. I recommend preserving the compiler's designated premise at each position. Keeping all origins means restricting the universal theorem to checked programs or calls. Restricting just entry dictionaries to solver output would require a separate provenance invariant for *every* nested assembly. (2) Decide the raw-form contract. I recommend the key guard for mapping reads and aligning direct-call failure with the actual signature segment. Keep literal and primitive-edge rules for covered-frame proofs unless the API promises exclusion on uncovered frames too. (3) Decide whether exact fault diagnostics and their effect order are public semantics. The weaker fault guarantee suffices for the requested success corollary. A canonical diagnostic function or ordered rules would be a separate deliverable. These decisions can be reviewed independently.

## Proof construction and packages

Induct structurally on the **first finite success derivation**. Do the comparison twice, with another success for functionality and with an arbitrary fault for exclusion. Quantify the second proof's outputs, final context and heap **inside** the motive. Invert the second proof after aligning source occurrences and constructor tags. For each shared evaluated prefix, first use functionality to rewrite its result and next heap. Only then is the induction hypothesis about the suffix at the correct input. A failure *in* that prefix is ruled out by its success–fault hypothesis. No induction on expression IDs, source syntax, number of loop iterations or evaluator fuel. A recursive call or loop may revisit the very same node with a different heap. No induction over two proof trees in lockstep is necessary.

Follow `Dynamic/WholeLanguagePreservation.lean`, `preserveExpressionRec`, `preserveFormRec`, …, in its local `mutual` block (`maxHeartbeats 2400000` there). The equations pattern match on the given derivation and call the corresponding smaller proof on each recursive premise. `Dynamic/Evaluation.lean`, `ExpressionEvaluates.initialization_extends` and siblings, is the lighter example with the same recursion. Keep the motive for input admissibility explicit. First prove by the same structural method that a successful prefix preserves `heapOK`, gives `valueOK` outputs, and preserves the checks for any returned context/environment as needed. The environment contains only locations. Dangling locations are compatible with the statement. The invariants concern code stored in cells, descriptor manufacture, substitutions that preserve source shape and occurrence IDs, `withLocal` preserving the ledger/assumptions, and entry dictionaries. For a custom leaf, parameterize the preservation lemma by closure of that operation on allowed values. Specialize it only to the actual operators down the statement recursion. For an indirect call use callable shape or an internally stronger comparison allowing both invocation dictionaries to differ. For a source place, prove local prefix lemmas using child hypotheses so the source expression induction is structurally decreasing.

`Scratch/Branch.lean` is a completed example. `ifTrueStep` consumes hypotheses for the first run's condition and statement-list child, eliminates the other statement constructors using `lookupStatement?_complete`, rules out both false branches using the condition's value, and transports through `restoreControl`. `branch` constructs the `if (true) {}` success and proves its uniqueness against **any** competing statement derivation, discharging both child hypotheses, including the competing `generalizedLocal` expression case. It checks without `sorry`. The whole 76-line file, including import and the closed argument, took **0.89 seconds wall clock** on a warm build with `/usr/bin/time -p lake env lean Scratch/Branch.lean`. This measures the small case only.

| Package | Proofs delivered before the next package | Estimated new Lean lines |
|---|---|---:|
| D1. Identity, storage and structural leaves | Soundness of occurrence, ledger and catalog-key checks. Writes, allocation, binder allocation, short-circuit and assignment disjointness, view and slice uniqueness, first-match pattern bindings and selection vs malformation. End with unconditional leaf theorems, or conditional-on-child case lemmas. | 450–700 |
| D2. Evidence and selection | Unique produced requirement/dictionary under `RequirementIdsUnique`. Direct-cut middle agreement, ordered head substitution, generalized-use lookup agreement through evidence and closure, finite origin/coherence checks, and equality of selected **body and dictionary**, including builtin `Int` and calls with type arguments. End with selection and instantiation theorems. | 650–1,000 |
| D3. Invariants of the admitted fragment | Prove `sourceOK`/`binderOK` transport through both substitutions and specialization, correct admission at body and closure entry, and preservation of `heapOK`/`valueOK` over successful execution. End with usable prefix-preservation theorems. | 500–850 |
| D4. Functionality | Package case lemmas with explicit hypotheses for children, then one complete 20-relation mutual comparison. Prove `Family .successOnly p` and export `Unique` projections with the actual control, context, environment and heap outputs. Prove the two higher-order update results separately under their leaf hypotheses. | 800–1,200 |
| D5. Exclusion | Prove that `.withFaults` admission implies `.successOnly` admission, reuse D4 on shared successful prefixes and D1–D3 for guards. Cover the 164 fault constructors by inverting the competing judgment. Complete `Family` including the separately derived `ProgramEvaluates`/`ProgramFaults` entry field. | 1,050–1,650 |
| D6. Evaluator | Instantiate the public corollaries with `evalExpression_evaluates` and, when available, callable/body success soundness. Discharge concrete loader checks by computation and connect the demonstration to the universal theorem. | 100–250 |
| **Total on the present rules** | Each package ends in proved theorems. A mutually recursive block is kept in one file. Preparatory case lemmas may be reviewed separately. | **3,550–5,650** |

These are planning estimates for the sufficient checked fragment. They exclude compiler metadata changes, revising client proofs after a semantics edit, a universal fault–fault theorem, and proofs in the upstream Yul evaluator. Prefer small case lemmas to raising the heartbeat limit on every client. The published corollary needs success soundness only and does not require evaluator completeness.

## Changes in flight

**EVM state in `Heap`.** Preserve equality of the *entire* final heap in all theorem statements. Prove `Heap.Writes`, `Heap.Allocates`, `Heap.AllocatesGeneralized` and `Heap.AllocatesCopy` copy every untouched field from the input, and compare two constructors at the same full input heap. Use record updates such as `{ h with cells := h.cells ++ [cell] }` and named projections. Avoid proving heap equality from equality of `cells` alone. Carry the original EVM component through copy/allocate/rebuild lemmas. `HeapInitializationExtend` is weaker than equality. `heapOK` may continue to scan `cells` while the EVM field contains no source closures. An empty initial heap uses `{}` or an explicit named EVM state. The signature comparison and admitted-domain decisions do not depend on the heap constructor's arity.

**Assembly.** After the new syntax/rules land, compare two existential fuel witnesses `m,n` by lifting both evaluations to `max m n`. The Yul theorem needed here says that *every finished result* at fuel `m` is the same at larger fuel, including normal vs halt tag, reason/return data where observable, and the full updated machine state. It must cover the very invocation used by the source bridge, with fixed input code, stack/environment and initial EVM state. A deterministic transfer into and out of the source heap then gives the same final heap and makes success and halt disjoint. If assembly may update source cells, prove it preserves the code invariant or extend `heapOK` accordingly. If it only updates the EVM field, show the other fields are copied. The two witnesses need not be equal and no least-fuel search is needed. Exhaustion alone gives neither outcome. Add one statement success comparison, the cross-comparison against the halt rule, and the new prefix-preservation case. For two *assembly* halts the same argument also fixes their reason/state when the source mapping is functional. This does not resolve the existing ambiguity for other faulting forms. These are interface requirements based on the description of the two pending branches. I did not inspect their code or verify the monotonicity proofs.

## Constructor audit index

Each table starts at the first judgment of its mutual block and stops at its `end`. Names on a row belong to the judgment in the first column. This makes the coverage reproducible as the two incoming branches change the counts.

### `Dynamic/Evaluation.lean`

| Judgment | Constructors in source order |
|---|---|
| `ExpressionEvaluates` | `intro`, `generalizedLocal` |
| `ExpressionFormEvaluates` | `literal`, `integerLiteral`, `local`, `localEmptyMapping`, `declaration`, `builtinFunction`, `builtinBoolean`, `group`, `tuple`, `unary`, `binaryShortCircuit`, `binaryEvaluateRight`, `conditionalTrue`, `conditionalFalse`, `lambda`, `directCall`, `builtinCall`, `indirectCall`, `constructor`, `member`, `proxy`, `indexFound`, `indexDefault`, `newArray`, `arrayLength`, `arrayIndex`, `arrayLiteral`, `arraySlice`, `toArray`, `elementRef`, `memrefLoad`, `memrefStore`, `methodCall`, `fromIntegerLiteralBuiltin`, `fromIntegerLiteralMethod` |
| `ExpressionsEvaluate` | `nil`, `cons` |
| `SourceProjectionsEvaluate` | `nil`, `member`, `index` |
| `SourcePlaceResolves` | `intro`, `element` |
| `SourcePlaceAssignment` | `intro` |
| `SourcePlaceSnapshotUpdate` | `intro` |
| `UnaryOperationApplies` | `primitive`, `method` |
| `BinaryOperationApplies` | `primitive`, `method` |
| `CoercionStepExecutes` | `primitive`, `method` |
| `CoercionPathExecutes` | `nil`, `cons` |
| `CallableApplies` | `builtin`, `global`, `closure`, `closureUnit` |
| `BodyInvokes` | `returned`, `unit` |
| `StatementExecutes` | `letUninitialized`, `letInitialized`, `letInitializedGeneralized`, `returnUnit`, `returnValue`, `expression`, `assignValue`, `assignBitNot`, `ifTrue`, `ifFalseWithoutElse`, `ifFalseWithElse`, `block`, `matchArm`, `matchDefault`, `matchNoBranch`, `forLoop`, `whileLoop`, `breakStmt`, `continueStmt` |
| `StatementsExecute` | `nil`, `cons`, `terminal` |
| `FunctionStatementsExecute` | `nil`, `tailExpression`, `singleton`, `cons`, `terminal` |
| `ForItemExecutes` | `letUninitialized`, `letInitialized`, `letInitializedGeneralized`, `expression`, `assignValue`, `assignBitNot` |
| `ForItemsExecute` | `nil`, `cons` |
| `WhileExecutes` | `done`, `nextFallthrough`, `nextContinue`, `breaks`, `returns` |
| `ForLoopExecutes` | `done`, `nextFallthrough`, `nextContinue`, `breaks`, `returns` |

### `Dynamic/Fault.lean`

| Judgment | Constructors in source order |
|---|---|
| `ExpressionFaults` | `missing`, `form`, `coercion`, `generalizedLocalRequirement`, `generalizedLocalCoercion` |
| `ExpressionFormFaults` | `integerRequirement`, `localUnbound`, `localDangling`, `localUninitialized`, `declarationRequirement`, `group`, `tuple`, `unaryOperand`, `unaryApply`, `binaryLeft`, `binaryLeftOperand`, `binaryRight`, `binaryApply`, `conditionalCondition`, `conditionalType`, `conditionalTrueBranch`, `conditionalFalseBranch`, `directCalleeMissing`, `directArguments`, `directRequirements`, `directApply`, `builtinArguments`, `builtinApply`, `indirectCallee`, `indirectNotCallable`, `indirectArguments`, `indirectSourceArity`, `indirectArgumentCoercion`, `indirectApply`, `constructorArgument`, `constructorMetadata`, `memberBase`, `memberShape`, `memberIndex`, `indexBase`, `indexKey`, `indexShape`, `indexKeyType`, `indexDefaultUnavailable`, `newArrayLength`, `newArrayLengthType`, `newArrayTooLong`, `arrayLengthBase`, `arrayIndexBase`, `arrayIndexIndex`, `arrayIndexType`, `arrayIndexOutOfBounds`, `arrayLiteralElements`, `arraySliceBase`, `arraySliceBounds`, `arraySliceBoundType`, `arraySliceOutOfBounds`, `toArraySlice`, `elementRefBase`, `elementRefIndex`, `elementRefIndexType`, `elementRefOutOfBounds`, `memrefLoadReference`, `memrefStoreReference`, `memrefStoreValue`, `methodCallArguments`, `methodCallRequirement`, `methodCallBody`, `fromIntegerRequirement`, `fromIntegerBody` |
| `ExpressionsFault` | `head`, `tail` |
| `UnaryOperationFaults` | `primitive`, `requirement`, `method` |
| `BinaryOperationFaults` | `primitive`, `panic`, `requirement`, `method` |
| `CoercionStepFaults` | `requirement`, `primitiveInput`, `method` |
| `CoercionPathFaults` | `head`, `tail` |
| `CallableFaults` | `notCallable`, `builtinArity`, `builtinArgumentType`, `builtinFaults`, `globalSignatureMissing`, `globalBodyMissing`, `globalArity`, `globalBody`, `closureArity`, `closureBody`, `closureControlEscape` |
| `BodyFaults` | `arity`, `statements`, `controlEscape` |
| `StatementFaults` | `missing`, `polymorphicLet`, `letInitializer`, `returnValue`, `expression`, `assignValue`, `assignBitNot`, `ifCondition`, `ifConditionType`, `ifTrueBody`, `ifFalseBody`, `block`, `matchScrutinee`, `matchPattern`, `matchArmBody`, `matchDefaultBody`, `forInitializer`, `forIteration`, `whileIteration` |
| `StatementsFault` | `head`, `tail` |
| `FunctionStatementsFault` | `singleton`, `tailExpression`, `head`, `tail` |
| `SourcePlaceFaults` | `unbound`, `dangling`, `projectionExpression`, `danglingAfterProjections`, `projectionRead`, `uninitialized`, `elementPrefix`, `elementIndex`, `elementIndexType`, `elementOutOfBounds`, `elementUninitialized` |
| `SourceProjectionsFault` | `indexHead`, `indexTail`, `memberTail` |
| `SourcePlaceAssignmentFaults` | `target`, `rhs`, `operands`, `panic`, `structuralUpdate` |
| `SourcePlaceBitNotFaults` | `target`, `uninitialized`, `operand` |
| `ForItemFaults` | `polymorphicLet`, `letInitializer`, `expression`, `assignValue`, `assignBitNot` |
| `ForItemsFault` | `head`, `tail` |
| `WhileFaults` | `condition`, `conditionType`, `body`, `nextFallthrough`, `nextContinue` |
| `ForLoopFaults` | `condition`, `conditionType`, `body`, `postFallthrough`, `postContinue`, `nextFallthrough`, `nextContinue` |

## Verification and limits

The success and fault mutual definitions above were read in full. I also checked the selection, evidence, local scheme, context, pattern, heap, place, primitive, compilation-layout and preservation definitions cited above. The lemma totals are a declaration-name scan, not a claim that every proof body in `CoreLowering` was read. The source-catalog, primitive-edge and alternative diagnostic examples described by inspection are design arguments. The executable counterexamples are the named scratch declarations. The finite-check soundness, preservation of the admitted fragment, the full mutual proof and the proposed rule migrations remain future work. I did not inspect the two unmerged branches, prove compiler-driver reachability of the conflicting extra caller entry, rebuild the library, or run the full test suite.

All four Lean experiments use the prebuilt dependencies and can be rerun from the worktree root.

```sh
lake env lean Scratch/Dispatch.lean
lake env lean Scratch/Counterexamples.lean
lake env lean Scratch/Branch.lean
lake env lean Scratch/Statements.lean
python3 Scratch/Impact.py --names --missing
```

Only the proposed `sourceDeterminate` in the statement experiment has a `sorry` body. The representative proof and counterexamples are independent of that declaration. [Compiler-accepted dispatch witness](../../../Scratch/Dispatch.lean) · [Raw counterexamples](../../../Scratch/Counterexamples.lean) · [Statement proof](../../../Scratch/Branch.lean) · [Executable checks and signatures](../../../Scratch/Statements.lean) · [Constructor users](../../../Scratch/Impact.py)

## D1 as built

Five modules provide 76 public theorems in 719 lines of Lean. The functionality and exclusion lemmas compare derivations at fixed inputs. The storage conclusions include the entire `Heap`. For a source transaction or a short circuit the caller supplies hypotheses about the particular children of its first derivation. This lets D4 use structural induction without assuming global expression determinism.

**Checks** lives in `Solcore.Prove.Determinism`. Its `sourceOK` checks occurrence IDs and the binders of initialized lets, including both for-loop headers. Its `programOK` checks catalog keys, implementation head occurrences and every retained definition. They are the policy-independent parts of the earlier parameterized checks. `ProgramFacts.functionBodies` and `ProgramFacts.methodBodies` give `definitionOK` for each member. All uniqueness conclusions apply to existing members. Structural recursion on values, lists and mapping entries lets plain Lean `decide` discharge checks on nested concrete values. [Checks.lean](Checks.lean) · [Closed examples](../../../Scratch/D1.lean)

| Theorem | What the caller gets |
|---|---|
| `binderOK_iff` | Every quantified variable occurs free in the scheme body. |
| `sourceOK_iff` | `NodeOccurrencesUnique` and a passing binder check for each node. |
| `occurrence_eq` | Two table members with the same category-erased occurrence ID are equal. |
| `expression_eq` | Two `ContainsExpression` witnesses at one ID select the same expression node. |
| `statement_eq` | Two `ContainsStatement` witnesses at one ID select the same statement node. |
| `statementBinders_of_contains` | A selected statement passes its form's binder check. |
| `forItems_of_contains` | Every initializer and post item in a selected loop passes `itemOK`. |
| `ledgerOK_iff` | The ledger's sequence of row IDs is duplicate-free. |
| `ledgerOK_context` | The context satisfies `RequirementIdsUnique`, the premise of `contains_unique`. |
| `definitionOK_iff` | The body's source passes and its ledger IDs are duplicate-free. |
| `ledger_eq` | Two rows of a checked definition with the same ID are equal. |
| `implementationOK_iff` | Method names are unique within the implementation and every declared parameter occurs in its head. |
| `programOK_sound` | All catalog, implementation and body facts are available in `ProgramFacts`. |
| `ProgramFacts.function_eq` | A top-level body owner determines the function definition. |
| `ProgramFacts.method_eq` | A method definition ID determines the method definition. |
| `ProgramFacts.trait_eq` | A trait ID determines the trait signature. |
| `ProgramFacts.implementation_eq` | An implementation ID determines the implementation signature. |
| `ProgramFacts.namedMethod_eq` | A name in a fixed implementation determines its method signature. |
| `ProgramFacts.parameter_occurs` | A parameter of a catalog member has a semantic `TypeParameterOccursInPredicate` witness. |
| `valuesOK_iff` | Each member of the value list passes `valueOK`. |
| `entriesOK_iff` | Each mapping entry's key and value pass `valueOK`. |
| `valueOK_sound` | Every closure reachable as data through `ContainsClosure` has a checked source. |
| `heapOK_iff` | Every cell's ordinary value passes and each generalized descriptor has a checked binder and source. |
| `heapOK_read` | A `Heap.Reads` derivation supplies those same facts about the selected cell. |

**Storage** and the remaining modules put theorems on their relations in `Solcore.SourceSemantics.Dynamic`. The write proof aligns the previous cell using `Heap.Reads.functional`, then compares the replacement lists. All four heap constructors copy the input's EVM state through their record update. The post-L1 scratch witnesses use `{ evm := default }` for an empty heap. [Storage.lean](Storage.lean) · [Heap.Writes.intro and the three allocation rules](../../SourceSemantics/Dynamic/Heap.lean)

| Theorem | Equal outputs |
|---|---|
| `Heap.CellsWrite.functional` | The replacement cell list at a fixed index. |
| `Heap.Writes.functional` | The whole heap after a write. |
| `Heap.Allocates.functional` | The fresh location and heap of an ordinary cell. |
| `Heap.AllocatesGeneralized.functional` | The fresh location and heap of a generalized closure. |
| `Heap.AllocatesCopy.functional` | The fresh location and heap of a copied cell. |
| `BindersAllocate.functional` | The final environment and heap after left-to-right allocation. |
| `ResolvedPlaceWrites.functional` | The rebuilt root and final heap, given a functional leaf modifier. |
| `PlaceAssignment.functional` | The root and heap for functional expression and combine callbacks. |
| `PlaceSnapshotUpdate.functional` | The root and heap for functional expression and snapshot callbacks. |
| `NewArrayDefault.functional` | The default element and heap, including the nested-array allocation. |
| `SourcePlaceAssignment.intro_functional` | The root and heap after comparing the target, RHS and combine result at the captured leaf. |
| `SourcePlaceSnapshotUpdate.intro_functional` | The root and heap after comparing the target and its snapshot modifier. |

**Operators** proves success and fault case lemmas for short circuits, plain and compound assignment, and bit-not updates. The choice of rule for fixed-width arithmetic follows the resolved target type. [Operators.lean](Operators.lean) · [Expression and assignment rules](../../SourceSemantics/Dynamic/Evaluation.lean) · [Operand and transaction faults](../../SourceSemantics/Dynamic/Fault.lean)

| Theorem | What the caller gets |
|---|---|
| `ShortCircuits.excludes_invalid` | A short-circuiting left operand passes the Boolean shape guard. |
| `EvaluatesRightOperand.excludes_invalid` | A left operand that permits right evaluation passes the left operand guard. |
| `ExpressionFormEvaluates.binaryShortCircuit_functional` | Comparing the left child fixes the result and heap and excludes the competing right branch. |
| `ExpressionFormEvaluates.binaryShortCircuit_excludes_fault` | Left-child comparison and exclusion rule out every binary form fault. |
| `AssignmentValueApplies.functional` | Plain assignment or a primitive compound operation fixes the new leaf. |
| `AssignmentValueApplies.excludes_invalid` | A successful primitive assignment excludes invalid operands. |
| `CompoundAssignmentApplies.binaryValue` | A compound spelling with a binary counterpart implements `BinaryValueApplies` at the target type. |
| `CompoundAssignmentApplies.functional` | The compound result is unique, including checked, unchecked and shift operations. |
| `CompoundAssignmentApplies.excludes_invalid` | A compound success excludes the uninitialized and invalid-pair rules. |
| `CompoundAssignmentApplies.excludes_panic` | A compound success excludes every panic code at that target type. |
| `BitNotAssignmentApplies.initialized` | A successful bit-not assignment requires a present snapshot. |
| `BitNotAssignmentApplies.unaryValue` | The result on that snapshot agrees with the type-indexed unary operation. |
| `BitNotAssignmentApplies.functional` | The snapshot fixes the bit-not result. |
| `BitNotAssignmentApplies.excludes_invalid` | The selected value cannot justify an invalid unary operand. |
| `ResolvedPlaceWrites.modified_leaf` | A successful write using a snapshot-only operation supplies a leaf that satisfies it. |
| `ResolvedPlaceWrites.excludes_projectionFault` | A structural fault on the same current root excludes the write. |
| `SourcePlaceResolves.valueType_eq` | The resolved target's value type equals the source place's type. |
| `SourcePlaceAssignment.intro_excludes_fault` | Target and RHS child hypotheses exclude all five assignment fault rules for the actual compound operator. |
| `SourcePlaceSnapshotUpdate.intro_excludes_bitNotFault` | Target child hypotheses exclude all three bit-not assignment fault rules. |

**Views** covers arrays, slices and control restoration. [Views.lean](Views.lean) · [View, slice and control rules](../../SourceSemantics/Dynamic/Evaluation.lean)

| Theorem | What the caller gets |
|---|---|
| `ViewLength.functional` | One length for a given heap and view. |
| `ViewReads.functional` | One element at a given position, including through nested slices. |
| `ViewReads.excludes_outOfBounds` | A successful read excludes both an outer and an inner bounds failure. |
| `ViewLength.array_excludes_outOfBounds` | A position below the length of an array reference excludes a bounds failure. |
| `ViewCopies.functional` | Copying the same range fixes the entire element list. |
| `SliceBounds.functional` | The start and stop IDs and evaluated bounds fix both endpoints at a given count. |
| `SliceBounds.word_of_mem` | Every supplied bound used by a successful choice is a word. |
| `SliceBounds.excludes_outOfBounds` | Ordered endpoints within the base exclude a competing bounds panic. |
| `TerminalControl.ne_fallthrough` | A terminal outcome differs from fallthrough in every environment. |
| `TerminalControl.restore` | A terminal outcome stays terminal after restoring the outer environment. |
| `restoreControl_eq_fallthrough_iff` | Restored fallthrough comes exactly from inner fallthrough and carries the outer environment. |

**Patterns** uses structural mutual recursion on a single match derivation, generalizing the competing bindings and suffix. [Patterns.lean](Patterns.lean) · [PatternInstructionMatches and MatchCasesSelect](../../SourceSemantics/Dynamic/Primitive.lean) · [PatternMalformed and MatchCasesPatternFault](../../SourceSemantics/Dynamic/Fault.lean)

| Theorem | What the caller gets |
|---|---|
| `PatternInstructionMatches.functional` | A value and prefix program determine the bindings and unconsumed suffix. |
| `PatternInstructionsMatch.functional` | The same result for a vector of values, preserving binding order. |
| `PatternInstructionMatches.consumes` | A successful instruction has a structural skip to exactly its suffix. |
| `PatternInstructionsMatch.consumes` | A successful vector skips exactly its length in pattern trees. |
| `PatternMatches.functional` | A complete source pattern fixes its bindings. |
| `PatternMatches.excludes_nonmatch` | A matched source pattern excludes its explicit non-match. |
| `PatternMatches.excludes_malformed` | A match excludes both a missing representation and a malformed prefix. |
| `PatternDoesNotMatch.excludes_malformed` | A well-delimited non-match also excludes both malformation rules. |
| `MatchCasesSelect.functional` | The first matching arm and bindings, default body or no-branch result are unique. |
| `MatchCasesSelect.excludes_patternFault` | A completed selection excludes a malformed arm on the same ordered search. |

**Reused proofs.** The checks use `lookupExpression?_complete`, `lookupStatement?_complete`, `StructuralSubstitution.eq_of_mem_of_mapped_nodup`, `TypedTraitResolution.mem_predicateParameters_iff` and `Heap.Reads.member`. Storage and assignment reuse `Heap.Reads.functional`, `RootInitialValue.functional`, `ProjectionsUpdate.functional`, `PlaceResolves.functional` and `ProjectionsFaults.excludes_update`. The operator proofs reuse `ShortCircuits.functional`, `ShortCircuits.excludes_right_operand`, `CompoundAssignmentApplies.eq_of_plain`, primitive and type-indexed application functionality, invalid-operand exclusions and `BinaryValuePanics.excludes_value`. Patterns reuse `ValuesPack.injective_of_length_eq` at the tuple's fixed arity, `MatchPatternSourceRepresents.rootArity_unique` and `PatternInstructionDoesNotMatch.excludes`. The public storage theorems in the table are new. [Place.lean](../../SourceSemantics/Dynamic/Place.lean) · [Primitive.lean](../../SourceSemantics/Dynamic/Primitive.lean) · [Preservation.lean](../../SourceSemantics/Dynamic/Preservation.lean)

**Two details for D4 and D5.** `SourcePlaceAssignmentFaults.panic` uses `target.valueType`. The successful `StatementExecutes.assignValue` uses `place.type`. Both `SourcePlaceResolves.intro` and `.element` set the former to the latter. A projected write returns the rebuilt root, so the exclusion proof extracts the modified leaf before comparing the arithmetic. Also, `ViewLength.slice` reports the outer length even for a forged slice. A length-one slice starting at zero over a length-zero slice has `ViewOutOfBounds.inner` at zero. The length-only exclusion used by `ExpressionFormEvaluates.elementRef` therefore takes an array reference. The read-based exclusion works for every view. [Evaluation.lean](../../SourceSemantics/Dynamic/Evaluation.lean) · [Fault.lean](../../SourceSemantics/Dynamic/Fault.lean) · [Checked slice example](../../../Scratch/D1.lean)

All D1 leaves are proved. The method-origin condition, raw-form comparison policy for index and direct-call expressions, and public exact-fault comparison belong to later packages pending the owner's decisions. D1's `programOK` accepts the compiler-accepted D0 dispatch example with its two different results. If the owner restricts raw forms for fault exclusion, that check also needs to cover source code carried by incoming closures and generalized cells. [Dispatch witness](../../../Scratch/Dispatch.lean)

## D3 as built

D3 proves prefix preservation for all 20 success judgments and for `ProgramEvaluates`. Its only catalog check, `catalogBodiesOK`, asks that every function and method definition pass D1's `definitionOK`. Both `Sol.Std.program` and `Sol.Main.program` pass this check by kernel reduction. It works with the current method-selection rules, including every dictionary they allow. [Entry.lean](Entry.lean) · [Loaded-program checks](../../../Scratch/D3Std.lean)

| Module | Lean lines | Public results |
|---|---:|---|
| [Transport](Transport.lean) | 120 | `shape_rigid`, `shape_flexible`, `shape_specialize` preserve the owner, input IDs, roots, ordered category-tagged node IDs, occurrence IDs and each node's ordered children. `binderOK_rigid`, `binderOK_flexible`, `binderOK_specialize` and the three corresponding `sourceOK_*` theorems transport admission. |
| [Specialization](Specialization.lean) | 19 | `specializeFunction_shape` and `specializeFunction_sourceOK` apply directly to a successful frontend `specializeFunction`, using `SourceCompiledLocalReadOrigins.specializeFunction_applied`. Clients of the runtime proof can import `Preservation` alone. |
| [Entry](Entry.lean) | 75 | `catalogBodiesOK_of_programOK` projects the body checks. `function_frame`, `method_frame`, `selected_frame`, `fromInteger_frame`, `closure_frame` give a checked source, program signatures and a duplicate-free ledger in the callee. `FrameAdmitted.extend` and `.bindInputs` carry these facts into the lexical frame. `generalized_value` checks a closure materialized from a generalized heap cell. |
| [AdmittedValues](AdmittedValues.lean) | 118 | `values_cons`, `packed_values`, `value_at`, `values_replace`, `default_value`, `lookup_value`, `mapping_insert` handle containers. `primitive_binary_value`, `fixed_binary_value`, `binary_value`, `unary_value`, `builtin_value`, `coercion_value`, `assignment_value`, `bitNot_value` cover pure operations. `pattern_value`, `pattern_values` and `selected_values` recover the checked binding values of the selected arm. |
| [AdmittedHeap](AdmittedHeap.lean) | 121 | `heapOK_of_cells_eq`, `alloc_heap`, `generalized_heap`, `write_heap`, `copy_heap`, `bind_heap`, `new_default`, `replicate_values`, `view_value`, `view_values` cover allocations, writes, snapshots and array views. `root_value`, `projections_read`, `projections_update` and `resolved_write` handle place access and reconstruction, including mapping keys. |
| [Preservation](Preservation.lean) | 353 | One structural recursion over success derivations, with `termination_by structural run` on each judgment, followed by whole-program preservation. |
| **Total** | **806** | **73 public theorems.** |

**The mutual induction.** A typical conclusion is `valueOK v ∧ heapOK after`. Each case passes the heap proof from one child to the next. Entry through `CallableApplies.global` uses the catalog, and entry through `.closure` or `.closureUnit` uses the callable's own `valueOK` and the rule's `ClosureFrame`. Both `StatementExecutes.letInitializedGeneralized` and its `ForItemExecutes` counterpart copy the captured cells and obtain the descriptor's binder check from the source. Standalone for-item judgments take `itemOK` for their supplied header items. [Evaluation rules](../../SourceSemantics/Dynamic/Evaluation.lean) · [Mutual proof](Preservation.lean)

| Successful prefix | Theorems and output |
|---|---|
| Expression, raw form, arguments | `expression_preserves`, `form_preserves`, `expressions_preserve` give a checked value or list and final heap. |
| Place, assignment, snapshot update | `projections_preserve` checks each evaluated mapping key. `place_preserves` checks the captured leaf and keys. `assignment_preserves` and `snapshot_preserves` require the supplied `CombinePreserves` or `ModifierPreserves` law, then check the rebuilt root and final heap. The statement cases discharge those laws for the actual operators. |
| Operators, coercions, calls | `unary_preserves`, `binary_preserves`, `step_preserves`, `path_preserves`, `callable_preserves`, `body_preserves` give a checked result and heap. `body_preserves` takes the source check for its input body. |
| Statements, sequences, loops | `statement_preserves`, `statements_preserve`, `functionStatements_preserve`, `while_preserves` and `forLoop_preserves` give `StatementResult`. A return carries a checked value. Every control outcome carries a checked final heap and `RuntimeContextFields` for the final context. `forItem_preserves` and `forItems_preserve` give the context fields and heap directly. |
| Program entry | `program_preserves` takes a successful `ProgramEvaluates` derivation, catalog body admission, a checked input heap and checked entry arguments. It gives `valueOK result ∧ heapOK after`. |

The context fields transport signatures, declaration and type scopes, assumptions and solved requirements. D4 and D5 can use `FrameAdmitted.extend` for ledger uniqueness and `RuntimeContextFields.covers` for the invocation dictionary. An environment contains local IDs and locations. The checked values come from `heapOK_read` when a rule actually reads a cell. [RuntimeContextFields](../../SourceSemantics/Dynamic/GeneralizedClosure.lean) · [Environment](../../SourceSemantics/Dynamic/Value.lean) · [Context coverage](../../SourceSemantics/Dynamic/Preservation.lean) · [D1 checks](Checks.lean)

**What shape preserves.** Scoped flexible substitution masks a binder's quantified variables. Rigid substitution preserves each flexible occurrence already present in the scheme body, including when a replacement itself is open. The graph equalities hold for arbitrary substitutions. In `ExpressionForm.applySubstitution`, closing an integer literal's target at a type with `closesAtFromInteger = true` changes its tag to `fromIntegerLiteral`. The occurrence and its edges stay fixed. [Frontend substitution](../../Frontend/SourceInference/TypedIR.lean) · [Graph transport](../../SourceSemantics/Graph.lean) · [Literal example](../../../Scratch/D3Shape.lean)

### Where-only parameters and std

**The body substitution can differ from the one that validated the primary evidence.** In `EvidenceValid.implementation`, `ImplHeadInstantiates.intro` uses one substitution for the head and the rule's ordered where predicates. Each immediate child's goal is fixed by `EvidenceValid.evidence_goal_eq`. In `MethodSelected.intro`, `closed_shape` checks the primary goal and implementation ID. Its child list is existential. `head_determined` independently checks ordered keys, exact domain and head equality. `method_requirements` checks `dispatchPredicates`, the selected **trait method's** predicates. `TraitMethodInstantiates.intro` applies that independently chosen substitution, extended with the method arguments, to the catalog body and ledger. `callee_assembled` supplies the resulting assumptions from first-match caller entries or evidence subtrees. `callee_covers` checks the assembled dictionary against the new body context. The same gap occurs in `FromIntegerMethodSelected.intro`. [Traits.lean](../../SourceSemantics/Traits.lean) · [Method selection and instantiation](../../SourceSemantics/Dynamic/Evaluation.lean) · [Dispatch predicates](../../SourceSemantics/Program.lean) · [Evidence origins](../../SourceSemantics/Dynamic/Evidence.lean)

A kernel-checked raw catalog has `impl<X> Probe<word> where Int<X>`. Its unit-returning method contains `proxy<X>`. The fixed primary tree has the single child `Int<word>`. The same covering caller also supplies valid entries for `Int<word>` and `Int<integer>`. Two `MethodSelected` derivations use the **caller** origin for the one callee entry in both cases. They select different specialized sources, `proxy<word>` and `proxy<integer>`. This witnesses selection ambiguity even with a single implementation, a fixed primary tree and a fixed origin kind. Compiler acceptance and different final results for a std call remain unverified. [Witness, including caller coverage](../../../Scratch/D3Where.lean)

The std fixture puts `rep` in `Generic<a,rep>` for `ABIGeneric.impl#ABIAttribs<$0>`, `ABIGeneric.impl#ABIEncode<$0>` and `dispatch.impl#SigString<$0>`. The `RVA<MemberAccessProxy(ContractStorage($0),$1,$2,$3),$2>` implementation puts `storageType` (`$4`) in `CStructField` and `CanStore`. The loaded catalog has four failing `implementationOK` checks, and `programOK Sol.Std.program = false`. Scanning head plus where would find every parameter in the loaded catalog. The selection witness shows why that scan is insufficient for D2. [std document](../Std/std.k.json) · [Kernel computations](../../../Scratch/D3Std.lean)

**Owner decision.** To use the wider check, bind the ordered immediate children in both selection rules and require that applying the **body's implementation substitution** to `implementation.wherePredicates` yields `children.map TraitEvidence.goal`, in order. Use the implementation's part before appending the method's own arguments. A rigid occurrence in either the fixed head or a fixed child goal can then determine the replacement by structural injectivity. For selection that must authenticate the rule as well, identify it with the catalog's `implementation.implRule`. The alternative under the current rules is the D1 head check, or a proof of uniqueness for the reached selections of a particular program. D3 uses body admission in all of these cases. [Implementation rule projection](../../Frontend/ProgramSignatures.lean) · [Current parameter check](Checks.lean)

**L2 and E2.** In `statement_preserves`, assembly keeps the context and falls through with the incoming environment.
Updating `evm` preserves `heapOK` because it checks only cells, and each `AssemblyStores.write` preserves it by `write_heap` because the value is a word. [Statement induction](Preservation.lean)

All planned D3 invariants are proved on this branch. Evidence and selection functionality, comparison of two runs, and fault exclusion remain in D2, D4 and D5.

## D4 as built

`successFamily (cat : ComparisonCatalog p) (laws : SelectionLaws p) : SuccessFamily p` proves the success-only part of the proposed family. Its 21 fields cover all 20 mutual judgments and program entry. For example, given two `ProgramEvaluates p entry h` derivations, `(successFamily cat laws).entry hp argsOK first second` proves `v₁ = v₂ ∧ after₁ = after₂`. Statement fields prove `c₁ = c₂ ∧ control₁ = control₂ ∧ after₁ = after₂`, including the environment in a control outcome. For-header fields compare the returned environments directly. Every heap equality is equality in `Dynamic.Heap`, including its EVM state. [SuccessFamily.lean](SuccessFamily.lean) · [Program entry](../../SourceSemantics/Dynamic/Program.lean)

| New module | Lean lines | Role |
|---|---:|---|
| [Choices](Choices.lean) | 136 | The four selection laws, catalog and frame premises, ledger and function-instance uniqueness, and agreement on the trait name that a method call leaves implicit. |
| [ExpressionCases](ExpressionCases.lean) | 170 | Occurrence and generalized reads, ordinary locals, strict binary expressions, indirect calls, methods, signed literals, and both mapping-read rules. |
| [FormCases](FormCases.lean) | 110 | Declaration dictionaries, unary and conditional forms, direct calls, arrays, slices, references and stores. |
| [CallCases](CallCases.lean) | 124 | Ordinary and element places, operator and coercion methods, captured environments, body roots and return versus unit fallthrough. |
| [StatementCases](StatementCases.lean) | 169 | One comparison per statement constructor. Each accepts the children of the first derivation at their own inputs. |
| [ControlCases](ControlCases.lean) | 108 | Ordinary and function sequencing, implicit tail returns, and continuing, breaking and returning from loops. |
| [Functionality](Functionality.lean) | 455 | One structural mutual induction and the derived entry theorem. |
| [SuccessFamily](SuccessFamily.lean) | 76 | The public family, `Unique`, `UniqueFrom` and the two concrete update projections. |

The eight modules contain 1,348 lines. Four existing modules add 38 net lines, for a total increase of 1,386 Lean lines. This exceeds the 1,200-line estimate and stays within the stop limit. `Checks` (228 lines, +16) and `Transport` (140, +20) carry the success layout. `Entry` (77, +2) extracts the method frame from the named or typed premises. `Preservation` (353, +0) uses named mapping premises, as do both D4 mapping cases. [Checks.lean](Checks.lean) · [Transport.lean](Transport.lean) · [Entry.lean](Entry.lean) · [Preservation.lean](Preservation.lean)

### The four obligations

| Field of `SelectionLaws p` | Equality used by D4 | Discharge |
|---|---|---|
| `method` | At the same context, caller dictionary, trait and method names, method type arguments and requirement IDs, the entire instantiated `BodyInstance` and the callee dictionary agree. | D2 identifies the catalog implementation and method, compares the substitution and its extension by the explicit method arguments, then proves dictionary equality. This uses the owner's method-origin and where-only-parameter decision, or a sufficient head-occurrence and origin-agreement condition on the reached selections. |
| `fromInteger` | At the same requirement and target outside the builtin literal carriers, the two selections give the same instantiated body and callee dictionary. | D2 applies the same substitution and origin argument to the builtin `Int` method. The primary tree supplies the roots for this selection. |
| `direct` | Two productions for an admitted layout of the same valid declaration instance give the same ordered dictionary. | D2 proves agreement of the signature middle. Empty predicates force an empty dictionary, an empty path fixes the middle, and distinct IDs recover the middle by removing the path's IDs. `dictionary_functional` handles the agreed middle. The direct-call fault decision has no role in this success argument. |
| `generalized` | Two runtime instantiations with one admitted binder, descriptor, requested type, ID list and produced prefix materialize the same closure, including the substituted caller evidence appended to that prefix. | D2 obtains pointwise lookup agreement from `binderOK`, exactness and the common instantiated type, then transports the descriptor, source and evidence. Each runtime instantiation supplies its selection through `toSelection`. D4 proves agreement of the produced prefix before invoking this field. |

The two method judgments expose the specialized context, source and result type through their body index. The rigid substitution is an existential constructor argument. D4 asks for equality of its action on the entire body and equality of the callee dictionary. For D2's head-occurrence route the stronger literal equality of ordered substitutions is already available. At a common implementation and goal, `CallableCoercionSelectionIdentity.determines_functional (implementationOK_iff.mp ok).2 left right` proves `σ = τ`. Applying `methodInstantiation` at the fixed method and type arguments preserves this equality. The where-only case still requires the owner's decision described under D3. For generalized locals the flexible substitution has a permutable association-list representation. Equality of the materialized closure is precisely what the next coercion consumes. [SelectionLaws](Choices.lean) · [Selection and instantiation rules](../../SourceSemantics/Dynamic/Evaluation.lean) · [Ordered head substitution](../../SourceSemantics/CoreLowering/Internal/Callable/CoercionSourceSelection.lean) · [Generalized use](../../SourceSemantics/Dynamic/Evidence.lean)

**Ledger and catalog facts.** `requirement_functional` fixes both the goal and the closed evidence tree at one requirement ID. It uses unique ledger membership, representation functionality and `CallableEvidenceEnvironment.closes_functional`. `dictionary_functional` lifts this to the two ordered lists of goals and evidence entries, even if both goal lists initially have different indices. `function_instance_eq` identifies a global or entry body by its unique owner. `method_trait_eq` identifies the freely chosen trait name of `ExpressionFormEvaluates.methodCall` by the primary requirement and unique trait ID. `owned_eq`, `captured_eq` and `roots_eq` recover the ordinary requirement prefix, captured generalized descriptor and ordered statement roots. All are proved independently of the four laws. [Choices.lean](Choices.lean) · [Evidence closure](../../SourceSemantics/CoreLowering/Internal/Callable/CallEvidence.lean)

**Admission.** `ComparisonCatalog` takes `catalogBodiesOK`, unique function owners and unique trait IDs. `ComparisonCatalog.of_programOK` projects these from D1. Both loaded programs `Sol.Std.program` and `Sol.Main.program` discharge these three facts by kernel computation. A `RunFrame` adds validity of the caller dictionary to D3's `FrameAdmitted`. Its `dispatch` and `extend` lemmas carry the required context facts. Call and closure entry obtain validity from their coverage premises. As in the D0 success-only statement, a raw form needs its own `successFormOK`. D4 connects this to `sourceOK` at stored expressions. Only direct calls with both predicates and an output path check for duplicate requirement IDs. This prevents the forged two-cut example above from becoming a universal D2 obligation on arbitrary raw forms or incoming closures. `directLayoutOK_iff`, `successForm_of_contains`, `successFormOK_rigid` and `successFormOK_flexible` expose the Boolean fact and transport it. Mapping reads pass the success form check. The contract for fault comparisons is still open. [Checks.lean](Checks.lean) · [Transport.lean](Transport.lean) · [Entry.lean](Entry.lean)

### The comparison theorems

| Group | Theorems |
|---|---|
| Expressions and places | `expression_functional`, `form_functional`, `expressions_functional`, `projections_functional`, `place_functional`. |
| Higher-order updates | `assignment_functional` under `CombineFunctional` and `snapshot_functional` under `LeafModificationFunctional` compare the rebuilt root and whole heap. `SuccessFamily.valueAssignment` and `SuccessFamily.bitNot` discharge the callback premise for the source operators. |
| Operators, coercion and calls | `unary_functional`, `binary_functional`, `step_functional`, `path_functional`, `callable_functional`, `body_functional`. |
| Statements, headers and loops | `statement_functional`, `statements_functional`, `functionStatements_functional`, `forItem_functional`, `forItems_functional`, `while_functional`, `forLoop_functional`. |
| Program and family | `program_functional` and `successFamily`. |

The induction is structural on the first derivation. Each case instantiates its child comparison after D3's preservation lemma supplies the heap, checked values or extended frame at that prefix. `CallableApplies.builtin` ignores the invocation dictionary left free by `ExpressionFormEvaluates.indirectCall`. The global and closure rules fix the body dictionary from the callable. Accordingly `callable_functional` compares even different invocation dictionaries, and the public field specializes it to the same input. The generic updates require only single-valuedness of the supplied leaf operation. The D1 transactions, pattern selection, view, allocation and short-circuit lemmas do the corresponding comparisons after their prefixes agree. [Functionality.lean](Functionality.lean) · [D3 preservation](Preservation.lean) · [D1 transactions](Storage.lean) · [Evaluation rules](../../SourceSemantics/Dynamic/Evaluation.lean)

**L2 integration.** `statement_functional` uses `StatementCases.assembly` to identify the assembly form at the shared occurrence, then `AssemblyExecutes.functional` gives equality of the whole result heaps, including the EVM state. [Statement comparison](StatementCases.lean) · [Assembly execution](../../SourceSemantics/Dynamic/Assembly.lean)

D4 proves conditional success functionality throughout. Discharging the four laws on concrete programs remains with D2. Success–fault exclusion and any public exact-fault theorem remain with D5 and the owner. The evaluator corollary belongs to D6.

The targeted and full `lake build --wfail` and `node scripts/check-kernel.mjs` passed. Lean's `#print axioms` on all 104 new public theorems reported only `propext`, `Classical.choice` and `Quot.sound`. The compiled projections were also checked on pairs of program-entry, statement and higher-order assignment derivations with common inputs.

## D5 as built

`program_determines` starts from one successful program entry. For every other success it proves equality of the value and the whole final heap. For every fault reason and every candidate final heap it proves that a fault derivation is impossible. `exclusionFamily` gives the corresponding result for all 20 judgments and the entry. Its control judgments also fix the final context and the environment or control outcome. [Public family](ExclusionFamily.lean) · [Program entry and mutual proof](Exclusion.lean)

### Selection laws

`selectionLaws (method : MethodLaw p) (fromInteger : FromIntegerLaw p) : SelectionLaws p` needs only the local admission already present in the fields it constructs. It can be passed directly to D4's `successFamily`. [Field statements](Choices.lean) · [Construction](Selection.lean)

| Field | Proof or remaining decision |
|---|---|
| `direct` | `direct_dictionary_eq` takes ledger uniqueness and `directLayoutOK`. Empty predicates give an empty dictionary. An empty path gives the entire ID list to the signature. With distinct occurrence IDs, filtering out the coercion IDs recovers the signature segment at either cut. D4's `dictionary_functional` then identifies the dictionaries in order. |
| `generalized` | `local_selection_lookup_eq` uses exact substitution domains and D1's binder occurrence check. A quantified variable's occurrence in the common result type fixes its image. `generalized_action_eq` transports lookup equality through the closure and the substituted runtime evidence with the same produced prefix. D4 identifies that prefix from the ledger. |
| `method` | D2 still owes equality of the selected body instance and the callee evidence. The owner decides how `MethodSelected.intro` obtains that evidence and how the validating evidence constrains where-only parameters in the body substitution. |
| `fromInteger` | D2 owes the corresponding equality for `FromIntegerMethodSelected` at a non-builtin carrier, under the same dispatch decision. |

Both loaded catalogs satisfy `ComparisonCatalog`. Their body checks under `.withFaults` also reduce to `true`, so both satisfy `FaultCatalog`. D1 checks occurrence, ledger, owner, trait and method keys and accepts repeated implementation assumptions. The dictionary proof preserves list order and repetitions of predicates. The four where-only implementations identified in D3 still fail the head-occurrence condition of `implementationOK`, so the separate full `programOK Sol.Std.program` still evaluates to `false`. The catalog used by D4 asks only for checked bodies, distinct function owners and distinct trait IDs. [Checks](Checks.lean) · [ComparisonCatalog](Choices.lean) · [Loaded catalog check](../../../Scratch/D5Catalog.lean) · [Where-only check](../../../Scratch/D3Std.lean)

### Admission and outstanding hypotheses

`ExclusionLaws p` has the two method fields above. Its `selection` projection supplies D4 at each shared prefix. `FaultCatalog` checks the same catalog properties under `.withFaults`. `CoveredFrame` requires source admission, agreement with the program signatures, a unique ledger and `d.Covers c`. `CoveredDispatch` supplies signatures, ledger and coverage to operators and coercions. Catalog body and closure entry recover the frame from the successful premise. `BodyInvokes.returned` and `.unit` supply coverage themselves. [Admission](FaultAdmission.lean) · [Body rules](../../SourceSemantics/Dynamic/Evaluation.lean)

| Potential overlapping pair in the current rules | What discharges it |
|---|---|
| `ExpressionFormEvaluates.indexFound` or `.indexDefault` with `ExpressionFormFaults.indexKeyType` | D0's `.withFaults` rejects raw `.index`. Array indexing and mapping-place projections remain admissible. Adding the proposed runtime key guard would allow a proof for the admitted raw read after relaxing this check. |
| `ExpressionFormEvaluates.directCall` with `ExpressionFormFaults.directRequirements` | `faultFormOK` admits empty predicates or an empty result path. In the first case the requirement fault has no constructor. In the second `direct_produces_of_nil_path` supplies evidence for exactly the list the fault tests. `direct_excludes_requirements` closes the pair. The proposed fault-segment alignment would allow a broader check. |
| `integerLiteral`, `fromIntegerLiteralBuiltin` or `CoercionStepExecutes.primitive` with an unavailable requirement | `literal_available` and `step_primitive` turn a proved requirement or sequence into produced evidence using `Covers`. Ledger uniqueness excludes unavailability. Method-backed literals use `int_available` on the selected evidence. |

The corresponding rules are in [Evaluation.lean](../../SourceSemantics/Dynamic/Evaluation.lean) and [Fault.lean](../../SourceSemantics/Dynamic/Fault.lean). The two raw-form conflicts use executable admission. Coverage is a named frame premise. The exact-fault decision contributes no hypothesis to this success theorem.

### Modules and induction

| New module | Lines | Theorems and role |
|---|---:|---|
| [Selection](Selection.lean) | 114 | `direct_dictionary_eq`, `local_selection_lookup_eq`, `generalized_action_eq`, `selectionLaws`. |
| [FaultAdmission](FaultAdmission.lean) | 130 | `sourceOK_success`, `definitionOK_success`, `programOK_success`, the value/list/entry and heap projections, `FaultCatalog.success`, `CoveredFrame.extend`, `ExclusionLaws.selection`, `direct_excludes_requirements`. |
| [FaultCalls](FaultCalls.lean) | 145 | Availability, method dispatch, primitive coercion, builtin, global, closure and body exclusion. |
| [FaultExpressions](FaultExpressions.lean) | 142 | Occurrence and generalized-local inversion, direct and indirect calls, method calls and method-backed literals. |
| [FaultForms](FaultForms.lean) | 96 | Operators, conditionals, members, arrays, bounds and element references. |
| [FaultPlaces](FaultPlaces.lean) | 83 | `ordinary` and `element` distinguish ordinary traversal from a final element projection, compare the same cell and index, and exclude all place faults. |
| [FaultStatements](FaultStatements.lean) | 109 | `site` rules out a missing or differently shaped statement. The subsequent lemmas handle lets, assignments, conditionals, match arms and loop entry. |
| [FaultControl](FaultControl.lean) | 92 | Statement and function sequencing, implicit return, and exit, repetition and post clauses of both loops. |
| [Exclusion](Exclusion.lean) | 448 | Twenty structurally recursive `*_determines` theorems and `program_determines`. |
| [ExclusionFamily](ExclusionFamily.lean) | 87 | `exclusionFamily` collects all 21 results. `program_excludes_fault` exposes the negative projection directly. |

D1's existing check and D3's transport, entry and preservation proofs are parameterized by `FormAdmission`. The default selects D4's success-only mode. The D5 modules explicitly select the strict mode, then project its checks to D4 through `FaultCatalog.success`, `heapOK_success` and the frame/value projections. Before L2 the mutual family had 105 success constructors and 164 fault constructors. Each `*_determines` uses D4 for `agrees` and inducts on the first success for `safe`. Before a later child, D3 supplies the next admitted heap and values. The assignment and snapshot fields specialize to the actual compound and bit-not operators, for which fault judgments exist. D4 continues to cover generic functional callbacks. D5 compares any fault reason, final heap and, for fault judgments returning it, final context. The EVM state participates through whole-heap equality. [Checks](Checks.lean) · [Preservation](Preservation.lean) · [Mutual induction](Exclusion.lean) · [Update rule lemmas](Operators.lean)

No further success–fault overlap surfaced on admitted inputs. The method-origin and where-only substitution proofs remain with D2 and the owner. The broader raw-form contract and the public status of exact faults remain open. Fault-against-fault comparison and the evaluator corollary are outside D5.

The ten new Lean modules total 1,446 lines. Eight existing Lean modules grew by 55 lines net. The targeted `lake build --wfail` passed (271 jobs), the full build passed (1,356 jobs), and `node scripts/check-kernel.mjs` verified the kernel policy. Lean checked the loaded catalogs and their conditional families, and checked the program and sequence projections with independent candidate fault heaps and contexts. The 110 declarations audited by `#print axioms` reported only `propext`, `Classical.choice` and `Quot.sound`. [Catalog proofs](../../../Scratch/D5Catalog.lean) · [Public projection checks](../../../Scratch/D5Use.lean) · [Axiom audit](../../../Scratch/D5Axioms.lean)

## D5b and D6 as built

The assembly branch of `statement_determines` uses `FaultStatements.assembly` to fix the form at the occurrence, then `AssemblyExecutes.not_halts` excludes `StatementFaults.assemblyHalts` at every fuel. An uninitialized cell supplies `none`. Reading it before a write is a Yul refusal. Both admission modes accept the statement. [Statement cases](FaultStatements.lean) · [Assembly rules](../../SourceSemantics/Dynamic/Assembly.lean) · [Fault rules](../../SourceSemantics/Dynamic/Fault.lean)

Use `invokeBody_returns_every` or `invokeBody_faults_noSuccess` for a found evaluator outcome. For a `Returns` specification, `returns_every` gives the observed state and `returns_every_heap` identifies the whole heap for a fixed admitted input. `returns_every_entry` discharges heap admission at a cell-free entry. For `Reverts`, `reverts_at_heap` retains the witnessed bytes and excludes every success. [Evaluator bridge](Evaluator.lean) · [Proof-layer predicates](../Tactic/Outcome.lean)

The loader can emit `<library>.faultCatalog` beside the final `<library>.program` with the proof `⟨by rfl, by decide, by decide⟩`. The loaded approval example obtains the frame from the prepared function instance and uses the two method laws and the five assembly call laws to prove the result, final heap and absence of faults. [Catalog proofs](Test/LoadedCatalog.lean) · [Approval example](Test/Approve.lean)

## D7 as built

Both policies accept `stringPrim`. Use `form_preserves` for the result and heap checks and `form_determines` for whole-heap agreement and fault exclusion. After the operands agree, the two outcomes are graphs of the same `StringPrim.run?`. For two faults, `FaultForms.stringPrim_fault_functional` lifts operand-list fault agreement when it is available. The numbered test body exercises all seven operations and the loader's per-body certificate. [Form cases](FormCases.lean) · [Fault cases](FaultForms.lean) · [String tests](Test/Strings.lean)
