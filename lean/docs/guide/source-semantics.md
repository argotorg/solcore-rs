# Source semantics

`Solcore/SourceSemantics`, apart from `CoreLowering`, is the independent declarative semantics of
the source language. It defines static typing, staging and a big-step dynamic semantics with
faults, proves source type preservation, and connects the executable frontend to these judgments.
No judgment here defines validity as success of an executable pass. The correspondence with Core is
on [its own page](core-lowering.md).

- **Input.** The judgments are stated over the frontend's typed source
  (`Frontend.SourceInference.TypedSource`) and its signatures; `Program.ofChecked` turns a checked
  program into a `Program`. Values use Core's words.
- **SAIL documents.** [Prove/Load](../../Solcore/Prove/Load/DESIGN.md) also reads a `Program` from
  a document the Rust compiler writes (`--emit-sail`). The loader rejects forms the writer never
  emits, including a name that resolves to nothing, a row with both a body and a refusal, a compiler
  primitive with either, a method call whose evidence is not at its argument and result types, an
  impl that does not give its trait's methods and superclass evidence, a wrong or repeated ABI
  selector, and a digest that differs from the header's. Recomputing the digest detects stale or
  edited documents. It cannot authenticate them because anyone who edits a document can supply a
  new digest. The loader relies on the Rust compiler to type the bodies it reads.
- **Builds on.** [Syntax](syntax.md), the type system and resolved syntax
  ([Foundations](foundations.md)), the frontend's typed IR, checker and inference
  ([Frontend](frontend.md)), and Core's primitives ([Core](core.md)).
- **Built on by.** [Core lowering](core-lowering.md), the tests, and two compiler passes: the
  native lowering imports [CaptureBinders](../../Solcore/SourceSemantics/CaptureBinders.lean), and
  the stage analysis imports
  [Staging/Classification](../../Solcore/SourceSemantics/Staging/Classification.lean).

The umbrella, [SourceSemantics](../../Solcore/SourceSemantics.lean), reaches the specification,
dynamic preservation, the substitution laws, the checker theorems and part of `Internal/Inference`,
`Soundness` included. The rest of `Internal/`, `Staging/Preservation` and `CompiledBodies` are
reached only through the [CoreLowering umbrella](../../Solcore/SourceSemantics/CoreLowering.lean).

## Where things are

### Static semantics

| File | Holds |
| --- | --- |
| [Context](../../Solcore/SourceSemantics/Context.lean) | `Context`, the context of every static judgment |
| [Types](../../Solcore/SourceSemantics/Types.lean), [Binders](../../Solcore/SourceSemantics/Binders.lean) | `TypeWellFormed`, `TypeAdmissible`, `SchemeWellFormed`; `BinderExtends`, `BindersExtend`, `MonoBindersExtend` |
| [CaptureBinders](../../Solcore/SourceSemantics/CaptureBinders.lean) | `CaptureBinders.copiedBinder?`, which bindings a closure copies |
| [WellFormed](../../Solcore/SourceSemantics/WellFormed.lean), [Graph](../../Solcore/SourceSemantics/Graph.lean) | The occurrence graph: `OccurrenceGraphWellFormed`, `ContainsExpression`, `Reachable`, `OccurrenceGraphClosed` |
| [Ownership](../../Solcore/SourceSemantics/Ownership.lean), [Instantiation](../../Solcore/SourceSemantics/Instantiation.lean) | `LocalIdentityOwnership`, `RequirementOwnership`; `ExactSubstitution`, `SchemeInstantiates`, `StructuralSubstitution.applyScheme` |
| [Traits](../../Solcore/SourceSemantics/Traits.lean), [Typing](../../Solcore/SourceSemantics/Typing.lean), [Requirements](../../Solcore/SourceSemantics/Requirements.lean) | Trait evidence (`EvidenceValid`), reference typing (`ReferenceHasRawType`), requirements and coercions (`RequirementValid`, `CoercionPathValid`) |
| [Expressions](../../Solcore/SourceSemantics/Expressions.lean) | The construct rules: literals (`IntegerLiteralValid`, and `FromIntegerLiteralValid` for one that its type's `fromInteger` makes), operators (`BinaryOperatorHasType`, its operator classes, `BinaryTraitDispatch`), a trait method called by its name, at one instantiation of all of its trait's parameters and of the method's own at the type arguments the call records (`MethodProfileInstantiates`, the operator's profile for a trait of any number of parameters; an operator's own profile takes only a method with no type parameters of its own, as a coercion's does), calls, patterns, places and assignments (`WordCompoundAssignmentOperator`, `FixedCompoundAssignmentOperator`). A binder's spelling in a pattern may name a boolean or a same-name constructor, and `.true` or `.false` names a boolean too (`MatchPatternSourceRepresents.boolLiteral`, `sameNameConstructor`, `leadingDotBool`). A new operator's typing goes here |
| [Control](../../Solcore/SourceSemantics/Control.lean) | `ControlContext`, `ControlSummary`, `BodyFacts` |
| [Static](../../Solcore/SourceSemantics/Static.lean) | `ExpressionHasType`, `ExpressionFormHasRawType`, `StatementHasType`, `StatementsHaveType`, `BodyHasType`, `MatchExhaustive`, whose `covered` case uses the Rust compiler's coverage rule for the arms' pattern programs (`RowsCover`). A trait method called by its name is typed by `ExpressionFormHasRawType.methodCall`, at none of the method's own type arguments. A literal that its type's `fromInteger` makes is typed by `ExpressionFormHasRawType.fromIntegerLiteral`: it has its resolution's target type, and its one requirement proves the builtin `Int` there. An assembly statement is typed by `StatementHasType.assembly`: every local it lists is in scope at `word`, and nothing is asked of its Yul block. A new expression or statement form gets its typing rule here |
| [StaticValidation](../../Solcore/SourceSemantics/StaticValidation.lean) | An executable scope validator and its correctness, `validateTypesWellScopedWith` |
| [Program](../../Solcore/SourceSemantics/Program.lean) | `Program`, `ProgramWellFormed`, which admits an implementation of the builtin `Int` at a program's type: its head is `Int<T>`, and its one method is `fromInteger(x: integer) returns (T)`, whose `where` predicates are among the implementation's (`BuiltinIntImplMethod`, `MethodDefinition.Valid.builtinInt`) |

### Dynamic semantics

[Dynamic](../../Solcore/SourceSemantics/Dynamic.lean) is the umbrella. Faults are positive evidence,
not the complement of success.

The frame's `outside.memoryGuard` supplies the backend's free pointer. `memoryguard(size)` uses it
from `size` through `size + 2^32` inclusive and returns `size` otherwise. At entry, `size` is 128.
Both `msize()` and `gas()` read a backend answer at the shared outside cursor and advance it.
A theorem over arbitrary frames holds for every choice consistent with its premises.

| File | Holds |
| --- | --- |
| [Value](../../Solcore/SourceSemantics/Dynamic/Value.lean) | `Dynamic.Value`, `Dynamic.Closure`, `Dynamic.SemanticFault`, whose `halted` holds how an assembly block or a string memory primitive ended the call frame (`Evm.Halt`), `Dynamic.ControlOutcome` |
| [Heap](../../Solcore/SourceSemantics/Dynamic/Heap.lean) | `Dynamic.Heap`: the cells, and `evm`, the EVM state of the running call frame ([Evm/State](../../Solcore/Evm/State.lean)); `Dynamic.Heap.Reads`; `Dynamic.Heap.Allocates`, `Dynamic.Heap.AllocatesCopy`, `Dynamic.Heap.Writes` and `Dynamic.EnvironmentCopies`, each with an `evm_eq` saying that it leaves the state as it is |
| [Assembly](../../Solcore/SourceSemantics/Dynamic/Assembly.lean) | An assembly statement's Yul block ([Evm/Yul](../../Solcore/Evm/Yul.lean)) against the heap. The statement lists the locals its block may name, and the block's `Var.source i` is the `i`-th of them. `Dynamic.AssemblyExecutes`: the block starts from the words of the listed locals' cells, an uninitialized cell giving none, and from the heap's EVM state, and at some fuel runs to its end; the result heap has the state the run leaves, and every listed cell the block leaves a word for is written with it. `Dynamic.AssemblyHalts`: at some fuel the block ends the frame (`stop`, `return`, `revert`, `invalid`, `selfdestruct`); the heap takes the state at that point and keeps its cells. A block that the Yul evaluator refuses, or that finishes at no fuel, has neither |
| [Strings](../../Solcore/SourceSemantics/Dynamic/String.lean) | A raw string holds bytes. Text literals in a SAIL document supply their UTF-8 encoding. Allocation writes the length and padded payload at the free pointer. A revert writes consecutive padded words from offset zero and returns exactly the original bytes. An empty revert writes one zero word. |
| [GeneralizedClosure](../../Solcore/SourceSemantics/Dynamic/GeneralizedClosure.lean), [Evidence](../../Solcore/SourceSemantics/Dynamic/Evidence.lean) | Generalized local closures (`Dynamic.GeneralizedClosure.instantiate`), evidence closure (`Dynamic.EvidenceCloses`) |
| [Typing](../../Solcore/SourceSemantics/Dynamic/Typing.lean) | `Dynamic.ValueHasType`, `Dynamic.HeapWellTyped`, `Dynamic.EnvironmentAgrees`, with their allocation and copy lemmas |
| [Primitive](../../Solcore/SourceSemantics/Dynamic/Primitive.lean) | `Dynamic.BinaryPrimitiveApplies`, `Dynamic.StrictBinaryOperator`, coercions, `Dynamic.PatternMatches`, literal values (`Dynamic.ResolvedIntegerLiteralConstructs`); `Dynamic.BinaryValueApplies` and `Dynamic.UnaryValueApplies`, which choose between the primitive meaning and `Dynamic.FixedBinaryApplies` or `Dynamic.FixedUnaryApplies` by the operand's static type; the panics (`Dynamic.BinaryValuePanics`, `Dynamic.FixedBinaryPanics`); the builtin functions (`Dynamic.BuiltinApplies`, `Dynamic.BuiltinFaults`, whose `panic` faults with its code), the pure word functions of `std.opcodes` among them (`WordOpcode.apply`). A new primitive operation goes here |
| [Place](../../Solcore/SourceSemantics/Dynamic/Place.lean) | `Dynamic.PlaceResolves`, `Dynamic.ProjectionsUpdate`, `Dynamic.PlaceAssignment` |
| [Evaluation](../../Solcore/SourceSemantics/Dynamic/Evaluation.lean) | Success: `Dynamic.ExpressionFormEvaluates`, `Dynamic.StatementExecutes`, `Dynamic.CallableApplies`, `Dynamic.AssignmentValueApplies`, and `Dynamic.CompoundAssignmentApplies` and `Dynamic.BitNotAssignmentApplies` at the target's static type. A trait method called by its name takes its arguments left to right, then the method its primary requirement selects at the call's type arguments (`ExpressionFormEvaluates.methodCall`, `MethodSelected`; under typing the selected trait is the call's, `MethodSelected.trait_of_methodProfile`); an operator's and a coercion's method is the selection at none (`OperatorMethodSelected`), and the frontend records none at a call so far. A literal that its type's `fromInteger` makes constructs its value as an integer literal does at a builtin integer type (`fromIntegerLiteralBuiltin`), and at a program's type is the constant its `fromInteger` gave when the program was admitted (`fromIntegerLiteralConstant`, `LiteralConstantsEvaluate`) or, with no constant, runs the `fromInteger` of the implementation of `Int` that its requirement selects (`Dynamic.FromIntegerMethodSelected`) on the literal's signed value as an `integer`, its magnitude negated for a negative spelling (`SignedLiteralDenotes`, `fromIntegerLiteralMethod`). An assembly statement falls through with the heap of `Dynamic.AssemblyExecutes` (`StatementExecutes.assembly`); it is the one rule that changes the heap's EVM state |
| [Fault](../../Solcore/SourceSemantics/Dynamic/Fault.lean) | Faults: `Dynamic.ExpressionFormFaults`, `Dynamic.StatementFaults`, `Dynamic.CallableFaults`, the invalid-operand relations (`Dynamic.WordBinaryOperator`, `Dynamic.AssignmentOperatorBinary`), and a method call's argument, requirement and body faults (`methodCallArguments`, `methodCallRequirement`, `methodCallBody`), and the requirement and body faults of a literal that its type's `fromInteger` makes at run time, one with no constant (`fromIntegerRequirement`, `fromIntegerBody`), and an assembly block that ends the frame, which faults with `SemanticFault.halted` and the heap of `Dynamic.AssemblyHalts` (`StatementFaults.assemblyHalts`) |
| [Control](../../Solcore/SourceSemantics/Dynamic/Control.lean), [Preservation](../../Solcore/SourceSemantics/Dynamic/Preservation.lean) | Control outcomes against static summaries (`TypingControlShape`); the statement `Dynamic.WholeLanguagePreservation`, `Dynamic.SourceRuntimeValid`, and the cases that need no recursion, such as `Dynamic.BinaryPrimitiveApplies.preserves`; both preservation proofs take a method body's certificate at a method profile, for a trait of any number of parameters (`MethodSelected.methodCertificateOfProfile`), and the selected `fromInteger`'s body has its own (`FromIntegerMethodSelected.certificate`) |
| [WholeLanguagePreservation](../../Solcore/SourceSemantics/Dynamic/WholeLanguagePreservation.lean) | One mutual block of private cases (`preserveFormRec`, `preserveBinaryRec`, `preserveStatementRec`, …) and `ProgramWellFormed.wholeLanguagePreservation` |
| [Program](../../Solcore/SourceSemantics/Dynamic/Program.lean) | `Dynamic.ProgramEvaluates`, `Dynamic.ProgramOutcome`, `Dynamic.ProgramEvaluates.preserves` |

### Staging and the frontend

| File | Holds |
| --- | --- |
| [Stage](../../Solcore/SourceSemantics/Staging/Stage.lean), [Classification](../../Solcore/SourceSemantics/Staging/Classification.lean), [Program](../../Solcore/SourceSemantics/Staging/Program.lean) | The stages (`Staging.Stage`: compile-time, runtime, deferred), scope-aware classification (`Staging.FunctionHasStages`), in which a match's binder takes the stage of the written scrutinee it binds (`Staging.MatchCaseStages`), a method call is deferred, its arguments staged (`HasStage.methodCall`), a comptime local's binder takes the compile-time stage unless its initializer is runtime (`Staging.letRequestedStage`), and a literal that its type's `fromInteger` makes is compile-time (`HasStage.fromIntegerLiteral`), whole-program staging (`Staging.ProgramHasStages`). An assembly statement has no stage: `Staging.StatementStages` has no rule for it, and the stage analysis refuses it (`SourceStageAnalysis.Error.assemblyStatement`) |
| [Materialization](../../Solcore/SourceSemantics/Staging/Materialization.lean), [CallGuard](../../Solcore/SourceSemantics/Staging/CallGuard.lean), [CallBoundary](../../Solcore/SourceSemantics/Staging/CallBoundary.lean) | The compile-time evaluation boundary (`Staging.Materializes`) and the stage guards of calls |
| [RecursiveProfile](../../Solcore/SourceSemantics/Staging/RecursiveProfile.lean) | The staged traces that the source-to-Core theorems are stated over: `Staging.Recursive.Expression`, `Staging.Recursive.Statements`, `Staging.Recursive.Applies`, `Staging.Recursive.Registry`. An in-place `~` through mapping indices whose selected leaf is no operand of `~` faults as the Source's `SourcePlaceBitNotFaults.operand` does (`bitNotProjectedOperandFault`), and so does one in a `for` header (`ForItems.projectedBitNotOperandFault`). A constructor whose metadata disagrees with its catalog entry faults as the Source's `constructorMetadata` does (`constructorMetadataFault`). Array forms are staged by `Expression.arrayResult` and `arrayFault`, and element places by `ElementTarget`, which `assignElement`, `bitNotElement` and their header items write through |
| [Erasure](../../Solcore/SourceSemantics/Staging/Erasure.lean), [Preservation](../../Solcore/SourceSemantics/Staging/Preservation.lean) | Staged outcomes project to the dynamic semantics; staged runs preserve heap typing |
| [ProgramCheckingSoundness](../../Solcore/SourceSemantics/ProgramCheckingSoundness.lean), [SourceProgramCheckingSoundness](../../Solcore/SourceSemantics/SourceProgramCheckingSoundness.lean) | What the checker establishes, up to `ProgramWellFormed` |
| [InferenceSoundness](../../Solcore/SourceSemantics/InferenceSoundness.lean), [TraitResolutionSoundness](../../Solcore/SourceSemantics/TraitResolutionSoundness.lean), [SourceStageAnalysisSoundness](../../Solcore/SourceSemantics/SourceStageAnalysisSoundness.lean) | Soundness of inference, trait resolution and stage analysis |
| [CompiledBodies](../../Solcore/SourceSemantics/CompiledBodies.lean) | Validity of every body the actual compiler cached |

### Internal

| Directory | Topic, and the file a new lemma goes to |
| --- | --- |
| [Internal/Substitution](../../Solcore/SourceSemantics/Internal/Substitution) | Substitution preserves typing: `StructuralLaws` (structural and flexible substitution of every static judgment), `TraitLaws` (closed generic bodies and evidence), `Unification` |
| [Internal/Inference](../../Solcore/SourceSemantics/Internal/Inference) | Typing soundness of inference. Finalization: `Soundness`. Expressions: `ExpressionInduction`, `ExpressionDispatch`, `ExpressionCalls`, `ExpressionRetained`, `FieldReads`, `CoercionFitting`. Statements: `StatementDispatch`, `StatementControl`, `StatementResources`, `StatementSequences`. Ledgers: `Ledgers`, `ExpressionLedgers`, `LedgerFamilies`, `LedgerSoundness`. Lets: `LetCertificates`, `GeneralizationBarriers`, `CaptureOrigins`. Rooted typing: `RootedContracts`, `RootedSoundness`, `Subtrees`, `ShapeClosure`, `ExecutableInterfaces` |
| [Internal/Privacy](../../Solcore/SourceSemantics/Internal/Privacy) | Scheme quantifiers stay private: protected variables (`ProtectedVariables`, `ProtectedFrames`, `ProtectedInference`), generalization lifetimes (`Lifetimes`, `LifetimeContinuations`, `LifetimeMatches`, `Active`), the selected route (`SelectedReferences`, `SelectedCalls`, `SelectedInference`) |
| [Internal/Selected](../../Solcore/SourceSemantics/Internal/Selected) | Soundness of the selected route, one file per construct (`Expressions`, `Operators`, `Calls`, `Lets`, `Loops`, `Matches`, `Statements`, …), closed by `ExpressionSoundness` |
| [Internal/Compiled](../../Solcore/SourceSemantics/Internal/Compiled), [Internal/Prepared](../../Solcore/SourceSemantics/Internal/Prepared) | What the compiler's selected bodies and prepared plans keep, from `BodySelection` and `Finalization` to `BodyAssembly` and `Barriers` |
| [Internal/Execution](../../Solcore/SourceSemantics/Internal/Execution) | The call tree of successful inference: `CallGraph`, `CallInputs`, `Reads`, `NodeShapes`, progress, binder retention, generalization events |
| [Internal/Formation](../../Solcore/SourceSemantics/Internal/Formation), [Internal/Checking](../../Solcore/SourceSemantics/Internal/Checking) | Formation under the final substitution (`Normalized*`, `Requirements`, `CoercionTargets`); typing certificates of selected bodies |
| [Staging/Internal](../../Solcore/SourceSemantics/Staging/Internal) | `TraceSize` (the sizes the staged inductions use) and the cases of staged preservation: `SelectedContracts`, `SelectedPreservation`, `FaultCalls`, `FaultStatements`, and `KeptLengths` (no staged step changes an array object's length) |
| [Dynamic/Internal](../../Solcore/SourceSemantics/Dynamic/Internal) | `ControlTransfer`, `PatternCompleteness` |

## Definitions and theorems you build on

Premises matter: several results are conditional on purpose.

| Name | Reading | Used by |
| --- | --- | --- |
| `ProgramWellFormed` | A valid program: signatures, unique and complete definitions, valid bodies | The premise of preservation; the checker theorems conclude it |
| `ProgramWellFormed.wholeLanguagePreservation` | A well-formed program gives `Dynamic.WholeLanguagePreservation`: successful expressions, statement lists and body invocations preserve typing, in structurally instantiated contexts, with the residual inference scope left open | `Internal/Owned` of Core lowering reads its `expression` field |
| `Dynamic.ProgramEvaluates.preserves` | A successful admitted run preserves the instantiated entry body. It says nothing about termination | Tests |
| `Dynamic.AssemblyExecutes.functional`, `Dynamic.AssemblyExecutes.not_halts`, `Dynamic.AssemblyHalts.functional` | An assembly statement has one result heap, does not both run to its end and end the frame, and ends the frame with one reason and one heap. Each uses `Block.run_mono` and nothing else about the Yul evaluator | Determinism of the rules |
| `Dynamic.Heap.Allocates.evm_eq`, `Dynamic.Heap.Writes.evm_eq`, `Dynamic.EnvironmentCopies.evm_eq`, `Dynamic.BindersAllocate.evm_eq`, `Dynamic.ResolvedPlaceWrites.evm_eq` | A heap operation leaves the heap's EVM state as it is. The judgments have no such theorem: an assembly statement changes the state, and a run can reach one through the code a closure value carries | Tests |
| `Dynamic.FunctionStatementsExecute.noEscapedControl` | A complete typed function body cannot leave a `break` or `continue` | `Internal/Owned/BodyReadyState` of Core lowering |
| `Staging.Recursive.Expression`, `Staging.Recursive.Statements`, `Staging.Recursive.Applies` | Staged traces of a finite profile | The statements of Core lowering's theorems |
| `Staging.Recursive.Expression.value_plain`, `Staging.Recursive.Expressions.values_plain` | A staged trace means an ordinary run | Core lowering, tests |
| `Staging.Recursive.SelectedPreservation.expression`, `.statements`, `.applies` | Staged runs preserve heap typing for a registry of selected bodies (`SelectedBodies`), without whole-program validity, and a run that does not fault keeps every array object's length (`KeepsLengths`) | Core lowering's `CellAware`, `Selected` and `Generalized` families |
| `Staging.Recursive.FaultPreservation.expression`, `.statements` | Faulting staged runs preserve heap typing, given `ProgramWellFormed` | — |
| `StructuralSubstitution.BodyHasType.applyParameters`, `FlexibleSubstitution.BodyHasType.applySubstitution`, `Dynamic.FunctionInstantiates.hasType` | Typing survives rigid and flexible substitution; an instantiated body has its substituted type | Inference soundness, preservation |
| `programWellFormed_ofCheckProgram_statements` | Checker success and statement typing of every body give `ProgramWellFormed` | Core lowering's test fixtures build `wellFormed` with it |
| `SourceInferenceSoundness.programWellFormed_ofCheckProgram_inferStatementsFuel_sound`, `programHasStages_ofCheckProgram_and_analysis` | The same from inference, with one premise left open, `SourceInferenceSoundness.InferStatementsFuelSoundness`; with it and a successful stage analysis of every body, the program has stages | — |
| `TraitResolutionSoundness.resolve_success_evidenceValid` | A successful resolution gives evidence that is valid under its givens | `Internal/Callable` of Core lowering |
| `SourceStageAnalysisSoundness.analyzeFunction_success_hasStages_of_wellFormed` | Stage analysis establishes the declarative stages | `Internal/RecursiveNamed` of Core lowering |
| `SourceCompiledActualInitializerBarriers.compile_cached_bodies` | A successful compilation with an artifact gives validity of every cached body. No other premise | `PublicSessions` of Core lowering |
| `CaptureBinders.copiedBinder?` | The copy decision of closures | The native lowering, Core lowering |

[SemanticsBoundary](../../Solcore/Test/SourceSemantics/SemanticsBoundary.lean) names the public
declarations with `example := @…`, so renaming one breaks it on purpose.

## Closures capture by value

solcore-rs issue #120 compares the Rust compiler and Lean on two closure programs. Lean follows
the decision to pass captured variables by value. A closure captures the values its captured
variables have when it is created:

1. a later assignment in the enclosing scope does not reach the closure;
2. an assignment inside the body does not reach the enclosing scope;
3. each call starts again from the creation-time values, so an assignment in the body does not
   carry over to the next call of the same closure;
4. a closure that captures another closure captures that closure value, which keeps its own
   creation-time values.

The Rust compiler's specializer passes captured values as ordinary runtime arguments of the
lifted lambda (`crates/specialize/src/evaluate/closures.rs`), which gives rule 3.
`Tests.SourceCoreExecution` runs #120's two programs and a repeated call: they give 42, 83 and 11,
where shared cells gave 101, 84 and 212.

**Uninitialized locals.** The Rust compiler and Lean's full-source checker report `SC0250` if a
`word` local may be read before assignment, directly or through a closure. In Lean's dynamic
semantics, copying an uninitialized cell into a closure succeeds and leaves the copy uninitialized.
For a non-mapping local, reading either cell before assignment faults
(`Dynamic.ExpressionFormFaults.localUninitialized`). Compiled code reports
`SourceTypedRuntime.RuntimeError.uninitializedLocal` for this fault. An uninitialized mapping
local reads as an empty mapping. An absent entry takes the value type's default
(`Dynamic.DefaultValue`). If the value type has no default, as with a user-defined data type,
reading or writing an absent entry faults (`Dynamic.ProjectionsFaults.indexDefaultUnavailable`).
Compiled code reports `SourceTypedRuntime.RuntimeError.typeMismatch` for a missing default.

**How the semantics does it.** A closure still holds an environment of locations; the copies are
fresh cells.
- `CaptureBinders.copiedBinder? source id` copies a binding when its identifier has exactly one
  declaration among the source's inputs, lambda parameters and `let`, `for` and `match` binders,
  and that declaration is monomorphic. A generalized local (an immutable principal) and a hidden
  match scrutinee (no declaration) are shared. The lowering calls the same function on the same
  source, so no invariant relates the two sides.
- `Dynamic.EnvironmentCopies` gives each copied binding a fresh cell holding an exact copy of its
  cell (`Dynamic.Heap.AllocatesCopy`).
- `ExpressionFormEvaluates.lambda` copies at creation, and
  `StatementExecutes.letInitializedGeneralized` and `ForItemExecutes.letInitializedGeneralized`
  copy once for all instances. `CallableApplies.closure` and `closureUnit` copy again at each call,
  and so do the fault rules `CallableFaults.closureBody` and `closureControlEscape`.
- Copying an exact cell keeps heap typing (`Dynamic.HeapWellTyped.copy`) and lexical agreement
  (`Dynamic.EnvironmentCopies.agrees`). The body sees only per-call copies, so a captured closure
  needs no deeper copy.

[Core lowering](core-lowering.md#closures-by-value) describes the lowering and its proofs.

## Making changes

[Adding a language feature](adding-a-feature.md) follows the shifts through every layer; these are
this area's steps, in order.

### Add a primitive operator

No preservation statement changes: each exhaustive `cases` over operators gains a case, and the
build finds them. The two operands are typed separately (`leftType` and `rightType` in
`BinaryOperatorHasType` and its consumers, down to `preserveBinaryRec`), so operands of different
types, as a shift's value and amount may be, need no new statement either.

1. **Typing**, in [Expressions](../../Solcore/SourceSemantics/Expressions.lean): an operator class
   (such as `ShiftBinaryOperator`), a `BinaryOperatorHasType` constructor (such as `wordShift`),
   and a `BinaryTraitDispatch` row if the operator dispatches to a trait. A compound form goes into
   `WordCompoundAssignmentOperator`, or `FixedCompoundAssignmentOperator` where it takes a
   fixed-width target's type. One whose operand has its own type needs a rule of its own, as
   `SourceAssignmentHasType.shiftCompound` is for `<<=` and `>>=`; the private `compound_preserves`
   then takes the leaf modification's preservation instead of the compound kind.
2. **Evaluation and faults**: `BinaryPrimitiveApplies` and `StrictBinaryOperator` in
   [Primitive](../../Solcore/SourceSemantics/Dynamic/Primitive.lean) (a Word-only operator stays
   out of `IntegerStrictBinaryOperator`), `AssignmentValueApplies` in
   [Evaluation](../../Solcore/SourceSemantics/Dynamic/Evaluation.lean), and `WordBinaryOperator`
   and `AssignmentOperatorBinary` in [Fault](../../Solcore/SourceSemantics/Dynamic/Fault.lean), so
   that a wrong operand faults.
   - An operator whose meaning at a fixed-width integer type differs from Word's also goes into
     `FixedBinaryApplies` and `FixedBinaryOwn`, which `BinaryWordMeaning` excludes, and its panics
     into `FixedBinaryPanics`. `BinaryValueApplies` and `BinaryValuePanics` choose by the left
     operand's static type (`operandType?`). A unary operator has `FixedUnaryApplies`,
     `UnaryWordMeaning` and `UnaryValueApplies`.
   - Compound assignment and in-place `~` choose by the target's static type
     (`CompoundAssignmentApplies`, `AssignmentOperandsPanic`, `BitNotAssignmentApplies`).
3. **Preservation**: `PrimitiveBinaryHasType` and its cases in
   `PrimitiveBinaryHasType.sourceTyping`, `BinaryPrimitiveApplies.preserves`,
   `AssignmentValueApplies.wordCompoundPreserves` and `CompoundAssignmentApplies.preserves`, then
   the binary case of `preserveBinaryRec`. `<<=` and `>>=` take
   `CompoundAssignmentApplies.shiftPreserves`, `bare_write_shift` and `projected_write_shift`. Where
   Word's result would leave a fixed-width type's range, the proof needs the looked-up type to be
   the operand's typed type (`BinaryValueApplies.preserves_checked` and its siblings), which
   `Dynamic.operandType?_of_typing` gives.
4. **Substitution and staging**: `StructuralSubstitution.BinaryOperatorHasType.applyParameters`,
   `BinaryOperatorHasType.result_type_admissible_of_left` and
   `FlexibleSubstitution.BinaryOperatorHasType.applySubstitution` in `StructuralLaws`, with a new
   assignment rule's case in its two assignment recursions; the `operatorTyped` cases of
   `Staging/Preservation` and `Staging/Internal/SelectedPreservation`.
5. **Inference soundness**: `BinaryOperatorInferenceCase`, `binaryBuiltin_hasType`,
   `binaryInteger_hasType`, `inferBinaryOperator_success_case` and
   `inferAssignedValueFuel_success_sound` in `Internal/Inference/Soundness`; then a case each in
   files of `Internal/Inference`, `Internal/Formation`, `Internal/Privacy` and `Internal/Selected`,
   such as `StatementDispatch`, `NormalizedCalls`, `ProtectedFrames` and `Operators`. What waits
   for its type during inference is checked at finalization, so the typing theorems take its fit as
   a premise, which their callers get from `FinalInferenceResources`:

   | What waits | Premise, taken by | From `FinalInferenceResources` |
   | --- | --- | --- |
   | An open compound target | `AssignmentTargetFits`, `inferAssignedValueFuel_success_sound` | `assignment_targets_fit` |
   | An unchecked operator's open literal operand | `uncheckedFits`, the binary typing theorems (case `BinaryOperatorInferenceCase.uncheckedFallback`) | `unchecked_operands_fit` |
   | A shift's value and amount | `shiftFits`, the binary typing theorems (case `BinaryOperatorInferenceCase.shift`) | `shift_operands_fit` |
   | A compound shift's amount | `AssignmentAmountFits`, `inferAssignedValueFuel_success_sound` | `shift_amounts_fit` (`ForItemAmountFits` for `for` headers) |
   | A memory array read's index, and `lidx(a, i)`'s | The index's fit, both typing routes | `array_indexes_fit` (`SourceArrayIndexesFit.of_operatorSite`) |

6. **Core lowering and tests**: see [Core lowering](core-lowering.md#making-changes). Add a
   public-API test with the probe's results, such as `Tests.SourceCoreShiftExecution`, registered
   in [Tests/Main.lean](../../Tests/Main.lean).

### Change an evaluation rule

As for closures by value:

1. Change the success and the fault rules together, in
   [Heap](../../Solcore/SourceSemantics/Dynamic/Heap.lean),
   [Evaluation](../../Solcore/SourceSemantics/Dynamic/Evaluation.lean) and
   [Fault](../../Solcore/SourceSemantics/Dynamic/Fault.lean): `CallableApplies.closure` and
   `CallableFaults.closureBody` take the same copy premise.
2. Add the typing facts the new premises need to `Dynamic/Typing` (`Dynamic.HeapWellTyped.copy`),
   then repair `Dynamic/Preservation` and `WholeLanguagePreservation`. The statement
   `Dynamic.WholeLanguagePreservation` did not change.
3. Mirror the rule in staging. `Staging/RecursiveProfile` reuses the dynamic rules for atomic forms
   (`Staging.Recursive.AtomicForm`, lambdas included), but restates calls, statements and
   generalized lets. Then repair `Staging/Erasure`, `Staging/Internal/TraceSize` and the staged
   preservation cases.
4. Core lowering keeps a sized copy of every dynamic rule in its
   `Internal/Foundations/SourceExecutionSize`. Change it in the same commit.
5. Update the hand-built traces of [Semantics](../../Solcore/Test/SourceSemantics/Semantics.lean).
   Its `Tests.SourceSemanticsCaptureCopies` section computes the copies those traces need.

### Add an expression or statement form

Add the typing rule to `Static` (`ExpressionFormHasRawType` or `StatementHasType`) and the rules to
`ExpressionFormEvaluates` and `ExpressionFormFaults` (or `StatementExecutes` and `StatementFaults`);
then the cases of `WholeLanguagePreservation`, `Dynamic/Control` if the form transfers control,
`Staging/Classification`, the staged profile, the sized copies and the substitution laws. Inference
reads `Syntax.Statement` itself, so a statement form reaches its proofs even if no typed program
keeps it, which is why `unchecked` blocks have no statement form.

### Work in the two large files

[Internal/Inference/Soundness](../../Solcore/SourceSemantics/Internal/Inference/Soundness.lean)
(namespace `SourceInferenceSoundness`) and `Internal/Substitution/StructuralLaws` (namespaces
`StructuralSubstitution`, then `FlexibleSubstitution`) have no `leanmerge` markers: find a proof by
its namespace and name. They cannot be cut, since private helpers declared near the top are used
thousands of lines below. A change to either rebuilds most of `Internal/` and of Core lowering, so
put a lemma that needs no private helper in a topic file that imports the large one, as
`Internal/Inference/StatementResources` imports `Soundness`.

## Pitfalls

- **Validity is never success of a pass.** State a rule as a judgment, and connect a pass to it by
  a theorem, as `SourceProgramCheckingSoundness` and `InferenceSoundness` do.
- **Faults are not derived by negation.** A new success rule whose premises can fail needs its fault
  rules; without them a failing program has no outcome at all.
- **Two files stay low.** The compiler imports `CaptureBinders` and `Staging/Classification`, so an
  import there that reaches the frontend's lowering or stage analysis makes a cycle.
- **A bare `Context` depends on imports.** [Context](../../Solcore/SourceSemantics/Context.lean)
  keeps its own file because lower Core lowering files mean `Core.Context` through `open Core`, and
  `Internal/Execution/Reads` sits below it because its proofs mean
  `Frontend.SourceInference.Context`. An import that reaches `Context` changes what the name means
  in those files.
- **`private` is per file.** Two files may each declare a private helper with the same namespace and
  name, and merging them makes the two clash: drop one copy if the texts are the same, and rename
  one if they differ. `scripts/refactor/leanmerge.py merge` refuses such a merge and, when the texts
  match, names the copy to delete; `leanmerge.py clashes` estimates the clashes beforehand. Such
  pairs are common in `Internal/Inference`, `Internal/Execution`, `Internal/Privacy` and
  `Internal/Formation`.
- **One public theorem, two proofs.** `RecursiveLedgerInvariant.fresh` is proved in
  `ExpressionLedgers` and in `LedgerFamilies`, and `SubtreePreserved.directChild` in
  `Selected/StatementReferences` and in `Selected/Children`. Lean refuses to declare a visible name
  again, so neither file of a pair may import the other; a third may import both, as
  `LedgerSoundness` does.
- **`@[simp]` reaches every importer.** `Internal/Inference/CoercionFitting` stays alone because the
  selected coercion plan lemmas it needs are `simp` lemmas; `Internal/Formation/CoercionTargets`
  stays apart so that a neighbour's `simp` lemmas cannot fire in its proofs; the test
  `IntegerBitNot` stays apart from `Semantics` for the same reason.
- **The umbrella does not reach most of `Internal/`.** `lake build Solcore.SourceSemantics` can pass
  while `Internal/Selected` or `Staging/Preservation` is broken. Build the CoreLowering umbrella, or
  the whole library, before you commit.
- **The compiled route sits above part of Core lowering.** `CompiledBodies`, `Internal/Compiled`,
  `Internal/Prepared` and `Staging/Internal/FaultCalls` import a few `CoreLowering/Internal` files,
  so a change there can break them ([Core lowering](core-lowering.md#pitfalls) lists them).
- **Front files hold proofs.** The front was not split into definitions and laws. Besides the files
  of the main theorems, `Dynamic/Control`, `Graph` and `Dynamic/Typing` hold the most proofs.

## Testing

| File | Covers |
| --- | --- |
| [Semantics](../../Solcore/Test/SourceSemantics/Semantics.lean) | Admission and execution in the source semantics: capture copies, faults, generalized closures, local schemes |
| [SemanticsBoundary](../../Solcore/Test/SourceSemantics/SemanticsBoundary.lean) | The public names, scoped requirements, static validation |
| [SemanticsSubstitution](../../Solcore/Test/SourceSemantics/SemanticsSubstitution.lean) | Rigid substitution through implementation matching, evidence and requirement ledgers |
| [Inference](../../Solcore/Test/SourceSemantics/Inference.lean) | Source inference, the typed IR, closure capture boundaries, mapping defaults |
| [CompiledOrigins](../../Solcore/Test/SourceSemantics/CompiledOrigins.lean) | Origins and owners of compiled calls and templates, recursive stage operations |
| [IntegerBitNot](../../Solcore/Test/SourceSemantics/IntegerBitNot.lean) | Integer bit-not against its lowering |
| [Assembly](../../Solcore/Test/SourceSemantics/Assembly.lean) | The assembly statement's two rules on blocks over storage: a block that runs to its end, one that reverts, and one the Yul evaluator refuses, which has no derivation |
| [Foundations/Execution](../../Solcore/Test/SourceSemantics/CoreLowering/Foundations/Execution.lean) | The public API on closures by value (`captureWorkspace`), shifts and unchecked arithmetic |

Focused checks, from fast to complete ([Tests](tests.md) says how tests run):

```sh
lake build Solcore.SourceSemantics                    # specification, preservation, checker theorems
lake build Solcore.Test.SourceSemantics.Semantics     # hand-built traces
lake build Solcore.SourceSemantics.Staging.Preservation
lake build Solcore.SourceSemantics.CoreLowering       # the rest of Internal/, and every consumer
```

Then run the checks of [Workflow](workflow.md#before-you-commit).
