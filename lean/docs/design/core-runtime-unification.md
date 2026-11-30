# Core runtime unification and semantic preservation

Updated: 2026-11-18.

## Status and scope

- **The first goal is complete.** Native source execution uses Core, and the separate typed-source
  runtime evaluator has been removed.
- **The second goal is incomplete.** No general theorem connects every successfully compiled
  native source body to its independent meaning through the complete public execution pipeline.
- **Differential testing.** The M0–M6 milestones are complete for their documented bounded
  profiles ([differential testing](../guide/differential-testing.md)). Those comparisons exercise
  the pinned Rust dialect against original generated Core and imported Hull; they do not finish
  the native source compiler's preservation theorem.

The [next implementation roadmap](next-implementation-roadmap.md) sets the order of further testing
and proof work. This note replaced the migration progress, API and audit appendices, whose dated
checkpoints are in git history; the API and proof definitions below take precedence over them.

## Original goals

1. Preserve existing runtime behavior while replacing direct typed-source execution with
   compilation to Core and execution by the Core machine.
2. Prove that the actual source-to-Core transformation preserves observable meaning, including
   values, failures, heap effects and retained callable environments, through the public API.

**Separate tasks.** The first goal concerns runtime execution: unifying the native frontend's
comptime evaluator is a separate task. Connecting native source contract members, persistent
storage and external calls to `ContractRuntime` is also separate; current native ABI discovery is
limited to static Word roots. The Rust Hull import path already has broader contract execution
support and its own [proof boundary](hull-meaning-preservation.md).

**The proof target** is a successful selected compilation: the requested roots, their discovered
dependencies and the callable instances actually compiled. Checker acceptance alone does not
guarantee that every declaration in the workspace is executable, and an unrelated unsupported
declaration need not block an executable selected entry. Do not replace this boundary with a
requirement that the entire workspace compiles, or with checker acceptance alone.

## Public runtime API

Import [SourceCompiler](../../Solcore/Frontend/SourceCompiler.lean). It exports the same artifacts,
values, sessions and checkpoints as
[SourceCoreExecution](../../Solcore/Frontend/SourceCoreExecution.lean); it is not another evaluator.

| Operation | Public entry points |
| --- | --- |
| Check and compile selected roots | `compile`, `compileChecked`; `compileEntry` selects the entry point. |
| Open and initialize | `Compiled.open`, `Artifact.bootstrap`, `Bootstrap.resume`. |
| Execute a named root | `Session.start`, `Session.run`. |
| Retain and invoke functions | `Session.named`, `Session.builtin`, `Session.invokePacked`. |
| Resume suspended execution | `Checkpoint.resume`. |
| Observe and restore local state | `Session.snapshot`, `Checkpoint.snapshot`, `Session.restoreSnapshot`. |
| Discover a static Word ABI | `compileStaticWord`, `StaticWordProgram.rootForSelector?`. |

- **Sessions and handles.** Use the session returned by a completed call for later calls. Public
  handles carry artifact and session authority; they are not raw Core references or serializable
  source closures. The API enforces the snapshot and handle restrictions. The
  [execution tests](../../Solcore/Test/SourceSemantics/CoreLowering/Foundations/Execution.lean)
  and [snapshot tests](../../Solcore/Test/SourceSemantics/CoreLowering/Foundations/Snapshots.lean)
  show current usage.
- **Budgets and outcomes.** `RunOptions` separates the budgets of input validation, Core execution
  and output validation. Initialization can also suspend. The public outcomes distinguish
  successful completion, language failure, an out-of-fuel checkpoint and an output export error.
  Exhausted fuel is a resumable resource outcome, not proof of source termination or of a
  successful result. Core fuel and EVM gas are not the same quantity.
- **What runs.** Runtime support includes closures, recursive functions, mapping values, mutable
  locals, compound values and function handles nested in data. Closures capture by value: a closure
  copies its captured locals when it is created and again at each call
  ([closure captures](../guide/source-semantics.md#closures-capture-by-value)). Source mapping
  values here are local language data; they are not an assertion that native contract storage is
  connected to the account-world runtime. Memory arrays, slices and memrefs have no public
  value: a root whose signature holds one is rejected, and a handle whose type holds one is
  issued but not called
  ([decision 5](memory-arrays-slices.md#5-arrays-at-the-public-api)).

## Established proof connections

Core typing and finite execution safety are established separately from source-to-Core meaning
preservation. The independent Source semantics provides the source-side executions; running
translated Core is not its definition. core-lowering's
[module table](../guide/core-lowering.md#front) says what each module of `CoreLowering/` holds.

### The checker connection

The checker connection derives the validity of every ordinary-function and implementation-method
body in the selected compilation cache, later-discovered dependencies included. It follows the
actual inference calls, initializer lifetimes, retained bindings and final substitution.

- `SourceCompiledActualInitializerBarriers.compile_cached_bodies`
  ([CompiledBodies](../../Solcore/SourceSemantics/CompiledBodies.lean)) derives cached-body validity
  from successful compilation and its artifact.
- `SelectedCompilationRawPublicReceipt.of_compile`
  ([PublicSessions](../../Solcore/SourceSemantics/CoreLowering/PublicSessions.lean)) retains the
  actual public compilation and prepared recipe.
- `Receipt.checker_bodies`, `checker_profiled` and `checker_initial_row` connect that receipt to
  body validity and the existing profiled public session. Initializer barriers and body typing are
  derived here rather than supplied independently. `StaticProfile` remains an explicit premise of
  the connections to the profiled public session.

### Profiled public sessions

The profiled public sessions in `PublicSessions` connect supported source bodies to actual
initialization, calls, resumptions and retained histories. The broader proof library covers
individual expression, statement, loop, assignment, mapping and callable connections. Their exact
premises matter: a connected restricted profile does not imply coverage of all compiler-accepted
syntax.

### Accepted bodies: the statement closure

The general accepted-body route starts from the actual compiler receipt of one body invocation,
`ActualBodyInvocation.Index`: a named cache row, a materialized contextual closure, or the body
of a closure that an accepted lambda site of a named row formed (`Index.lambda`, over
`LambdaBody`). In `CellAwareInvocationAcceptedFlow`
([AcceptedStatements](../../Solcore/SourceSemantics/CoreLowering/AcceptedStatements.lean)),
`correct` closes the mixed-cell statement flows by induction over the actual accepted compiler tree
(`AcceptedNamedBodyFlow.Tree`), not over a Source recognizer. Each branch uses the compiler's own
receipts, and fixed-control checker typing supplies the Source facts. `body_preserves` and
`body_reflects` compose it with the actual footer and relate `index.body` to independent Source
execution in both directions, including failures, control transfers and the reached heap.

These theorems keep explicit premises:

- **`ReachedExpressions`** supplies meaning for an expression only where the body's compiler trees
  lower it (`CellAwareInvocationAcceptedInputs.ReachedExpressions`, at `reached`: a child of a
  transparent flow tree of the body, `AcceptedNamedBodyFlow.Tree.Transparent`). The closure, the
  named application, the call entry and a closure's application take it. The meaning of every
  expression the compiler accepted, at every compiler fuel (`Expressions`), implies it
  (`Expressions.reached`), and the expression closure below discharges `Expressions` for named-row
  bodies of a first subset with direct calls and the builtin conversions at any expression
  position.
- **`Covered`** admits returns, final values, discards, `break`/`continue`, blocks, conditionals,
  `while` and `for` loops, monomorphic initialized or uninitialized declarations, and bare,
  projected and element assignments and bit-not updates (an element of a local memory array:
  `a[i] = v`, `a[i] op= v`, `a[i] ~=;`) when the compiler's source is a metadata view of the
  original Source (`LambdaMetadataViews.MetadataView`): the Source itself for a named row, a view
  for a closure's body. It requires a function-mode fallthrough to have Unit result, except
  after a block, a conditional or a match whose branches all return (`ReturnStopped`,
  `MatchReturns`), whose suffix no run reaches and only has to be transparent; and a final
  bare value to have the declared result type. A view keeps the root binders
  (`MetadataView.rootBinder`) but not expression types, so a projected write, in a statement or a
  `for` header, also asks the original Source's route of its root binder
  (`AcceptedProjectedAssignmentRoute.Route`), which has its keys' types.
  - Write heads come from the tree's assignment receipts, the compiler's own key and right-hand
    lowerings and the body's actual assignment policy
    (`ActualBodyInvocation.Index.assignment_policy` and `bitNot_policy`).
  - An element write's head comes from its tree receipt
    (`AcceptedElementAssignmentReceipt.Receipt`, `AcceptedElementBitNotReceipt.Receipt`) and
    its site's token for a root not yet initialized from the reached diagnostics'
    `Ready.element`. Its reflect direction keeps the array's length across the right side by
    the selected bodies, which `correct`, `body_preserves` and `body_reflects` take.
  - `for` headers are closed over the compiler's header items
    (`CellAwareInvocationAcceptedForItems`), with their declarations authenticated by the original
    compilation receipt, and a header's write to one element is closed as a statement's is
    (`ItemsCovered`, `post_correct`, `initial_correct`).
  - Matches are closed along the same view (`CellAwareInvocationAcceptedMatches`), with the
    scrutinee's node type from the original Source.
    `Covered` requires a match receipt's compilation context to be admitted (`Admitted`: the
    checked catalog's initial values, the body's own allocator and definitions extended by the
    indexed layouts). `AcceptedNamedBodyFlow.Tree.refine_matches` refines a tree with every
    match receipt at its match policy's context and states it (`Tree.MatchContexts`).
  - Generalized declarations are closed through `CellAwareInvocationGeneralizedAcceptedAllocation`
    when their initializer is a direct lambda without requirements or coercions and the
    `CellAwareInvocationAcceptedInputs.Generalized` inputs hold: the captured-scope descriptor
    attachment, the residual entry of a contextual invocation (trivial for named rows) and the
    body's diagnostic issuer. For this the closure carries the compiler's statement sites
    (`ActualBodyInvocation.Index.Site`), and it also concludes that every native typing of the
    emitted code has a Word failure component (`CellAwareInvocationAcceptedNative`), which fixes
    the initializer's native type at its language result.
- **Typing.** The caller supplies Core typing of the compiled body, fixed-control checker typing and
  the result projection. For an actual prepared named header,
  `CellAwareInvocationAcceptedNamedHeaders.static_inputs`, in `AcceptedExpressions`, derives all
  three from checker certification and the cached body's Core typing.
- **Other inputs:** the invocation's physical entry state, the original compilation receipt and the
  write inputs (`CellAwareInvocationAcceptedInputs.Writes`). The write inputs are the fault
  interpretation of the body's assignment diagnostic words at its typed assignment occurrences,
  reached place diagnostics and function identity views. The public connection below constructs
  the physical entry state and the write inputs for named rows whose accepted expressions lie in
  the first expression subset.

### The first expression subset

The first expression closure is `CellAwareInvocationAcceptedExpressions`
([AcceptedExpressions](../../Solcore/SourceSemantics/CoreLowering/AcceptedExpressions.lean)).

- **The subset.** `Closed` states it as a predicate on the actual accepted expression receipts:
  every expression the compiler accepts for the body, at any fuel and scope, is a site of the
  subset (`InSubset`). For a named row these sites are `Subset` of
  `CellAwareInvocationAcceptedExpressionTrees`: literals, ordinary local reads, groups, pairs,
  primitive unary and binary operators and conditionals. Each such site has no coercions, has no
  requirements except at an integer literal, is not a generalized initializer and reads no
  generalized binder. A contextual closure admits no site.
- **Its closure.** `closed_of_nodes` derives `Closed` from the body's expression nodes alone, since
  the compiler accepts only expressions it finds in its view. `of_subset` extracts a receipt tree
  from the compiler's own acceptance, and `CellAwareInvocationAcceptedExpressionBounds` closes it by
  structural recursion over the existing invocation-family heads. No expression or body execution
  law is an input.
- **The body theorems.** `expressions` turns `Closed` into `Expressions` at every budget. The
  module's `body_preserves` and `body_reflects` are then the whole-body theorems above without the
  `Expressions` premise. In its place they take `Closed`, `Reads` (the fault interpretation of the
  body's uninitialized-read diagnostic words) and selected-body typing of the staged registry
  (`SelectedBodies`); the registry extension comes from `Writes`. Their other premises are
  unchanged.
- **Outside the subset.** Direct calls do not fit this structural recursion, because their staged
  trace runs the callee body; they need the shared size induction across bodies, below. Indirect,
  builtin and method calls, indices, longer tuples, constructors, builtin references, generalized
  reads, lambdas and coercions are also outside the subset.

### Direct calls

Direct calls are in [AcceptedCalls](../../Solcore/SourceSemantics/CoreLowering/AcceptedCalls.lean).

- **The head.** `CellAwareInvocationAcceptedDirectCalls` works at a site with the actual compiler
  receipt, call authority and evidence (the plain-heap family's `Receipt`, `Port` and
  `EvidenceAt`). Its `preserves` and `reflects` close the argument vector, read the issued global
  cell and restore the caller carrier; argument faults stop before the read.
- **Its input.** Applying the selected closure is an explicit input below the grade of the call.
  `PreservesBelow` and `ReflectsBelow` of the callee header state that applying its issued closure
  from a reached caller pool enters the callee, runs it and restores the same pool over accepted
  cells, with the Source application at its own grade. The pool comes with its physical capture
  and cache, stable rows and argument rows.
- **The protocol.** The caller carrier must retain every ordinary global slot (`Globals`), and
  every reached caller the physical cache. The physical canonical protocol does both, with the cell
  producer of `CellAwareInvocationAcceptedGlobalSlots`. The accepted flow and the derived write
  inputs are generic in the protocol, so accepted bodies can run on it. The head also uses
  `ProgramWellFormed`, which the public named support does not carry.
- **Named application.** `CellAwareInvocationAcceptedNamedApplication` derives the head's input
  from the callee's own accepted body. From the receipts of the public named root, its `preserves`
  and `reflects` prove `PreservesAt` and `ReflectsAt` of a named row's header. The only expression
  input is the meaning of the body's accepted expressions below the grade on the slot-retaining
  protocol, for every owner key with physical locations. For reflection the callee's registry
  scope is a row receipt, as at the public root.
- **The entry.** `CellAwareInvocationAcceptedNamedEntry` is `CellAwareNamedEntry.prepare_selected`
  over any instance model of the caller's cells. It also returns the parameter spine, and it
  inverts a sized native completion into a strictly smaller body completion through a sized prefix
  agreement (`SizedAgreement`).
- **Closed callees.** `expressions_closed` discharges the expression input when every accepted
  expression of the callee lies in the closed subset, so `preserves_closed` and `reflects_closed`
  give the input for such a callee at every grade without the induction.

### Direct calls at expression roots

- **The extended subset.** `CellAwareInvocationAcceptedCallTrees` adds direct calls to the first
  subset (`CallSubset`) when four conditions hold:
  - the call's arguments are first-subset sites;
  - its node has no coercions or requirements;
  - its declaration is monomorphic and the calling row has no evidence assumptions (`DirectSite`,
    whose policy lemmas are in `CellAwareInvocationAcceptedDirectSites`);
  - the family admits its instantiation.
- **The receipt tree.** The tree (`CallTree`) keeps the compiler's direct-call receipt, the
  authority (`Port`) of the selected header and the subset receipt trees of the arguments, and
  `of_call_subset` extracts it from the compiler's acceptance. On a compiled row,
  `CellAwareInvocationAcceptedCallSubsetCheck.nodes?` checks the extended roots and `closedCalls`
  gives `ClosedCalls`. The call authority of the body's receipts is an input (`Ports`).
- **The closure.** `CellAwareInvocationAcceptedCallBounds` closes the tree: subset roots use the
  existing bounds, and calls use the direct-call head. `CellAwareInvocationAcceptedCallExpressions`
  turns `ClosedCalls` into `Expressions` on the slot-retaining protocol, given the application of
  every admitted callee below the budget.
- **Families.** `CellAwareInvocationAcceptedCallFamily` closes a family. If every catalog header
  with an admitted instantiation has the receipts of such a row (`Row`), one strong induction on
  the grade gives `Expressions` for every family body, and its `preserves` and `reflects` give the
  application of every admitted header at every grade.
  `CellAwareInvocationAcceptedNestedTrees.Nested` closes the subset's forms and direct calls under
  one another, so a call may also be an operand, a branch, a pair element or another call's
  argument; the family takes rows whose accepted expressions are nested sites (`ClosedNested`).
  The builtin conversions are nested sites too, with the dirty-integer revert's token law as an
  instance argument (`CellAwareInvocationAcceptedConversionFaults.DirtyToken`). So are mapping
  indices (`Nested.index`), whose key equality and missing-default fault the family derives from
  the callable profile and the row's issuer, and references to builtin closures and calls of
  them (`Nested.builtinValue`, `Nested.builtin`), with the function model's inclusion of the
  builtin values, which the family derives from the callable profile. So are tuples of more
  than two elements (`Nested.tuple`), as compiler sites of their own (`TupleSite`), since the
  first subset's sites stop at pairs, and constructor applications (`Nested.constructor`), as
  compiler sites whose parameter substitution is closed (`ConstructorSite`). So are the memory
  array forms (`Nested.array`, over `ArraySite`), `lidx(a, i)` among them wherever it stands,
  and a load or a store through a `lidx` made on the spot (`Nested.memrefLoad`,
  `Nested.memrefStore`, over `MemrefSite`). So are a named function used as a value
  (`Nested.namedValue`, over `ValueSite`), whose header's port is an input like a direct call's
  (`valuePorts`, from the same complete inventory; a row with no reference edge in the plan,
  `NamedValuesOf`, asks nothing), and an uncoerced indirect call (`Nested.indirect`, over
  `IndirectSite`). An indirect site carries three whole-program facts: the family admits every
  planned instantiation (`CoversPlan`), the callable table records no lambda (`NoLambdas`) or
  the site's regime holds (`IndirectRegime`), and every planned contract has runtime parameters
  and an unstaged result (`RuntimeContracts`). The route without lambdas has the regime
  `IndirectRegime.main`, which holds nothing, so it asks `NoLambdas`; `lambdaRegime` is the
  regime for rows that form lambdas, and holds when no binding of the local inventory has an
  instance (`InstancesEmpty`). Its heads (`AcceptedIndirectCalls`) take the callee's
  application as an input, which the family gives at the root model: a builtin applies as a
  packed builtin, a named function as its header's direct-call application, and a closure
  that an accepted lambda site formed through its body's meaning below the grade
  (`CellAwareInvocationAcceptedLambdaLeaves.preserves_closure`, `reflects_closure`); under
  `NoLambdas` no closure is a function value.
- **Authority.** `CellAwareInvocationAcceptedCallAuthority` derives `Ports` from a complete
  inventory: a call receipt's global slot names an indexed function, and the inventory's header for
  that index gives the `Port`. `CellAwareNamedValuePorts.ports` derives `ValuePorts` from the
  same inventory.
- **The function model.** The root model (`CellAwarePhysicalFunctionOrigins.FunctionOrigins`) has
  a leaf for a closure that an accepted lambda site formed (`FunctionOrigins.accepted`), and its
  `ordinary` leaf holds only retained globals and builtins (`notClosure`), so a closure an older
  route formed is not represented at the root model. Nothing reachable is lost: the public
  start's heap and data arguments are built at the root model by producers generic in the
  function model. The accepted leaf keeps
  the closure's captures, its actual code and history, the creation frame paired with its
  Source, the captured slots (its owner's frame reference and the global cells at their
  physical locations) and the accepted receipt of its code (`AcceptedCode`): the row's header
  and compilation, the named policy and body lowerer, the row's context, empty substitution,
  Source and reason words, unique nodes, runtime parameters and result, copied captures,
  monomorphic context locals, the row's ledger, the creation scope's declarations, the row's
  issued diagnostics (their base and places, and the issued reason words), the row's header
  among the model's headers (`member`), the creation scope's copied binders (`copiedScope`),
  and the code's administrative context, the row's native prefix (`prefixContext`). Each
  field is proved where the closure is formed, so no leaf admits an erased closure. No
  theorem's text changed with the leaf. A theorem that takes a represented value, heap or step
  now covers such a closure, and one that concludes representation concludes it under the
  model with that leaf.
- **Closures at named rows.** `AcceptedLambdaFormation` forms the leaf at a lambda site and
  gives the site its heads, and `AcceptedLambdaApplication` applies such a closure in both
  directions: its body runs at its own index (`ActualBodyInvocation.Index.lambda`) through the
  statement flow's `correct`. `CellAwareInvocationPhysical.Physical` also keeps the frame's
  metadata at the invocation's own Source (`frameSource`) and the row's packed argument bundle
  just past the scope (`bundle`, at `ActualBodyInvocation.Index.parameterType`); each builder
  proves both. The accepted route takes a lambda only where every local in its scope is a
  copied binder, one declared once and monomorphically, and no two share an identifier, so
  that no generalized local and no match scrutinee is in scope; closures that capture
  generalized locals wait for the unit that connects generalized declarations. A named row's
  lambdas are checked as a whole (`CellAwareInvocationAcceptedLambdaChecks`): every declared
  binder of the row is copied, the row has no `match` statement, and no lambda stands in a
  condition, a scrutinee, a loop item or a key, or inside a lambda body; every lambda body has
  the closure-body shape. At such a row a lambda's scope holds only copied binders and its code
  is typed (`Tree.lambda_scopes`, `Tree.lambda_typed`). A second set of whole-row checks
  (`WholeArms`) asks instead that no lambda stand in a match arm or a match's default body
  (`ArmFree`), so that a row with a match comes in when its lambdas stand outside the arms. The
  reached bounds, the lambda rows and the family have versions over those checks
  (`LambdaRowArms`, `reached_of_lambda_family_arms`), from which the first versions follow.
  A third set (`WholeNested`) keeps `WholeArms` but lets a lambda stand inside a lambda body,
  so that a closure body may form closures. Its versions (`LambdaRowNested`,
  `reached_of_lambda_family_nested`) give the second set's.
  A named row whose accepted expressions
  are nested call sites or lambda sites, and whose lambdas pass the row's checks, has the
  meaning of its reached expressions
  (`CellAwareInvocationAcceptedNestedExpressions.reached_expressions`): a lambda child comes in
  through the accepted formation, with its scope's copies, its code's typing and its distinct
  scope, which the lambda body hook gives. A family of such rows (`CallFamily.LambdaRow`, which
  checks every expression node of the row's Source, and which every `Row` gives with its nested
  sweep) supplies the call roots' reached twins
  (`CellAwarePublicAcceptedCallRoot.reached_of_family`, `preserves_root_selected_reached` and
  the others), from which the existing roots follow. Such a family applies its closures through
  an indirect call (`AcceptedLambdaCalls`): where no binding of the local inventory has an
  instance, a closure value of the root model is one an accepted lambda site formed, and it
  applies through its body's meaning below the grade. The nested bounds take their applications
  below their grade (`PreservedBelow`, `ReflectedBelow`), so one strong induction over the
  grade gives the indirect sites' input and the bodies' reached expressions together
  (`CallFamily.lambda_applications`, `reached_lambda`). Its root is
  `CellAwarePublicAcceptedCallRoot.reached_of_lambda_family`, which gives the call roots'
  reached twins their input for such a family under `CoversPlan` and `InstancesEmpty`; the
  third accepted fixture instantiates it.
- **The public root.** `CellAwareInvocationAcceptedCallEntry` is the body-trace counterpart of the
  row lemma in both directions (`preserves_selected`, `reflects_selected`), packaged as the root's
  `NamedResultAt` with the restored caller's post-admission. In
  [AcceptedPublicRoots](../../Solcore/SourceSemantics/CoreLowering/AcceptedPublicRoots.lean),
  `CellAwarePublicAcceptedCallRoot` relates a call-containing row to the unchanged public root in
  both directions (`checkpoint_has_sufficient_fuel_selected`, `checkpoint_reflects_selected`), and
  `CellAwarePublicAcceptedCallForward.first_value_selected` takes a returning trace to a successful
  public resumption, and `first_fault_selected` takes a faulting trace to a failed one whose token
  represents the fault. The body runs on the slot-retaining protocol from the root's physical cache
  and capture. Its expression meaning is an input, which `expressions_of_family` gives at every
  grade from the row's extended roots, its call authority and a family of callee rows.
  A later public call of a session has the call roots too: the `_reached` twins have variants
  at heaps represented in the accepted cell model (`preserves_root_selected_reached_accepted`
  and the other three), from which the twins follow.
  `CellAwarePublicAcceptedCallForward.after_value_selected_reached` and
  `after_fault_selected_reached` take the history an earlier call left and give the next
  resumption's result and the history after it, through
  `CellAwarePublicNamedOutput.after_success` and `CellAwarePublicNamedFailure.after_failure`, so
  calls chain on one session.

### The public connection of the subset

`CellAwareInvocationAcceptedNamedInvocation`, in `AcceptedExpressions`, connects the first subset at
a named row.

- **Diagnostics.** Its `reads` derives `Reads` from the retained diagnostic issuer and the public
  fault receiver, and its `writes` derives `Writes` from the issued compilation, its prepared
  assignment table and the public receiver, as the older named family's diagnostics do. The
  registry extension is the receiver's own.
- **Where `Writes` asks.** `Writes` asks for the operand and unary words only at the typed
  assignment occurrences of the Source, as for the reached place diagnostics. An input over every
  site would have no instance with the actual fault relation: a site without a table entry yields
  the zero word for both kinds of fault, and the receiving table cannot decode one word as both.
- **The row.** `preserves_selected` and `reflects_selected` run the actual named parameter entry
  (`CellAwareNamedEntry.prepare_selected`), build from it the physical entry state of the row's own
  accepted-body index, whose parameters are monomorphic, apply the subset's body theorems and
  restore the saved physical caller. The caller's heap is the older family's profiled instance
  model, which `cell_of_profiled` embeds in the accepted instance model with the trivial
  attachment, and the results are stated in that model.
- **The public root.** At an actual prepared header, `CellAwarePublicAcceptedNamedRoot`, in
  `AcceptedPublicRoots`, derives the static inputs, the issuer, the issued tables and the prepared
  assignment table from the public diagnostic receipt. Its
  `checkpoint_has_sufficient_fuel_selected` and `checkpoint_reflects_selected` relate a staged
  Source trace of the body to the native completion of the actual public start in both directions,
  through the unchanged public root. `CellAwarePublicAcceptedNamedForward.first_value_selected`
  takes a staged trace that returns a value to a successful public resumption
  (`SourceCoreExecution.Checkpoint.ResumeAt`), which carries the exported value and the physical
  history of the returned session.

These public theorems keep as explicit premises `Closed`, the accepted body receipt and its
`Covered`, the original compilation receipt, the root, start and caller-state receipts that the
older public root takes, and a staged Source trace. The trivial attachment does not satisfy
`Generalized`, so generalized declarations are not connected. The reached heap and history are in
the accepted instance model, and no continuation theorem consumes them, so later public calls do not
yet chain from them.

### Premises at an actual program

Each premise of the public theorems above, and the staged trace, can be produced at an actual
program.

- **The subset check.** `CellAwareInvocationAcceptedSubsetCheck`, in `AcceptedExpressions`: its
  `nodes?` reads a row's Source nodes and the prepared local inventory and returns a proof that
  every expression node is a `Subset` site. A site depends on its row only through the row's key,
  so `transport` moves the proof to every row with that key, and `closed` turns it into `Closed`.
- **The body shape.** `Shape`, in `CellAwareInvocationAcceptedBodyShape`
  ([AcceptedShapes](../../Solcore/SourceSemantics/CoreLowering/AcceptedShapes.lean)), recognizes on
  the Source statement lists of value and unit returns, monomorphic declarations, bare assignments
  that the compiler refines (`Assignable`), bare in-place `~` that it refines
  (`BitNotAssignable`), assignments and in-place `~` through mapping indices that it refines
  (`ProjectedAssignable`, `ProjectedBitNotAssignable`), assignments and in-place `~` at one
  element of a local array (`ElementAssignable`, `ElementBitNotAssignable`), expression
  statements, blocks,
  conditionals, matches whose arms and default are branch bodies (`Shape.matched`), `while` and
  `for` loops, `break` and `continue`, and a function body's final value whose node has the
  declared result type (`Shape.tail`), with every expression and key in a given predicate. A
  `for` header is a vector of the same declarations, expression items, refined writes and
  writes to one element of a local array (`ItemsShape`, checked by `itemsWith?`). A list that
  may end without returning is a branch or block body, belongs to a Unit function, or ends
  right after a block, a conditional or a match whose branches all return. `covered` shows
  that every refined accepted tree of such a list whose
  match receipts are at admitted contexts (`Tree.MatchContexts`) is covered. At a match it
  gives the receipt's admitted context, the original Source view, and the covered branches and
  suffix. A refined tree keeps the unrefined assignment branch only for writes that are neither
  `ValueAssignable` nor `ElementAssignable`, and the unrefined `~=` branch only for those that
  are neither `UnaryAssignable` nor `ElementBitNotAssignable`; a `for` header keeps an element
  write unrefined, which `items_covered` covers.
  It also covers the loop trees and their headers, and refutes the header boundary, which no
  header reaches. `shape?` checks a shape with subset-site expressions on an actually compiled
  row.
- **The receipts.** `CellAwarePublicAcceptedNamedRoot.refined_body` refines the actual body receipt
  at a prepared header with the header's own assignment, bit-not and match policies.
  The refined tree also records that every match receipt is at a context that
  `CellAwareInvocationAcceptedMatches.Admitted` admits for the header's own index
  (`Tree.MatchContexts`): the header's match context, with the checked catalog's initial values,
  the header's own allocator and the indexed layouts' definitions.
  `CellAwarePublicAcceptedNamedRoot.compilation_receipts` derives the original compilation receipt
  from the checked program, its public compilation and the issued recipe.
- **Lifting**, also in `AcceptedShapes`. `CellAwareInvocationAcceptedSourceLifting.expression_value`
  stages every value execution of a subset expression, by structural induction on `Subset` with no
  typing or state input. `CellAwareInvocationAcceptedStatementLifting.statements` stages every
  ordinary execution of a shaped list whose expressions are subset sites, in both compiler modes,
  by structural induction on `Shape`. A loop's iterations lift by strong induction on the size of
  their Source derivation, and its header items by induction on `ItemsShape`. Every control
  outcome is carried unchanged, with the context, environment and heap of the original execution,
  and `body` gives the sized staged trace of a function body.
- **Lifting with calls.** `CellAwareInvocationAcceptedCallLifting`
  ([AcceptedCallLifting](../../Solcore/SourceSemantics/CoreLowering/AcceptedCallLifting.lean))
  lifts original executions of bodies whose expressions are extended roots (`CallSubset`), over
  sized derivations (`CellAwareInvocationAcceptedSizedLifting.statements`). At a direct call the
  callee body's derivation is smaller than the call's, so `bodies` lifts every admitted callee's
  body by one strong induction on the size, and `body` gives the sized staged trace of a
  call-containing function body. The admitted callees' static receipts are a premise (`Callees`).
  An assignment through mapping indices lifts to the staged `assignProjected`, with its keys and
  `ProjectedTarget.Snapshot` from the Source's place resolution (`projected_target`), and each of
  its faults to the staged rule at the same point. An in-place `~` through mapping indices lifts
  the same way to `bitNotProjected`, and an invalid operand at its selected leaf to
  `bitNotProjectedOperandFault`, which the lowering heads refute from the heap representation. A
  call of a builtin closure lifts to the staged `builtinApplied` and `builtinArgumentsFault`, and a
  reference to one to the staged atomic value. A tuple lifts to the staged `tupleValue` and
  `tupleFault`, and a constructor application to `constructorValue`, `constructorFault` and
  `constructorMetadataFault`. The last mirrors the Source's constructor metadata fault, and the
  constructor heads refute it from the metadata's validity. A match lifts to the staged `Match`
  from its scrutinee's and its selected body's liftings, a selected arm or default being one
  of the match's own (`selected_body`). The liftings carry the functions a Source state stores
  (`CellAwareInvocationAcceptedStoredFunctions`): every function value in the starting state is
  a builtin, a named function at an instantiation the plan records with an empty dictionary, or
  a stored closure, one with its registry scope, a supported body and runtime parameters and
  result (`StoredClosure`); and no cell holds a generalized closure. A data-only start meets
  it, and every supported form keeps it. A stored closure is applied at an indirect call
  through the guard of its own contract, and its body is lifted in the same induction as the
  callees'. Under its guard only a family with an indirect call asks it (`FamilyIndirect`).
  An indirect call lifts to the staged `applied`: its guard accepts through the scope's ledger
  frame and the plan's runtime contract (`IndirectFacts`, discharged at the stages registry by
  `ClosuresFramed.stages` and `Aligned.of_wellFormed`), a builtin callee applies as a builtin
  and a named callee through its body's lifting.
- **Fault lifting.** `CellAwareInvocationAcceptedFaultLifting`, in the same file, lifts the
  original fault executions of the same bodies with the same reason and heap (`body_fault`). The
  staged traces express every reason but a type mismatch and a missing declaration
  (`Expressible`). The direct calls must have plain callee nodes (`CalleesPlain`, a finite
  check), because the Source's fault rule after a call's arguments does not record its callee.
  A loop's condition, body, header items and later iterations fault as the staged loop rules do.
  It takes families without an indirect site: `CalleesPlain` also excludes an indirect call.
  The staged guard pairs a named value's contract parameters with the call's arguments, and the
  lifting carries no Source typing to give a stored value's arity. So an indirect row has its
  values in both directions, and its faults from a Core run back to the Source only.

### Instances

- **One named row.** The tick test in
  [Generalized/Export](../../Solcore/Test/SourceSemantics/CoreLowering/Generalized/Export.lean),
  merged there from `Solcore.Test.SourceCoreGeneralizedExportAcceptedTick`, compiles the existing
  three-function GeneralizedExport program at runtime and takes its `tick` row, whose body returns
  its Bool parameter. Its `accepted_tick` meets every premise of `first_value_selected`,
  `checkpoint_has_sufficient_fuel_selected` and `checkpoint_reflects_selected` at the row's first
  public call, with the existing start receipts.
  The premises come from the runtime subset and shape checks, the refined body receipt and its
  coverage, the compilation receipts and the trace of the row's independent Source execution
  lifted through the shape. Program support comes from the compiler's receipts
  (`SelectedCompilationNamedSupport.Support.of_receipts`): the program's check, its compilation,
  the prepared public recipe and the method ranges, which the fixture takes from its complete
  inventory; no `StaticProfile` enters. The runtime harness checks the subset and
  the shape, builds this kernel-checked plan for both inputs and resumes the actual call. The
  instance exercises one ordinary local read under a returning first statement; the theorems it
  uses are general over the subset and the shape.
- **One call.** The test
  [Accepted/OneCall](../../Solcore/Test/SourceSemantics/CoreLowering/Accepted/OneCall.lean) compiles
  a seventeen-function program at runtime: `identity` returns its `word` parameter, `relay` returns
  `identity(value)`, `twice` returns `identity(identity(value))`, `narrow` returns `uint8(value)`,
  `roundTrip` returns `Typedef.rep(uint8(value))`, `doubled`, `shifted` and `flipped` update a
  `uint8` local in place with `+=`, `<<=` and `~`, `tailed` ends in `identity(value)` as its final
  value, `stored` assigns its parameter at `table[value]` of a local mapping and returns
  `table[value]`, `inverted` complements `table[value]` in place and returns it, `summed` returns
  `integerAdd(wordToInteger(value), wordToInteger(value))`, an integer, `zeroed` returns
  `iszero(value)` with `iszero` imported from `std.opcodes`, `broken` runs
  `while (true) { break; }`, and `counted` runs
  `for (let go: bool = true; go; go = false) { continue; }`, each before it returns its
  parameter, `tripled` returns `(value, value, value)`, and `boxed` returns `.Item(value)` of the
  program's enum `Box`. Its `accepted_call` meets every premise of
  `CellAwarePublicAcceptedCallForward.first_value_selected`,
  `CellAwarePublicAcceptedCallRoot.checkpoint_has_sufficient_fuel_selected` and
  `checkpoint_reflects_selected` at the first public calls of `relay`, `tailed`, `zeroed`, `broken`
  and `counted`, at `twice`'s, where the inner call's result is the outer call's argument, and at
  `narrow`'s and
  `roundTrip`'s at a canonical word. At `stored` and `inverted`, `accepted_call_with_locals` meets
  them with a Source execution that ends in the local's context, and at `summed`, `tripled` and
  `boxed`, `accepted_call_returning` with one that returns an integer, a triple and a
  constructed value. At a dirty word,
  `accepted_reflection` meets the reflection's premises at `narrow` and `roundTrip`, and the call
  fails with the dirty-integer reason. At the
  faulting words of `narrow`, `doubled`, `shifted` and `flipped`, `accepted_failure` lifts the
  row's original Source fault and meets every premise of `first_fault_selected`: the actual call
  fails with the token of the Source fault, the dirty-integer reason or `0x11` from `doubled`'s
  checked `+=`. The fixture
  [Accepted/Fixture](../../Solcore/Test/SourceSemantics/CoreLowering/Accepted/Fixture.lean) builds
  the family rows and the callees' receipts from runtime checks of every cache row and a complete
  inventory (`WholeInventory.family_row`, `WholeInventory.callees`), and the staged trace is lifted
  from `relay`'s original execution. A call's callee is an expression node of its own: the check
  admits it as a declaration reference with no plan reference edge, which the named compiler cannot
  lower on its own (`CellAwareInvocationAcceptedCallSubsetCheck.reference_rejected`).
- **Indirect calls.** The test
  [Accepted/Indirect](../../Solcore/Test/SourceSemantics/CoreLowering/Accepted/Indirect.lean)
  compiles a second program, whose family admits every planned instantiation. `viaLocal` reads
  the named function `identity` from a local, `let f: function(word) returns (word) = identity;`,
  and returns `f(value)`; `viaBuiltin` reads the word opcode `add` of `std.opcodes` from a local
  and returns `plus(value, value)`. Each has the call root's theorems in both directions from
  its original Source execution (`accepted_call`, `accepted_reflection`). The rows hold for
  programs without a lambda in any planned source and whose planned functions all have runtime
  parameters and a runtime result (`RuntimeContracts`): a function returning `integer`, a
  comptime-only type, excludes the program. Rows that form lambdas take `lambdaRegime` instead,
  which asks `InstancesEmpty` in place of the lambda premise (`Accepted/Closures`, below);
  `RuntimeContracts` would narrow to the callee's type once the lifting carries Source typing.
- **Closures.** The test
  [Accepted/Closures](../../Solcore/Test/SourceSemantics/CoreLowering/Accepted/Closures.lean)
  compiles a third program, whose rows form lambdas that capture an input and apply them
  through local function values: `bumped` binds
  `lam(item: word) -> word { seed += item; return seed; }` to a local `f` and returns
  `f(seed)`, and `twice` binds `lam(item: word) -> word { return item + value; }` to `add` and
  returns `add(add(value))`. Its rows pass the lambda check at `lambdaRegime`, and each has the
  call root's reached twins in both directions at the root's own staged scope, through
  `reached_of_lambda_family`, at 0, 7 and 2^256 - 1 (`accepted_closure`). The reflection's
  staged trace drives the sufficiency theorem, so no Source execution is lifted
  (`AcceptedClosure.round_trip`). Its per-site report of the lambda check refuses a lambda in a
  match arm, whose scope holds the hidden scrutinee.
- **Matched closures.** The test
  [MatchedClosures](../../Solcore/Test/SourceSemantics/CoreLowering/Accepted/MatchedClosures.lean)
  compiles `matched`, which binds a lambda that captures its input and applies it in a match
  arm, `match (value) { case copy { return add(copy); } }`, before it returns. The row fails the
  first checks and passes the arm-free ones, and has the call root's reached twins in both
  directions at 0, 7 and 2^256 - 1, through `reached_of_lambda_family_arms`. Its counts show
  `armed`, whose lambda stands in an arm, refused by both.
- **Closure factories.** The test
  [Factories](../../Solcore/Test/SourceSemantics/CoreLowering/Accepted/Factories.lean)
  compiles `make`, which returns a lambda over its parameter, and `made` and `within`, which
  apply that closure from a row and from inside a lambda body. Every row passes the first
  checks, and `made` and `within` have the call root's reached twins in both directions at
  0, 7 and 2^256 - 1 through `reached_of_lambda_family`: a closure formed in one row is
  applied in another, through an indirect call.
- **Closures formed in closure bodies.** The test
  [NestedClosures](../../Solcore/Test/SourceSemantics/CoreLowering/Accepted/NestedClosures.lean)
  compiles `curried`, a lambda that returns a lambda over its parameter and is applied twice,
  and `nested`, whose lambda body forms and applies a closure of its own. Both fail the first
  and the arm-free checks and pass the third set, and have the call root's reached twins in
  both directions at 0, 7 and 2^256 - 1 through `reached_of_lambda_family_nested`.
- **A richer instance.** The test
  [Richer](../../Solcore/Test/SourceSemantics/CoreLowering/Accepted/Richer.lean) compiles
  `mixed`, whose body has declarations, plain assignments, an if/else, `+`, `*`, `<` and `-` on
  words and a pair it returns. It has the call root's reached twins in both directions at 0, 1,
  2, 7 and 2^256 - 1, taking both branches, through `reached_of_lambda_family`, and no Source
  execution is lifted.
- **Chained calls.** The test
  [Accepted/Chained](../../Solcore/Test/SourceSemantics/CoreLowering/Accepted/Chained.lean)
  calls `relay(7)` on a fresh session and then `twice(2^256 - 1)`, `relay(0)` and the faulting
  `narrow(256)`, each on the session the call before it returned. Each later call has the
  forward theorems at every staged trace and the reflection at every native completion, from
  the state the earlier calls left, and no Source execution is lifted.

## Remaining work for the second goal

`StaticProfile` deliberately recognizes a strict subset. Successful compilation cannot imply it for
every accepted program. Complete the general body proof from actual named and contextual compiler
receipts, rather than widening a recognizer until it appears universal or assuming a body-execution
law.

On the accepted-body route above, the next connected steps are:

- **Close the remaining compiler branches in `Covered`.**
  - Derive the lambda shape of generalized initializers from the compiler's initializer receipt.
  - Derive the `Generalized` issuer at actual headers from the public diagnostic receipt, as
    `CellAwareNamedDiagnosticIssuer.of_prepared` does.
  - Recognize in `Shape` a nonempty suffix after a block, a conditional or a match whose
    branches all return; `Covered` already admits it, as the flows take the prefix's stopping
    (`GenericLexicalStatements.Stopped`, or `CellAwareInvocationMatchSequences.NoFallthrough`
    from `match_control`) in place of the suffix's bounds.
- **Extend the expression closure beyond its first subset**, over the same actual accepted
  expression compiler.
  - Direct calls, the builtin conversions, mapping indices, builtin closures with their calls,
    tuples beyond pairs and constructor applications at any expression position are closed over
    families of rows, with call authority from a complete inventory. They are connected at the
    public root in both directions, original
    traces of call-containing bodies are lifted, and a program with a call, a nested call, a
    conversion, `Typedef.rep` of a conversion, an index read after a write through the same
    index, a call of an integer closure, a call of an imported opcode, a triple and a constructor
    application instantiates both directions.
  - The memory array forms, named functions as values and uncoerced indirect calls are nested
    sites too, and closures formed at named rows are applied through indirect calls
    (`Accepted/Closures`). Next come methods, generalized reads and coercions.
  - Expressions of contextual closures need the relation between the compiler view and the Source
    that their writes and matches also need.
- **Strengthen the named-row public connection.**
  - Extend the shape, its coverage and the lifting to the statement forms it does not have yet,
    such as a write to a nested element or through a field.
  - Take program well-formedness from the compiler receipt rather than from an observation of
    the program's typings; support already comes from the receipts (`Support.of_receipts`).

The final connection must:

- Preserve independently instantiated Source metadata, generalized local closures, captured
  environments and the actual reached heap.
- Assemble expression, statement and loop simulations for complete accepted bodies, including
  calls, control transfers and failure paths.
- Compose specialization, evidence handling, staging and lowering without substituting a previously
  transformed program for the original Source meaning.
- Derive initialization, argument, heap and callable-history conditions from the actual public
  compiler, bootstrap and call receipts, and carry them through repeated resumptions and later
  calls.
- Relate completed values, language failures and export behavior under the stated validation
  budgets. State finite-execution and termination premises explicitly; fuel exhaustion must not
  disguise a missing preservation case.

End each extension in a consumer of the real public API. Isolated helper lemmas, declaration counts
and runtime test counts do not establish completion of this goal. The final theorem and its
remaining premises, rather than a percentage estimate, determine the boundary.

## Validation

For implementation or proof changes, run focused checks, then the required repository build, tests
and semantic-kernel policy check. Audit the public theorem's assumptions and test its real execution
path. Keep unresolved upstream questions in the ignored `questions.md`, and keep confirmed
regressions and public limitations in tracked tests and documentation. Delete disposable validation
files after recording their results.
