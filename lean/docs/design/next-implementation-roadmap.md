# Next implementation roadmap

Updated: 2026-11-22. Where the work stands, and the order of the next work, as the user approved
it from 2026-11-17 to 2026-11-22. solcore-rs is pinned at `d1b5ac28`.

## Status at a glance

Core typing is proved for admitted programs. Source-emitter preservation, native Source
whole-compiler preservation and the remaining Hull public connections are separate proof
obligations. None follows from agreement in a test corpus.

### Done

- **Three-way differential testing.** Generated programs run as the original Core program, as EVM
  bytecode from the pinned Rust compiler (Sonatina O0 or O2, or Yul through solc), and as the Rust
  compiler's Hull imported into Core. The default suite has 66 profiles, 34 pure and 32 stateful.
  Yul runs every pure profile and 30 stateful ones; `stateful-calls` and
  `stateful-forwarded-value` stay on Sonatina.
  [SEMANTIC_DIFFERENTIAL.md](../../scripts/SEMANTIC_DIFFERENTIAL.md) describes each profile.
- **Runners.** A saved case replays strictly, and a campaign reduces a failure and keeps its
  classification. The suite runs fixed corpora and recorded random seeds under shared time and disk
  limits. The fuzz driver repeats random suites with advancing seeds. It counts findings by
  signature, so recorded upstream findings with stable signatures and recorded mismatch classes
  count as known.
- **Pinned fixtures.** All 184 end-to-end fixtures of solcore-rs at `d1b5ac28` compile on Hull, O0,
  O2 and Yul, and their recorded steps agree on every path. Mutants of their derived ADT arguments,
  call sequences and sources run too. The fixtures have no original Core, so only the compiled
  paths are compared. The comparison runs only locally, standalone or as the fuzz driver's opt-in
  run kind.
- **Runtime operations.** The fourteen raw `std.opcodes` operations of the
  [mapping table](../../scripts/SEMANTIC_DIFFERENTIAL.md#runtime-operation-mappings) render in
  the generated sources.
- **Generated grammar.** Call graphs, bounded loops and recursion, loop closures, recursive loops,
  aggregates, generics, inline Yul with loops and memory, enums, traits and trait hierarchies,
  memory values and calls, revert data, halts, checked arithmetic, shifts, memory arrays and their
  ABI, and closure captures and factories. G0 revision four is the random default for the
  seventeen G0-based pure profiles.
- **State and ABI.** The stateful profiles cover storage and loops over it, logs, call value,
  dynamic ABI values, mappings, malformed calldata, several methods, returned values, constructor
  arguments, and return data across calls. All of them compare the contracts' whole committed
  storage on all three paths.
- **Source emitter proofs** for fifteen emitters
  ([source emitter meaning](scalar-emitter-meaning.md)).
- **The re-pins to `e2eef194`** (`4da119798`) **and `d1b5ac28`** (row 8). Neither found a new
  upstream defect.
- **Upstream rows 1 to 7** in Lean, row 4 for memory arrays in functions: see
  [the upstream table](#following-upstreams-semantics-the-next-units).
- **Closures capture by value** (solcore-rs #120), in Lean and in the closure capture and closure
  factory profiles ([source semantics](../guide/source-semantics.md#closures-capture-by-value)).

### In progress

- **Native Source goal two**: complete accepted-body preservation, with every actual pass
  connected to the public session
  ([Core runtime unification](core-runtime-unification.md#remaining-work-for-the-second-goal)).
  - Done: statement closure over the actual compiler tree; a first expression subset and
    statement shape for named rows, connected to the unchanged public root; one concrete instance
    (`AcceptedTick` in `Generalized/Export`); direct calls, the builtin conversions, mapping
    indices and builtin closures at any expression position, closed by one size induction over a
    family of rows, and final values, assignments and in-place `~` through mapping indices,
    matches and loops in the shape; call authority from a complete inventory; and the public
    root in both directions for call-containing rows
    (`CellAwarePublicAcceptedCallRoot`), with their original traces lifted and instances at a
    call, a nested call, a conversion and `Typedef.rep` of a conversion (`Accepted/OneCall`); and
    the fault lifting of call-containing rows with the public failure theorem, instanced at the
    faulting words of four rows; and closures at named rows, formed by lambdas that capture an
    input and applied through indirect calls, over a family whose rows form lambdas, with the
    call roots in both directions (`Accepted/Closures`), also at a row with a match whose
    lambdas stand outside its arms (`Accepted/MatchedClosures`), and closure factories, a
    named function returning a closure that other rows apply (`Accepted/Factories`); and
    chained public calls: every later call of a session at the call roots, from the history
    the earlier calls left (`Accepted/Chained`); and a richer instance: declarations,
    assignments, a conditional, operators and a pair (`Accepted/Richer`); and bodies that end
    in, or after, a block, a conditional or a match whose branches all return
    (`Accepted/Fallthrough`).
  - Remaining: the remaining expression and statement forms (lambdas in match arms or nested
    in an expression, and closures over generalized locals among them).
- **Hull public connections** ([Hull meaning preservation](hull-meaning-preservation.md)).
  - Connected: recursive functions, loops, language faults, memory, storage, logs, return data, all
    four message-call modes, root reentry and account destruction; the identity, SHA-256 and
    RIPEMD-160 precompiles; refused CREATE and CREATE2 attempts and admitted ones without an init
    frame, with the init-template catalog premise of the public theorems; Hull's explicit revert;
    and inline Yul statement lists with `let`, assignment, nested blocks, `if`, `switch`, the
    memory and termination builtins and `add`, `sub`, `lt`, `gt`, `eq` and `iszero`.
  - Remaining: further state operations, ECRECOVER and P256VERIFY, init frames and public
    deployment, the rest of inline Yul, object linking, and then divergence and reverse
    correspondence.
- **Upstream's match rules**: row 13, the literal `lidx` index, the declaration checks, the
  boolean patterns, the bare-name rule, constructor names and match exhaustiveness are done;
  the remaining checker rules follow
  ([where Lean and upstream differ](#where-lean-and-upstream-differ)).
- **Lean's native frontend as a fourth path**: the harness and the fuzz driver's `native` run kind
  compare the admitted pure cases with direct Core, memory arrays with their slices and memrefs
  among them. Native `std.opcodes` is under way.

### Open

- **Emitter proofs** for the other emitters. The unproved ones that render with `AggregateRenderer`
  are the closure, comptime, module, storage mapping, sender-keyed ledger, dynamic array, dynamic
  bytes, long bytes, call value, contract call and forwarded value emitters.
- **The fixed suite's budget.** At fifty-five profiles the default fixed suite ran locally within
  its documented 7,200 seconds and 1 GiB on Sonatina O0, and its twenty-six pure profiles on Yul.
  With the profiles added since, the O0 fixed suite would now take more than its 7,200 seconds.
  Splitting the fixed CI job by `--profile`, already open, would keep each job within it.
- **Not built** in the generators: `bytes` returns beyond 64 bytes; returned enums, enum arguments,
  enum arrays, array returns, constructor arguments, call returns, call sequences and call branches
  beyond the recorded shapes; and other dynamic return values.
- **Impl checks Lean lacks.** Upstream accepts, under `pragma no-bounded-variable-condition`, a
  condition whose variable is not in its impl's head (`SC0214`). Lean refuses it either way, since
  an impl's parameters all occur in its head. And Lean holds a function type's parameters as one
  product, so for `SC0213` it counts `function(a, b)` as one tuple parameter and `function()` as
  `()`. It accepts the two heads of those forms that upstream refuses.

### Known upstream findings

The ignored `questions.md` records the evidence for each:

- Q013's `usize` overflow at O2 and in inline Yul on O0, O2 and Yul, and its `sar` wrong code at O2;
- the O2 `signextend` overflow on `stateful-adt-storage`;
- solc's `StackTooDeepError` on the exported Yul of specialized trait methods;
- `SC0401` through two superclass bounds;
- std's mapping slot order;
- Hull memory's range on a store at `2^256 - 1` that solc removes;
- Sonatina's first allocation, at `0x200` on O0 and at `0x140` on O2;
- the frontend's `SC0299` on two near spellings of row 4's forms, `new uint256[](uint256(2))` and
  `Typedef.rep(s[0])` for a literal index of a slice or a calldata array;
- the frontend's `SC0422` on closure forms that the pin cannot lower: it lowers only closures that
  are statically one lambda.

The last two are recorded without investigation, and the generators avoid them.

## Priorities

### Now

1. **Upstream's new trait coherence rules** (row 13). The re-pin and rows 9 to 12 are done.
   Lean's trait search takes a goal from a body's `where` predicates at any depth, and uses no
   default once an ordinary impl's head can describe the goal. A `where` predicate gives its
   superclasses, and each impl proves its superclasses where it is declared (`SC0248`) instead
   of restating them. A goal that two different `where` predicates reach is ambiguous where it
   is used, as upstream reports it (`SC0208`), so a body cannot use a superclass that its
   `where` clause states beside the subclass. A method's own `where` predicates give their
   superclasses in its body too. Lean keeps ignoring `#[derive]`. Each impl's head and declared
   conditions are checked where it is declared, as upstream's `SC0219`, `SC0212` and `SC0213` do,
   with its two pragmas. A `true` or `false` pattern is the boolean, as upstream reads it, and
   so is any other bare name in a pattern: a constructor that shares its type's name is that
   constructor, and another visible constructor's spelling is refused (`SC0106`). A constructor
   head written unqualified follows upstream too: one that shares its type's name is that
   type's constructor, one spelled like upstream's builtin `inl`, `inr` or `pair` is left to
   the scrutinee's type, and any other is refused. In an expression, a bare name that no local,
   parameter, function or builtin takes is the constructor that shares its type's name. A
   match's exhaustiveness follows upstream's coverage: arms that only together cover the
   scrutinee's type, as Maranget's usefulness algorithm decides it, need no `_` arm, over
   booleans, tuples, `uint256(p)` and data types alike. A type with hidden constructors is
   covered over all its constructors, which refuses what upstream's `SC0223` refuses.

   Lean's `&&` and `||` are builtins, as upstream's are: they take `bool` operands,
   short-circuit, and never call a program's own or an imported `and` or `or`. Beside a
   program's implementation of an operator's trait at `word` or a fixed-width type, Lean
   refuses the builtin operator there
   ([where Lean and upstream differ](#where-lean-and-upstream-differ)).
2. **Meaning proofs.** The rest of native Source goal two
   ([remaining work](core-runtime-unification.md#remaining-work-for-the-second-goal)). Row 1 has
   no leftover, and the faults, the final values, the mapping indices and the builtin closures of
   call-containing rows are lifted, with assignments and in-place `~` through mapping indices,
   loops, matches, tuples beyond pairs and constructor applications. Memory arrays are under way
   ([decision 6](memory-arrays-slices.md#6-meaning-proofs)): the staged traces have the array
   forms and the element writes, the selected preservation keeps every array object's length,
   the heap and payload relations relate array objects and views to their Core cells, and the
   compiler's receipts and the cell-aware heads take the array forms as nested sites, which
   accepted rows run through the public root. The writes to an element are closed at named
   rows, in a statement or a `for` header, with rows that run them through the public root; a
   write to a nested element and a write through a field are not. This unit takes
   a memref only as the
   operand of a load or a store, and `toArray` only of slices made where it is called. The
   public compiler rejects a root whose signature holds an array, a slice or a memref, and a
   session does not call a handle whose type holds one
   ([decision 5](memory-arrays-slices.md#5-arrays-at-the-public-api)).
3. **Lean's native frontend as a fourth differential path.** The harness runs the admitted pure
   cases through the native pipeline, alone or as the fuzz driver's `native` run kind, memory
   arrays with their slices and memrefs among them. Lean's imports follow upstream's `SC0108`,
   `SC0110`, `SC0117`, `SC0120` (for unused names too) and `SC0121`, in the modules reachable
   from the entry, as upstream checks only those. An unknown module is refused at the import,
   and of two imports that bind one name from one module the first is kept. The load resolves
   `std.opcodes` with its 81 names: selected, aliased, wildcard and hiding imports bind them,
   the 26 pure functions are builtins, and the others are refused where they are used. The
   harness admits the cases that import them, those whose method takes or returns one of the
   twelve fixed-width types, those that call std's `tobool` or name upstream's builtin `sum`,
   and the comptime and modules emitters. Beside a name that such an import binds, Lean's
   operators follow upstream's: `<` and `!` call the bound `lt` and `not`, so `<` is refused
   (each of the 26 gives a word where `<` wants a bool), and the trait methods and `&&` and `||`
   see no bound name. The load knows upstream's other std modules by the names they export and
   their namespaces, read from the pinned checkout (`scripts/standard-modules.py`): their imports
   meet upstream's import rules, and their names, whose declarations Lean lacks, bind nothing, so
   a program resolves past them. A plain import of `std.opcodes` names the module `opcodes` and
   `std.opcodes`, and a namespace import by its alias: under them the 26 pure functions are
   builtins in calls and as values, and the others are refused where they are used. The load
   follows upstream's export checks (`SC0111` to `SC0115`) and `SC0116`, std's modules by
   their export tables, which hold each std name's origin and the constructors a std type
   shows. A std name that a user module re-exports binds on through its importers,
   `std.opcodes`' functions to their builtins. A function of any imported module is named
   qualified as a value as in a call, and a plain import of a nested path names its module
   by its full path too.

### Then

4. The rest of memory arrays in the meaning proofs: a memref in a local, a parameter or a
   result, and `toArray` of a stored slice, need an invariant over views in the heap relation.
   It is unscheduled.
5. The remaining Hull public connections and emitter proofs.
6. Deferred type resolution at finalization. It would lift row 4's differences 14, 15, 18, 19 and
   22 to 24 and the open `Typedef` call. It is unscheduled.

### Later

7. The fuzzing leftovers.
8. Generic code over the twelve integer types, `where` with builtin `Int`, and contract storage at
   the twelve types.
9. Storage and calldata arrays, which first need native contract storage and a calldata ABI.

CI has no passing hosted run, and its automatic triggers are disabled: the
[workflow](../../.github/workflows/semantic.yml) runs only on manual dispatch.

## Following upstream's semantics: the next units

The re-pin keeps every comparison working. These rows bring to Lean's source language the features
that upstream added between the pins. A row needs work in some of these layers:

- the parser (`Solcore/Syntax`);
- typing (`Solcore/TypeSystem`, `Solcore/Frontend/SourceInference`);
- the source semantics (`Solcore/SourceSemantics`);
- the lowering to Core (`Solcore/Frontend/SourceCore*`);
- the Hull importer (`Solcore/Frontend/RustHull`);
- the generators (`Solcore/Synthesis`).

Core needs nothing in any row. Checks, panics and wrapping are ordinary Core over Words, row 4's
arrays are Core cells and ordered mappings, and the Hull importer's byte memory is ordinary Core
code.

| Row | Upstream change | Status | Fixtures |
| ---: | --- | --- | --- |
| 1 | Checked integer types and literal defaulting (#95): `uint8` to `uint256` and `int8` to `int256`, checked `+ - * / %` that panic with `0x11` or `0x12`, unary negation, range-checked literals, ABI validation of narrow integers, and an unconstrained literal defaulting to `uint256` instead of `word` | **Done.** The twelve types are builtins with comparisons, bitwise operators, checked and unchecked arithmetic, shifts and their compound forms, range-checked literals, the `uint256` default, the constructors from `word`, and `Typedef.abs` and `Typedef.rep` where the call's type is known. Four differences from upstream remain ([integer note](integer-types-unchecked-shifts.md#semantics-in-lean), [differences](integer-types-unchecked-shifts.md#differences-from-upstream)). | `checked-arith`, `int-ops`, `issue92-checked-defaults`, `shift-operators`, `mini-erc20`, `deposit` |
| 2 | `unchecked` blocks (#119): `+ - * / %` inside a block resolve to `std.unchecked`'s wrapping instances, lexically | **Done** for `word` and the twelve types. `+ - * / %` and their compound forms wrap to the type's width, and `/ %` panic with `0x12` on a zero divisor ([unchecked blocks](integer-types-unchecked-shifts.md#unchecked-blocks-as-implemented)). | `unchecked-scope`, `shift-operators` |
| 3 | Shift operators (#129): `<<` and `>>` with `Shl`, `Shr` and `ShiftAmount`, arithmetic `>>` for signed types, no revert, amounts of at least the width giving 0 or -1 | **Done** for `word` and the twelve types: `<<`, `>>`, `<<=` and `>>=` by a `word` or unsigned amount ([shifts](integer-types-unchecked-shifts.md#shifts-as-implemented)). | `shift-operators` |
| 4 | Memory arrays, slices and panic codes (#145): `T[]`, `new T[](n)` zeroed, `a.length` and methods on any receiver, `a[i]` through a checked `memref`, read-only slices `a[s:e]`, memory arrays in the public ABI, `Panic(0x32)` for indices and slice bounds, `Panic(0x31)` for an empty pop, `Panic(0x41)` for allocation overflow | **Done for memory arrays in functions.** `T[]`, `new`, literals, reads, element writes and compound assignments, lengths, slices, `toArray(s)`, `memref<T>`, `lidx(a, i)`, `CanStore.load(r)` and `CanStore.store(r, v)` are typed, have their source semantics and compile through the compatible profile, outside the meaning proofs. A compound assignment evaluates its element place once, by the user's decision, where upstream evaluates it twice. Storage and calldata arrays and `T[]` in the ABI wait for native contract storage and a calldata ABI ([memory arrays note](memory-arrays-slices.md), [differences](memory-arrays-slices.md#differences-from-upstream-that-lean-would-keep)). | `array-syntax`, `mem-array`, `array-slice`, `calldata-slice`, `memory-array-abi`, `user-collection-index`, `memory-allocation-bounds`, `allocator-bounds`, `abi-sum-padding`, `array-ops` |
| 5 | `pragma solcore;` (#141): required first in every file, once, without arguments | **Done.** Every emitter prints the pragma. Lean's loader rejects a file without it, with it after another declaration, twice, or with arguments, as upstream's `SC0002` does; the parser reads it as an ordinary pragma. | every fixture |
| 6 | Compiler fixes #130 to #133: recursive layouts rejected with `SC0420`, canonical ABI outputs of memory dynamic arrays, frontend diagnostics before specialization, inline Yul calls to Hull functions qualified with `usr$` | **Done.** The recursive-layout gate and the records of the three fixtures that Q008 and Q010 admitted follow upstream, and the importer accepts a plain-name Hull call from inline Yul as upstream's checker resolves it (Q006). Lean's catalogs refuse a non-regular recursive layout at once, as upstream's Hull emitter does with `SC0420`, and a nominal instantiation of more than 4096 nodes, the default of upstream's `--pe-max-type-nodes`, which upstream applies only where it specializes. Lean keeps accepting and running the regular recursive layouts that upstream's backends refuse with `SC0420`, a limit of their lowering rather than of the language, and the mutually recursive data types that upstream's name resolution refuses for now (`SC0203`). | `storage-array`, `ufcs-array`, `module-local-function-evidence`, `storage-adt-recursive-ok`, `asm-substitution` |
| 7 | Closure factories (`bf7114a8`, `ad1f49cf`): captures resolved in the factory's own scope, a factory's runtime effects kept | **Done where the native pipeline runs the fixture.** Captures resolve in the factory's own scope, and a factory's body runs when it is called, as upstream now does; Lean's typing, source semantics and lowering needed no change. Calls that use contract storage or inline assembly wait for them ([closures](../guide/source-semantics.md#closures-capture-by-value)). | `closure-parameters` (36 → 49 calls) |
| — | `msgSender` (#142) and contract-declared struct state (#138) | **Nothing to do.** #142 uses std's existing `msgSender` in examples, and #138 changes only examples. | `msg-context` |
| 8 | Re-pin to `d1b5ac28` (#146, #155; #147 and #148 change only the playground) | **Done.** Upstream's Hull format and backends are unchanged, so the importer and the harness took only the new commit, and every existing expectation holds. | `abi-layout-through-reexport` (new), `superclass-default-through-subtrait` (new), `abi-raw-default-codec` (6 → 8 calls), `abi-word-custom-codec` |
| 9 | Impl method constraints (`81afb96b`, `SC0249`): each constraint of an impl method is one of its trait method's, its impl's conditions or its head's direct superclasses, and an entailed one is refused | **Done.** Lean accepts the omitted, reordered, repeated and restated constraints that its equality refused, and refuses an undeclared or entailed one, as upstream does. The method's body sees only its declared constraints. | uitest `impl_method_extra_constraint` |
| 10 | No default for a type-parameter goal (`1c7fe983`, `SC0207`) | **Done.** Lean's checker refuses a generic whose body needs a default for a goal on its type parameter, or on a product whose first component is one, called or not, and accepts the goal from a `where` predicate, as upstream does. Where Lean's search lacks upstream's superclass projection, it keeps the default it used before rather than refuse what upstream accepts. | uitest `default_not_used_for_type_parameter`, `default_not_used_for_tuple_of_type_parameter` |
| 11 | Overlapping unconditional defaults (`4f22ddb0`, `SC0247`) | **Done.** Lean refuses a default implementation whose subject unifies with an earlier default of the same trait when either has no `where` predicates, comparing only subjects, as upstream's `SC0247` does. Two conditional defaults, a default with an ordinary implementation, and defaults whose subjects don't unify stay accepted. | uitest `overlapping_unconditional_default` |
| 12 | The orphan rule (`02456cee`, `282cb2c8`, `SC0246`): an impl sits next to its trait or its type, std counting as one unit and a tuple as its first element | **Done.** Lean refuses an implementation that sits neither in its trait's module nor in the module of the type at its subject's head, a product counting as its first component, nor in a module that sees that module and is seen by it through imports and re-exports, as upstream's `SC0246` does. Two tests now implement the imported trait for the consumer's own type. Upstream's two `invokable` uitests have no Lean form. | uitest `orphan_*`; the six rewritten e2e fixtures |
| 13 | Superclass obligations (`6e3c4d3c`, `7bdd9a0a`, `SC0248`): each impl proves its superclasses at declaration, and a given entails its superclasses | **Done.** Lean's trait search decides a goal equal to one of the body's `where` predicates by that given at any depth, before any impl, as upstream ranks its local givens. It uses no default once a non-default impl's head can describe the goal, whether that impl's conditions hold or not. A body's givens are closed under their superclasses, and its callers prove them. A goal that two different declared predicates reach is refused where it is used (`SC0208`). An impl need not restate its head's superclasses: each one that it does not state is solved where the impl is declared, from its conditions, and a failure is `SC0248`. The superclasses of a method's own `where` predicates are givens in its body too: a trait method's are closed under their superclasses, which its caller proves. | `superclass-default-through-subtrait`; uitest `missing_superclass_instance`; the solver fixtures |
| — | Impls through re-exports (`9286baea`), std's generic impls (`ad8f003f`), `SC0416` (`86d7bc02`), derive checks (`ba16e8e5`) | **Nothing to do.** Lean's impls are visible everywhere, so neither re-export visibility nor a goal with two impls in different places arises. std's changes reach the importer through the Hull. Lean ignores `#[derive]`, so `SC0230`'s check waits for derive itself. | `abi-layout-through-reexport` |

The new `evm-word-boundaries` fixture checks the `word` operations at their extremes, which the
scalar meaning already covers.

### Where Lean and upstream differ

Where the two differ on what a program means or on whether it is accepted, Lean takes the side
that general language design supports, and upstream is not followed by default. The differences
below come from running upstream's own test programs through Lean's native frontend.

- **Lean follows upstream.** Done:
  - an unqualified constructor head in a pattern (`case None`) is refused unless it is a
    same-name or builtin constructor, and a same-name constructor may be written bare in an
    expression;
  - a call of a name that a function or a builtin takes calls it before a constructor that
    shares its type's name, as a bare name does;
  - upstream's primitive `primAddWord` is a name for the builtin;
  - two modules exported under one alias are refused (`SC0112`);
  - `.true` and `.false` are the booleans where an expected `bool` reaches them, the operands
    of `&&` and `||` among them, which are inferred at `bool`;
  - a match is exhaustive where its arms together cover the scrutinee's type, a tuple pattern
    in parentheses among them;
  - a statement after a `return` in its sequence is refused (`SC0222`), and a block that ends
    in a `return` may be followed by more statements;
  - two ordinary impls of a trait are refused where their main types unify, among the impls a
    module sees, with aliases expanded and the occurs check, and with the other arguments and
    the conditions not compared (`SC0218`);
  - upstream's builtin `sum<a, b>`, with `inl` and `inr`, is a data type every module sees after
    its own and imported names;
  - a local annotated `comptime<T>` holds a `T`, and its binder is compile-time in Lean's own
    stage analysis unless its initializer is runtime. It takes an initializer that Lean's
    staging defers, an ordinary function's call, a method call, a lambda or a function's
    name, as upstream accepts it, and the compiler runs each comptime local's initializer
    once while compiling, an admission check that leaves the emitted code unchanged. A
    runtime initializer, a later assignment, a missing one and a run that reads a runtime
    value, faults or does not finish are refused as upstream refuses them (`SC0241`,
    `SC0411`, `SC0409`, `SC0410`);
  - a requirement's open trait argument is fixed from the one given, ordinary impl or default
    whose main type matches its subject, before a literal defaults and after; a program's own
    `Coerce` keeps its target for Lean's coercion search;
  - an impl method's results are compared with its trait method's as one tuple, so
    `returns (a, b)` and `returns ((a, b))` are one result (`SC0221`);
  - two functions of one name in a module the entry reaches are refused, whatever their
    parameters, and a function and a type may share a name (`SC0108`);
  - an operator in generic code reaches the trait declared with its name under any name an
    import gives it, so `where t: Plus` with `{ Add as Plus }` runs `Add`'s method;
  - the spellings `Word`, `Bool`, `Unit` and `unit` are refused (`SC0103`), and a type name is
    looked up in the module's own types, then its imports', then the builtins, so a program's
    own `Word` or `Bool` is its own;
  - a binder of one of several written scrutinees, `match (x, flag)`, takes that scrutinee's
    stage, so a comptime part's binder reaches a comptime parameter, and one tuple-valued
    scrutinee, `match ((x, flag))`, keeps one stage (`SC0240`);
  - a call's arguments are inferred against the parameter types of the one function its name
    calls, or of the local of a function type it reads, and a tuple's elements against an
    expected product's components, so an unannotated lambda's result, a leading dot and
    `.true` or `.false` reach their types there; a hint only unifies, so where it would plan
    a coercion the arguments are inferred on their own;
  - `case .true` and `case .false` are the booleans' patterns at a `bool` scrutinee, as `true`
    and `false` are, with one case of the Source's pattern relation
    (`MatchPatternSourceRepresents.leadingDotBool`);
  - a trait method is called by its name, with upstream's lookup order: a local, a function
    or builtin, the method, then a same-name constructor. Bare `m(args)` is the one method of
    that name among the module's own traits, and `T.m(args)` the method of the trait the
    module declares or imports as `T`. Its arguments are inferred against the method's
    parameter types. The native compiler calls the implementation method that the call's
    primary requirement selects, and direct linking inlines it. Each method of an
    implementation is a specialization of its own (`SpecializationKey.method`), so a program
    reaches several methods of one implementation, as upstream runs them. A method called on a
    receiver, `x.m(args)`, is the method's call with `x` its first argument, as upstream reads
    it: the one method of that name among the traits the module sees, its own, those it imports
    by name or by a wildcard, and those of the modules an imported namespace reaches. A std
    trait that an import shows, directly or through a user module's exports, counts among
    them, so the call is refused where a program's method has the same name beside it, as
    upstream refuses it (`SC0101`). Std's `Typedef` methods on a receiver, `x.rep()` and
    `w.abs()`, are Lean's forms for `Typedef.rep(x)` and `Typedef.abs(w)` where an import
    shows std's `Typedef` and no trait of the program has the method, as upstream finds
    std's method alone. `e.f(args)` is the method's call, and `(e.f)(args)` the call of a
    field's function;
  - a program's own or imported trait named `Typedef`, `Length` or `CanStore`, and an own
    method named `toArray` or `lidx`, come before Lean's compiler forms of those names, as
    upstream reads them as the program's own;
  - an operator outside Lean's operator profile calls its trait's method on its operands, as
    upstream reads every operator, where its left operand is a type no builtin operator
    takes, such as a program's data type, a type parameter or a product: a trait of two
    parameters, a method with several results or one of another type, and a shift, which
    calls `Shl.bshl` or `Shr.bshr`. The profile is a trait of one parameter whose method is
    `(t, t) -> t`, `-> bool` for `==` and `>`, or `t -> t` for `~`. Lean's own operator form
    keeps the profile and the builtins, and no Source rule changes;
  - a `struct` declaration, at the top level or in a contract, is parsed as the data type of
    one constructor named like the struct, with its fields' types as the payload and their
    names kept, as upstream parses it. A repeated field name is refused where the type's
    signature is formed, which upstream refuses at parse (`SC0001`). The struct's value is
    made by its constructor's call and taken apart by its constructor's pattern, and `p.x`
    reads the field at its position, at the field's type for the struct's type arguments,
    where the struct's constructor is visible. A struct's own `length` comes before an
    array's, and an unknown field, or a field of a struct imported without its constructor,
    is refused at the read (`SC0205`). An array held in a struct or an enum stays a
    reference: its elements are read through the field, or after a local or a match takes
    the array out, and written through the field, `h.xs[i] = v`, as upstream runs them;
  - `Int` names the builtin trait where a module declares and imports no trait of that name,
    and a program's own `Int` comes first. A `where` predicate of it holds at the builtin
    integer types and at a type the program implements it at. Such an implementation has the
    builtin's one method, `fromInteger(x: integer) returns (T)`, checked under its own and
    the implementation's `where` predicates. A literal at such a type is checked:
    finalization closes its target there, where it is the literal the implementation's
    `fromInteger` makes, and the implementation proves its requirement. A literal at a closed
    type with no implementation is refused (`noTraitImplementation`). The compiler refuses
    such a literal until the unit below;
  - `panic(code)` is std's `panic`, which an import of std names as an import of
    `std.opcodes` names its functions: selected, wildcard, plain (`std.panic`), namespace, and
    through a user module's relay. It is a builtin from `word` to the unit whose meaning is
    the Source's panic fault with that code, and the compiled code fails with `Panic(code)`,
    as the checked operations do. A comptime local's run that reaches it refuses the program,
    as upstream's `SC0409` does. `mstore`, `revert_` and `invalid` stay refused.

  To come, with a Source rule each:
  - a compound assignment at a program's own type or at a type variable runs the operator's
    trait method, with its place evaluated once, also where the operator is a method's call:
    a right operand of another type, a trait of two parameters, a shift at a declared type.
    Until then it is refused there (`compoundTargetNotSupported`), as `x += 1` is on a literal
    that meets a program's type with `Add`;
  - a trait method's own type parameters, with their `where` predicates, are instantiated at
    each call, which records them in its form. Their declarations are checked and a method's
    body may name them. The checker takes a call of such a method at fresh types for them,
    and the compiler refuses it until its selection takes their type arguments. An
    implementation method with more of them than its trait method has, and
    one that nothing at a call determines, are refused, where upstream accepts them; so is
    one named like a parameter of its trait or repeated in its own list
    (`duplicateGenericParameter`), where upstream lets it shadow;
  - a literal at a program's type that implements the builtin `Int` is a call of that
    implementation's `fromInteger` on the literal's signed value
    (`ExpressionForm.fromIntegerLiteral`), and it compiles as that call. The compiler runs the
    call once while compiling for each type and value, in a function or a method, and refuses
    the program when the run faults or does not finish, as upstream's `SC0409` and `SC0410`
    do. Each run starts at a root of its own that no source names, so a run that reaches the
    literal's own function or `main` runs that function. A literal at a type parameter that a
    builtin integer type instantiates is that type's builtin literal, refused while compiling
    out of the type's range. The meaning proofs do not cover the literal's lowering yet; its
    receipts come next.
- **Lean keeps its own rule:**
  - mutually recursive data is accepted, as directly recursive data is;
  - an operator's trait is the one declared with its name, so a trait imported as `Add` under
    another declared name gives `+` no trait, where upstream calls its method;
  - a binder repeated in one pattern and cyclic superclasses are refused;
  - an implementation's type parameter that occurs nowhere is refused;
  - a struct local's field is a place: `p.x = v`, a compound operator and `~=` write it
    wherever its base is a place Lean's assignments take, a nested field among them, where
    upstream writes a field only at a contract's storage variable (`SC0201`). The struct
    stays a value, so a copy taken before the write and a caller's argument keep their
    fields. A local mapping has no default for an absent cell at a data type, so a write to
    such a cell, of the whole value or of one field, faults when it runs;
  - an implementation of the builtin `Int` with a missing, an extra or a mismatched method is
    refused where it is declared, where upstream accepts it while no literal uses it;
  - `panic`'s code is a constant below 256, the byte of the Source's panic fault: a call with
    any other code, and `panic` named as a value, are refused while checking
    (`panicCodeNotConstant`, `panicNotCalled`), where upstream reverts with the word it gets;
  - a comptime local's run is bounded by Lean's own fuel and runs what Lean's Core runs, so a
    loop in the callee, a recursion past upstream's depth and a lambda that captures a
    comptime local are accepted where upstream refuses them (`SC0411`, `SC0410`), and a
    lambda that captures a runtime local is refused where upstream accepts it. A comptime
    local that reads its function's comptime parameter runs only within a run that reaches
    it, so a failure that upstream refuses while compiling can stay a revert at run time;
  - a literal's run while compiling is the whole call of its `fromInteger`, where upstream's
    diagnostics show it evaluating the call's compile-time part: a `fromInteger` that calls
    the function holding the literal runs where upstream refuses it (`SC0411`);
  - a two-parameter trait named `Coerce` gives implicit coercions, which upstream does not
    have, and two of its impls overlap only where both arguments unify;
  - a function type holds its parameters as one product, so a function of one pair takes two
    arguments;
  - `@T` is Lean's builtin proxy, whatever `Proxy` a program declares;
  - a trait named as an operator's but without the operator's method leaves the builtin
    operator as it is, where upstream refuses the operator (`SC0207`);
  - a comptime value may sit in a tuple or a constructor's payload, which upstream's Hull
    lowering cannot represent;
  - expressions nest past 128 levels.
- **Lean differs from both** in one place. At `word` and the fixed-width types, Lean applies
  its builtin operator where the type is known, and runs a program's implementation of the
  operator's trait in generic code, where upstream always runs the implementation. A program
  that has both can mean two things, so Lean refuses the builtin's use there, a compound
  assignment and an in-place `~` among them, beside an implementation of the operator's trait
  at that type: one that upstream's lookup reaches and that declares the operator's method,
  whether the use runs or not. An implementation of `Shl` or `Shr` at those types is refused
  where it is declared, since Lean never runs one. Generic code keeps the program's
  implementation, as upstream runs it.
- **Measured, to decide:** `let` generalization: upstream leaves a `let`'s open type for
  later statements to fix and refuses it where nothing does (`SC0299`), and Lean generalizes
  it, so a type that nothing fixes is refused only where specialization reaches it. Lean's
  staging defers a call, a constructor of compile-time values and a builtin's call, where
  upstream evaluates them while staged: a comptime local takes them, but a comptime
  parameter refuses such an argument, and a builtin's call that gives an `integer` is
  refused outside a constant function. A comptime local whose deferred initializer reads a
  match's binder is refused, as its run holds only the binders a `let` introduces, where
  upstream accepts it. A loop header's binder that is never assigned is compile-time in
  Lean, where upstream reads it as runtime (`SC0409`). A local assigned later is deferred
  wherever it is assigned, where upstream follows the value assigned to it. Lean's
  forms for std's `Typedef.abs` and `Typedef.rep` stand where a program does not import
  std's `Typedef`, where upstream refuses them until the program imports it by name, and
  an array's `a.length()` stands where no import shows std's `Length`, where upstream finds
  no such method (`SC0101`). A function of a comptime and a runtime parameter runs in Lean,
  whose comptime parameters are runtime values behind a stage guard, where upstream refuses
  it (`SC0411`). A call whose
  callee is not a name, such as a call's result or a lambda called in place, gives its
  arguments no hints, so an argument that needs one, a leading dot or a lambda's untyped
  parameter, is refused where upstream accepts it. The builtin `Int`'s method called by its
  name, `Int.fromInteger(5)`, is refused, as Lean's method calls name a declared trait,
  where upstream calls the implementation's method. A struct's function-typed field called
  in parentheses, `(h.f)(args)`, calls the field's function in Lean, where upstream reads it
  as the method call `h.f(args)`: it refuses the call where no method has the name and calls
  the method where one does. A conditional whose arms are literals is typed arm by
  arm at the expected type, so `untag(true ? 3 : 4)` at a program's type is checked and
  runs, where upstream refuses it (`SC0201`). The operands of `&&` and `||` are inferred at
  `bool`, so a program's `Coerce` to
  `bool` converts one, as Lean's coercion converts a condition and an annotated `let`:
  `c && true` with `impl Coerce<Choice, bool>` runs, where upstream refuses it (`SC0201`).
  An operator on a literal that meets `word` is the builtin's without std's trait,
  so `~x` there runs where upstream refuses it without std's `BitNot` (`SC0207`). A local
  mapping's write and read at `word` keys run in Lean, where upstream checks them and
  refuses them where it lowers the program (`SC0406`). One keyed by a struct that holds a
  memory array, `m[h]` at `mapping(Holder => word)`, is checked by Lean and refused while
  compiling, since comparing its keys would compare the arrays.
- **Forms Lean's native frontend lacks,** in the order planned after the rules above:
  std's errors and reverts; std's own types and traits; strings and bytes; `#[derive]`;
  inline assembly; and contracts, with storage, dispatch and the ABI.
- **The integer types stay builtin for now.** Upstream defines them in std, over `word` and
  the opcode functions. Whether Lean takes them from std's code is decided by differential
  testing, once the forms that std's integers need are in: a native mode with std's integers
  is compared with the builtin mode and with upstream. That mode is off by default. Its
  loading is built: std's integer modules are read from a root given to the tool, checked
  against their digests at the pin, and load as source: only the modules a program's imports
  reach, with only the declarations it reaches. The harness runs a batch of programs in one
  tool process, with std parsed once. The mode takes std's integer declarations only: Lean's
  other compiler forms stay builtin in it, arrays and slices, `Length`, `CanStore` and
  memrefs, and the public boundary, with std's declarations of those names set aside.
  Whether those parts move to std's code is undecided. That would need std's effectful code
  to run in Lean: memory as bytes, storage and calldata in the Source and Core, where Lean's
  memory holds typed values. The rest waits: Lean's builtins stepping aside where std
  declares a name, except `panic` and the shifts at `word`, and the comparison's runs. The
  builtin rules would then stay as the specification of std's integer module.

## Handoff rules

- Follow the order above. Finish each operational connection before the next large expansion. An
  ambiguous comparison or a confirmed defect can justify a narrow proof or implementation fix
  sooner: record why, then return to the order.
- Keep existing profile behavior and saved-case semantics stable, or version a deliberate change
  explicitly.
- Use separate commits for a coherent operational change and for its validation.
- Keep `questions.md` ignored and uncommitted. Put confirmed regressions and public limitations in
  tracked tests and documentation.
- When a gate is actually complete, update its status here in a sentence or two. Commands, counts,
  seeds and timings stay out of this file.
- Delete disposable exports and validation caches once their evidence is saved.

Delivery records up to 2026-11-17 are in git history at `049f8ce1f`.
