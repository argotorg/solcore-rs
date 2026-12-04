# Loading K documents: design (L3a, L3c)

`solcore_load <Namespace> from "<file>" hash "<hash>"` reads a `solcore.k/1` document while the
file holding the command is elaborated and adds a `Solcore.SourceSemantics.Program` with the
constants and facts proofs name. L3a built the loader on the prototype's documents; L3c takes
it to all of std (`s3-loading-spec-std.md`): the prelude (section 3), a chain of libraries
(section 2) and the forms of section 4. The costs of section 1 were measured on the
prototype's std (827 KB, 480 functions, 5.5k nodes) on Lean 4.33.1.

## 1. How the program is built

1. Read the file (a path relative to the file holding the command) and parse it (13 to 48 ms).
2. Check the format name, the stated hash against the document's `hash`, and each dependency's
   name and hash against a library loaded in an imported module (kept in an environment
   extension, as the prototype's). Any mismatch is an error and nothing is added.
3. Build Lean values of the real types (`ProgramFunctionSignature`, `TypedSource`, …) in
   `Except`: `bad` (the document is wrong: dangling name, wrong arity; an error) or `form` (a
   form the Lean side cannot write: that definition is left out, with the reason). This is
   `readLibrary : Option Library → Json → D Library` (`Library.lean`), a plain function that
   runs outside the command too. Every reader is structural on a fuel argument: `Lean.Json`
   is a nested type, and the kernel check's roots allow no other kind of recursion.
4. Run `validateSourceGraph`, `validateSourceLocalIdentities` and
   `validateSourceRequirementOwnership` on each body's value. A failing body is left out with
   the validator's error as its reason; the tests pin that the fixtures have none.
5. Turn the values into terms with `ToExpr` (64 types derive it; the identity, the span, the
   syntax nodes, `ProgramPredicate` and the evidence type are written by hand) and add
   definitions with `addDecl`.

### Constants

A definition `std:std.add` gets constants under `Sol.Std.std.add`: the namespace, then the K
name without its library, split at the dots outside brackets, a piece quoted when it is not an
identifier (`Sol.Std.std.«impl#Num<$0>».fromInteger`). std's 784 names stay distinct.

| Constant | Type | For |
| --- | --- | --- |
| `<def>.id` | `Resolved.DeclarationId` (`ProgramImplMethodId` for an impl's method) | every definition with an identity, left-out ones too; every method of a loaded impl |
| `<def>.signature` | the catalog's entry (`ProgramDataSignature`, `ProgramTraitSignature`, `ProgramImplementationSignature`, `ProgramFunctionSignature`, `ProgramImplMethodSignature`) | every definition with a signature; an impl names its methods' constants |
| `<fn>.requirements` | `List SolvedRequirement` | every loaded body |
| `<fn>.source` | `TypedSource` | the same |
| `<fn>.definition` | `FunctionDefinition` or `MethodDefinition`, naming the two above | the same |
| `<fn>.numbered` | theorem `Numbered <fn>.requirements <fn>.source`: node `k` has occurrence `⟨owner, k⟩` and row `k` has requirement `k` | the same |
| `Sol.Std.module` | `Workspace.ModuleId` | the library |
| `Sol.Std.own` | `Program`: literal lists of the constants above | the library's own definitions |
| `Sol.Std.sorted` | theorem `ProgramSorted Sol.Std.module Sol.Std.own`: each catalog list's ids, and the loaded functions' owners, are of the module at increasing indices | the library |
| `Sol.Std.program`, `Sol.Std.extends`, `Sol.Std.module_ne`, `Sol.Std.apart`, `Sol.Std.distinct` | section 2 | the library on the ones under it |
| `Sol.Std.names`, `Sol.Std.leftOut` | `List (String × Resolved.DeclarationId)`, `List (String × String × String)` (name, kind, reason) | the name table; what is left out |

The prelude is on no other library: it has `Sol.Prelude.program` in place of `own`, with
`sorted` and `distinct` on it.

Every id, the module, the empty span and the empty syntax nodes are written as references to
constants, never repeated as literals. The same tables are kept in the environment extension
for commands (`#solcore_left_out`) and for L5's tactics. The contracts table comes with L3b.
There are no context constants: a context is per instantiation and is made by the evaluator's
`functionBodyInstance`; the loader's facts are about the catalog and the uninstantiated source.

### Form and cost (measured on a slice: 480 bodies of std's real sizes, 6,400 nodes)

| | |
| --- | --- |
| values to terms | 10 to 90 ms |
| `addDecl`, one constant for each body | 0.2 to 0.6 s; file 3.4 s with imports; olean 4.2 MB |
| the same with one constant for each node | 1.1 s; olean 5.7 MB |
| the same compiled (`addAndCompile`) | 26 s; olean 84 MB |
| kernel: `decide ("std" = "std")` | 1.6 ms (15 characters: 6.6 ms) |
| kernel: two equal `DeclarationId`s | 2.1 ms once in a check, then cached; different libraries 49 µs |
| kernel: `find?` by id over 480 literal entries | 35 to 46 ms (70 µs an entry) |
| kernel: `list[479]?` | 10 ms (22 µs a step) |
| kernel: `lookupExpression?` in a body of 211 nodes | 11 to 27 ms; in a small body 3 ms |
| kernel: checking the numbering of 211 nodes | 40 ms |

What follows from it:

- **Data is added uncompiled.** Adding is cheap in any shape; compiling is not. So `#eval` and
  `#guard` cannot run on loaded constants (the compiler panics on them): the validators run on
  the values at load, and tests state facts as theorems.
- **Lookups go by position, not by comparing ids.** `<fn>.numbered` and `Sol.Std.sorted` are
  checked once by the kernel when the library loads (1 to 2 s for all of std, estimated from
  the table). General lemmas in `Solcore/Prove/Load/Lookup.lean` then give
  `source.lookupNode? ⟨source.owner, k⟩ = some node` from `source.nodes[k]? = some node`, and
  `list.find? (·.id = x.id) = some x` from `list[k]? = some x`; the premise is `rfl` with no
  string compared. Holes in the numbering (a left-out definition keeps its index) do not
  matter to `sorted`.
- **No lookup fact is made eagerly.** A stored theorem for each of 5.5k nodes and 1,000
  catalog entries costs tens of seconds if by `decide`, and is not needed by position: L5 can
  make a fact when a proof touches a node (a `simproc` from `numbered` and the extension's
  table), or for one function at a time. Node constants (`<fn>.node k`) are not made; they are
  cheap to add later if L5 wants small goals.
- Deciding the evaluator's tests whole in the kernel (several 480-entry searches for each call
  node) would take minutes for the PoC: L5 rewrites lookups with lemmas.

Measured on the prototype's std: the file that loads it took 2.7 s (imports 0.7 to 1.2 s,
reading and building the terms 0.8 s in the interpreter, the kernel 0.8 s for 3,000 constants
with the numbering facts), olean 4.5 MB. All of std (twice the document) takes about 9 s and
8 MB, and ERC20's main on it 2 s and 1 MB.

## 2. A library on the ones under it

Libraries load in a chain: the prelude, std on it, main on std. A document that depends on
no library is loaded on the prelude, one that depends on a library on that library; two
independent dependencies are refused. `Sol.Std.program := Sol.Prelude.program.extend
Sol.Std.own` and `Sol.Main.program := Sol.Std.program.extend Sol.Main.own`, where `extend`
appends the library's own lists to each list of the program under it (catalog lists,
`functions`, `methods`). A definition is its library's constant at its library's id.

```lean
structure Program.Extends (base program : Program) : Prop where  -- each list a prefix
  functions : base.signatures.functions <+: program.signatures.functions
  …                                     -- implRules, traits, implementations, dataTypes
  definitions : base.functions <+: program.functions
  methods : base.methods <+: program.methods

theorem Sol.Main.extends : Sol.Std.program.Extends Sol.Main.program  -- by `extends_extend`
```

with reflexivity, transitivity, and the transfers: membership (`function_mem`,
`definition_mem`, `method_mem`, or a list's field), a successful `find?` (`trait?`,
`implementation?`, `dataType?`, or `find?_of_prefix` on a list's field), `resolutionRules`
(the builtin rules, then a prefix).

A library's own entry is found in its program from its position in `own`:

```lean
theorem Sol.Main.sorted : ProgramSorted Sol.Main.module Sol.Main.own
theorem Sol.Main.apart : ProgramApart Sol.Main.module Sol.Std.program  -- no id of main's module
theorem Sol.Main.distinct : ProgramDistinct Sol.Main.program           -- no id twice in a list

theorem ProgramSorted.function?_extend (sorted : ProgramSorted module own)
    (apart : ProgramApart module base) (at_index : own.signatures.functions[index]? = some f) :
    (base.extend own).signatures.functions.find? (fun c => decide (c.id = f.id)) = some f
```

and likewise `trait?_extend`, `implementation?_extend`, `dataType?_extend`,
`definition?_extend`; membership is `Program.function_mem_extend`, `definition_mem_extend`,
`method_mem_extend`. The search passes over the lists under the library without comparing an
entry. `apart` is proved along the chain: each library under it is sorted in a module that
differs (`ProgramSorted.apart`, the modules compared once by `decide`), put together by
`ProgramApart.extend`. `module_ne` is the difference from the module directly under it.

`solcore_position% Sol.Std.std.ge.signature` is the entry's position in its library's own
list (`X.signature` among the functions, traits, impls or data types; `X.definition` among
the loaded bodies of functions or of methods), read from the environment extension, so that
no proof or test writes the number: `(index := solcore_position% …) rfl`.

## 3. The prelude

`Sol.Prelude` is the loader's own library, under every other, loaded by
`solcore_load_prelude` in `Prelude.lean` from a K document the loader builds
(`PreludeDocument.lean`), so the ordinary reader and validators check it. Its module is an
external library named `prelude`. It holds what solcore-rs has as builtins and the semantics
as ordinary definitions:

- **`sum<a, b>`** with `inl(a)` and `inr(b)`. A `{sum: [t, u]}` is the data type at `[t, u]`;
  the builtin constructors `inl` and `inr` are its constructors, in a call and in a pattern.
- **`invokable<self; args, ret>`** with `invoke(self, args) -> ret`, and the impl
  `invokable<n>` for each number of parameters from 0 to `invokableBound` (8), with the head
  `invokable<fn(a1, …, an) -> r; A, r>`: `A` is unit, `a1`, or right-nested pairs. Its
  `invoke` takes `args` apart by one pattern and calls `self`, an indirect call.
  - Builtin evidence of `invokable` at a function type is the impl of the type's number of
    parameters, counted in the document; more than the bound is refused with that reason.
  - A call with `invoke: ε` is the method call of `invoke` with ε on the callee and the one
    argument. The callee is a parameter or local, read at its declared type, which must be
    the evidence's subject.
  - The heads overlap as Lean types, more than in the document: a function type's parameters
    are one packed type, so `fn() -> r` and a function of one unit parameter are the same
    type, as `fn(a, b) -> r` and a function of one pair. Evidence names its impl, and no
    rule asks for coherence.

## 4. The forms all of std adds

- **A match over several scrutinees** is a match on their tuple, with tuple patterns; the
  resolution keeps the scrutinees as `parts`.
- **`for`**: the for-loop form, with `init` and `post` as items; a block among them is
  flattened when it holds only items.
- **A local of a one-value type without an initializer** (`let p : Proxy<…>;`) gets the
  type's one constructor as its initializer, when the type is a data type with exactly one
  constructor without fields. Any other `let` without an initializer stays so.
- **Comptime integer builtins** are the semantics' builtin functions of the same names.
- **Modules.** A library has one module in ids (S1). A definition's name in its entry is the
  document's without the library and its module's path, the longest of the document's
  `sources` that begins it (`std:unchecked.signed.f` is `f`); Lean names keep the path.
- **A library's name** other than `std` and `main` gives an external library of that name.

- **A struct's field read** (`project`) is `member` at the field's position, named by the
  constructor's `fieldNames`, when the data type has exactly one constructor; a field of any
  other data type is left out.
- **Intrinsics.** A function with `intrinsic` and a body loads as any other. One without a
  body (the five string operations) has its signature and no definition, and a body that
  uses it is left out too, until the semantics has the operation.

Waiting for other lanes: strings (L9) and assembly bodies and contracts (L3b).

### Superclasses

The semantics takes nothing out of evidence, so a list of assumptions is closed
(`Catalog.close`, the frontend's `superclassClosure`): the written list, then the
superclasses it implies and does not hold, in the order they are first reached.

- A trait's `supers` are its `where` predicates, as the frontend has them.
- A function's `scheme.predicates` is its closed list; `declaredPredicates` is the written
  one. A method's own assumptions likewise.
- An impl's `wherePredicates` (its rule's) is its closed list, then its trait's superclasses
  at its head; `declaredWherePredicates` is the written list. A superclass that is also
  written is there twice, with equal evidence at every use (`impl#Num<$0>`: the frontend
  would state it once).
- Evidence. `given i` is the `i`-th written assumption. `impl N` with `sub` has a premise for
  each of N's `where` predicates: `sub`'s for the written ones; for each one the closure
  adds, the evidence of the earlier one it is a superclass of, taken as `super` below; and
  N's `supers`, with N's type arguments put in and each assumption replaced by the premise
  of it. `super` of ε at `k` is the assumption of that superclass when ε is an assumption,
  and when ε is by an impl, its premise at place `k` among the last ones.
- A use of a function has a row for each predicate of the callee's closed list: the document
  states evidence of the written ones, the rest is taken from theirs in the same way.
- An impl's `supers` are read after those of each impl they name (in rounds, since the
  document's order is free). An impl with `refused` in their place is left out with that
  reason. A document without the field has no superclass evidence (the prelude's, and any
  whose traits have no superclass).

## 5. Section 11 of the spec

- **Empty syntax nodes.** Every `source` field has an empty node of its kind (`FunctionDecl`,
  `EnumDecl`, `EnumConstructor`, `TraitDecl`, `TraitMethod`, `ImplDecl`, `ImplMethod`): one
  hand-written constant each in the loader's module, and one empty `SourceSpan`.
- **A statement node's `type`.** No dynamic rule reads it: `.unit`. What the rules read of
  types: a match's scrutinee node, an assignment's place, a binder's scheme body (the cell),
  and operand types of `unary` and `binary`, which the loader never writes.
- **`comptime`.** No dynamic rule reads the marker or a flag; `runtimeType` erases the marker.
  See difference 1.
- **Unit and pairs** are `.tuple []` and `.tuple [a, b]`; a constructor without fields is
  `.constructor instantiation []`.
- **Constants and `rfl` facts**: section 1.
- **A law for every program extending std's.** Possible in principle: over loaded sources no
  success rule has a negative premise about the program (the one such premise, a primitive
  coercion step's, needs `coercions ≠ []`, which the loader never writes), and every lookup is
  a `find?` or a membership. Either laws are stated for every `p` with `Extends Sol.Std.program
  p` and each evaluator lookup has a transfer lemma, or laws are proved over `Sol.Std.program`
  and carried by one monotonicity theorem of the judgments. Not the loader's to decide
  (question 4); the loader gives `Extends` and the list transfers either way.

## 6. Where the spec differs from the code or the documents

Found against S1's spec on the prototype's documents (L3a); the numbers are those documents'.

1. **`comptime`.** The spec writes `{comptime: t}` as `.comptime t` and `returnComptime :=
   false`. The frontend strips an outer marker into flags (a parameter's `comptime` with the
   bare type, `returnComptime := true`). In the documents the marker is only at the top of a
   type or of a callee's parameter or result, and node types disagree with declared types up to
   it: `std:std.impl#Num<$0>.fromInteger`, which the PoC reaches, calls `Typedef.abs` at
   `fn(word) -> comptime($0)` where the trait says `-> $0`; five `method` nodes and one `ctor`
   node of `impl#Int<uint256>.fromInteger` likewise. Proposed: erase the marker from every
   type and keep the flags (`ProgramFunctionParameter.comptime`, `returnComptime`,
   `comptimeLocal`, the instantiation's two fields); a trait method's parameter has no flag in
   K, so it is taken from the marker.
2. **Type parameters outside the signature.** "Every type parameter occurs in its function's
   signature" is false for five: `ABIGeneric.encode`, `decode`, `StorageGeneric.storeGeneric`,
   `loadGeneric` (in predicates only) and `std.memberAccessBase` (nowhere). A `fn` node of
   solcore-rs's documents states its `tyArgs`, which the reader takes and checks against the
   use's type; without them the arguments come from matching the type.
3. **There is no builtin string type.** `string` is std's adt `std:std.string` and loads. What
   is missing is the string literal (each with builtin `Str` evidence); section 4.
   Six adts of std and one of ERC20 have no constructors; they load.
4. **Literals.** None is at plain `integer`: 291 at `word`, 2 at `comptime(integer)`, 1 at
   `comptime(word)`; all decimal, none with `via`. The four pattern literals are at `word`.
5. **Default impls.** std has 12 (the PoC reaches `impl#Num<$0>`, with six assumptions). The
   semantics never reads `isDefault` and evidence names an impl by id, so they load as rules.
6. **`given i`** becomes `.assumption predicate`, found by the first equal predicate, so two
   equal assumptions would be one. No written list has two today; a definition whose list
   has is left out.
7. **`validateSourceRequirementOwnership`** takes `List Requirement` (id and predicate), not
   the solved rows; the three validators are in `Solcore.Frontend.SourceInference.Detail`.
8. **Modules.** std's names span 12 modules, two of them under `unchecked`; the one module of
   the spec collapses them in ids, and the Lean names keep them.
9. Confirmed as the spec says: `given i` counts the impl's written predicates, then the
   method's; selection is by name (seven impls list
   methods in another order than their trait); no trait or impl method has type parameters or
   assumptions of its own; every function ending in an expression statement returns `unit`;
   all 1,360 calls have the callee's argument and result types.

## 7. Left out, and tests

`#solcore_left_out Sol.Std` prints each left-out name with its kind and reason; with
`summary` it prints the count for each reason. A body is said to wait for assembly only when
nothing else keeps it out. Over solcore-rs's document of all of std, each remaining reason
waits for another lane:

| Reason | Waits for |
| --- | --- |
| an impl of the builtin trait `Str`, and its method | strings: L9 |
| a string literal | strings: L9 |
| an intrinsic without a body, and a use of one | strings: L9 |
| an assembly statement | L3b (the EVM model's decoder) |

The counts are pinned in `Test/Loaded.lean` and `Test/Reader.lean`.

Tests are Lean files under `Solcore/Prove/Load/Test/`, built by the library's glob as the
evaluator's are, so no shared file changes:

- `Std.lean`, `Main.lean`: the two loads alone, from `fixtures/std.k.json` and
  `fixtures/128minierc20.k.json` (copies of solcore-rs's documents). A file that needs
  `Sol.Std` or `Sol.Main` imports these.
- `Loaded.lean`: the prelude's entries, the chain's facts, the left-out lists by
  `#guard_msgs`, named definitions at their positions, lookups from a position through
  `Numbered`, `ProgramSorted` and `ProgramApart`, std's and the prelude's entries in every
  program that extends std's, and each form of sections 3 and 4 in a body of std.
- `Refused.lean`: planted documents with `#guard_msgs` on the refusal (wrong format, wrong
  stated hash, dangling name, a dependency that is not loaded or is loaded at another hash, a
  library loaded twice, the prelude's name), a planted pair of libraries that loads, a
  library of another name with `invokable` evidence at and past the bound, and one with a
  chain of three traits: `super` of `super`, impls in an order that makes one wait for
  another, `refused` superclass evidence, a field of a struct and of another data type, an
  intrinsic without a body and a use of it.
- `Reader.lean`: `readLibrary` run by `#eval` on the prelude, std and two contracts: what
  loads of each, each of the three validators on every loaded body, the impls of `invokable`
  the contracts' evidence names, and the functions that `mint`, `transferFrom` and `approve`
  reach.

## 8. Limits

- The stated hash is compared with the document's `hash` field; the loader does not recompute
  it from the content. Lake does not track the document: a changed document rebuilds its
  loading file only because the hash in the line has to change with it.
- The validators run on the values, not on the constants; the two are tied by the `ToExpr`
  instances (derived, two by hand), which the `rfl` tests exercise.
- A library is on at most one other, and has one module.
- Forms the reader refuses, none of them in std (spec section 7): a lambda, a method or
  builtin function that is not called, a constructor with fields as a value, a literal
  pattern at a type that is not builtin, a call through `invokable` of a callee that is no
  parameter or local.
- `program.methods` has no `sorted` fact (a method's identity is an impl's and a position),
  so that no two loaded methods share an identity is by evaluation today.
- Contracts are not loaded (`contracts := []`; L3b); a contract has an identity and a name in
  `names`.
- The entry kept in the environment extension holds the library's catalog with those of the
  libraries under it, so main's olean repeats std's signatures.

## 9. Decisions of the main session (2026-12-04)

1. `comptime` is erased from every type and the flags are kept (difference 1).
2. Default impls load as ordinary rules, with `isDefault` as the document says.
3. The reader uses fuel: `Solcore/Prove` is a root of `scripts/check-kernel.mjs`.
4. Lookups go by position with facts made on demand. Laws are stated for every `p` with
   `Sol.Std.program.Extends p` and proved through the transfer lemmas; there is no
   monotonicity theorem of the judgments in the PoC. How a law is stated and used is L5's.
5. The Lean names and the fixtures under `Solcore/Prove/Load/Test/` stand; the fixtures are
   the writer's final documents of all of std and of the two contracts.
