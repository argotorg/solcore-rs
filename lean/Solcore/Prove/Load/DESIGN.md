# Loading K documents: design (L3a)

`solcore_load <Namespace> from "<file>" hash "<hash>"` reads a `solcore.k/1` document while the
file holding the command is elaborated and adds a `Solcore.SourceSemantics.Program` with the
constants and facts proofs name. Numbers below are for std's document of the prototype
(827 KB; 34 adts, 53 traits, 217 impls, 480 functions, 5.5k nodes) on Lean 4.33.1.

## 1. How the program is built

1. Read the file (a path relative to the file holding the command) and parse it (13 to 48 ms).
2. Check the format name, the stated hash against the document's `hash`, and each dependency's
   name and hash against a library loaded in an imported module (kept in an environment
   extension, as the prototype's). Any mismatch is an error and nothing is added.
3. Build Lean values of the real types (`ProgramFunctionSignature`, `TypedSource`, …) in
   `Except`: `bad` (the document is wrong: dangling name, wrong arity; an error) or `form` (a
   form the Lean side cannot write: that definition is left out, with the reason).
4. Run `validateSourceGraph`, `validateSourceLocalIdentities` and
   `validateSourceRequirementOwnership` on each body's value. A failing body is left out with
   the validator's error as its reason; the tests pin that the fixtures have none.
5. Turn the values into terms with `ToExpr` (55 types derive it unchanged; `ProgramPredicate`
   and the evidence type are written by hand) and add definitions with `addDecl`.

### Constants

A definition `std:std.add` gets constants under `Sol.Std.std.add`: the namespace, then the K
name without its library, split at the dots outside brackets, a piece quoted when it is not an
identifier (`Sol.Std.std.«impl#Num<$0>».fromInteger`). std's 784 names stay distinct.

| Constant | Type | For |
| --- | --- | --- |
| `<def>.id` | `Resolved.DeclarationId` (`ProgramImplMethodId` for an impl's method) | every cataloged definition |
| `<def>.signature` | the catalog's entry (`ProgramDataSignature`, `ProgramTraitSignature`, `ProgramImplementationSignature`, `ProgramFunctionSignature`, `ProgramImplMethodSignature`) | the same |
| `<fn>.requirements` | `List SolvedRequirement` | every loaded body |
| `<fn>.source` | `TypedSource` | the same |
| `<fn>.definition` | `FunctionDefinition` or `MethodDefinition`, naming the two above | the same |
| `<fn>.numbered` | theorem: node `k` of `<fn>.source` has occurrence `⟨owner, k⟩` | the same |
| `Sol.Std.module` | `Workspace.ModuleId` | the library |
| `Sol.Std.signatures`, `Sol.Std.program` | `ProgramSignatures`, `Program`: literal lists of the constants above | the library |
| `Sol.Std.sorted` | theorems: each catalog list's ids are of `Sol.Std.module` with increasing index | the library |
| `Sol.Std.names`, `Sol.Std.leftOut` | `List (String × Resolved.DeclarationId)`, `List (String × String)` | the name table; what is left out, with reasons |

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

Expected for std in step 2: 4 to 6 s to elaborate, an olean of 3 to 5 MB.

## 2. A second library on top of std's

`Sol.Main.program := Sol.Std.program.extend own`, where `extend` appends main's own lists to
each of the base's (catalog lists, `functions`, `methods`). std's definitions are std's
constants at std's ids; main's are numbered in `Sol.Main.module`.

```lean
structure Program.Extends (base program : Program) : Prop where  -- each list a prefix
  functions : base.signatures.functions <+: program.signatures.functions
  …                                     -- implRules, traits, implementations, dataTypes
  definitions : base.functions <+: program.functions
  methods : base.methods <+: program.methods

theorem Sol.Main.extends : Sol.Std.program.Extends Sol.Main.program  -- by `extends_extend`
```

with reflexivity, transitivity, and the transfers: membership, a successful `find?`,
`resolutionRules` (the builtin rules, then a prefix). A lookup by an id of the other module
skips the base's list by one cheap comparison (`sorted`). Only a chain of dependencies loads
(main on std; a library with two independent dependencies is refused, as in the prototype).

## 3. Section 11 of the spec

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

## 4. Where the spec differs from the code or the documents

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
   `loadGeneric` (in predicates only) and `std.memberAccessBase` (nowhere). No `fn` node names
   one today, so matching gives all 533 `fn` nodes exactly; a body that names one before R3's
   `tyArgs` is left out.
3. **There is no builtin string type.** `string` is std's adt `std:std.string` and loads. What
   is missing is the string literal (22 in std, 4 in ERC20, each with builtin `Str` evidence).
   Six adts of std and one of ERC20 have no constructors; they load.
4. **Literals.** None is at plain `integer`: 291 at `word`, 2 at `comptime(integer)`, 1 at
   `comptime(word)`; all decimal, none with `via`. The four pattern literals are at `word`.
5. **Default impls.** std has 12 (the PoC reaches `impl#Num<$0>`, with six assumptions). The
   semantics never reads `isDefault` and evidence names an impl by id, so they load as rules.
6. **`given i`** becomes `.assumption predicate`, found by the first equal predicate, so two
   equal assumptions would be one. No definition has two today; one that has is left out.
7. **`validateSourceRequirementOwnership`** takes `List Requirement` (id and predicate), not
   the solved rows; the three validators are in `Solcore.Frontend.SourceInference.Detail`.
8. **Modules.** std's names span six modules (`std`, `opcodes`, `dispatch`, `StorageGeneric`,
   `ABIGeneric`, `Generic`); the one module of the spec collapses them in ids, and the Lean
   names keep them.
9. Confirmed as the spec says: with `wherePredicates := []`, `methodAssumptions` is the impl's
   predicates then the method's, K's order for `given`; selection is by name (seven impls list
   methods in another order than their trait); no trait or impl method has type parameters or
   assumptions of its own; every function ending in an expression statement returns `unit`;
   all 1,360 calls have the callee's argument and result types.

## 5. Left out, and tests

Expected under the spec's rules (step 2 pins the real counts):

| | signatures | bodies loaded | wait for assembly (L3b) | bodies left out |
| --- | --- | --- | --- | --- |
| std | 462 of 480 functions, 203 of 217 impls, all adts and traits | 363 | 82 | 17: 15 string literal, 1 `super` evidence, 1 refused by the writer |
| ERC20's main | 19 functions, 1 impl, 1 adt | 14 | 2 | 3: 2 string literal, 1 `invokable` evidence |
| the 76 reached | 76 | 62 | 14 | 0 |

The 18 functions and 14 impls of std without a signature have `sum`, `invokable` or `Str` in
it.
`#solcore_left_out Sol.Std` prints each left-out name with its kind and reason; with `summary`
it prints the count for each reason.

Tests are Lean files under `Solcore/Prove/Load/Test/`, built by the library's glob as the
evaluator's are, so no shared file changes: fixture copies of `std.k.json` and `erc20.k.json`
and three small planted documents (wrong format, wrong stated hash, dangling name) with
`#guard_msgs` on the refusal; a dependency loaded at another hash refused; counts as theorems
by `rfl` and the left-out summary by `#guard_msgs`; lookups of a few named definitions and
nodes as theorems by `rfl` or `decide`, through the positional lemmas and directly; `Extends`
used to carry one std lookup to `Sol.Main.program`.

## 6. Limits

- The stated hash is compared with the document's `hash` field; the loader does not recompute
  it from the content.
- The validators run on the values, not on the constants; the two are tied by the `ToExpr`
  instances (derived, two by hand), which the `rfl` tests exercise.
- Size: about 1,800 lines of library and 300 of tests, beside the fixtures (850 KB).

## 7. Questions for the main session

1. `comptime` erased from types with the flags kept (difference 1), instead of the spec's
   `.comptime t` and `returnComptime := false`?
2. Default impls loaded as ordinary rules (difference 5)?
3. The reader from JSON to values is recursive over `Lean.Json`, a nested type: `partial def`
   in `Solcore/Prove/Load` (elaboration-time code only; `scripts/check-kernel.mjs` forbids the
   word in its roots, of which `Solcore/Prove` is none), or fuel?
4. Lookups by position with facts on demand (section 1), and who owns carrying laws to an
   extending program: laws over every `p` extending std's with transfer lemmas, or a
   monotonicity theorem of the judgments (section 3)?
5. The Lean names (`Sol.Std.std.add.id`, …) and tests with an 827 KB fixture under
   `Solcore/Prove/Load/Test/`: any objection?
