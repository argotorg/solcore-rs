# Conventions

This page covers:
- how the code is laid out;
- where a new declaration goes;
- which proof rules hold everywhere;
- how to find code by an older module path.

## Layout of an area

| Place | Contents |
| --- | --- |
| `Solcore/<Area>.lean` | The umbrella. It imports the area, and its module doc says what to read first. |
| `Solcore/<Area>/<Name>.lean` | The front: the definitions that make up the specification, and the main theorems. Each file opens with a module doc that names its main declarations. |
| `Solcore/<Area>/Internal/<Topic>.lean` | Everything else, by topic: supporting lemmas, case analyses, certificates, receipts and executable helpers. |

A large part of an area has its own subdirectory, laid out the same way. Examples are
`Solcore/Syntax/Parser`, `Solcore/Syntax/Grammar` and
`Solcore/SourceSemantics/CoreLowering`.

**Sections and namespaces.**
- Most `Internal/` files, and some front files, were merged from many small modules.
- Each merged part is a `section`. It starts at a line `-- leanmerge: from <old module>` and keeps
  the namespace of that old module, such as `Solcore.SourceSemantics.CoreLowering.Foo`.
- So a namespace names a section, not a file. To find a declaration, search for its name or for the
  marker; do not derive a path from its namespace.
- Namespaces were left as they were, because renaming them would rename most declarations.

## Where a new declaration goes

- **A definition that theorems are stated over, or that the public API exposes.** Put it in the
  front file of its topic, and its laws in `Internal/`. ContractRuntime follows this split most
  closely; [its page](contract-runtime.md) lists the front files that keep laws, and why.
- **A main result.** This is a theorem that README's Proof status would name. Put it in the front next to the theorems of its kind, and its helper lemmas in `Internal/`.
- **Anything else.** Put it in the `Internal/` file of its topic; each area's page lists the topics.
  - Add it to the section whose namespace fits.
  - For a new topic, start a new section at the end of the file with its own namespace.
  - Do not add `-- leanmerge:` markers to new code. They record where merged code came from.
- **A new file.**
  - Create one when no topic fits, or when an existing file would grow past about 6,000 lines.
  - The target is 1,000 to 4,000 lines on one topic.
  - Two files are far larger: `SourceSemantics/Internal/Inference/Soundness` and
    `SourceSemantics/Internal/Substitution/StructuralLaws`. Each was one module before the layout,
    and they stay whole.
- **Build and import.**
  - `lake build` builds every module under `Solcore/`, imported or not: the library's glob is
    `Solcore.*`.
  - Import a new front file from the area's umbrella, directly or through another front file.
  - A few modules are left out of their umbrella on purpose. `SourceSemantics/CompiledBodies` and
    `SourceSemantics/Staging/Preservation` use Core lowering files, so the Core lowering umbrella
    imports them. `Synthesis/Source/ScalarMeaning/` and some synthesis families are reached only
    from tests. Each area's page says what its umbrella leaves out.
  - A test runs only once it is registered; see [Tests](tests.md).

## What moving code can change

Moving a declaration to another file keeps its statement. It can still change what other proofs
see.

- **`@[simp]` reach.**
  - A `@[simp]` lemma is active in every module that imports its file.
  - Merging two files gives each importer the other's simp lemmas. That can change what `simp` does
    far away.
  - This is why some files on one topic stay separate. The Core primitive laws are an example (see
    [Core](core.md)).
  - When a move breaks a proof in another area, regroup the files instead of editing that area.
- **Instances.** Instances spread to importers the same way.
- **`private` is per file.**
  - A private helper is visible only in its file, so a proof that unfolds a private definition must
    stay in that file.
  - Two merged files cannot both declare a private helper with the same namespace and name.
- **Matchers and equation lemmas.** Lean reuses a structurally equal matcher within a module.
  Moving a definition can therefore change the binder names in its equation lemmas (`.eq_1`,
  `.eq_def`), which proofs that rewrite with them may notice.

[Workflow](workflow.md#refactoring-without-changing-declarations) describes the tools that check a
pure move.

## Proof rules

- **No `sorry`, `admit`, new axioms or native evaluation in the protected modules.**
  [`scripts/check-kernel.mjs`](../../scripts/check-kernel.mjs) checks them: every file under
  `Solcore/Abi`, `Solcore/Core`, `Solcore/Util`, `Solcore/ContractRuntime`, `Solcore/Resolved`,
  `Solcore/SourceSemantics`, `Solcore/Synthesis/Source/ScalarMeaning`, `Solcore/TypeSystem`,
  `Solcore/Frontend`, `Solcore/Syntax`, `Solcore/Workspace`, `Solcore/Evm` and `Solcore/Prove`,
  the umbrellas beside them, and every project module these import. A missing one is an error.
  - **The source.** It rejects any line that contains one of these as a whole word: `sorry`,
    `admit`, `axiom`, `partial`, `unsafe`, `noncomputable`, `extern`, `implemented_by`,
    `native_decide`, `ofReduceBool`, `trustCompiler`, `sorryAx`, `skipKernelTC`, and `+native`.
    The check is textual, so the words also fail in comments and docstrings. Prose such as "a
    partial result" fails there too: write "an incomplete result" instead. `--source-only` runs
    this part alone, before a build.
  - **The built modules.** After `lake build` it runs
    [`scripts/kernel-policy.lean`](../../scripts/kernel-policy.lean): no constant of a protected
    module reaches an axiom beyond `propext`, `Classical.choice` and `Quot.sound`, and no theorem
    reaches a project constant whose executed code may differ from its checked definition (not
    marked safe, without a checked body, opaque, with an alternative or external implementation,
    or without executable code). Two kinds that Lean generates are admitted, each identified by
    Lean's own data rather than by its name: the `T.ctorIdx` of an inductive type `T` with its
    alternative implementation, which reads the constructor's tag, and the `_functional` of a
    definition by `partial_fixpoint`, which has no executable code. The few that Lean's
    `deriving` generates under a theorem are listed there with their reason.
  - **Tests.** `#solcore_check_axioms` makes the same check from the declarations it names, and
    checks again with the kernel those of the current file they reach. Tests outside the protected
    modules may decide a fixture with `native_decide`.
  - **The kernel's own check.** A module's declarations were checked by the kernel when it was
    built, unless an option switched that off.
    [`scripts/kernel-replay.lean`](../../scripts/kernel-replay.lean) adds them again with checking
    on: `lake env lean --run scripts/kernel-replay.lean -j2 MODULE…`. It is not part of the
    checks above. `Solcore.Test.ProofPolicy` fails it on purpose.
- **Warnings are errors.** The package sets `warningAsError`, so an unused variable or a deprecated
  name fails the build.
- **Front theorems state what the project claims.** Change one only deliberately. When you do,
  update README's Proof status and the area's guide page with it.

## Documentation

- Write docs in English.
- **Module docs.**
  - Each front file opens with a module doc that names its main declarations.
  - Each umbrella's module doc says what to read first.
  - Keep them current when you add or move a main declaration.
- **Guide.** This guide describes the code as it is.
- **Links.** When you rename or move a file, update its links in the README and this guide.

## Following older notes

Older commit messages name module paths that the current layout does not have.

- **Moves.** Each merged section starts with the marker `-- leanmerge: from <old module>`. Search
  for it, as in `git grep -n "leanmerge: from Solcore.Core.Store"`, to find the file and section
  that hold an old module.
- **Splits.** Many old modules were split before they were merged, nearly all into definitions for
  the area's front and laws for `Internal/`. The marker that names the old module finds one part;
  search for the name of a declaration in the other part to find it.
- **Earlier merges.** Some sections carry a heading `## Consolidated module: …` from an earlier
  merge, which the moves map does not list.
- **Names.** Declarations kept their names, so a search for a name from an older note finds it.
  The exceptions are private helpers: the refactor renamed some to avoid clashes, most with a
  `_variant` suffix, and removed identical private copies.
