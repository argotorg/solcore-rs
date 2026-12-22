# Publishing proof libraries

`solcore --emit-sail` writes a `<library>.sail.json` document for each reachable library.
Import `Solcore.Prove.Load` to load a `solcore.sail/1` library. The import supplies
`Sol.Prelude`, built by `solcore_load_prelude`. A project imports std's loader `SolStd.Std`
from [`std/proofs`](../../../../std/proofs). The loader tests load the document of std
that the driver's tests keep, `crates/driver/tests/fixtures/sail/std.sail.json` (`Test/Std.lean`).

```lean
import Solcore.Prove.Load
import SolStd.Std

solcore_load Sol.Main from "main.sail.json" hash "…"
#solcore_left_out Sol.Main
#solcore_left_out Sol.Main summary
```

The path is relative to the Lean file. The loader checks the format, the stated hash,
the digest it recomputes from the document (`Digest.document`) and dependency hashes.
A library read again from its document for a label has the digest it was loaded at. A library with no dependency loads on the prelude. A
library with one dependency loads on that library. Lake tracks the load command,
so a regenerated document needs its new hash in the command.

## From document to program

`readLibrary` in `Library.lean` is the executable reader. It resolves names to
declaration IDs in document order across data types, traits, implementations,
standalone functions and contracts. An implementation method has its
implementation's ID and its index in that implementation. Missing references and
malformed declarations are errors. An unsupported form leaves out the affected
entry with a reason and preserves its allocated identity. A standalone function
with the name of an adt or a trait of its library, such as std's `uint8(w)` beside
`uint8` or the function that makes an interface's handles beside the interface's
trait, is under that name with `.function` after it (`std:unsigned.uint8.function`,
as a method is under its impl's name), so the two have constants of their own; a
reference finds it by its kind.

The body reader numbers nodes in preorder and records each requirement at the
node that owns it. A trait method's own assumptions, such as std's
`CanStore.store` `where a: CanWrite<b>`, are closed at the trait's parameters; a
call of it has the primary row, then a row for each of them, from the call's
`own` evidence. A trait method with type parameters of its own is left out. Each
statement carries the result type prescribed by
`StatementHasType`, computed from the enclosing return type and child facts.
Every loaded body passes `validateSourceGraph`,
`validateSourceLocalIdentities` and `validateSourceRequirementOwnership`.
Assembly uses `Evm.Yul.Block.ofJson?`. When the binders through the last
reference are in scope at `word`, the statement lists that prefix in
parameter-then-local order and carries the decoded block verbatim. If a gap
contains an unavailable binder, each reference becomes its position in the
ordered list of captured cells. A refused block, an out-of-scope reference or a
reference at a non-word type leaves out its enclosing body with the diagnostic.

The prelude supplies the sum type, the `Str<Self>.fromString` method and
arity-indexed implementations of `invokable`. A library supplies the additional
arities its evidence selects, and later libraries reuse them.
`Solcore.Prove.Load.SourcePrelude` provides `solcore_load_source_prelude` for the
native typed prefix. Source producers prepare the environment with
`Frontend.SourcePrelude.prepareEnvironment` and pin the inherited rule order with
`Load.SourcePrelude.prepareSignatures`. They check bodies with
`Frontend.SourcePrelude.checkFunctionBody` and publish with `Load.SourcePrelude.publishChecked`.
A std checked by `SolcoreSource.Checked` publishes with `publishCheckedStandard`, and a
project checked by `solcore_load_project_source` with `publishCheckedProject` over it; each
hashes the bytes its check read for the origins. On the native route a project imports
`SolcoreSource.Published` (library `SolcoreSourcePublished`), which publishes the source prelude
as `Sol.Prelude` and std as `Sol.Std` (`solcore_publish_source_std`), and its loader runs
`solcore_load_project_source L from "…"` then `solcore_publish_project_source L`.
The catalog closes written predicates under superclasses and expands their evidence at uses. Types erase
the comptime marker and retain the parameter, result and binder flags. The body
reader follows the `means` of source sugar, packs multiple scrutinees into a
tuple and represents struct projections by field position. An uninitialized
binder of a single nullary constructor type receives its one value.

Std's opaque `string` is `Ty.string`. A literal supplies UTF-8 bytes to the
conversion selected by its evidence. Raw strings use identity, std's
`memory<string>` wraps `allocWord` with its real constructor, and a dictionary
calls `fromString` with its evidence row. Explicit conversions use the same
rules. The five bodyless std string intrinsics become ordinary definitions
after the reader checks the marker, owner, types and parameter flags. Direct
calls and function values refer to the same numbered body.

## What proofs can name

Both producers call `Load.publish` with a `Fragment` containing a program, public
names, contract metadata, origins and a dependency pin. The SAIL reader uses
`Fragment.ofLibrary`. Import `Solcore.Prove.Load.Native` for `publishChecked`,
which projects `Program.ofChecked`; a published method takes its header evidence from its
caller's, as a SAIL reading's does, and an instantiation lists its substitution in its function's
parameter order, as a document does (`declaredOrder`; `DeclaredOrder.valid` keeps a valid
instantiation valid). A derived impl takes the name the Rust compiler's SAIL writer gives it
(`SourcePrelude.derivedNames`). A source publisher resolves a body's labels and literal constants
as the reader does (`SourcePrelude.Labels`), and leaves a body out where the reader would, with
the reader's reason. A project's source publisher adds its checked contracts as the writer
publishes them: their members, the generated runtime dispatch and `SigString` instances, and
their metadata (`SourcePrelude.Contracts`).
`NativeNames.publicNames` gives a checked native program's public names, spelled as in the
Rust compiler's SAIL output.
`canonicalBody` numbers the native occurrence forest in preorder. Its preservation
proof relates node lookup, child order and ledger ownership to the originals.
The registry keeps the original positions for diagnostics. A native library and
its SAIL control can share a library name under distinct Lean namespaces.

Each definition has a namespace derived from its qualified public name. For example,
`Sol.Std.std.ge` holds `id`, `signature`, and, for the loaded body, `source`,
`requirements`, `definition` and `numbered`. Quotation shares named identities,
syntax placeholders and signatures. The kernel checks the declarations. Proofs
use the constants by reduction and rewriting. Use `readLibrary` for executable
inspection.

Each library exposes its own `names`, `leftOut` and `contracts : List ContractInfo`.
A contract also has a named constant such as `Sol.Main.main.MiniERC20.contract`.
Its fields are in declaration order and carry their types and storage-reference
function IDs. `fieldIndex?` returns a zero-based position. The table records
constructor, deploy and runtime functions and the writer's ABI methods with selector,
signature and payability. A declared fallback records its function ID and payability in
`contract.fallback`, which is `none` when the contract declares no fallback.
`sourceFunction?` also finds internal source functions through the writer's qualified
owner names. For MiniERC20,
`sourceFunction? "approve"` resolves its function and `methods` contains the
external `run()` entry. The semantics uses the ordinary functions in the program.

`program` appends `own` to the program of the library below it. `extends` records
the parent prefix, `sorted` checks the library's numbering, `apart` separates its
declaration identities from its ancestors, and `distinct` gives uniqueness for catalog and body
lookups. The prelude's own program is named `program`.

- `solcore_position% F.signature` or `F.definition` gives the position in its
  library's own list. `ProgramSorted.function?_extend` and the corresponding
  trait, implementation, data, contract and body lemmas turn a positional read into a
  successful search.
- `Load.nodeTerms` takes the name of a loaded `F.source` and returns an array of
  Lean node terms. `F.numbered.lookupNode?_eq_getElem?` rewrites the semantic
  lookup at `⟨F.source.owner, i⟩` to `F.source.nodes[i]?`. The typed variants
  `lookupExpression?` and `lookupStatement?` accept the positional equality.
- Import `Solcore.Prove.Load.Method` for `solcore_method_index% M.definition`.
  `MethodIndex.lookup?` reads the implementation, trait, method signature and
  body at their positions in the defining library's program. Given the indexed
  equality, the library's `distinct` and an extension, `MethodIndex.methodEntry?_of_extends`
  rewrites the evaluator's `methodEntry?` in that extension. No condition on
  the suffix or per-node or per-method lookup theorem is needed at load time.

Import `Solcore.Prove.Load.Admission` for `solcore_certify L` on an ordinary
load and `#solcore_admission L` for diagnosis. Project loads certify automatically.
Admission reuses the nearest certified prefix, each body's numbering and the
whole program's `distinct`. The kernel checks the remaining node forms in
determinism's fault mode. SAIL omits spans, so a refusal records the occurrence
and its enclosing source statement. When the source SHA-256 matches the
document, the diagnostic uses the parsed source to locate the form.

## Remaining limits

The reader reports unrecognized bodyless intrinsics and their uses. Unsupported
input includes builtin `Str` dictionaries passed outside conversions, unapplied
methods and constructor values with fields. A lambda needs its function type in
the document. The reader supports a single dependency chain. The Rust compiler checks the
types of bodies. The reader checks the document's form and refuses a row with a body and a
refusal, a compiler primitive with either, a method call at types inconsistent with its
evidence, an impl missing its trait's methods or superclass evidence, or a wrong or repeated
selector or field name. A document is a Lake input only where a project's lakefile names it
([`examples/template`](../../../../examples/template)). The loader tests cover the real
documents and individual refusals. Execution and typing judgments belong to the semantics.
