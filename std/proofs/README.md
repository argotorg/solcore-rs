# std's proofs

Lean proofs of std's functions, checked against std's own SAIL document.

```bash
cd std/proofs
solcore prove
```

`solcore prove` reads `std/solcore.toml` (`library = "std"`), writes std's document and its
loader `SolStd.Std` to `.solcore/SolStd/`, and runs `lake build`. Lake builds the loader and each proof file
outside `.lake` and `.solcore`, excluding `lakefile.lean`. The project checker then checks
their theorems and replays their modules through Lean's kernel. The loader loads std
as the namespace `Sol.Std`. The driver passes the absolute path of [the Lean library](../../lean/)
beside std to Lake and checks that the manifest names the same directory.

In a user's project, `solcore prove` copies this directory to `proofs/.solcore/StdProofs/`
(without `.lake`, `.solcore` and `lake-manifest.json`) and writes the copy's loader the same
way. The [project](../../examples/template/) requires it as `StdProofs`. The project's own loaders
are under `Sol`, and std's root `SolStd` is std's alone, because Lean finds a module root in
the first `LEAN_PATH` entry that has it.

Keep [the package toolchain](../../lean/lean-toolchain), `lean-toolchain` and the project's
toolchain in sync. Commit a change to Lean and any required changes to these proofs together.
Run [the proof checks](../../scripts/check-proofs.sh) from the repository root.

`StdProofs.lean` imports every module. A theorem named `*_every` states what every run of a
call does: its result and final state, or its revert data.

The laws are in namespace `Solcore.Prove.StdLaws`. The base layers are `Opcodes`, `Opcodes/Calls` and
`Values`; the generic helpers (`solcore_data`, `implEvidence`, `evidenceDictionary`, `nominalWord`,
`storageRef`, `stringAllocation`) come from `Solcore.Prove.Tactic`. `Derive` adds the commands `solcore_derive` and
`solcore_word_rep`. Each assembly wrapper of `std.opcodes` is prepared
once and has one law tagged `@[solcore_law]`.
`Events` holds what events need: a log of the 32 bytes at offset 0 with its final state, `log1<t>` and `bytes32`'s `Typedef`.
The arithmetic family is `Pure`, `Scalar`, `Comparison`, `Panic`, `Arithmetic` and `Conversion`.
`MulDiv` adds checked `*`, `/` and `%` to the family.
`Basics` adds `gt`, `maxVal`, `toWord`, `assert`, `revertEmpty`, `fst` and `snd`, and `Context` `msgSender` and `msgValue`.
`Transient` holds `tload` and `tstore` and the order a run keeps their writes in. `Keccak` holds
`hash1`, `erc7201` at a string, `bnotWord`, `BitNot` at `word` and `uint256`, and `%` at `word`.

`Strings` holds std's string literals, `revertLit` and `Error` from a string. `Messages` keeps
such a message folded in a run, from a method's premise `FreeMemory s n`. For a method that
passes a string message to `require` or `revertWithError`, use
`solcore_outcomes … assuming [fun s => FreeMemory s n]`. Each message of 1 to 32 bytes takes
64 of the `n` bytes. `Allocated` tracks how far the messages advance the free pointer.
`solcore_entry` proves `FreeMemory` at `entryMemory s` from the bound `entryPtrMax`, and with
`Allocated` the room for a unit or one-word result behind the messages, so an entry theorem
states neither. `MessageReverts` holds the reverts of `revertWithError` and
`require(false, _)` at a string message, and of
`revertWithError` at `Error.Empty`. `messageBytes "text"` is a message's bytes, for a statement
that gives the message as text. `Signatures` holds
method spellings and selectors. A selector's arguments are spelled through `MethodFields`:
`solcore_fields_leaf`, `solcore_fields_pair` and `solcore_fields_tuple` build the arguments'
package for `solcore_selector`.

The generic family is `Generic`, `Instances` and `PairOrder`: laws of generic bodies at every
admitted type, and the commands `solcore_storage_rep`, `solcore_size_pair`, `solcore_size_sum`,
`solcore_size_mapping`, `solcore_mapping` and `solcore_pair_order`. `Rval` gives `solcore_rval`,
which proves `rval`'s law at a project's own `RVA` instance.

The storage family is `WordStorage`, `Storage`, `Layout`, `Mapping` and `Clear`: a word, a
`uint256`, an `address` and a `bool` in storage, whose stores and assignments go through the write
capability `CanWrite` (an address load reverts on a dirty word), `layoutFor` for a field's layout,
the mappings from `address`, and `clearStorageSlots`.
`StorageGeneric` adds `()` in storage and `solcore_storage_generic`, which proves `CanStore` and
`CanWrite` at a type built from `()`, `word`, `uint256`, `address`, `bool`, pairs and `sum`;
`solcore_storage_type_laws` proves `StorageType` at each pair and `sum` of a type, and
`solcore_storage_generic_fns` proves `storeGeneric` and `loadGeneric` at a data type.
`solcore_storage_derived` proves a data type's derived storage impls from its `Generic`
representation's laws, at type arguments too (`solcore_storage_derived Option<address> as N`) and
over data types it holds, each given its own line first; `layoutFor` sizes the type through its
derived `StorageSize`.

The dispatch family starts with `Invoke`, `Dispatch` and `UnitDispatch`: the prelude's
`invoke` at `panic`, and `do_exec` at a unit method whose callback faults or returns, ending in
the RETURN of the unit encoding.
`EntryFallback`, `EntryWire` and `EntryDispatch` give a contract's entry: the memory guard, the
payable check and the default fallback, the selector word of calldata, and the ordered dispatch
with its entry certificate.

`entryMemory s` stores the backend's `memoryguard(128)` at byte 64. The free pointer ranges
from 128 through `entryPtrMax` (`128 + 2^32`), so the room premise for dynamic arguments uses
that upper bound. Like `gas_op`, `msize_op` reads the backend's answer and advances the outside
cursor. A theorem over arbitrary frames covers every such choice under its premises.

The ABI family begins with `ABI` (`isStatic` at `bool` and `memory<bool>`). `ABI/Heads`,
`ABI/Guards`, `ABI/MemoryGuard`, `ABI/CheckedCall` and `ABI/Reader` hold the static heads, the
guards before a callback (call value, reader range; a selector's revert is `Conversion`'s
`errorBytes` and `errorState`), the entry memory and the bounded calldata reader.
`ABI/Encode`, `ABI/Output` and `ABI/Compose` encode one-word results and return them, and
`ABI/EncodeAny` any other result at an `ABI/Encoding` node (`abi_encode` and the bytes RETURN gives);
`ABI/Decode`, `ABI/Pairs`, `ABI/Arguments`, `ABI/Wire` and `ABI/DoExec` decode flat arguments
from calldata (a dirty address reverts through the checking `address(w)`).
`ABI/Selected` holds what an entry theorem needs around a row's codec, which `Entry/Codec` builds.

A proofs project imports three tools from here:
- `Field` gives `solcore_field`, a contract field's accessor and its storage reference.
- `Entry` gives `solcore_prepare_entry`, and `Entry/Command` gives `solcore_entry` and
  `solcore_entry_apply`. They certify a contract's runtime over the dispatch family, build each
  row's ABI codec from its dictionary (`Entry/Codec`), and lift a method's theorem to it.
  On a row of separate one-word arguments or no arguments, `solcore_entry` also gives
  `name.reads` for any calldata with the selector, a full head and clean argument words, when
  the method's theorem states each argument as a variable of its own.
  `Entry/Observation` holds the certificate's every-run revert. `Entry/Rejects` gives
  `solcore_entry_rejects`, the exact revert when calldata holds the selector but falls short of
  the head (`short`) or std's decoder rejects an argument word (`at i`). `tests/proofs/entry-codecs`
  tests both forms on the one-word types of `ABI/WordReads` and `ABI/ComposeWords`.
  `Entry/Cases` gives `solcore_entry_cases`, a theorem about one call from any state: the call
  ends with an observation that has a property `Q` once `Q` holds of every revert and each
  method's case is proved, with its selector, no value on a row that is not payable, a full head
  and clean argument words. A declared fallback adds its case, and the exact reverts of the
  other cases have names under the theorem's.
  In `Entry/Calls`, `Calls.preserved` carries a storage invariant through any number of calls.
  `solcore_prepare_entry C as L` gives `L.CallLeaves` for a call from a given state, and
  `L.OneCall` and `L.Calls` for the storage before and after one call or any number of calls.
- `Apart` gives `solcore_apart`, a contract's premise that its mapping entries do not share
  slots or fall among its fields, which the Lean library's `solcore_outcomes` takes.

`Field` and `Entry` are tested in the project `tests/proofs/std-laws`, `Apart` in
`tests/proofs/outcomes`.
The message laws of `Messages` are tested on the playground's workshop token in
`tests/proofs/playground-token`.
The laws `solcore_storage_derived` gives are tested on workshop-solution's token and LightSwitch in
`tests/proofs/playground-derived`.
At type arguments and nested, they are tested on workshop-bonus-done's token, whose stored hook is
`Stacked<Stacked<MaxTransfer, Blocked>, NoBurn>`, in `tests/proofs/playground-bonus-done`.
So are workshop-bonus's and workshop-demo-hooks' tokens, whose stored hook is
`Stacked<MaxTransfer, Blocked>`, in `tests/proofs/playground-bonus` and
`tests/proofs/playground-demo-hooks`.
`Calls` holds `gas`, `staticcall` and `ecrecover`, whose reply is the outside's answer to its
STATICCALL (`ecrecoverReply`), tested on the playground's composition vaults in
`tests/proofs/playground-vaults`.
`Invoke`'s `invokable0.invoke` on a closure, at unit and `uint256`, is tested on the playground's
reentrancy vault, whose methods pass lambdas to its locks, in `tests/proofs/playground-reentrancy`.
A mapping passed by its storage reference, `solcore_mapping`'s `Load`, is tested on extensions'
token, with a `bool` leaf in its stored `Pausable`, in `tests/proofs/playground-extensions`.
`Option<address>`'s derived laws, as mapping entries, are tested on mini-nft's MiniNFT in
`tests/proofs/playground-mini-nft`.
`External` holds `std.external`'s typed calls: `externalCall` with one `address` argument and a
`uint256` result when the outside's answer to its CALL (`typedCallReply`) succeeds with at least
32 bytes, and `externalCallUnit` without arguments when that answer succeeds or when the target
has no code. A contract that calls an oracle through an interface uses them in
`tests/proofs/typed-calls`.
Shifts by an amount type (`solcore_shifts_by`), `Typedef.abs` at a reference type (`solcore_word_abs`),
`ABITuple` (`solcore_abi_tuple`) and `Eq`/`Ord` on sums and pairs (`solcore_sum_order`, `solcore_pair_eq`)
are commands a project runs at its own types, as `StdProofsTest/ProjectCommands.lean` does.
`Unsigned` holds `std.unsigned`'s laws at `uint8` to `uint128`, proved by its commands `solcore_unsigned_base`, `solcore_unsigned` and `solcore_unsigned_shifts` and tested in `tests/proofs/std-laws` (`Unsigned`).
`DispatchSignatures` gives dispatch's spellings at every shape and the `Generic` laws of its data
types, tested in `tests/proofs/std-laws`' `StdProofsTest/Dispatch.lean`.
`std.signed`'s `int8` to `int256` have their laws from `solcore_signed_base` and `solcore_signed`, one line per width, in `StdProofs/Signed.lean`.
`Widths`' `solcore_from_integer_laws` gives each width's `Int.fromInteger`, which a literal at a type parameter runs when the parameter is the width; a literal written at the width is already the constant it gives (`uint256`'s and `int8`'s are in `Conversion`).
`ABI/MemoryReader`'s `solcore_abi_memory_reader` and `solcore_abi_memory_word_decode` decode at std's `MemoryWordReader`, used in `WidthsMemory` at `uint8` to `uint128` and `int8` to `int256`, and `solcore_signed_shifts` gives the signed shifts at the amounts `uint8` to `uint128`.
`StorageArrays` gives mapping reads at keys `address`, `uint256` and `word` with values `word`,
`uint256` and `bool`. It also gives the index of `mapping(uint256 => address)` (`MapUintAddress`),
whose value `readStorage` reads at `address`, tested in `tests/proofs/outcomes`.
A project proves a mapping's laws at other key and value types with one line,
`solcore_mapping K V using rep encode as N`, where `rep` and `encode` are the key type's
(`RepAddress.member` and `RepAddress.encode` for `address`, and so `RepUint` and `RepWord` for
`uint256` and `word`); `reading S decode` adds `m[key]`'s read. `tests/proofs/outcomes`'
`OutcomesTest/Delegation.lean` runs it from `address` to `address`.
`StorageArrays` and `StorageBytes` hold storage arrays of one-slot elements, short storage strings and bytes and `memref` at `uint256`, tested in `StdProofsTest/Storage.lean`, and `solcore_storage_generic_fns` gives `storeGeneric` and `loadGeneric` at a data type, tested on LightSwitch's `Switch` in `tests/proofs/playground-derived`.
ABI encoding composes at pairs, `ABITuple` and `TupleValue` in `ABI/Encoding`, where a node's `run`
gives the writes in order, including the offset write, copy and padding for a bytes-like value.
The calldata readers' copies and array heads are in `ABI/Readers`.
`ABIGeneric` holds ABIGeneric's sum codecs, `encodeVariant`, `abiSumReader` and `Generic`'s ABI defaults, and `TupleValue`'s ABI impls, as commands whose laws take their callees' laws as premises, tested in `StdProofsTest/ABIGeneric.lean`.
Every decode node states its outcome in one form (`ABI/Decode`): `L.read s ptr off`, the value or the
revert and the state after, and `L.reads`, its law under `L.fits`; a static node also keeps its
`FlatArgs` shape and `model`. Decoding composes at pairs in `ABI/Pairs`, with a dynamic half too, and at
`ABITuple` (inline or behind an offset word) and `ABIElement` in `ABI/Decoding`, which also has std's
raw-word decoder at `word` and `byte` and `memory<string>` and `memory<bytes>` decoded from calldata by
`decodeBytesLike`.
A pair reads and writes its head through the head's element view, `ABIElement<a>`: std's default
element node, or at a pair head that pair's `ABITuple`, a nested tuple (the pair commands' `head E`,
over `solcore_abi_element_pair`, `solcore_abi_decode_element_pair` and
`solcore_abi_encode_element_pair`).
`memory<ABITuple<string>>` and `memory<ABITuple<bytes>>` decode through the offset word at the head in
`ABI/Decoding` too, and `TupleValue` over its `ABITuple` in `ABIGeneric`
(`solcore_abi_decode_tuple_value`), tested in `StdProofsTest/DecodeRead.lean`.
`ABI/Canonical` states the canonical ABI encoding of words, bytes-like values, pairs and tuples
(`Arg`, `canonicalCall`) and proves that the corresponding decode nodes read it back under `Canon`'s
premises, with bytes-like values in memory from the free pointer (`HoldsBytes`). A row with a
bytes-like argument takes such calldata (`Entry/Codec`), and its entry theorem takes the bytes;
its method takes a pointer and the premise that memory holds the bytes there.
`ABI/Arrays` proves `memory<uint256[]>`'s `encodeInto` and `decode`, two `for` loops, by their loops' own laws (`solcore_loop`), tested in `StdProofsTest/ABIArrays.lean`.
Calldata arrays' decode and reads by index (`solcore_calldata_array`, `solcore_calldata_dynarray`) and slices
(`solcore_slices`) are commands a project runs at its own element and base types, as `StdProofsTest/CalldataArrays.lean`
and `StdProofsTest/Slices.lean` do.
`StorageArrayLoops` proves a storage array's whole-array assignment (`write`, `store`, `copySlot`) and `storeArrayLit` by `solcore_loop` and `evalLoop_induction`, as commands run at word, `uint256`, `address` and `bytes32`.
`toArray`, a loop copying a slice into a new memory array, is `solcore_to_array` in `ToArray`, run in a
project in `StdProofsTest/ToArray.lean`.
