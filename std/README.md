# Solcore standard library

The `.sol` files here and in `unchecked/` make up std for the Rust compiler.
Format them with `solcore-fmt`. Parser, frontend, specialization, and
backend tests read these same sources directly.

## Maintenance policy

Maintain std alongside the Rust compiler. Format each source you edit.
Cover language and ABI changes with focused frontend,
specialization, and backend regressions.

ABI metadata support alone does not make a type externally dispatchable. Keep
ABI JSON, selector spelling, calldata decoding, and result encoding aligned.

Check each std source as an entry module. Imports skip some checks of std
bodies. The Rust test `standard_library_sources_pass_normal_frontend_checks`
checks each top-level source this way.

## Public arguments and results

Each declared argument and each written result is one ABI value. For example,
`f(x: (uint256, bool))` signs as `f((uint256,bool))`. `returns ((uint256, bool))`
describes one tuple output, while `returns (uint256, bool)` describes two outputs.
A tuple is a field list. A tuple in a head position, `((A, B), C)` or `(P, C)`
with `P` an alias of a tuple, is a nested ABI tuple, signed `((A,B),C)` and laid
out as in Solidity. A tuple in the last position, `(A, (B, C))`, is the same type
as `(A, B, C)` and is published flat; the compiler warns (SC0259). Write
`(A, TupleValue<(B, C)>)` for an inner ABI tuple there. The rule holds for
arguments, results, constructors, array elements and `abi_encode`.
A user type with one constructor is an ABI tuple of its fields, as a Solidity
struct: `enum Row { Row(uint256, memory<string>) }` signs as `(uint256,string)`,
its JSON is a `tuple` with components and `internalType: "struct Row"`, and a
one-field type is a 1-tuple, `(uint256)`. A type with several constructors, or a
fieldless enumeration, keeps solcore's tagged sum `sum(...)`, which is no
standard ABI type. Generated dispatch uses `TupleValue` from `std.dispatch` for
a written tuple item. A bare `()` argument or tuple component denotes the empty
ABI tuple and occupies zero bytes. A sole `returns (())` retains zero outputs.
Arrays of unit use `()[]`. A calldata array of product elements with a bare
unit component currently requires writing that component as `TupleValue<()>`.
Method signatures spell a declared unit field (including a type alias for unit)
as `()`. A constructor with no fields contributes an empty string. The branches
`A` and `B(())` contribute `sum(,())`. This rule applies through nested user types
and array elements. A polymorphic method descriptor takes `MethodFields` evidence
for its argument product. Concrete scalar arguments inherit their `SigString`
spelling through the default impl. Variant tags and value codecs use the original
Generic representation.

## Integer types and checked arithmetic

`signed.sol` provides `int8` .. `int256` and `unsigned.sol` provides `uint8` ..
`uint128` (`uint256` is in `std.sol`). They are accepted as external ABI types
(`intN`/`uintN`). Arithmetic on them and on `uint256` is checked as in
Solidity 0.8: overflow, underflow and `MIN / -1` revert with `Panic(0x11)`,
division or modulo by zero with `Panic(0x12)`. The per-type instances delegate
to the `uAddChecked` .. `sModChecked` helpers in `std.sol`, whose conditions are
bound to `let` locals rather than nested calls to keep call nesting within the
default parser stack. Regressions: `tests/e2e/int-ops` (ABI decode/encode and
storage), `tests/e2e/checked-arith`, and
the shared matrix in `crates/test-utils/src/e2e/integers.rs` (538 arithmetic,
bitwise, shift, comparison and bounds cases across all 11 added integer types).
Both backends generate its source fixtures at test time and execute them
against independently calculated results.

Integer defaulting selects the canonical `uint256` type. Arithmetic and compound
assignments therefore remain checked without a type annotation. Programs using
this default must import the standard library; an unavailable default type is
an error. Explicit `word` arithmetic retains the low-level EVM wrapping behavior.

Unary `-x` uses checked subtraction from zero. Negating a signed type's minimum
value panics with code `0x11`; negating a nonzero unsigned value also overflows.
Negative literals, including signed minima, use the type's `Int.fromInteger`
conversion. In a required `comptime` evaluation, a failing arithmetic check is
a compile error.

Literals and `Int.fromInteger` conversions for all these integer types are checked
against the type's bounds at compile time, before conversion to a 256-bit
word. Explicit `word` literal conversions retain their modulo-2^256 behavior.

A conversion from `word` through `uintN(w)`, `intN(w)` or `Typedef.abs(w)`
requires the word to be canonical. Unsigned values must fit in N bits and
signed values must already be sign-extended to 256 bits. A dirty word reverts
with `DirtyHigherBitsForInteger()` (0x6cc54a63), including at ABI decoding and
typed storage or memory loads. Both 256-bit types accept every word.
`Typedef.rep` returns the canonical word. `case uint256(w)` also extracts it.

The eleven struct types export ordinary conversion functions. Their fields and
data constructors are private. For widths below 256, checked and wrapping
arithmetic uses the private constructor after establishing the range. The shared
matrix in `crates/test-utils/src/e2e/integers/abi.rs` exercises all twelve types.

The public conversions `address(w)` and `bytes4(w)`, including through
`Typedef.abs`, require an unsigned word of at most 160 or 32 bits respectively.
Typed memory reads check both types. Typed storage reads also check `address`.
A dirty address reverts with `DirtyHigherBitsForAddress()` (0x7cc04fa7) and a
dirty `bytes4` with `DirtyPaddingForBytes4()` (0xf8eff6b3). Use `Typedef.rep`
to extract either type's word. A `bytes4` occupies the low 32 bits internally
and the high 32 bits of its ABI word, where the remaining 224 bits must be zero.

## Unchecked arithmetic

`unchecked/unsigned.sol` declares the `UncheckedAdd`, `UncheckedSub`,
`UncheckedMul`, `UncheckedDiv`, and `UncheckedMod` traits, re-exported by
`unchecked/signed.sol`. The unchecked modules provide the instances for
`word`, `uint256`, and `int256`. The narrow instances live beside their
private constructors in `unsigned.sol` and `signed.sol`.
The compiler lowers `+ - * / %`, their
compound assignments, and unary `-` written directly inside `unchecked { ... }`
to these traits. Importing `std.unchecked.unsigned` or `std.unchecked.signed`
makes their names visible to operator lookup. Importing `std.signed` alone
also makes them visible through its imports. A caller importing only
`std.unsigned` must explicitly opt in. Results wrap to the type's width.
`MIN / -1` is `MIN`. Division or modulo by zero still panics with code `0x12`. The scope is
lexical: called functions and lambda bodies inside the block stay checked, and
nested blocks are rejected. Regressions: `tests/e2e/unchecked-scope` and the
unchecked part of the shared matrix in `crates/test-utils/src/e2e/integers.rs`.

## Shift operators

`std.sol` declares `ShiftAmount<n>`, `Shl<t, n>`, and `Shr<t, n>`. The compiler
lowers `<<`, `>>`, `<<=`, and `>>=` to `Shl.bshl` and `Shr.bshr`. Instances for
`word` and `uint256` are in `std.sol`; `unsigned.sol` and `signed.sol` provide
the `uintN` and `intN` instances. As in Solidity, the result has the type of the
shifted value, only unsigned types (`word`, `uint8` .. `uint256`) are shift
amounts, bits shifted past the width are discarded, `>>` is arithmetic for
signed types, and shifts never revert, inside or outside `unchecked`.
Regressions: `tests/e2e/shift-operators` and the shift part of the shared
matrix in `crates/test-utils/src/e2e/integers.rs`.

## Arrays and slices

The array syntax follows Solidity. The meaning of `T[]` depends on where it is
written:

- in a contract field it is a storage array `array<T>`;
- in a local, a parameter or a return type it is a memory array
  `memory<DynArray<T>>`;
- inside `storage<...>`, `mapping(...)` or `calldata<...>` it is `array<T>`;
- inside `memory<...>` it is `DynArray<T>`.

Fixed-size arrays `T[k]` are rejected.

`new T[](n)` allocates `n` zeroed elements with `newArray`. For
`new T[][](n)`, `newNestedArray` points every element at the empty array at
`0x60`.

Element access:

- `a[i]` and `a[i] = v` on memory arrays go through the `RValueIdxAccess`,
  `LValueIdxAccess`, `CanStore` and `CanWrite` instances.
- `lidx(a, i)` checks the bounds and returns a `memref<T>`, a reference to one
  element. `CanStore.load` reads it and `CanWrite.write` writes it. A function
  can take that reference as an argument.
- `memref` is sealed: its constructor is not exported and it has no
  `Typedef<word>` instance, so a reference cannot be built from an address,
  offset, or stored in an array. A `memory<T>` pointer is not a writable cell.
- Any other collection with an `RValueIdxAccess` instance can also be indexed.
- `a.length` reads `Length.length(a)` unless the value has a `length` field.
- `push` and `pop` exist only for storage arrays; memory arrays have a fixed
  length.

A storage assignment needs a `CanWrite<reference, value>` impl.
`CanStore.store` takes that same capability. A whole mapping has no writer.
Loading a mapping returns its storage reference, which can be passed around
and used to read or write an individual entry.

Slices:

- `a[s:e]`, `a[s:]`, `a[:e]` and `a[:]` call `sliceRange`, `sliceFrom`,
  `sliceTo` and `sliceAll`.
- Each returns a read-only `arraySlice<B>` view over any base `B` with `Length`
  and `RValueIdxAccess` instances: memory, storage and calldata arrays, or
  another slice.
- `toArray(s)` copies a slice into a fresh memory array.

Memory arrays of word-sized elements may appear in public signatures, where
they sign as `T[]`.

Errors use Solidity's panic codes:

| Code | Cause |
|---|---|
| `0x32` | An index or slice bound is out of range. |
| `0x31` | `pop` on an empty storage array. |
| `0x41` | An allocation or storage array is too large. |

Regressions:
`tests/e2e/{array-syntax,mem-array,array-slice,calldata-slice,memory-array-abi,user-collection-index,allocator-bounds,memory-allocation-bounds}`.

## ABI representations

An impl of `ABIRepr<t, r>` gives `t` the ABI spelling of `r` in public
signatures and constructors. The default encoder calls `toABI`. The default
decoder checks the input with the decoder for `r` before calling `fromABI`,
which can revert. The Rust compiler reports SC0231 if a derived Generic
layout or a user type's `Typedef<word>` layout competes with the representation.
Use `pragma no-generic-instance-for` to exclude a type from Generic derivation.

See `tests/e2e/abi-repr`, `tests/e2e/abi-repr-constructor-bounds` and
`typeck/abi_repr_conflicts` in the UI tests.

## External calls

Import `std.external` to declare an interface. For `interface I { ... }`,
`I(a)` builds a handle to the address `a`. The type `I` stands for
`Handle<I$tag>`. The tag distinguishes interfaces, and the ABI represents
the handle as an address. `toAddress` returns the address of a handle.

A call `I.f(h, x)` uses the interface trait. When several interfaces declare
`f`, the type of the handle selects the method in `h.f(x)`. If the receiver
cannot select an interface, the Rust compiler reports SC0264. Use the
qualified form for a generic receiver with an interface bound.

`contract C satisfies I` checks public function names and ABI parameter and
result types. Parameter names may differ. The clause emits no code.

An interface function writes its results as a public function does:
`returns (a, b)` is two results and `returns ((a, b))` is one tuple.

`externalCall(target, "name", args, @ret)` sends zero value and decodes the
reply as `ret`. A failed call propagates the revert data. An empty reply
cannot supply a required word and causes `ABIInputTruncated()`.
`externalCallUnit` checks for code first and reverts with empty data if
there is none. It ignores the reply on success. `selectorOf("name", @args)`
computes the selector at compile time. `args` is the parameter, a tuple of
the parameters, or `()`. A parameter that is itself a tuple is passed as a
`TupleValue`, which `std.external` exports as `ExternalTuple`. The calls
generated for an interface do this.

See `tests/e2e/external-calls`, `tests/e2e/interfaces`,
`tests/e2e/interface-handles`, `tests/e2e/interface-methods` and
`tests/e2e/interface-tuples`.

## Verification

After every std update, verify at least:

```sh
cargo test -p solcore-parser -p solcore-hir-ty -p solcore-specialize --locked
E2E=1 E2E_REQUIRED=1 cargo test --profile e2e \
  -p solcore-yul --test e2e --locked -- \
  --nocapture --test-threads=1
```

Raw-vector cases retain their calldata, output, and EVM metadata; fixtures may
append regressions. Both Yul and Sonatina compile
and execute the complete set against Osaka. See
[`tests/e2e/README.md`](../tests/e2e/README.md) for the full validation
commands.
