# solcore-rs

Experimental Core Solidity Compiler
This is a prototype implementation of Solidity's new type system. It is functional and can produce executable EVM code.

> [!WARNING]
> This project is a work in progress and is not ready for production use.

Try it in the [online playground](https://playground.solcore.soliditylang.org/).

Learn with the English [Solcore Tutorial](solcore-tutorial/README.md): a guided
path from your first program to traits, compile-time computation, and a tested
contract. The tutorial owns and tests its source examples.
The book bundles the Playground editor and compiler to run those projects in
the page and can be distributed as a standalone static site.

## Installation

Release archives include the compiler, formatter and matching language server;
Rust is not required to use them. If an archive is not yet available for your
platform, [build from source](#build-and-test).

### macOS and Linux

1. Choose a [release](https://github.com/argotorg/solcore-rs/releases) version
   and the target for your machine. The current release, `0.1.0-alpha`, is an
   alpha prerelease. Only targets attached to that release are available.

   | Platform | Target |
   | --- | --- |
   | macOS, Apple Silicon | `aarch64-apple-darwin` |
   | macOS, Intel | `x86_64-apple-darwin` |
   | Linux, x86-64 | `x86_64-unknown-linux-gnu` |
   | Linux, ARM64 | `aarch64-unknown-linux-gnu` |

2. Download `SHA256SUMS` and the archive into a new temporary directory, then
   verify the archive. For example, on Apple Silicon macOS:

   ```sh
   version=0.1.0-alpha
   target=aarch64-apple-darwin
   release="solcore-v${version}-${target}"
   archive="${release}.tar.gz"
   url="https://github.com/argotorg/solcore-rs/releases/download/v${version}"

   cd "$(mktemp -d)"
   curl -fLO "$url/SHA256SUMS"
   curl -fLO "$url/$archive"
   awk -v file="$archive" '$2 == file' SHA256SUMS | shasum -a 256 --check
   ```

   On Linux, use `sha256sum --check` instead of `shasum -a 256 --check`.
   Continue only if verification reports `OK` for the downloaded archive, and
   run the next step in the same terminal. Use `curl` rather than a web browser:
   macOS quarantines browser downloads, and Gatekeeper blocks the extracted
   executables because they are not yet notarized.

3. Extract the entire archive and add its directory to `PATH`:

   ```sh
   mkdir -p "$HOME/.local/opt/solcore"
   tar -xzf "$archive" -C "$HOME/.local/opt/solcore"
   export SOLCORE_PATH="$HOME/.local/opt/solcore/$release/solcore"
   export PATH="${SOLCORE_PATH%/*}:$PATH"

   solcore --version
   solcore lsp --version
   solcore-fmt --version
   ```

   Keep `std/` beside the executables. To make the settings persist, add the
   `SOLCORE_PATH` and `PATH` exports to `~/.zshrc` or `~/.bashrc`, replacing
   `$release` with the actual extracted directory name. Restart your terminal
   and editor after changing these settings.

Compile a source file with `solcore main.sol --emit-yul`. The native Windows
release is not yet qualified; WSL can use a matching Linux archive.

### Editor support

Editor integrations add syntax highlighting and LSP features. Install the one
for your editor from the same release:

- [VS Code](editors/vscode-solcore/README.md#install)
- [Neovim and Vim](editors/vim-solcore/README.md#install)
- [Emacs](editors/emacs-solcore/README.md#install)

The integrations start `solcore lsp` automatically; you do not need to run it in
a terminal. [Editor integrations](editors/README.md) explains how they find the
compiler.

`SOLCORE_PATH` selects the installed compiler explicitly. If a GUI editor does
not inherit your shell environment, configure the absolute executable path in
the editor (for example, `solcore.path` in VS Code). Updating the compiler also
updates its LSP; editor packages need updating only when their integration changes.

Maintainers: [local release workflow](docs/releasing.md) covers native archives,
editor packages, GitHub Releases and playground deployment without hosted CI.

## Language and standard library

The Rust compiler and its regression tests define the supported Solcore
language. Sources use the canonical `.sol` syntax, and every source file must
begin with `pragma solcore;` (comments may precede it). The pragma marks the file
as Solcore rather than Solidity, which shares the extension; the compiler rejects
files without it (`SC0002`). The ten library sources
in [`std/`](std/) are maintained with this compiler; see the standard library's
[README](std/README.md) for its maintenance and verification policy.

The compiler reports structured diagnostics and validates ABI support before
backend execution. The 499-source parser corpus is a fixed historical
regression set, as documented in its
[README](crates/parser/tests/fixtures/corpus/README.md).

## Build and test

[Rust](https://www.rust-lang.org/tools/install) is required. The checked-in
`rust-toolchain.toml` selects Rust 1.97.0 automatically when using rustup.

```sh
cargo build --workspace --locked
cargo test --workspace --locked
```

## Run the compiler

From the repository root, compile an example and print the generated Yul:

```sh
cargo run -p solcore-driver -- tests/e2e/00answer/main.sol --emit-yul
```

Replace the example path with your own `.sol` file. For all available options:

```sh
cargo run -p solcore-driver -- --help
```

## Debug information

`--ethdebug` writes [ETHDebug](https://ethdebug.github.io/format/) debug
information next to the bytecode of each contract. It requires `--output-dir`:

```sh
cargo run -p solcore-driver -- tests/ethdebug/storage-fields/main.sol --ethdebug --output-dir out
```

For a contract `C` the directory receives:

- `C.bin` and `C.bin-runtime`: the creation and runtime bytecode as hex.
- `C_ethdebug.json` and `C_ethdebug-runtime.json`: the ETHDebug programs for the
  creation code and the runtime code, with one entry per instruction.
- `ethdebug_compilation.json`: the compiler, the source files with their ids
  (strings, `"0"`, `"1"` and so on), paths and contents, and a compilation id. The
  id is a hash of the compiler version, the optimization level and the paths and
  contents of the source files that the compiler was given; the synthetic
  generated sources below are not part of it.
- `ethdebug_resources.json`: the compilation, and the type objects and pointer
  templates that the programs refer to by name.

The documents follow ETHDebug format 0.1.0-draft.3 (ethdebug/format commit
`952f1bd`), except for the type objects, which follow the draft type schema of
ethdebug/format pull request #424 (commit `e326f17`).
`compilation.settings.ethdebugTypes` in `ethdebug_compilation.json` names that
revision.

Debug information exists only for bytecode compiled with the Sonatina backend;
the Yul output carries none. `--ethdebug` requires optimization level 0 (the
default of `--opt-level`), because optimization can merge code that has
different source locations. `--bin` writes the bytecode alone, at the level that
`--opt-level 0|1|2|s` selects. With `--ethdebug` only level 0 is accepted.

What the programs describe:

- Instructions. One entry for each opcode, with its offset and mnemonic and, for
  `PUSH1` to `PUSH32`, the immediate as the one argument of the operation, in
  hex (`"arguments": ["0x60"]`).
- Source locations. Each instruction carries the range of source text it was
  compiled from, as byte offsets into the contents in `ethdebug_compilation.json`.
  Code that the compiler generated (entry code, storage helpers, derived
  methods, literal helpers, the dispatchers that a join of function values
  calls) carries a `code` context pointing to a synthetic
  compiler-generated source (`solcore:generated/<reason>`) in `compilation.sources`,
  whose `language` is `text` and whose contents name the reason.
  The condition of an `if` is located at the condition, and the jumps that leave
  its arms have no location. A `match` is located at its parts: the scrutinee at
  the scrutinee, the test of a constructor or literal at the pattern of the
  first arm that names it (at the first arm with a wildcard or a variable there
  when none does; an arm after an arm that matches everything is never reached
  and has no test), and the read of a payload at that pattern. The variables of
  an arm are bound after all its patterns have been tested, so a test at a
  pattern that follows a variable of its arm, and the reads that bind the
  variables, are located at the patterns of the arm together, which start before
  every variable; each variable is bound at its own text when the bindings are
  made in the order of the text. For a type of three or more constructors the
  test that enters the remaining constructors is at the pattern of the test
  that failed before it, and the tests inside it are at their own patterns. The
  jumps that leave an arm, and the end of a `match` whose arms all leave, have
  no location. The tests are made in the order of the declaration of the type,
  so the arms of a `match` that names the constructors in another order are
  visited in that order.
  The instructions that make a call (the return address, the jump and the
  point where the callee returns to) carry the range of the call expression,
  such as `a + b` or `f(x)`; the other instructions of the statement, those
  that compute the arguments included, keep the range of the statement, or of
  the part of it that they were made for, such as the scrutinee of a `match` or
  the condition of an `if`. A call inside an `assembly` block keeps the range of
  its statement of the block.
- Calls. The `JUMP` that makes an internal call and the first instruction of the
  function that it enters, a `JUMPDEST`, have an `invoke` context of kind
  `jump`, with the same `activation`; each `JUMP` that returns from the function
  has a `return` context; and each `REVERT` inside a function has a `revert`
  context. A context holds after its instruction has run, so a debugger that
  applies the contexts of the instructions that ran has the callee on its call
  stack from the first step in the callee on, and the caller again after the
  `JUMP` that returns. The format's reference viewer reads the two `invoke`s on
  consecutive steps as one call, and so does a reader that needs the entry
  alone. The three contexts name the function as the source declares it:
  `identifier` is the name as written (for a method of an instance, the name of
  the method), `declaration` is the range of the definition, and `activation` is
  the name of the compiled function, which no other function has. The `invoke`
  of a function and its `return` and `revert` carry the same `activation`; it
  belongs to the function, not to a run-time call, so the concurrent calls of a
  recursive function share it, and a debugger pairs them in the order of the
  stack. A function that the compiler made has an identifier and no
  declaration: the method name for a derived method, the compiled name for a
  helper such as the dispatcher that a join of function values calls. A lifted
  lambda has a declaration and no identifier, because the source gives it no
  name. A call that ends the transaction (`RETURN`, `STOP` or `REVERT`) leaves
  the frames of its callers open: the stack at that instruction is the stack of
  the call. `INVALID` has no context. The code of a
  section is entered by the EVM, not by a call, and has no contexts. A
  function is described only when everything that closes its frame is known:
  none is described above `--opt-level 0`, and a function that a jump other than
  a call lands on (a branch back to its first instruction) has no contexts and
  runs in the frame of its caller. The pointers to arguments, return values and
  revert reasons are not written.
- Types. Types are written in the draft type schema: numbers, booleans,
  addresses, bytes, strings, arrays, mappings and functions, and user data types
  (one constructor is a struct, two or more are a variant with one case for each
  constructor, numbered in the order of the declaration). The draft leaves where
  the bytes of a variant's discriminant and payload are to the location of a
  value, so the case numbers hold whatever the compiler stores. A type that has
  no description, such as a contract type or a type with a compile-time part, is
  left out, and so is a type that contains one; a variable of that type is
  listed with its name only. Every type that is written, numbers and booleans
  included, is an entry of `types` in `ethdebug_resources.json`, and a variable
  names it as `{"id": "t<N>"}`. A variable of a data type of two or more
  constructors has a type and no location: std stores such a value as nested
  tags, and for three or more constructors the first stored word is 0 or 1
  and not the declaration index.
- Storage fields. Each runtime instruction lists the contract's storage fields
  with their types, except a field that a local of the same name hides at an
  instruction that lists locals (a jump lists none, so it lists every field).
  The declaration range of a field is in the program-level context only: written
  in the list of every instruction it would raise the size of the programs by
  about 60 percent (measured on `tests/ethdebug`), and a reader that applies the
  program-level context only before the first instruction has no declaration of
  a field after it.
  With `--ethdebug` the compiler records the slot of each declared field: the
  number that the `StorageSize` of the earlier fields adds up to, as the code of
  the contract computes it, or the declaration index for a program that does
  not use std. The size of each type is worked out with an evaluation budget
  of its own. A field has no slot when that number is not a constant the
  compiler can compute (a `StorageSize` that reads storage, loops, reverts or
  needs more work than the budget allows), when it does not fit 64 bits, or
  when the type of an earlier field mentions a type parameter of the contract.
  A field after one that has no slot has none either, except that sizes add
  modulo 2^256, so a sum that wraps around gives the field after it a slot
  again. The slot is that sum only if the library's `StorageSize` of `()` is 0
  and its instance for a product adds the sizes of its two types, and the
  library can be replaced. The compiler therefore folds, for the types of each
  contract, the size of `()`, and for each field the size of the product of its
  type alone and with the type of the next field, and gives a field no slot where
  that does not agree with the sizes. Where the code that accesses a field folds
  a different slot from the recorded one, the contract has no slot at all. A
  field of type
  `word`, `bool`, `uint8` to `uint256`, `int8` to `int256`, `bytes32` or
  `address` has a storage location. Std stores such a value as one word in a
  slot of its own, right-aligned: the location names the bytes that hold the
  value, with `offset` counted from the most significant byte of the slot, so a
  `uint8` is `offset` 31 and `length` 1, an `address` is `offset` 12 and `length`
  20, and a `bool` is the last byte. A 32-byte type (`word`, `uint256`, `int256`,
  `bytes32`) names the whole slot. The type of a number has no width in the
  draft schema, which reads it from the length of the location, and a signed
  integer is described as a signed number, read in two's complement. Std keeps a
  signed value sign-extended in the slot, and an unsigned value, a `bool` and an
  `address` within their widths, because the ways std makes such a value check or
  normalize it: `fromInteger` of the type is range-checked, checked arithmetic
  is range-checked, the bit operations mask or sign-extend, `frombool` gives 0
  or 1, and ABI decoding rejects a word that is out of range. These do not check
  and can leave bits above the width set, or a negative `intN` not sign-extended:
  `Typedef.abs`, the constructor of the type (`int8(w)`), `Num.fromWord` and
  `Num.fromInteger` of the default `Num` instance (both call `Typedef.abs`), and
  inline assembly that stores to the slot. The location then names the low bytes
  and a debugger shows those, not the rest of the word: an `int8` slot that holds
  `0xff` is shown as -1 while the contract compares the word as 255, one that
  holds `0x100` is shown as 0 while the contract compares 256, and a `bool` slot
  that holds 2 is shown as 2, which the draft does not define, while a load
  reads true. A mapping from a one-word key to a one-word value has a pointer
  template that locates an entry from a key; for an `address` value the entry
  has the same `offset` 12 and `length` 20 as a field of that type. Other fields
  (structs, enums, strings, arrays) have a type and no location. A tuple field has
  neither a type nor a location.
- Parameters and locals. Each runtime instruction of user and library code lists
  the parameters and local variables in scope, with name, declaration range and
  type. Generated code, opcodes that jump, and the last opcode before
  straight-line inlined code from another function or lambda list none for the
  leaving scope. An outer local shadowed by an inline-assembly `let` of the same
  name is omitted inside that assembly block. Bindings that exist only at
  compile time and bindings that hold a function are not listed.
- Local locations. A parameter or local of one word (`word`, `bool`, `uint8` to
  `uint256`, `int8` to `int256`, `address`, `bytes32`) has a pointer after an
  opcode when the compiler knows its value and where it lives:
  - A runtime value on the stack gets `{"location": "stack", "slot": n}` (slot 0
    is the top of the stack) when the compiler can verify, from its stack plan,
    which word of the stack holds the value after that opcode, including a
    block-head `JUMPDEST` immediately followed by a verified instruction in the
    same block. When the same backend value appears in more than one stack slot,
    the deepest matching slot is chosen; if distinct backend values share a
    label, no pointer is emitted. A dead value remains located while it is still
    physically on the stack, until popped or consumed.
  - A compile-time constant or immediate value that is definitely initialized on
    every path reaching the instruction gets a virtual region
    `{"location": "virtual", "expression": "0x..."}` with an even-digit
    big-endian hex literal of the type's width. A virtual pointer does not
    require a verified stack plan (it is emitted at non-jump block-ending
    instructions as well), except that instructions whose opcodes were split
    across multiple runs by a peephole rewrite emit none.
  - Narrow and signed one-word locals follow the same byte-width rule as storage
    fields: a 32-byte type (`word`, `uint256`, `int256`, `bytes32`) names the
    whole stack slot or 32-byte virtual literal, while a narrower type (`n`
    bytes) names the low `n` bytes (`offset` `32 - n` and `length` `n` on a
    stack slot, or a `2 * n`-hex-digit virtual literal). The same unchecked
    constructors that can leave upper bits set in storage (`Typedef.abs`, raw
    constructors, default `Num` conversions, inline assembly) apply on the
    stack.
  The pointer is for the value the variable holds at that point, so a variable
  that is assigned again has a different word afterwards, and possibly a
  different slot. Variables that hold the same value are located at the same
  word, and so are values that the backend merges because they are equal. The
  tests check `uint256`, `word`, `bool`, `uint8`, `uint128`, `address`, `int8`
  and `int256` locals (including negative signed values). A variable has no
  pointer, and is listed with its type only, in these cases:
  - its type is not one of those (pairs, data types of any number of
    constructors, strings, bytes, arrays);
  - it has not been explicitly initialized on every path reaching the
    instruction (an uninitialized `let x: T;`, or a variable copied from one);
  - it is a runtime value that the backend popped, consumed, spilled, or folded
    away after lowering;
  - the instruction is in a block that is entered from more than one place, such
    as the head of a loop or the code after an `if`, and nothing before it in
    that block has read or assigned the variable. A variable has the value that
    the last read or assignment in its own block gave it, or, at the start of a
    block with a single predecessor, the value at the end of that predecessor.
    The values that several predecessors give are not joined. This is the cause
    of many of the missing locations inside loops;
  - distinct backend values on the stack carry the same label;
  - the opcode is a jump, which includes the jump of a call, or (for a stack
    value) its instruction ends its block;
  - (for a stack value) the stack plan of the instruction cannot be verified:
    its opcodes are not one contiguous run, the plan does not agree with the
    plan of the next instruction, or an opcode has a stack effect that is not
    known. A call is verified only if every word below the address that it
    pushes for its return is the same value at the bottom of the next
    instruction's plan, so a call with no word below that address has no stack
    location, at any of its opcodes.

Not described: values of non-one-word variables or runtime values not on the
stack, variables in creation code, arguments, return values and revert reasons
of calls, and optimized code.

The tests validate the emitted documents against the ethdebug/format schemas.
The schemas are fetched with `git` from the ethdebug/format repository at the
two pinned commits the first time a test needs them, and kept under the target
directory. Without network access the validation is skipped with a message;
`SOLCORE_REQUIRE_ETHDEBUG_SCHEMAS=1` makes missing schemas an error, as in CI.
`SOLCORE_ETHDEBUG_FORMAT_REPO` names another URL or a local path to fetch from.

A default `cargo test` compares the bytecode with and without `--ethdebug` for
ten programs of `tests/e2e`. The comparison of every program of `tests/e2e` and
`tests/ethdebug` takes minutes and is ignored by default:
`cargo test -p solcore-driver --test ethdebug -- --ignored storage_corpus::`.
The check that the Yul output carries no debug information takes three
programs of `tests/ethdebug` and the inline programs by default; the ignored
test `every_program_has_yul_output_without_debug_information` takes every
program.

## Formatting Solcore

The standalone `solcore-fmt` command formats UTF-8 Solcore source files:

```sh
# Print formatted source without changing the file.
cargo run -p solcore-fmt -- main.sol

# Read stdin and print the result.
cargo run -p solcore-fmt -- < main.sol

# Format one or more files in place.
cargo run -p solcore-fmt -- --write main.sol library.sol

# Check formatting in CI without changing files.
cargo run -p solcore-fmt -- --check main.sol

# Install the standalone command locally.
cargo install --path crates/fmt
```

Use `solcore-fmt --help` for all options. Indentation defaults to four spaces;
`--indent-width N` changes it (1–16 spaces). A `-` input reads stdin. Multiple
inputs are printed in argument order unless `--write` or `--check` is selected.
Inputs are individual files; directories are not searched recursively. `--check` exits
with status 1 when formatting differs; invalid syntax, arguments, or I/O errors
exit with status 2.

## License

Licensed under the [Apache License 2.0](LICENSE).
