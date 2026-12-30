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

Native archives include the Rust compiler, formatter, language server, std and
the Lean library in `lean/`. The library modules needed for proofs and std's proofs
are already built. You can use the archive without installing Rust. If your
platform has no archive, [build from source](#build-and-test).

`solcore prove` needs Lean and Lake at the pinned version. Install elan to have
it select the toolchain from your project's `proofs/lean-toolchain`.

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

   Keep `std/` and `lean/` beside the executables. To make the settings persist, add the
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

### EVM bytecode

`--emit-evm` compiles through the Sonatina backend and prints EVM bytecode as
one `0x`-prefixed hex line, or writes it to a file with `--emit-evm=FILE`:

```sh
cargo run -p solcore-driver -- tests/e2e/00answer/main.sol --emit-evm
```

A source file with contracts yields the creation code of one contract; when it
defines several, select one with `--emit-evm-object NAME` (for example
`--emit-evm-object AnswerDeploy`). A source file without contracts yields its
runtime code.

By default the code is not optimized (`-O 0`). `-O LEVEL` selects the Sonatina
optimization level, as in `sonatina build`: `0`, `1`, `2` or `s`. `--optimize-runs N`
additionally optimizes for about `N` executions of the runtime code: small
values favor code size, and large values let Sonatina spend code size on
run-time gas, for example by unrolling loops with a constant trip count. Like
`solc --optimize-runs`, `N` is an estimate, not a limit. Without `-O`,
`--optimize-runs` selects `-O 2`; it cannot be combined with `-O 0` or `-O s`.
Both options require `--emit-evm`.

```sh
cargo run -p solcore-driver -- tests/e2e/00answer/main.sol --emit-evm -O 2
cargo run -p solcore-driver -- tests/e2e/00answer/main.sol --emit-evm --optimize-runs 200
```

## Prove a contract

Create a [proof project](examples/template/) and check the example contract.

```sh
solcore new my-project
cd my-project
solcore prove
```

With the pinned toolchain installed, the first check usually takes well under
a minute with a native release archive. In a source checkout, allow about
twenty minutes for the first build of the Lean library and std's proofs.

Use `solcore init` in an existing directory. Read the [tutorial](docs/proving.md)
for proofs of a contract's methods, an invariant over two of them and a call
through the dispatcher, and [What a proof establishes](docs/what-a-proof-establishes.md)
for the scope of those results.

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
