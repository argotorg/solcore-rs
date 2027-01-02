# Changelog

Changes a user of solcore can see, newest first. The notes of each release are
in [`releases/`](releases/). Numbers name the pull requests.

## Unreleased

### Language and standard library

- Memory arrays and slices, and arrays in the ABI (#145).
- Interfaces and typed calls to other contracts: a contract declares an
  `interface`, states that it `satisfies` one, and calls another contract
  through a typed handle (#219).
- A trait goal resolves to the same impl everywhere in a program. An impl must
  be defined next to its trait or its type (SC0246), and overlapping
  unconditional defaults are rejected (SC0247). **Breaking:** sibling modules
  can no longer implement one trait for one type, and user code can no longer
  implement std's traits for std's types (#146).
- An impl needs its trait's superclasses to hold for the same type (SC0248),
  and a derived impl needs the trait for the type's `Generic` representation
  (SC0230) (#155).
- A default impl no longer decides a goal in generic code when an
  instantiation could choose another (#188). A derive whose methods cannot be
  built from a `Generic` representation is rejected (#186).
- Integer literals are accepted in conditional branches of any type with an
  `Int` impl (#184) and as patterns on such a type (#204).
- An integer literal that only a trait constraint fixes stays `uint256` when
  `uint256` satisfies the constraint, and otherwise takes the one type with an
  impl of the trait and of `Int`. With several such types the error lists
  them.
- A function value can be chosen by a conditional expression (#205), and a
  variable that holds one can be assigned under a run-time `if`, `match` or
  loop (#190).
- `w[i] = v` on a user-defined collection is stored. It is an error when the
  collection has no `LValueIdxAccess` (#200).

### Compiler

- `--emit-evm[=FILE]` writes EVM bytecode through the Sonatina backend. `-O`
  and `--optimize-runs` choose how it is optimized (#217).
- `--emit-sail` writes the typed program as SAIL documents, one for each
  library (#218).
- A field access on a struct in storage loads and stores that field only
  (#210).
- Fixed: a leading-dot constructor is lowered to the constructor that was
  inferred (#181), also when it is assigned to a contract field (#203); a
  constructor reference is matched by its qualified name first (#201); a
  compound assignment evaluates a memory array element's place once (#182);
  names in the length of `new T[](n)` are resolved (#187); a closure can
  capture a field read and a function argument (#220); two faults of
  `comptime` code (#222, #223); an ambiguity in the trait solver (#157);
  trait solving that did not end (#189); dictionaries that doubled in size
  with every level of a conditional impl (#202).

### Diagnostics

- An integer literal out of range is one error at the literal, SC0409 (#206).
- Hints for undefined names and for code written the Solidity way (#192).
  Mistakes in an import path are reported at the import (#193). A constructor
  or field that a module does not export is reported as hidden (#194).
- A hand-written `Generic` impl outside the module of its type is reported
  as SC0227 (#213).
- [`docs/diagnostics.md`](docs/diagnostics.md) lists every diagnostic code
  (#232).

### Proving

- `solcore prove` checks Lean proofs about a contract against the program the
  compiler made of it. It writes the SAIL documents and their Lean loaders,
  copies std's laws from `std/proofs`, then builds and checks the project's
  proofs with the Lean library in `lean/` (#218, #221). `solcore new <path>`
  and `solcore init` create a project to start from, and the
  [tutorial](docs/proving.md) goes on from there (#236).
- A native release archive carries the Lean library with std's proofs already
  built, so a project that imports only the proving modules builds only its
  own files (#236).
- `solcore_outcomes` derives a theorem for each path of a method.
  `solcore_apart` states, as one premise, that a contract's mapping entries
  lie past its fields and do not share slots (#233, #242).
- `solcore_outcomes` also derives a constructor's body, which the tutorial
  now shows (#258). With `assuming [fun s => P s]` it takes premises on the
  state a method starts in, which derives a method whose `require` has a
  string message (#256). `rw` and `simp only` open the final state it
  defines (#262).
- `solcore_entry`, which lifts a method's theorem to a call from calldata to
  return data, takes arguments and results of every one-word ABI type (#234)
  and methods with string messages (#257). For a method whose arguments are
  one word each it also states the outcome for any calldata that starts with
  the selector and holds the argument words, and `solcore_entry_rejects`
  states the revert of shorter calldata (#264). Lemmas of std's proofs state
  that the final state of an entry theorem has the storage the method left
  (#253).
- A `solcore_run` that stops reports where it stopped, why, and what to write
  to go on (#235). `solcore_outcomes` reports the piece it stops at in the
  same words (#255), and a stop at an assembly block says so (#258). Where
  the tactics ended with "maximum recursion depth has been reached", they now
  show the open goal or name the premise they could not prove (#259).
- A hypothesis passed to `solcore_run` decides the condition it states as
  written, so `solcore_outcomes` derives methods that read an `address` field
  (#254).
- A derived statement prints a message's bytes as numerals, `[122, 101, ...]`
  (#261).
- `solcore prove` refuses a proof that depends on a module of the Lean library
  outside its checked roots (#237).
- The model takes the value of `memoryguard` and `msize` from the backend
  and no longer fixes them itself (#245).
- The tutorial's invariant holds for calls by any caller (#246).
- A method's signature hash is checked in about 0.55 s instead of 4.3 s
  (#250).
- The Lean side builds with Lean v4.37.0 (#230).

### Documentation and playground

- A guide to [deploying a token](docs/deploying.md) on a local chain (#231)
  and a [page for Solidity developers](docs/from-solidity.md) (#232), which
  also covers `require` without a message and the calls std rejects (#263).
- [What a proof establishes](docs/what-a-proof-establishes.md) and what lies
  outside it (#252).
- The summaries of std's laws no longer say more than the laws: they give
  the writes in order or name the bound a result needs (#260).
- [`CONTRIBUTING.md`](CONTRIBUTING.md) lists the checks a change needs
  (#265).
- The playground has the Devcon 2026 workshop examples (#147).

## 0.1.0-alpha, 2026-10-30

The first alpha release:
[`releases/v0.1.0-alpha.md`](releases/v0.1.0-alpha.md).
