# What a proof establishes

`solcore prove` checks theorems about a program loaded into Lean. Applying a theorem to
a deployed contract also requires evidence about the code at its address.

## The program

The Rust compiler reads the `.sol` sources and writes the typed program as it stands before
specialization. It writes one SAIL document per reachable project library and one for all
of std. Each records the paths and SHA-256 hashes of its sources.

In the [tutorial](../examples/tutorial/), the generated Lean loaders read `std.sail.json`
as `Sol.Std.program` and extend it with `main.sail.json` to give `Sol.Main.program`.
The statement of `deposit_entry` names that program and its dispatcher.
[`Load.readDocument`](../lean/Solcore/Prove/Load/Command.lean) checks the hash it computes
against the document header and the loader. It rejects a main document that names a
different hash for std. `#solcore_left_out Sol.Main` lists the definitions and bodies
that library leaves out.

The link to your source depends on the compiler and loader translating it faithfully.
After a source edit, `lake build` can still check the old program. Rerun `solcore prove`
to regenerate the documents and loaders. Someone who edits a document and its loader
together can supply a new matching hash.
The generated loaders do not use the separate Lean frontend in `SolcoreSource`.

## What it means to run the program

[`Eval.invokeBody`](../lean/Solcore/Prove/Eval/Evaluator.lean) runs a body according to
Lean's `SourceSemantics.Dynamic` rules. Assembly uses [`Solcore.Evm`](../lean/Solcore/Evm/)
to read and update the call frame's `Evm.State`. In [`std/proofs`](../std/proofs/), laws
such as `msgSender_law` are theorems about the bodies loaded from std's own document.

## What the machine checks

Look for the final `checked` and `replayed` counts. They do not say which methods have proofs.
`--no-build` skips the proof check. Lake builds every proof file, loader and copied std
module, even those nothing imports. The [checker](../lean/scripts/check-project-proofs.lean)
replays the project's modules and loaders through Lean's kernel. It does not replay the
Lean library or the copy of std. It rejects a project theorem that depends on a library
module outside the files and directories in
[`kernel-roots.json`](../lean/scripts/kernel-roots.json), and the error names the module.
Running `solcore prove` in std replays std's own modules and loader.

For every stored project theorem, including private and generated ones, the checker follows
dependencies of the statement and proof through definitions and imports. It trusts Lean's
own axioms for propositional extensionality (`propext`), choice (`Classical.choice`) and
quotients (`Quot.sound`). It rejects any other axiom a theorem uses, including `sorryAx`
from `sorry` and axioms from `native_decide`. An unused axiom can pass. Replay skips
unsafe and partial declarations, but the checker rejects a theorem that depends on one.
The kernel checks logical definitions. It does not compare them with executable code.

[`scripts/check-proofs.sh`](../scripts/check-proofs.sh) checks clean copies of std and examples
and rejects `sorry` in the tutorial. It looks for std bodies in the conclusions of std's laws,
following up to four levels of definitions in std's proofs. A body named only in a hypothesis
does not count. [`std-coverage.txt`](../scripts/std-coverage.txt) must list exactly the bodies
the search misses. It groups them under `command` (laws generated on demand), `compile-time`,
`unreachable` and `open` (no law in std's proofs). A law can cover just one case.

The [library's kernel policy](../lean/docs/guide/conventions.md#proof-rules) covers the roots
in `kernel-roots.json` and the library modules they import. Its source scan rejects `sorry`,
`axiom`, `native_decide` and similar words, even in comments. After a build it rejects a
constant that reaches an axiom beyond Lean's three, and a theorem that reaches a library
definition whose executed code may differ from the checked one. It admits a few kinds of
definition that Lean generates.

## Method and entry theorems

A method theorem starts at the body with argument values. For every heap with the stated
initial EVM state, [`Returns`](../lean/Solcore/Prove/Tactic/Outcome.lean) gives a run with
the stated value and final state. `Reverts` gives a run with the stated revert bytes.

An entry theorem from `solcore_entry` starts at the loaded dispatcher, already inside one
call frame. For the stated calldata it covers selector matching, any check on call value,
ABI decoding and the method through the end of the frame. A run exists and all terminal
runs agree. [`EntryOutputs`](../lean/Solcore/Prove/Determinism/Terminal/Observation.lean)
gives the ABI-encoded return bytes and final state, including storage and logs (topics and data).
`EntryRevertsExact` gives only the revert bytes.

The tutorial's [`deposit_entry`](../examples/tutorial/proofs/Vault/Entry.lean) assumes
the calldata is the selector followed by the amount and the call sends no value.
Adding the amount to the caller's deposit and to the total must not overflow, and the new
total must be within the cap. The Keccak hash of the mapping's base slot followed by the
caller must differ from the total's slot. The call then updates both sums and returns no bytes.

[`capped_reachable`](../examples/tutorial/proofs/Vault/Invariant.lean) says a total within
the cap stays within it through any sequence of steps. Each `Step` is one successful `deposit`
or `withdraw` by any caller. It starts with the preceding state's storage and requires the
caller's deposit slot to differ from the total's and the cap's.

[`capped_after_calls`](../examples/tutorial/proofs/Vault/Calls.lean) says it of calls
instead of steps: after any number of calls to the contract, a total within the cap is still
within it. [`OneCall`](../std/proofs/StdProofs/Entry/Calls.lean) is one run of the runtime
from any state that has the storage the call before it left. The sender, the value, the
calldata (fewer than `2^256` bytes), the block, the balances, the transient storage and the
replies to the calls it makes are arbitrary. A call that ends at `RETURN` or `STOP` leaves
the final state's storage, and a call that reverts leaves the storage it started with. The
theorem assumes of every address that the Keccak slot of its deposit is none of the
contract's fields.

When a `CALL` passes the memory range, depth and balance checks,
[`Evm.Outside`](../lean/Solcore/Evm/State.lean) supplies the reply without running the other
contract. Both failure and success give bytes. A successful reply can also include logs and
reentrant writes to the caller's storage. In the [oracle example](../tests/proofs/typed-calls/),
one premise of `quote_returns` is a successful reply of at least 32 bytes.

## Outside the proof

- The proof does not cover the later compiler stages. [End-to-end tests](../tests/e2e/)
  exercise specialization, lowering to Hull and both backends (Yul with solc, and Sonatina).
- An entry theorem neither covers deployment nor checks the code at an address. The
  [deployment guide](deploying.md) deploys one token on Anvil and calls it.
- A list of `Calls` carries the contract's storage from one call to the next and nothing
  else: balances and transient storage are inputs of each call. The constructor's run is not
  one of the calls, so the storage the list starts from is a hypothesis.
- `Calls` lists the calls whose writes are kept. When a frame that called the contract
  reverts, the chain discards the writes of the calls made inside it, and the storage is one
  from before them. A call that runs out of gas, or that writes inside a static call, also
  leaves the storage it started with.
- `OneCall` puts no condition on the storage after a run that ends in another way than
  `RETURN`, `STOP` or a revert (`INVALID`, `SELFDESTRUCT`, a fault only the source semantics
  has). A theorem about every call has to show that no run ends so. An entry theorem at the
  state shows it.
- A successful reply to an outside call may write any values to the calling contract's
  storage: the model does not run the reentrant calls those writes stand for. A property
  that must hold after such a reply is proved only if it holds for every such write, so a
  contract that calls out can lack a proof of a property it has on chain.
- An entry theorem takes balances as inputs and omits the initial transfer of call value.
  The [evaluator test](../lean/Tests/Prove/Evaluator.lean) credits it first except on self-calls.
- The model charges no gas. A call can still run out of gas on chain.
- The model has no operand stack and no read-only flag for the running frame.
- std sets the free memory pointer to `memoryguard(128)`, whose value the backend chooses:
  [Sonatina](../crates/sonatina/src/lower.rs) returns the end of an allocation. Lean takes the
  pointer as an input from 128 through `entryPtrMax` (`128 + 2^32`) and uses 128 for any other.
- Lean also takes each `msize()` and `gas()` reading as an input. A theorem over an arbitrary
  state holds for every choice that satisfies its premises.
- [`ObjectView.check`](../lean/Solcore/Evm/Objects.lean) checks the supplied layout for
  `dataoffset`, `datasize` and immutables and compares the section bytes with the frame's code.
- [`--emit-sail-objects`](../crates/driver/src/sail_objects.rs) records sections from solc,
  but `solcore prove` does not bind the frame to that file.

The [evaluator test](../lean/Solcore/Prove/EVALUATOR-PARITY.md) compares Lean runs with calls
recorded in Anvil. The recorder uses solc to compile Yul with optimization for Osaka.
The test compares terminal status, return or revert bytes, nonzero storage, the contract's
ETH balance, log topics and data, and the number of outside answers used. Recorded gas readings
and immediate child replies are inputs. For these runs Lean uses 128 for `memoryguard(128)` and
zero for `msize()`. The test skips calls marked `unreplayed`. Some calls have no Lean result.
The test does not prove equivalence.

## How to read a result

Read the statement and the definitions it uses. Lean checks the proof.
Check which calls and outcomes the statement covers. Prove or accept each hypothesis.
Check the limits above against the build, deployment and call you are reviewing.
