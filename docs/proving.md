# Proving a contract

This tutorial proves properties of a small contract, from the source to a theorem about a
call to the contract. Its example is the project [`examples/tutorial`](../examples/tutorial), which
`scripts/check-proofs.sh` builds, so every Lean excerpt below is checked code.

Use a release archive or build `solcore` and [the Lean library in `lean/`](../lean/).
Use `elan` with the toolchain in [`std/proofs/lean-toolchain`](../std/proofs/lean-toolchain).

## 1. The workflow

1. Start from the project template in section 2 and write the contract in `src/`.
2. Run `solcore prove` to compile the contract and generate the documents and loaders for the
   template's Lean project. [What a proof establishes](what-a-proof-establishes.md)
   explains how those documents tie a theorem to your source.
3. For each method, prove a **law** (its outcome from any heap) with `solcore_run`. A loop
   gets a law of its own (`solcore_loop`).
4. Project each law to a **result** (`Returns` or `Reverts`) with `solcore_project`.
5. Prove an invariant by chaining calls through the storage each one leaves.
6. Lift results to **entry theorems** about a whole call with `solcore_entry`.
7. Run `solcore prove` again to check the finished proofs (section 11).

Section 12 says where each tactic and command is defined.

The tutorial uses existing laws for std's functions from [`std/proofs`](../std/proofs).
`solcore_run` applies them.

## 2. The project

Run `solcore new my-project` to create a project from [`examples/template`](../examples/template),
or run `solcore init` in an existing directory. The tutorial's project has this layout:

```text
examples/tutorial/
  solcore.toml              the package
  src/main.sol              the contract
  proofs/lakefile.lean      the Lean project
  proofs/lean-toolchain     std/proofs/lean-toolchain
  proofs/Vault.lean         imports the modules below
  proofs/Vault/Methods.lean laws and results of each method
  proofs/Vault/Invariant.lean
  proofs/Vault/Entry.lean   entry theorems
  proofs/Vault/Outcomes.lean
  proofs/Vault/Calls.lean   any number of calls
  proofs/.solcore/          written by `solcore prove`
```

Run `solcore prove` from the project root. The driver uses the Lean library in `lean/` beside
the [std](../std/) directory it compiles with, even for a project outside this repository.
It sets `SOLCORE_LEAN` for each Lake process and prints the absolute path before building.

Lake records the dependency in `proofs/lake-manifest.json`. If that file retains an old path,
remove the generated manifest and rerun `solcore prove`. For direct Lake commands outside this
repository, pass the path printed by `solcore prove` as `SOLCORE_LEAN`.

`solcore prove` compiles `src/main.sol`, writes `proofs/.solcore/Sol/main.sail.json` and its
loader `proofs/.solcore/Sol/Main.lean`, copies std's proofs to `proofs/.solcore/StdProofs/`, and
runs `lake build` in `proofs/`. A native archive supplies std's proofs and the library modules
under `Solcore.Abi`, `Solcore.Evm` and `Solcore.Prove` other than tests, built with their imports.
When a project imports another library module, Lake builds it in the installed `lean/.lake` on
first use, so that directory must be writable then.
From a clean source checkout, the first build takes about twenty minutes.
During editing you can run `lake build` in `proofs/` for the default targets. Run `solcore prove`
after a contract change and whenever you want the full check. `solcore prove --no-build` writes
the files without running Lake or the proof check.

Lake gets the default targets and the paths of every proof file, every generated loader and
the copied std files. Proof files are the `.lean` files in `proofs/` outside `.lake` directories
and `proofs/.solcore/`, excluding `proofs/lakefile.lean`. Put your proof files in one of the
lakefile's libraries. For example, `lean_lib Vault` takes `Vault.lean` and the files under `Vault/`.
Even a file that nothing imports must build. After the build, `solcore prove` checks the project's
theorems and replays its modules, including the loaders, through Lean's kernel.

The template's and the tutorial's `proofs/lakefile.lean` limit each `lean` process that builds one
of the package's modules to 8192 MiB of resident memory (`weakLeanArgs`), so that a proof step
that keeps computing ends the build before it exhausts the machine. At the limit Lean reports
`(kernel) excessive memory consumption detected` at the theorem, or the process aborts: Lake then
prints `lean::memory_exception: excessive memory consumption detected at 'interpreter'` and
`Lean exited with code 134`, and none of the file's messages. After an abort, write
`set_option Elab.async false` at the top of the file and build again. Lean then finishes each
declaration before it starts the next, and the messages up to the abort are printed. If a
finished proof needs more memory, raise the number after `-M`. Lake does not build the finished
modules again for that change.

A **SAIL document** (`*.sail.json`) is the compiler's typed program: every function body with its
types resolved and every call bound to the function or impl it reaches. The **loader**
(`Sol.Main`) reads it into the Lean library's source semantics as `Sol.Main.program` and checks it
against std's own document. A library under `[libraries]` in `solcore.toml` gets a document of its
own, which the documents that use it name by its hash, so `solcore prove` refuses libraries that
import each other in a cycle; the modules of one library may import each other.

## 3. The contract

```solidity
contract Vault {
    cap: uint256;
    total: uint256;
    deposits: mapping(address => uint256);

    constructor() {
        cap = uint256(1000000);
    }

    // Add `amount` to the sender's deposit. The addition is checked: it reverts
    // with Panic(0x11) on overflow. Past the cap it reverts with CapExceeded().
    function deposit(amount: uint256) public {
        let who = msgSender();
        let next = total + amount;
        require(next <= cap, Error(0xa4875a49)); // CapExceeded()
        deposits[who] = deposits[who] + amount;
        total = next;
    }
```

It uses storage fields, a mapping, checked arithmetic, `require` with a custom error and
`msgSender()` (the `CALLER` opcode). `withdraw(amount)` and `totalDeposits()` complete it.

## 4. Reading the contract in Lean

The loader names each declaration under `Sol.Main.<module>`; `src/main.sol` is the module `main`.
Two commands give the pieces a proof uses:

```lean
-- The fields' storage slots, read from the loaded contract.
solcore_field Sol.Main.main.Vault.contract["cap"] as Cap, capSlot
solcore_field Sol.Main.main.Vault.contract["total"] as Total, totalSlot
solcore_field Sol.Main.main.Vault.contract["deposits"] as Deposits, depositsSlot

-- The methods' bodies, prepared for `solcore_run`.
solcore_prepare Sol.Main.main.Vault.contract["deposit"] as Deposit
solcore_prepare Sol.Main.main.Vault.contract["withdraw"] as Withdraw
solcore_prepare Sol.Main.main.Vault.contract["totalDeposits"] as TotalDeposits
```

- `solcore_field C["f"] as F, fSlot` defines `fSlot`, the field's storage slot.
- `solcore_prepare C["m"] as M` checks the method's body once and names it: `M.instantiation`
  (the function), `M.body p` (its body in a program `p`), and the facts `solcore_run` uses.
  A free function is `Sol.Main.main.f.definition`.

Then name the state the theorems talk about. A mapping entry lives at `mapSlot base key`, the
Keccak hash of the base slot and the key:

```lean
def capOf (s : Evm.State) : Word := s.storage capSlot
def totalOf (s : Evm.State) : Word := s.storage totalSlot
def depositSlot (who : Word) : Word := mapSlot depositsSlot who
def depositOf (s : Evm.State) (who : Word) : Word := s.storage (depositSlot who)
```

## 5. The shape of a law

The three forms come from `Solcore.Prove` in [Outcome.lean](../lean/Solcore/Prove/Tactic/Outcome.lean)
and [Cells.lean](../lean/Solcore/Prove/Tactic/Cells.lean).

- `CallOutcome (applyFunction p M.instantiation [] args) h result final`: called from the heap
  `h` (the caller's local cells and the EVM state `h.evm`), the method ends with `result`
  (`.ok v`, or `.error (.fault (.halted (.revert bytes)))`) and the EVM state `final`, keeping
  the caller's cells. This is a **law**: callers' runs use it.
- `Returns p (M.body p) [] args s v final`: from every heap whose EVM state is `s`, the body
  returns `v` and ends in `final`.
- `Reverts p (M.body p) [] args s bytes`: from every heap whose EVM state is `s`, the body
  reverts with `bytes`.

Arguments and results are source values: `uintValue w` is a `uint256`, `addressValue w` an
`address`, `.unit` the unit value. Words are `Word` (`Fin 2^256`), with `Word.add`, `Word.sub`
and `≤`.

Each theorem takes `ext : Sol.Main.program.Extends p`: it holds in any program `p` that contains
the loaded one, so it still holds when the contract is linked into a larger program. At the
loaded program itself, pass `.refl _`.

## 6. A method's outcome

The success law of `deposit`:

```lean
theorem deposit_law (amount : Word) (h : Heap)
    (apart : depositSlot (Evm.caller h.evm) ≠ totalSlot)
    (fits : AddFits (totalOf h.evm) amount) (capped : (totalOf h.evm).add amount ≤ capOf h.evm)
    (room : AddFits (depositOf h.evm (Evm.caller h.evm)) amount) :
    CallOutcome (applyFunction p Deposit.instantiation [] [uintValue amount]) h
      (.ok .unit) (afterDeposit h.evm (Evm.caller h.evm) amount) := by
  have distinct := Ne.symm apart
  simp only [totalOf, capOf, depositOf, depositSlot] at distinct fits capped room
  solcore_run Deposit [afterDeposit, totalOf, depositOf, depositSlot, StdLaws.checkedResult, checkedState,
    guardedResult, guardedState, fits, capped, room]
```

`solcore_run Deposit [facts]` opens the body once and runs it statement by statement. Each call
to std (`msgSender`, `+` at `uint256`, `<=`, `require`, the mapping's index) is rewritten by its
law, which `solcore_run` finds by itself. What it cannot know, you pass as facts:

- **Premises** in the form the run meets them. The run reads `h.evm.storage totalSlot`, not
  `totalOf h.evm`, so the proof unfolds the premises first (`simp only [...] at ...`).
- **The branch a law takes.** A checked operation's law returns `checkedResult fits v` (the value,
  or a `Panic(0x11)` revert), and `require`'s returns `guardedResult cond v selector`. Pass those
  definitions and the premise that decides them (`fits`, `capped`). `address(w)` and the read of
  an `address` field check their word the same way, on `AddressClean w`.
- **Your definitions** in the statement (`afterDeposit`, `totalOf`, ...), so both sides meet.
- **Slot facts**: storage reads past a write need the two slots apart. `depositSlot who` is a
  Keccak hash; that it differs from `totalSlot` (slot 1) is the premise `apart`. The run needs it
  in the direction the read meets it (`distinct`).

The final state is a definition you write to match the run: the mapping's hash leaves its
inputs in scratch memory (`hashMemory`), then the two storage writes, in order:

```lean
/-- After `deposit(amount)` by `who`: the deposit, then the total, over the mapping's hash. -/
def afterDeposit (s : Evm.State) (who amount : Word) : Evm.State :=
  Evm.sstore totalSlot ((totalOf s).add amount)
    (Evm.sstore (depositSlot who) ((depositOf s who).add amount) (hashMemory depositsSlot who s))
```

A revert is a law too. Past the cap, `require` reverts with the error's four bytes:

```lean
theorem deposit_cap_law (amount : Word) (h : Heap) (fits : AddFits (totalOf h.evm) amount)
    (past : ¬ (totalOf h.evm).add amount ≤ capOf h.evm) :
    CallOutcome (applyFunction p Deposit.instantiation [] [uintValue amount]) h
      (.error (.fault (.halted (.revert (errorBytes capExceeded))))) (errorState capExceeded h.evm) := by
  simp only [totalOf, capOf] at fits past
  solcore_run Deposit [StdLaws.checkedResult, checkedState, guardedResult, guardedState, capExceeded,
    fits, past]
```

`solcore_project` projects a law to a result, with the premises now on the state `s`. It does
not run the body again: it reads the outcome off the law.

```lean
theorem deposit_returns (amount : Word) (s : Evm.State)
    (apart : depositSlot (Evm.caller s) ≠ totalSlot)
    (fits : AddFits (totalOf s) amount) (capped : (totalOf s).add amount ≤ capOf s)
    (room : AddFits (depositOf s (Evm.caller s)) amount) :
    Returns p (Deposit.body p) [] [uintValue amount] s .unit (afterDeposit s (Evm.caller s) amount) := by
  solcore_project Deposit [deposit_law ext]

theorem deposit_overflow (amount : Word) (s : Evm.State) (over : ¬ AddFits (totalOf s) amount) :
    Reverts p (Deposit.body p) [] [uintValue amount] s (panicBytes arithmeticCode) := by
  solcore_project Deposit [deposit_overflow_law ext]
```

`Vault/Methods.lean` writes six outcomes of the three methods this way. It leaves out two that
`solcore_outcomes` finds: the overflow of the deposit's own addition and of the total's subtraction
on withdrawal.

### Deriving the outcomes

`solcore_outcomes` derives such laws for a method. It runs the method on symbolic arguments,
splits where the run meets a condition, and adds a final state, law and result for each path
the run finds. Each is one conditional theorem for one path: nothing
proves that the paths' conditions cover every input, and a parameter's form (below) decides which
arguments the statements speak about. `Vault/Outcomes.lean` derives the withdrawal's outcomes
from the body `Vault/Methods.lean` prepares:

```lean
solcore_apart Sol.Main.main.Vault.contract as Apart
solcore_outcomes Withdraw apart Apart
```

`Withdraw.final s amount` is the state a returning path ends in, as the run computes it.
`Withdraw.reverts_1`, `Withdraw.reverts_2` and `Withdraw.returns` (each with a `_law`) take the
conditions of their path, `c1`, `c2`, …, in the order the run meets them, the failing side
first. A path whose run needs a mapping's entry apart from another slot, and finds that in no
hypothesis, also takes `apart : Apart [entries]`: the contract's premise, from `solcore_apart`,
that those entries lie past its fields and do not share slots. It is false in two ways: two
listed entries share a slot (a Keccak collision), or an entry's slot falls among the contract's
fields. `solcore_apart` proves a slot fact `x ≠ y` from it.

`solcore_outcomes?` also prints the number of paths the run finds, the steps it took and each
path's declarations. The statements are the run's normal form. A hand-written result with the
same conditions is proved by applying the derived one, as `Vault/Outcomes.lean` does for
`withdraw_low`. `withdraw_returns` is not recovered as written: `Withdraw.returns` takes
`Apart [(depositsSlot, Evm.caller s)]` where it takes `depositSlot (Evm.caller s) ≠ totalSlot`,
a stronger premise that implies that one.

It splits on `require`, comparisons and checked arithmetic, as in the Vault's methods, on a
`bool` parameter, and on whether the word read from an `address` field is a clean address
(`AddressClean`). At a read after a write to the same mapping, it can also split on whether the
two slots are equal. It refuses a run that stops anywhere else (a loop, an assembly block, a call
with no law, a `match` over another value) and says which piece the run waits on and what to
write to go on, in the words of a run's report (below).
`set_option solcore.outcomes.stopTerm true` adds the whole
term it stopped at. `using [facts]` at the end of the command passes facts to the run, as the
list after `solcore_run`'s alias does. The search allows 64 steps on one path
and `solcore.outcomes.maxSteps` steps over all paths (128 unless set). The command checks
`maxHeartbeats` during the search and while building the declarations. Each bound fails with a
message. Heartbeats count allocations, so these bounds do not limit elapsed time.
A parameter of a type other than `word`, `bool`, `uint256` and `address` needs a form
(`solcore_parameter_form T => f`). A form registered `with` a fact that rewrites a constructor
value of the type to it, as std's two are, also covers a value the body builds, such as the
literal in `count + 1`: every run rewrites by those facts, so the literal reaches std's laws in
the form a parameter has. The commands are in `Tactic/Paths.lean`,
`Tactic/Apart.lean` and std's `StdProofs/Apart.lean`; `tests/proofs/outcomes` derives all three
methods' outcomes and proves from them five of the tutorial's six results as written, and
`withdraw_returns` under `Apart`.

In `tests/proofs/outcomes`, `solcore_outcomes` also derives the outcomes of the ERC20 example's
`transferFrom` from laws for `caller`, `myrevert` and `myrequire`. The run finds 14 paths.
The example's `Main/Transfer.lean` states the results by hand.

`assuming [premises]`, written before `at`, `with` and `using`, adds premises on the state the
method starts in. Each is a function of that state, `fun s => …`, and can name the method's
parameters. Every statement the command proves takes each premise, `premise1`, `premise2`, …,
before its path's conditions. The run uses a premise as it uses a path's condition, so a premise
can decide a split in advance, and a law that needs an instance finds it among the premises.
A method that passes a string message to `require` or `revertWithError` needs one. std writes
the message at the free memory pointer, on the path that passes too, and its laws take
`FreeMemory s n` (`StdProofs/Messages.lean`): the pointer is at least 96 and `n` more bytes fit
below `2^256`. A message of 1 to 32 bytes takes 64 of them, and `n` must hold every message one
path reaches: 128 for a method with two such `require`s. A larger `n` than the messages take is
accepted. `OutcomesTest/Guarded.lean` of
`tests/proofs/outcomes` derives a method that checks its argument with
`require(amount != 0, "zero amount")`:
`solcore_outcomes Sol.Main.guarded.Guarded.contract["add"] as Add assuming [fun s => FreeMemory s 64]`
adds the revert with the message's bytes and the returning path, whose final state holds the
message in memory. The statements list the message's bytes. `messageBytes "zero amount"`
(`StdProofs/MessageReverts.lean`) is that list, so a theorem of your own can give the message as
text and take the derived one as its proof. Without the premise the command stops at the
message, and its report lists `an instance of FreeMemory h.evm ?n` and `64 ≤ ?n`. With too little
room it stops at the message that does not fit, and the report shows the bound as `128 ≤ 64`. A
law written by hand states the premise as an instance, `[FreeMemory h.evm 64]`, and section 9 says
how an entry theorem gets it at the state a call enters with.

### When the run stops

If `solcore_prepare` fails, nothing was run yet. It reads the body's static checks, and a failure
names the form it could not prepare:

- `static check returned none` followed by the check: one of the body's static checks reduced to
  `none` at the prepared type arguments and dictionary. Check the `at [...]` and `with` lists.
- `a match arm's integer literal has no value at this type`: an arm's literal whose type has no
  integer reading at the prepared types.
- `no loaded method …`, `missing implementation …`: the name or the impl after `as` is not in the
  loaded program; check the spelling against the loader's names.

When a proof fails and a `solcore_run` or `solcore_step` in it left a goal of its own, the run
reports beside the error what that goal shows of where it stopped and why, and what to write to go
on, in the run's own form. When the goal does not show the place or the cause, the report says so.

| It stopped at | Write |
| --- | --- |
| A condition the run did not decide: an `if`, a `match` case, a loop's round, a law's result | The hypothesis the report names, as a fact, in the form shown if the report asks for that. Otherwise the condition or its negation; `by_cases` gives both |
| A call no law gives | A law of the callee (next section), passed as a fact or tagged `@[solcore_law]`, or what the matching laws it lists need |
| A callee passed as a value | Its run as a premise, or `solcore_obtain_call` (section 12) |
| A scrutinee not in constructor form | The part its cases test in constructor form, or `cases` before the run |
| A loop | The loop's law, then `rw` by it (section 10) |
| An assembly block | The law of the function that holds the block, proved by `solcore_opcode` (section 12) |
| A storage read past a write | The two slots apart, in the direction the read meets them, or equal |
| The end, with part of the statement or `False` left | The definitions your statement uses, or a corrected statement |

`solcore_run A` fails, naming the goal's first `EvalM.outcome`, when the rewrite by `A`'s equation
finds no call of the body at its prepared type arguments and evidence.
`set_option linter.solcore.runReport false` turns the report off.

- A call such as `applyFunction p ... [...]` or `invokeBody p ... [...]` left whole: no law
  matches that call. Find the callee's law (next section). If std's proofs have none, prove one
  in your project as a `CallOutcome` law and pass it as a fact (or tag it `@[solcore_law]`); for
  a body of std, ask for a law in std's proofs. A premise you cannot discharge from the run
  (a hash collision, say) belongs in the theorem's statement.
- A body of std reached only through your project's instances (a `Generic` instance of your data
  type, for example) has its law from a command you run at your type, such as
  `solcore_storage_derived`; [`std/proofs/README.md`](../std/proofs/README.md) lists them. The
  commands over std's containers take their parts by keyword, as
  `solcore_calldata_array t => d attribs E length N decoder c as L` and
  `solcore_slices coll => v length lm Len lookup bm Base as L` in
  `StdProofs/CalldataArrays.lean` and `StdProofs/Slices.lean`.
  The report names the command for a body registered with `solcore_law_command`.

## 7. std's laws

std's laws are in the Lean package `StdProofs` (`import StdProofs`), namespace
`Solcore.Prove.StdLaws`. [`std/proofs/README.md`](../std/proofs/README.md) maps std's areas to
modules (`Arithmetic`, `Comparison`, `Storage`, `Mapping`, `Context`, `Conversion`, ...). To find
the law of a std function `f`, search `std/proofs/StdProofs` for the line that prepares it,
`solcore_prepare Sol.Std.std.f`; its `@[solcore_law]` theorems follow. The law's statement shows
which definitions and premises to pass: `require`'s is

```lean
@[solcore_law] theorem require_law (cond : Bool) (selector : Word) (h : Heap) :
    CallOutcome (applyFunction p Require.instantiation [] [.bool cond, errorValue selector]) h
      (guardedResult cond .unit selector) (guardedState cond selector h.evm) := by
```

Statements over std's types write them in the form a loaded body uses. `StdProofs/Base` says
where each shared piece is: `uintTy` and `addressTy` are open wherever `StdLaws` is, and `open
StdTypes` gives `wordTy`, `bytes32Ty`, `stringTy`, `bytesTy` and `storageTy(t)`. `open AtEntry`
(from `StdProofs/Base/AtEntry`) gives what a lift to every run from std's entry takes
(`Returns.atEntry`): the admission, `std` and std's fault `catalog`.

A mapping's laws are proved for each pair of key and value types. std's proofs have them from
`address` to `uint256`, `word`, `bool` and a mapping from `address` to `uint256`, from `uint256`
to `uint256`, `word`, `bool` and `address`, and from `word` to `uint256`, `word` and `bool`. A
run that indexes a mapping of another pair stops at the index, and its report names the command
that proves the laws. Run it in your project before the methods that index the mapping. std's
own line for `mapping(uint256 => address)`, in `StdProofs/StorageArrays.lean`, is

```lean
solcore_mapping uintTy addressTy using RepUint.member RepUint.encode as MapUintAddress
```

The two names after `using` belong to the key's type: `RepAddress`, `RepUint` and `RepWord` are
those of `address`, `uint256` and `word`. The name after `as` is yours.
`tests/proofs/outcomes`' `OutcomesTest/Delegation.lean` does this for a mapping from `address`
to `address`.

[`scripts/std-coverage.txt`](../scripts/std-coverage.txt) lists the bodies of std without a law
in std's proofs: those a command proves at your types (`command`), those the compiler folds
away (`compile-time`), those no program can call (`unreachable`), and those not proved yet
(`open`).

## 8. An invariant

If Bob deposits after Alice, his call starts with the storage she left. In `Step s s'`, only
storage must match between `s` and the entry state `e`, so the caller, calldata, value, memory
and block may all change (`Step.deposit_with_call`).

```lean
/-- The total held is at most the cap. -/
def Capped (s : Evm.State) : Prop := totalOf s ≤ capOf s

/-- The caller's deposit slot differs from the cap slot. -/
abbrev DepositNotCap (s : Evm.State) : Prop := depositSlot (Evm.caller s) ≠ capSlot

/-- One successful `deposit` or `withdraw` by any caller, entered at `e` with the storage of `s`. -/
inductive Step : Evm.State → Evm.State → Prop
  | deposit (s e : Evm.State) (amount : Word) (same : e.storage = s.storage)
      (notCap : DepositNotCap e) (apart : depositSlot (Evm.caller e) ≠ totalSlot)
      (fits : AddFits (totalOf e) amount) (capped : (totalOf e).add amount ≤ capOf e)
      (room : AddFits (depositOf e (Evm.caller e)) amount) :
      Step s (afterDeposit e (Evm.caller e) amount)
  | withdraw (s e : Evm.State) (amount : Word) (same : e.storage = s.storage)
      (notCap : DepositNotCap e) (apart : depositSlot (Evm.caller e) ≠ totalSlot)
      (covered : amount ≤ depositOf e (Evm.caller e)) (fits : SubFits (totalOf e) amount) :
      Step s (afterWithdraw e (Evm.caller e) amount)
```

`Step.runs` gives a `Returns` for the method body from `e` to `s'`. On each call, the caller's
deposit slot must differ from the total and cap slots. In `deposit_keeps`, `Ne.symm apart`
lets `storage_other` read the cap past the write to the caller's deposit.
Prefer `rw` with named lemmas here to a `simp` with many facts: a reader can follow each read.

```lean
theorem deposit_keeps (s : Evm.State) (amount : Word) (apart : DepositNotCap s)
    (capped : (totalOf s).add amount ≤ capOf s) : Capped (afterDeposit s (Evm.caller s) amount) := by
  unfold Capped afterDeposit totalOf capOf
  rw [storage_same, storage_other _ _ _ _ cap_ne_total, storage_other _ _ _ _ (Ne.symm apart),
    storage_hashMemory]
  exact capped
```

`Reachable` chains these calls. Deposits check the sum against the cap, and withdrawals cannot
increase the total. Since `Capped` reads only storage, the previous bound holds at `e` when
`withdraw_keeps` needs it.

```lean
/-- The cap bound depends only on storage. -/
theorem Capped.of_storage_eq {s e : Evm.State} (same : e.storage = s.storage) (inv : Capped s) :
    Capped e := by
  unfold Capped totalOf capOf
  rw [same]
  exact inv

/-- A vault that starts capped stays capped through successful steps by any caller. -/
theorem capped_reachable {start s : Evm.State} (init : Capped start) (reach : Reachable start s) :
    Capped s := by
  induction reach with
  | start => exact init
  | step _ step inv =>
    cases step with
    | deposit e amount _ notCap _ _ capped _ => exact deposit_keeps e amount notCap capped
    | withdraw e amount same notCap _ _ fits =>
      exact withdraw_keeps e amount notCap (Capped.of_storage_eq same inv) fits
```

`capped_reachable` starts from a capped vault, and the constructor makes one. A constructor is
loaded as a function of its own, `Sol.Main.main.Vault.constructor.definition`, and
`solcore_outcomes` derives its body's paths as it does a method's. `Construct.returns` says the
body returns from every state `s` into `Construct.final s`, and `constructed_capped` reads the
bound there.

```lean
solcore_outcomes Sol.Main.main.Vault.constructor.definition as Construct

/-- The constructor's body writes the cap and nothing else, so on storage whose total is zero it
leaves the vault capped. -/
theorem constructed_capped (s : Evm.State) (fresh : totalOf s = Word.zero) :
    Capped (Construct.final s) := by
  unfold Capped Construct.final totalOf capOf at *
  rw [storage_same, storage_other _ _ _ _ (Ne.symm cap_ne_total), fresh]
  decide
```

These theorems are about the constructor's body, as a method's are about its body, and `fresh` is
a premise. The creation code around the body is generated assembly: it rejects value sent with
the deployment unless the constructor is `payable`, decodes the constructor's arguments from the
end of the code, calls the body and returns the contract's code. No command derives its
outcomes. So nothing here proves that a deployment starts the body on empty storage, or that it
installs the code the entry theorems of the next section are about. A constructor with an
argument and a `require` derives the same way, as `OutcomesTest/Seeded.lean` of
`tests/proofs/outcomes` does.

## 9. An entry theorem

A result is about a method's body. An entry theorem is about a call to the contract: the calldata,
the dispatch by selector, the ABI decoding, the method, and the encoded output.

```lean
solcore_prepare_entry Sol.Main.main.Vault.contract as VaultEntry
```

`solcore_prepare_entry` certifies the contract's runtime: the memory guard, the selector match
of each public method, the payable check and the fallback. Then `solcore_entry` lifts a result
through its method's row. It needs the law the result came from, registered once:

```lean
-- Each result theorem, with the law it came from.
solcore_entry_frame deposit_returns using deposit_law
solcore_entry_frame withdraw_low using withdraw_low_law
solcore_entry_frame totalDeposits_returns using totalDeposits_law

solcore_entry VaultEntry["deposit"] using deposit_returns as deposit_entry
solcore_entry VaultEntry["withdraw"] using withdraw_low as withdraw_low_entry
solcore_entry VaultEntry["totalDeposits"] using totalDeposits_returns as totalDeposits_entry
```

The statement `deposit_entry` gets:

```lean
/-- A call of `deposit(amount)` with no value, under `deposit_returns`'s premises,
returns empty output and ends in `afterDeposit` (after the entry's memory guard). -/
example (amount : Word) (s : Evm.State) (apart : depositSlot (Evm.caller s) ≠ totalSlot)
    (fits : AddFits (totalOf s) amount) (capped : (totalOf s).add amount ≤ capOf s)
    (room : AddFits (depositOf s (Evm.caller s)) amount)
    (wire : s.call.calldata = callBytes VaultEntry.Methods.deposit.word [amount])
    (zero : Evm.callvalue s = Word.zero) :
    EntryOutputs Sol.Main.program (VaultEntry.Runtime.body Sol.Main.program) [] [] s []
      (unitEncoded (afterDeposit (entryMemory s) (Evm.caller s) amount)) :=
  deposit_entry amount s apart fits capped room wire zero
```

`wire` says the calldata is the selector of `deposit(uint256)` and the argument. `zero` says the
call sends no value because the method is nonpayable. A revert result gives an `EntryRevertsExact`
theorem the same way.

std's decoder takes more calldata than that: any that starts with the selector and holds the
argument words, whatever follows them. For a method whose arguments are one word each, or that
takes none, `solcore_entry` also gives `deposit_entry.reads`: the same statement for every such
calldata, with the word the decoder reads at byte 4, `wordAt s 4`, as the amount.

```lean
/-- Every call that selects `deposit` and holds its argument takes the amount from byte 4.
The bytes after the argument do not affect the result. -/
example (s : Evm.State) (fits : s.call.calldata.length < Core.wordModulus)
    (header : s.call.calldata.take 4 = VaultEntry.Methods.deposit.wire)
    (zero : Evm.callvalue s = Word.zero) (full : 36 ≤ s.call.calldata.length)
    (apart : depositSlot (Evm.caller s) ≠ totalSlot)
    (totalFits : AddFits (totalOf s) (wordAt s 4))
    (capped : (totalOf s).add (wordAt s 4) ≤ capOf s)
    (room : AddFits (depositOf s (Evm.caller s)) (wordAt s 4)) :
    EntryOutputs Sol.Main.program (VaultEntry.Runtime.body Sol.Main.program) [] [] s []
      (unitEncoded (afterDeposit (entryMemory s) (Evm.caller s) (wordAt s 4))) :=
  deposit_entry.reads s fits header zero full apart totalFits capped room
```

`fits` bounds the calldata's length, `header` says it starts with the selector, and `full` says
the argument word is there. A method without arguments takes no `full` because `header` already
gives the whole head. An argument std checks adds a premise `clean<k>` on its word, for an `address`
at byte 4 `AddressClean (wordAt s 4)`. `solcore_entry` gives the theorem when the method's theorem
states each argument as a variable of its own, as `deposit_returns` does.

In `entryMemory s` the runtime has stored `entryPtr s`, the result of `memoryguard(128)`, at byte 64.
The backend can choose any pointer from 128 through `entryPtrMax` (`128 + 2^32`). It also supplies
each answer to `msize()` and `gas()`. A theorem over arbitrary `s` holds for every choice that
satisfies its premises.

The final state is the method's final state inside the entry's own steps: the memory guard before
the method and the encoding of the result after it (`unitEncoded` for `()`, `wordEncoded` for one
word). Neither writes storage, as `storage_entryMemory`, `storage_unitEncoded` and
`storage_wordEncoded` say. A fact about a field after the call unfolds the field and the method's
final state and rewrites with them:

```lean
/-- The total in that final state is the old total plus `amount`: the memory guard and the
result's encoding leave storage as it is. -/
example (amount : Word) (s : Evm.State) :
    totalOf (unitEncoded (afterDeposit (entryMemory s) (Evm.caller s) amount)) =
      (totalOf s).add amount := by
  simp only [totalOf, storage_unitEncoded, afterDeposit, storage_same, storage_entryMemory]
```

Rewrite with these lemmas before a closing `rfl`: a bare `rfl` between the storage of two such
states can make Lean's kernel use all the memory it is given. The same can happen at any step Lean
accepts by unfolding definitions (`rfl`, `change`, `show`, an `exact` whose term has another form
of the goal) when the step holds a term that reads memory, such as `freePtr s`. `generalize` does
not prevent it: the finished proof holds the term again. Prove the step for a variable (a lemma, or
a `have` with a parameter) and apply it to the term, or rewrite with an equation.

The output's encoding needs room in memory, so the entry needs to know the method leaves the
free memory pointer. For a final state you defined, state it and tag it:

```lean
/-- `deposit` leaves the free memory pointer, so the unit result's encoding has room. -/
@[solcore_entry_memory] theorem freePtr_afterDeposit (s : Evm.State) (who amount : Word) :
    freePtr (afterDeposit s who amount) = freePtr s := by
  simp only [afterDeposit, freePtr_sstore, freePtr_hashMemory]
```

Without such a lemma, `solcore_entry` says so and the entry theorem takes the room as a premise
`outputSpace`.

A method that writes a string message moves the free memory pointer, and its theorem takes
`FreeMemory s n` (section 6). `solcore_entry` proves that premise at `entryMemory s` from
`entryPtrMax`, and from the same bound the room for a `()` or one-word result behind the
messages, so the entry theorem states neither. `OutcomesTest/Guarded.lean` of
`tests/proofs/outcomes` lifts both paths of its `add`:
`solcore_entry GuardedEntry["add"] using Add.returns as add_entry` takes `amount ≠ Word.zero`, the
addition's bound, `wire` and `zero`, and the revert's entry theorem takes `amount = Word.zero`,
`wire` and `zero`.

`solcore_prepare_entry` builds each row's ABI codec, `VaultEntry.Methods.m.Codec`, from the row's
dictionary. Its static arguments may be of the one-word types `bool`, `uint8` to `uint256`, `int8`
to `int256`, `address`, `bytes4` and `bytes32`, or one tuple parameter of them; for a row it does
not take, `solcore_entry` names what it stopped at. In `wire` a `bool` binder `b` is the word
`flagWord b`; a `bytes4` binder `w` holds the four bytes at its low end, and its word is
`bytes4Wire w`, with them at the high end; any other binder is its word. A binder whose word std's
decoder checks takes the premise that it is clean (`AddressClean w`, `Bytes4Clean w`, `U8Clean w`,
`I16Clean w`, …); a `bool` binder takes none.
`solcore_entry_rejects VaultEntry["m"] at i as name`, on a row of separate one-word arguments (not a
tuple parameter), states that the call reverts with the error std's decoder gives for the
argument `i`, `EntryRevertsExact … (errorBytes e)`, when the calldata holds the row's selector and
its whole head (`4 + 32n` bytes for `n` arguments, or more), the value is zero on a row that is not
payable, the checked arguments before `i` are clean and the word of `i` is not.
For `n ≥ 1`, `solcore_entry_rejects VaultEntry["m"] short as name` gives
`EntryRevertsExact … (errorBytes truncatedSelector)` when the calldata starts with the selector
but is shorter than `4 + 32n` bytes, with the same condition on the value. Sending value to a
nonpayable method reverts with another error. std's source decodes the arguments before it calls
the method. The theorem states the revert and its bytes. On such a row the three forms cover
every calldata of fewer than `2^256` bytes that starts with the selector, under that condition
on the value: `short` when it is shorter than the head, `at i` when the word of `i` is the first
that std's decoder rejects, and `name.reads` when every checked word is clean. In the last case
the method's theorem and its premises decide the outcome.
A `()` result gives no bytes (`[]`, as in `deposit_entry`). A result of one of these types gives the
word std's encoder stores: `flagWord b`, `bytes4Wire w`, `w.bitAnd uNMax` for `uintN`, the
sign-extended word for `intN`, which equals `w` under the clean premise only by a rewrite.
Several one-word results or a static tuple give the words' bytes one after another. The command
proves room as for one word, or takes `OutputSpace (32 + 32 * n) s` as `outputSpace` for `n` words.
The final state is `Codec.Output.final x s` at the method's result `x` and post-state `s`.
`Codec.Output.storage_final` rewrites its storage to `s.storage`. A dynamic result such as
`memory<string>`, `memory<bytes>` or a tuple containing either gives `Codec.Output.bytes x s`
and the same form of final state, with `Codec.Output.Space x s` as `outputSpace`.
Dispatch calls a method returning several values, `returns (a, b)`, directly. The compiler's adapter
wraps a single tuple result, `returns ((a, b))`, in a `TupleValue` or unwraps a tuple parameter.
`solcore_dispatch_adapter` lifts the method's theorem to the adapter. A lemma tagged
`solcore_entry_premise` can prove a method's memory premise at `entryMemory s` using
`entryMemory_freePtr` and the bounds on `entryPtr s`. The entry theorem then omits that premise.
When `solcore_entry` cannot show a premise there, its error prints the premise.

### Every call, and any number of calls

An entry theorem is about the calls its premises describe. A statement about every call has to
cover every calldata, value and sender. `solcore_entry_cases` states what is left once the
library has proved the cases that revert before the method runs:

```lean
-- One call to the vault, as the cases left to prove: a revert, and each method with its
-- selector, no value and its argument present.
solcore_entry_cases VaultEntry as call_cases
```

For a state `s` and a property `Q` of what the call's caller observes, `call_cases s fits`
concludes `∃ obs, EntryTerminal … s obs ∧ Q obs`: the call from `s` ends, and `Q` holds of how it
ends. It takes `reverted`, that `Q` holds of every revert, and one premise for each method, named
after it. The premise `deposit` takes `header`, `zero` and `full` as `deposit_entry.reads` does,
and `clean<k>` for each word std checks, and concludes the same. A declared fallback adds
`fallback`, which takes `miss : Misses VaultEntry.rows s`. The library proves the other cases.
Each is an exact revert with a name under `call_cases`: value sent to a method that is not payable
(`call_cases.deposit.paid`), calldata shorter than the head (`call_cases.deposit.short`), a word
std's decoder rejects (`name.m.at<i>`), and no method selected in a contract without a fallback
(`call_cases.unmatched`, `call_cases.unmatched_paid`). A method named like a keyword of Lean is
written `case «open» =>`. A row with a tuple, a string or a bytes argument gets `header` and `zero`
only, and every calldata with its selector is left to its case.

A method's case needs an entry theorem for each path of the method. `solcore_outcomes` derives
the paths and `solcore_entry` lifts each one:

```lean
solcore_entry VaultEntry["deposit"] using Deposit.returns as deposit_call
solcore_entry VaultEntry["deposit"] using Deposit.reverts_1 as deposit_overflow_call
solcore_entry VaultEntry["deposit"] using Deposit.reverts_2 as deposit_past_cap_call
solcore_entry VaultEntry["deposit"] using Deposit.reverts_3 as deposit_entry_overflow_call
```

The proof applies `call_cases` and takes the cases by name. A method's case splits on the
condition of each path, in the order of the method's checks. Nothing states that the derived
paths cover every input: the split shows it.

```lean
theorem call_keeps_cap (s : Evm.State) (fits : s.call.calldata.length < Core.wordModulus)
    (apart : Apart [(depositsSlot, Evm.caller s)]) (capped : CappedStorage s.storage) :
    ∃ obs, EntryTerminal Sol.Main.program (VaultEntry.Runtime.body Sol.Main.program) [] [] s obs ∧
      CappedStorage (storageAfter s.storage obs) := by
  apply call_cases s fits
  case reverted => intro bytes; exact capped
  case deposit =>
    intro header zero full
    by_cases sums : s.storage totalSlot ≤ (s.storage totalSlot).add (wordAt s 4)
    case neg => exact ⟨_, deposit_overflow_call.reads s fits header zero full sums, capped⟩
    by_cases within : (s.storage totalSlot).add (wordAt s 4) ≤ s.storage capSlot
    case neg => exact ⟨_, deposit_past_cap_call.reads s fits header zero full sums within, capped⟩
    by_cases room : s.storage (mapSlot depositsSlot (Evm.caller s)) ≤
        (s.storage (mapSlot depositsSlot (Evm.caller s))).add (wordAt s 4)
    case neg => exact ⟨_, deposit_entry_overflow_call.reads s fits header zero full sums within room, capped⟩
    refine ⟨_, deposit_call.reads s fits header zero full sums within room, ?_⟩
    rw [storageAfter_output]
    unfold CappedStorage
    rw [storage_unitEncoded, deposit_final_total, deposit_final_cap _ _ (caller_entryMemory s ▸ apart),
      storage_entryMemory]
    exact within
```

`storageAfter before obs` is the storage the call leaves: the final state's after `RETURN` or
`STOP`, and `before` after a revert. A reverting path keeps `capped` as it is. The returning path
rewrites the final state's storage, with `storageAfter_output` and then the lemmas above.

`OneCall p body before after`, in std's `StdProofs/Entry/Calls.lean`, says that one call takes the
contract's storage from `before` to `after`: a call from some state with the storage `before`,
whatever its sender, value, calldata, block, balances and the replies to the calls it makes.
`Calls p body start now` is any number of calls, each from the storage the one before left.
`solcore_prepare_entry` names them at the contract: `VaultEntry.OneCall`, `VaultEntry.Calls`.
`Calls.preserved` is the induction: a property of the storage holds after any calls if every call
from a state whose storage has it ends and leaves a storage that has it.

```lean
/-- Whatever calls are made, and by whom, a capped vault stays capped. The premise on the hash is
stated once, for every address: the model's caller is always one (`caller_clean`). -/
theorem capped_after_calls {start now : Word → Word}
    (apart : ∀ who : Word, AddressClean who → Apart [(depositsSlot, who)])
    (init : CappedStorage start) (calls : VaultEntry.Calls start now) : CappedStorage now :=
  calls.preserved init fun s capped fits => call_keeps_cap s fits (apart _ (caller_clean s)) capped
```

The premise on the hash is stated for addresses, not for every word. A hash that behaves like a
random function sends some of the `2^256` words into the contract's fields, and almost surely none
of the `2^160` addresses.

The storage the calls start from is a hypothesis: `capped_after_constructor_calls` takes it from
the constructor's body, not from a deployment. Balances and transient storage are not carried from
one call to the next. A run that ends at `INVALID` or `SELFDESTRUCT` counts as a call that can
leave any storage, so a theorem needs every call to end at `RETURN`, `STOP` or a revert, which the
entry theorems show. In a contract that calls another, a reply may rewrite its storage (section
13). [What a proof establishes](what-a-proof-establishes.md) lists these limits.

## 10. Loops

`solcore_run` stops at a `for` or `while` loop. The loop gets a law of its own, proved by
induction, and the body's run goes on past it by that law. std's `clearStorageSlots` is the
example, in [`std/proofs/StdProofs/Clear.lean`](../std/proofs/StdProofs/Clear.lean):

```text
function clearStorageSlots(start: word, count: word) returns (()) {
    for (let i: word = 0; i < count; i += 1) {
        sstore(start + i, 0);
    }
}
```

`solcore_loop A as L` names the first loop of the body prepared as `A` (`solcore_loop A 1 as L`
the second). `L.run p env` is the loop from its condition on, and `L.env l₀ l₁ l₂` its
environment with the frame's locals (parameters first) at the cell indices `lᵢ`:

```lean
solcore_prepare Sol.Std.std.clearStorageSlots.definition as Clear
solcore_loop Clear as ClearLoop
```

The loop's law holds from any cells: its premises are the frame's reads, and that the counter's
cell differs from the others. Its conclusion is a `LoopOutcome`. The loop falls through with the
counter's last value written (`cells.set l₂ …`) and a final state, here `clearFrom`, the slots
zeroed one by one:

```lean
theorem clearLoop_law (cells : List Cell) (s : Evm.State) (l₀ l₁ l₂ : Nat) (start count : Word)
    (atStart : cells[l₀]? = some (cell start)) (atCount : cells[l₁]? = some (cell count))
    (atI : cells[l₂]? = some (cell Word.zero)) (ne₀ : l₂ ≠ l₀) (ne₁ : l₂ ≠ l₁) :
    LoopOutcome (ClearLoop.run p (ClearLoop.env l₀ l₁ l₂)) ⟨cells, s⟩ (cells.set l₂ (cell count))
      (.ok (ClearLoop.context p, .fallthrough (ClearLoop.env l₀ l₁ l₂)))
      (clearFrom start count.val Word.zero s) := by
```

Its proof is `evalLoop_induction` with an invariant `Inv k h`: `k` rounds are left, at a heap
`h` whose counter holds `i`, and the remaining rounds lead to the final state. Two goals remain,
each one round, and `solcore_step Clear in p [facts]` runs it: `round` (the condition holds and
the next heap satisfies `Inv k`) and `exit` (at `Inv 0` the condition is false). Inside a round
the frame's cells are written in place: `read_set` and `write_set` read and write one local
there, `read_written` and `write_written` several. See [A loop](../lean/Solcore/Prove/Tactic/DESIGN.md#a-loop) for the steps.

The function's law runs the body to the loop, rewrites the loop by its law and runs on:

```lean
@[solcore_law] theorem clearSlots_law (start count : Word) (h : Heap) :
    CallOutcome (applyFunction p Clear.instantiation [] [.word start, .word count]) h (.ok .unit)
      (clearFrom start count.val Word.zero h.evm) := by
  solcore_run Clear
  rw [clearLoop_law ext _ _ _ _ _ start count]
  · solcore_step Clear in p [List.set]
  solcore_frame_facts
```

`solcore_frame_facts` closes the loop law's premises from the frame the run built. When callees
ran before the loop, `solcore_generalize_fresh` first makes their cells variables, so the law's
`cells` matches.

## 11. Checking

The `built` line from `solcore prove` counts the files Lake built. The driver then runs
[`lean/scripts/check-project-proofs.lean`](../lean/scripts/check-project-proofs.lean).
A missing or incompatible checker fails the run. On success the last line gives the
number of theorems checked and project modules replayed.

The check follows the statements and proofs of all stored project theorems, including private
and generated ones, through definitions and imports. Only `propext`, `Classical.choice` and
`Quot.sound` may occur as axioms. A theorem that uses your axiom, `sorry` or `native_decide`
fails. An axiom that no theorem uses is allowed. The tutorial's lakefile treats warnings as
errors, so `sorry` can already stop the build. Suppressing the warning still leaves a dependency
on `sorryAx`. Look at the dependency path in the error and use `#print axioms T` to inspect a
theorem while editing.

From the Lean library in `lean/`, a theorem may depend only on the modules of
[`kernel-roots.json`](../lean/scripts/kernel-roots.json): a listed file, or a module under a
listed directory. The library holds these to its own proof rules. A dependency on another of
its modules, such as one of its tests, fails, and the error names that module.

Replay checks the stored declarations again with kernel checking on. A failure names the
module and reports the kernel error. Lean skips unsafe and partial declarations during replay.
The checker refuses a theorem that depends on a declaration marked unsafe or partial in the
kernel. It checks the logical meaning of definitions. It cannot show that compiled code or a
foreign implementation behaves the same way.

In the tutorial, the checker replays `Vault`, the four modules it imports and the generated
`Sol.Main` loader. The copy of std supplies imports. To replay std's own modules and loader, run
`solcore prove` in std. The counts say nothing about which contract properties you chose to state.
Before applying a theorem to a deployed contract, check
[what lies outside the proof](what-a-proof-establishes.md#outside-the-proof).

In this repository, `scripts/check-proofs.sh <solcore>` rebuilds std's
proofs and the tutorial, among other projects, from clean copies.

When the contract changes, run `solcore prove`: the loader is rewritten, and a law whose body
changed fails where the run no longer meets its statement.

## 12. Where things are

The tactics and commands live under [`Solcore/Prove`](../lean/Solcore/Prove/).
The header of [Tactic.lean](../lean/Solcore/Prove/Tactic.lean) lists the files in the order a proof meets them.

| You write | Defined in |
|---|---|
| `solcore_prepare`, its facts and rules | `Tactic/Prepare.lean`, which imports `Prepare/Command.lean` (the command), `Prepare/Forms.lean` (each form's facts), `Prepare/Emit.lean` and `Prepare/Registry.lean` (the rules a run reads); `Tactic/Sites.lean` (the binders in scope at each node), `Tactic/Match.lean` (a match's arms, compiled once) |
| `solcore_run`, `solcore_step A in p`, `solcore_project` | `Tactic/Run.lean`, whose header says which to use where |
| `CallOutcome`, `Returns`, `Reverts` | `Tactic/Cells.lean`, `Tactic/Outcome.lean` |
| `solcore_loop`, `solcore_frame_facts`, `solcore_generalize_fresh` | `Tactic/Loop/Command.lean`; the lemmas a loop's law uses (`evalLoop_induction`, `read_set`, …) are in `Tactic/Loop/Laws.lean` |
| `solcore_field` | std's `StdProofs/Field.lean` |
| `solcore_prepare_entry`, `solcore_entry_frame`, `solcore_entry` | std's `StdProofs/Entry/Prepare.lean`, `StdProofs/Entry/Codec.lean` and `StdProofs/Entry/Command.lean`, over [Project/Entry](../lean/Solcore/Prove/Project/Entry/) |
| `solcore_entry_rejects`, `solcore_entry_cases` | std's `StdProofs/Entry/Rejects.lean` and `StdProofs/Entry/Cases.lean` |
| `OneCall`, `Calls`, `Calls.preserved` | std's `StdProofs/Entry/Calls.lean` |

Two more tactics appear in std's proofs. `solcore_opcode A fuel n [facts]` proves a law of a
function that holds assembly, prepared as `A` by `solcore_prepare`, such as a wrapper around an
EVM opcode, where `solcore_run` and `solcore_outcomes` stop at the block
(`Tactic/Opcode.lean`). It is a `solcore_run` with the facts
that run the function's assembly blocks at the Yul fuel `n`, so it takes facts as a run does: a
callee's law, or an opcode's transition where the run leaves one symbolic. A call of a Yul
function and a taken round of a Yul loop each take one unit of fuel, and opcodes take none: a
block without either runs at 0. std's `StdProofs/Opcodes` proves the wrappers of `std.opcodes`
this way.
`solcore_obtain_call w preserving prior as ⟨r, k, eqn, post⟩` uses a witness `w` (a `CallFrom`)
for a call the caller has reached, such as a callee passed as a value (`Tactic/Callback.lean`).
`prior` says the caller's cells extend the witness's. It gives the call's result `r`, the heap `k`
after it, the equation `eqn` and the witness's postcondition `post`.

## 13. A call to another contract

An interface declares the methods of another contract, and `I(a)` makes a handle to the contract
at `a`. A call through a handle is std's `externalCall` (or `externalCallUnit`, for a method
without a result), in `std.external`.

```text
interface IOracle { function price(asset: address) returns (uint256); function poke(); }
...
return IOracle(oracle).price(asset) * amount;
```

The loader names the interface's pieces after it: the trait `Sol.Main.<module>.IOracle`, the
function that makes handles `Sol.Main.<module>.IOracle.function` (a function named as a trait or a
data type has `.function` after the name), and each method that calls,
`Sol.Main.<module>.«impl#IOracle<Handle(IOracle$tag)>».price`.

The Lean library does not know the callee's code. A CALL asks the state's outside, and its answer
is the callee's result: `.failure bytes`, or `.success bytes effects`. A law about a method that
makes a CALL takes the answer as a premise and says what the method does with it. For a `uint256`
result it also asks for a reply of at least a word (`externalCallAddressUint_returns` in
`StdProofs/External.lean`):

```lean
    (word : 32 ≤ bs.length)
    (answer : typedCallReply (TypedArgsAddress.run a) target (typedSelector name FieldsAddress.bytes) h.evm =
      .success bs e) :
```

std's proofs state three laws. `externalCallAddressUint_returns`: a call with one `address`
argument whose answer succeeds with at least 32 bytes gives the word of the reply's first 32.
`externalCallUnit_returns`: a call without arguments to a target with code returns when its answer
succeeds. `externalCallUnit_noCode`: the same call to a target without code reverts with empty
data before any CALL. No law covers a failed answer, which `callOrRevert` passes on as its revert
with the answer's bytes, or a successful reply shorter than 32 bytes for a `uint256` result, whose
decoding reverts with std's `ABIInputTruncated()`. The two `…_returns` laws come from theorems
`…_of` that state the body over its callees' outcomes, with every state left abstract;
`externalCallUnit_noCode` runs the body to its revert.

The project [`tests/proofs/typed-calls`](../tests/proofs/typed-calls) proves a contract's methods
with these laws (`TypedCallsTest/Consumer.lean`). A theorem about a method that makes a CALL takes
the law at its own program, `(p := p) (by solcore_extension)`, and unfolds the method's name bytes
in it as in the run; `poke_noCode` takes `externalCallUnit_noCode` the same way. The handle's
address comes from std's `toAddress` at `Handle<IOracle$tag>`, with the evidence of its impl, and
from that impl's `toAddress` at `IOracle$tag`. Both are prepared `in Sol.Main.program`, the program
that declares the tag type.
