# Proofs over loaded code

## Preparing one body

`solcore_prepare F.definition as A` prepares one function or method. Supply
`at [types]` in declaration order (implementation parameters first for a method) and
`with dictionary` for its closed evidence. Both default to `[]`. The optional
`in Sol.Std.program` selects the base when preparing an inherited definition.
`solcore_prepare F.signature as A` gives a function's call instantiation and evidence even
when the K document's body is left out.

The command specializes the source once. `A.body p`, `A.parameters p`, `A.contextN p` and
`A.source` keep large terms out of goals. The entry facts cover roots, inputs, result type
and evidence. Each `A.lookupN` uses a position proved by `rfl`, the loader's numbering
theorem and the evaluator's substitution lemma. The scope walk accounts for the parameters,
earlier lets, pattern binders and for headers. A let initializer uses the preceding context.
Direct calls get their instantiation, validity, produced dictionary and, when present, body
instance. A method call gets `A.selectMethodN` for its selected body and dictionary.
A match gets a `selectCase?` equation for any value and a direct selection for each shape
that determines an arm. Word-literal comparisons can still depend on a run-time argument.

All closed static checks reduce in the kernel. Program-dependent facts reduce on
`base.extend tail` for arbitrary `tail`. The eight prefix fields of `Program.Extends` then
transport them to every extending program. This keeps std laws usable in ERC20, including
method dispatch. Load adds zero L5 constants. The command stores the active body's simp
arguments with its alias. Preparing a caller leaves its callees available for separate reuse.

## Writing and using laws

- `[solcore_eval]` holds the evaluator's equations on known forms, monad outcome rules,
  operator rules on loaded type constructors and fresh-cell reads. Entry and loop-round
  equations require an explicit rewrite. `@[solcore_law]` registers a callee equation on every heap and argument.
  Use `(applyFunction p inst dict args).outcome h` for a function and
  `(invokeBody p (A.body p) dict args).outcome h` for a method.
- `solcore_run A [facts]` opens the body once, simplifies its nodes and rewrites calls with
  the registered laws or quantified hypotheses in scope. It accepts an outcome equation,
  `Returns`, or `Reverts`. At the base, the tactic supplies reflexivity. At an extension, it uses
  a local `base.Extends p` hypothesis. Split symbolic branches with `by_cases` or `cases`.
  `solcore_result A` projects an existing outcome law without opening the body a second time.
- `Returns p (A.body p) dict args s v t` quantifies over every heap at `s` and witnesses a
  `BodyInvokes` derivation returning `v` with final EVM state `t`. `Reverts … s bytes`
  witnesses `BodyFaults` with those bytes. Both retain the evaluator's terminating outcome
  for DET. The public statements hide every cell. `returns_of_outcome` and
  `reverts_of_outcome` derive the judgments by evaluator soundness.
- Laws use outcome equations because they compose at both call boundaries and project
  directly to the judgments. Lean synthesizes `Std.Do.WPMonad EvalM _` for a future
  Hoare interface. Choosing `simp` keeps `mvcgen`'s experimental warning off the proof path.
- For a loop, rewrite `evalLoop_round` once, simplify the round and apply an induction
  hypothesis at the new heap. Package that sequence and the arithmetic side-goal tactic
  when proving the first loaded loop. Today `solcore_run` stops at the loop.

`Returns.every` takes DET's comparison of a found success with every derivation. It yields
the same return value and EVM state for every success and excludes faults. `Reverts.every`
takes fault-reason agreement and success exclusion. Both are conditional pending D6 and its
admission premises. A theorem such as `ne_returns … : Returns …` keeps that statement when
the comparison becomes available.

## Loaded examples and cost

The storage tests fix the opcode premises at their real K signatures. `SLoadLaw p` returns
`h.evm.storage k` and appends the key and result cells. `SStoreLaw p` returns unit, appends
the two parameter cells and leaves `Evm.sstore k v h.evm`. Both preserve all earlier cells.
The callers work on every extending program where the relevant law holds. Registering the
assembly outcome at the same left side allows the hypothesis to be removed from the statement
with the caller's proof text unchanged. The delivered std fixture provides only the signatures.

The K document has 873 functions, 868 bodies and 551 implementations. The fault test uses
std's inherited `invokable1.invoke` with the builtin `panic` as its function argument.
A byte-sized word gives the 36 bytes of `Panic(code)`. A scan of all
114 std-owned loaded functions and 640 methods found no native unary, binary or indirect
call nodes, builtin panic or fixed-from-word references. An unmatched arm falls through.
The std-owned `std.panic` calls assembly wrappers.

All times below are seconds. Each entry is the median of three sequential Lean 4.33.1
runs with `lake env lean -j1`, `set_option Elab.async false` and `#time` on the individual
command or theorem after imports. The constant column counts declarations under the generated
alias. The law column times the reusable outcome equation. The last column times the
`Returns` or `Reverts` theorem, including body evaluation when it is proved directly.
Every proof uses the default heartbeat budget.

| Loaded definition or specialization | Nodes | Constants | Prepare | Law | Public theorem |
|---|---:|---:|---:|---:|---:|
| `std.not` | 6 | 24 | 0.061 | 2.207 | `not_returns` 0.009 |
| `std.tobool` | 6 | 25 | 0.063 | — | `tobool_returns` 2.141 |
| `Eq<integer>.eq` | 5 | 15 | 0.022 | 0.989 | `eq_returns` 0.008 |
| `std.ne<integer>` | 6 | 26 | 0.285 | 1.254 | `ne_returns` 0.010 |
| `ABIAttribs<bool>.isStatic` | 2 | 12 | 0.025 | 0.062 | `bool_static_returns` 0.007 |
| `ABIAttribs<memory(bool)>.isStatic` | 5 | 20 | 0.320 | — | `memory_static_returns` 0.415 |
| `Typedef<storage(word),word>.rep` | 4 | 20 | 0.082 | 1.481 | `slot_returns` 0.008 |
| `opcodes.sload` signature | — | 2 | 0.003 | hypothesis | — |
| `opcodes.sstore` signature | — | 2 | 0.001 | hypothesis | — |
| `StorageType<word>.load` | 4 | 18 | 0.041 | 0.332 | `read_returns` 0.008 |
| `StorageType<word>.store` | 5 | 19 | 0.042 | 1.025 | `write_returns` 0.007 |
| `CanStore<storage(word),word>.store` | 5 | 19 | 0.538 | 1.216 | `storeWord_returns` 0.011 |
| `Assign<storage(word),word>.assign` | 4 | 16 | 0.383 | 1.012 | `assign_returns` 0.013 |
| `std.assignRef<storage(word),word>` | 4 | 18 | 0.607 | — | `assignRef_returns` 1.040 |
| `invokable1.invoke<word,unit>` | 4 | 16 | 0.047 | 1.225 | `invoke_reverts` 0.028 |
| `std.clearStorageSlots` (loop, preparation benchmark) | 17 | 51 | 0.709 | — | — |
| `std.uAddChecked` (preparation benchmark) | 28 | 76 | 0.229 | — | — |

Opening `applyBuiltin` under monad continuations took 8.706 s for `eq_law` and 8.915 s
for `invoke_fault_law`. The table uses `outcome_applyBuiltin`, which delays dispatch until
the argument list reaches the action's `outcome`.

One specialization creates one lookup per node plus facts for its binders, calls and arms.
Preparing each of the 754 loaded bodies even once would create 7,256 lookup facts alone.
The largest body has 151 nodes. Catalog searches inside selection traverse the prefix up to
the matching entries. Repeated positional accesses in one long body's node list can also
be quadratic. For ERC20's 76 functions, prepare reached specializations and rewrite their
laws at calls. Inlining callees would repeat their evaluation and expand heap append terms
at each use. The table measures individual bodies. End-to-end ERC20 timing remains for the next stage.

## Requests and next stage

- **LOAD** Expose a supported metaprogram accessor for a loaded source's individual node
  terms. The bridge currently reads the literal node list from the loader's source definition.
  An indexed method-entry lookup through program extension would also shorten the kernel's
  catalog search. Today `Numbered` handles source nodes and a successful prefix reduction
  handles catalog selection. The command constructs expressions over the named constants
  directly and needs no new `ToExpr` instance.
- **EVAL** Export the direct-call equation ending in `applyFunction` with signature validity,
  direct-callee and produced-evidence premises. The bridge proves `evalForm_applyFunction`
  from the existing step equation. This permits a law for a body omitted for assembly.
  An equation for `selectMethod?` from indexed entry facts would further reduce preparation cost.
- **Integration** When L2/L3b/L4c land, prove the two opcode laws, add the assembly equation
  and map `.halted (.revert bytes)` in `revertData?`. D6 supplies the comparisons for the
  public predicates. Exercise the loop tactic and its heap invariant on the ERC20 path.
