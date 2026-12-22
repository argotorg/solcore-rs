# Runtime evaluator parity

Build `sail-runtime` with Lake. Pass the std document, main document and qualified
contract name as arguments. Each input line is JSON, for example
`{"calldata":"0xc0406226","caller":0,"value":0,"storage":[[5,42]]}`.
Byte strings are hex and quantities are unsigned JSON integers. The runner uses the
ordinary SAIL reader, extends the prelude in loader order and invokes the runtime body.
For a contract with an explicit source `main`, the document names that function in the
source table and has no generated dispatch entry.

An outcome gives the terminal status, bytes, committed sparse storage, contract ETH balance and logs.
The input balance is taken before the call-value transfer. Revert rolls back that transfer, storage and logs. Optional `slots` include explicit zeroes.
The native observer enumerates the chain from final storage to initial storage using
a real `sstore` as its witness, then reads values through the evaluator’s storage
function. An unfamiliar native representation fails the check. A refusal has an
`unavailable` reason. Send `{"inspect":true}` to see the reader’s omissions.

From `lean/`, use `../target/debug/solcore` or set `SOLCORE` to another build. Run
`python3 scripts/evaluator/record.py --output .lake/evaluator-record.json.gz`
to resolve the e2e test directives, compile optimized Osaka Yul and record loopback
Anvil executions. `bash scripts/check-evaluator.sh` re-emits SAIL and compares the
evaluator with the checked-in record. Pass `--record PATH` to replay another capture or `--fixture NAME` to check one input.
The check rejects changed coverage, observations, refusals and resolved differences.
It reads [the checkout’s e2e sources](../../../tests/e2e/). When those inputs change,
compare a separate recording with `bash scripts/check-evaluator.sh --record .lake/evaluator-record.json.gz`
and review differences before replacing the tracked record or its exception list.

Each call starts from the compiled deployment and preceding committed transactions.
Ordinary directive calls and extra probes are read-only simulations. GAS samples and
immediate child replies matched by kind, target, value and calldata are environment inputs; child execution, gas
accounting and deployment semantics are outside the comparison. A call whose child would
require a storage or log journal, or calls again, is recorded with the reason under
`unreplayed`: the evaluator does not run it and the comparison counts it as unavailable.
Agreement is specific to the sampled calls and this backend.
