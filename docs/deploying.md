# Deploy a token on Anvil

The [workshop Token](../playground/src/examples/workshop-solution/Token.sol)
exposes `balanceOf` and `transfer` and logs each transfer.
[MiniERC20](../examples/erc20/src/main.sol) exposes only `run()`.

Put `solcore`, Foundry and `jq` on `PATH`. The Forge test also uses a local
`solc` (`pragma solidity ^0.8.20`).

Run `anvil --host 127.0.0.1 --port 0` in one terminal and leave it running.
In a second terminal, use Bash at the repository root. Enter the port from
Anvil's `Listening on` line at this prompt.

```bash
read -rp 'Anvil port: ' port
```

## Compile and deploy

The Rust compiler uses this checkout's std. It writes one line of
`0x`-prefixed creation code to `Token.hex` and a JSON array to `Token.abi`.
`--standard-json` reports diagnostics only. Keep `--unlocked` local to Anvil.

```bash
mkdir -p "$PWD/target"
out=$(mktemp -d "$PWD/target/deploy.XXXXXX")
solcore "$PWD/playground/src/examples/workshop-solution/Token.sol" \
  --std-root "$PWD/std" --abi --emit-evm=Token.hex -o "$out"

export ETH_RPC_URL="http://127.0.0.1:$port"
accounts=$(cast rpc eth_accounts)
sender=$(jq -er '.[0]' <<<"$accounts")
recipient=$(jq -er '.[1]' <<<"$accounts")
cast send --unlocked --from "$sender" --json --create "$(cat "$out/Token.hex")" \
  > "$out/deploy.json"
token=$(jq -er '.contractAddress' "$out/deploy.json")
echo "$token"
```

The constructor takes no arguments and mints 1,000 tokens to the deployer.
For a constructor with inputs, pass its signature and values after the hex.
Cast appends the ABI-encoded arguments without a function selector.

## Transfer 100 tokens

`cast call` reads the balance. `cast send` submits the transfer and returns
its receipt. This token's `transfer` has no return value.

```bash
balance='balanceOf(address)(uint256)'
initial=$(cast call "$token" "$balance" "$sender")
cast send --unlocked --from "$sender" --json "$token" \
  'transfer(address,uint256)' "$recipient" 100 > "$out/transfer.json"
remaining=$(cast call "$token" "$balance" "$sender")
received=$(cast call "$token" "$balance" "$recipient")
echo "$sender -> $recipient"
echo "$initial -> $remaining, recipient $received"
```

Expect `1000 -> 900, recipient 100`. Read the transfer receipt separately
from the mint in the deployment receipt.

```bash
jq '.logs[] | {address, topics, data}' "$out/transfer.json"
signature=$(cast sig-event 'Transfer(address,address,uint256)')
amount=$(cast to-dec "$(jq -er '.logs[0].data' "$out/transfer.json")")
echo "$signature, amount $amount"
```

The log's address is `$token`. Topic 0 matches the signature hash printed by
`cast sig-event`. Topics 1 and 2 are the sender and recipient padded on the
left to 32 bytes. The data is one 32-byte word ending in `64` hex (`100` decimal).
[events.sol](../playground/src/examples/workshop-solution/events.sol) writes
the log with `log3`, so `Token.abi` has no `Transfer` entry.
Stop Anvil with Ctrl-C in its terminal.

## Run the same transfer in Forge

`Token.hex` is plain text. Forge's `vm.getCode` expects a contract artifact.
Give the test read access to the hex file and generate its interface from the ABI.

```bash
mkdir -p "$out/test"
cp "$PWD/scripts/test-support/Deploy.t.sol" "$out/test/"
cast interface "$out/Token.abi" --name IToken > "$out/test/IToken.sol"
printf '%s\n' '[profile.default]' \
  'fs_permissions = [{ access = "read", path = "./Token.hex" }]' > "$out/foundry.toml"
forge test --root "$out" --offline --use "$(command -v solc)"
```

[Deploy.t.sol](../scripts/test-support/Deploy.t.sol) uses `vm.readLine` to
drop the trailing newline before `vm.parseBytes`. It deploys those bytes with
`create`, receives the mint, checks both balances and uses
`vm.expectEmit` to check the emitter, indexed addresses and amount.

[The deployment check](../scripts/check-deploy.sh) runs these Bash blocks
on its own Anvil instance. It exits with status 77 if `anvil` or `cast` is missing.

## Limits

This example covers a local chain and a constructor without arguments.
It leaves out public networks, key management and source verification.
