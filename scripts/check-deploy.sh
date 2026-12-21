#!/usr/bin/env bash
# Run the Bash blocks in docs/deploying.md against a private Anvil instance.
set -euo pipefail

root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd -P)
cd "$root"

fail() { echo "error: $*" >&2; exit 1; }

for tool in anvil cast; do
    command -v "$tool" >/dev/null || {
        echo "check-deploy: $tool not found on PATH" >&2
        exit 77
    }
done
if [[ -x "$root/target/debug/solcore" ]]; then
    export PATH="$root/target/debug:$PATH"
fi
for tool in solcore jq forge solc; do
    command -v "$tool" >/dev/null || fail "$tool not found on PATH"
done

mkdir -p "$root/target"
work=$(mktemp -d "$root/target/check-deploy.XXXXXX")
out=
pid=
cleanup() {
    local status=$?
    if [[ -n $pid ]]; then
        kill "$pid" 2>/dev/null || true
        wait "$pid" 2>/dev/null || true
    fi
    if [[ $status != 0 && -f $work/output ]]; then cat "$work/output" >&2; fi
    if [[ $out == "$root"/target/deploy.?????? ]]; then rm -rf -- "$out"; fi
    rm -rf -- "$work"
}
trap cleanup EXIT
trap 'exit 130' INT
trap 'exit 143' TERM
trap 'exit 129' HUP

export NO_COLOR=1
anvil --host 127.0.0.1 --port 0 > "$work/anvil.log" 2>&1 &
pid=$!
port=
for attempt in {1..100}; do
    kill -0 "$pid" 2>/dev/null || break
    endpoint=$(awk '/^Listening on 127[.]0[.]0[.]1:[0-9]+$/ {print $3; exit}' "$work/anvil.log")
    if [[ -n $endpoint ]] && cast block-number --rpc-url "http://$endpoint" \
            --rpc-timeout 1 >/dev/null 2>&1; then
        port=${endpoint##*:}
        break
    fi
    sleep 0.1
done
if [[ -z $port ]]; then
    tail -n 2 "$work/anvil.log" >&2
    fail "Anvil did not become ready"
fi

# Supply the port at the guide's prompt and keep its variables for the checks.
awk '/^```bash$/ {copy=1; next} /^```$/ {copy=0} copy' \
    "$root/docs/deploying.md" > "$work/guide.sh"
source "$work/guide.sh" <<< "$port" > "$work/output"

expect() {
    [[ $2 == "$3" ]] || fail "$1: expected $2, got $3"
}
expect "initial balance" 1000 "$initial"
expect "sender balance" 900 "$remaining"
expect "recipient balance" 100 "$received"

topic=0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef
expect "Transfer signature hash" "$topic" "$signature"
expect "decoded amount" 100 "$amount"
grep -Fq '[PASS] testTransfer()' "$work/output" || fail "Forge did not pass testTransfer"
jq -e '
    any(.[]; .type == "constructor" and .inputs == []) and
    any(.[]; .name == "transfer" and .outputs == []) and
    all(.[]; .type != "event" or .name != "Transfer")
' "$out/Token.abi" >/dev/null || fail "Token.abi differs from the guide"

check_receipt() {
    local file=$1 from to data
    from=$(cast abi-encode 'f(address)' "$2")
    to=$(cast abi-encode 'f(address)' "$3")
    data=$(printf '0x%064x' "$4")
    jq -e --arg token "$token" --arg topic "$topic" --arg from "$from" \
        --arg to "$to" --arg data "$data" '
        .status == "0x1" and (.logs | length) == 1 and
        (.logs[0] | .address == $token and .topics == [$topic, $from, $to] and .data == $data)
    ' "$file" >/dev/null || {
        jq '{status, logs: [.logs[] | {address, topics, data}]}' "$file" >&2
        fail "expected one Transfer from $2 to $3 for $4 in ${file##*/}"
    }
}

check_receipt "$out/deploy.json" 0x0000000000000000000000000000000000000000 "$sender" 1000
check_receipt "$out/transfer.json" "$sender" "$recipient" 100
cat "$work/output"
echo "Deployment, balances, Transfer logs and Forge test passed."
