"""Record an independent Osaka Anvil observation for each source directive and probe."""
import argparse
import contextlib
import gzip
import http.client
import os
import re
import subprocess
from threading import Thread
from collections import deque
from concurrent.futures import ThreadPoolExecutor
import time
import tempfile
import json
from pathlib import Path

from corpus import ROOT, WORK, inventory, sources
from vectors import build_resolver, compile_case

RAW = "0x1212121212121212121212121212120000000012"
ZERO = "0x" + "00" * 20
GAS = "0x1312d00"
BASE = ROOT / "Tests/Prove/evaluator-record.json.gz"


class NoReplay(Exception):
    """A call whose child calls cannot be handed to the evaluator as replies."""


class Rpc:
    """One node's JSON-RPC. The connection is kept between calls, so that receipt polling does not
    use up the local ports; it is opened again when the node closed it."""
    def __init__(self, port):
        self.port = port
        self.conn = None

    def close(self):
        if self.conn is not None:
            self.conn.close()
            self.conn = None

    def reply(self, method, *args):
        msg = json.dumps({"jsonrpc": "2.0", "id": 1, "method": method, "params": list(args)})
        for attempt in (1, 2):
            if self.conn is None:
                self.conn = http.client.HTTPConnection("127.0.0.1", self.port, timeout=90)
            try:
                self.conn.request("POST", "/", msg, {"Content-Type": "application/json"})
                return json.loads(self.conn.getresponse().read())
            except (http.client.RemoteDisconnected, BrokenPipeError, ConnectionResetError):
                self.close()
                if attempt == 2:
                    raise

    def __call__(self, method, *args):
        result = self.reply(method, *args)
        if "error" in result:
            raise RuntimeError(f"{method}: {result['error']}")
        return result["result"]


@contextlib.contextmanager
def node():
    binary = os.environ.get("ANVIL", Path.home() / ".foundry/bin/anvil")
    proc = subprocess.Popen([binary, "--host", "127.0.0.1", "--port", "0", "--hardfork", "osaka",
                             "--steps-tracing", "--timestamp", "1700000000"],
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    drain = None
    try:
        for line in proc.stdout:
            port = re.search(r"Listening on 127\.0\.0\.1:(\d+)", line)
            if port:
                # Drain stdout while recording. Anvil logs RPCs even without verbose tracing.
                drain = Thread(target=deque, args=(proc.stdout, 0), daemon=True)
                drain.start()
                rpc = Rpc(int(port[1]))
                try:
                    yield rpc
                finally:
                    rpc.close()
                break
            if "Error:" in line:
                raise RuntimeError(line.strip())
        else:
            raise RuntimeError("Anvil exited before opening its loopback port")
    finally:
        proc.terminate()
        try:
            proc.wait(5)
        except subprocess.TimeoutExpired:
            proc.kill()
            proc.wait()
        if drain:
            drain.join()
        proc.stdout.close()


def quantity(value):
    return int(value, 16)


def byte_string(data):
    return "0x" + data.removeprefix("0x").lower()


def tx(rpc, params):
    tx_hash = rpc("eth_sendTransaction", params)
    for _ in range(200):
        receipt = rpc("eth_getTransactionReceipt", tx_hash)
        if receipt:
            return receipt
        time.sleep(.05)
    raise RuntimeError(f"transaction not mined: {tx_hash}")


def check_expected(label, kind, data, status, actual):
    observed = "success" if status in ("output", "stop") else "revert"
    if (kind != "*" and kind != observed) or (data != "*" and data != actual):
        raise ValueError(f"{label}: directive expected {kind} {data}, Anvil gave {status} {actual}")


def trace_outcome(trace):
    last = next((s["op"] for s in reversed(trace["structLogs"]) if s["depth"] == 1), "STOP")
    data = byte_string(trace["returnValue"])
    terminals = {"REVERT": "revert", "INVALID": "invalid"} if trace["failed"] else {"RETURN": "output", "STOP": "stop"}
    if last not in terminals:
        raise ValueError(f"unrecognized terminal opcode {last} (failed={trace['failed']})")
    return terminals[last], data


def storage(account):
    return {quantity(k): quantity(v) for k, v in account.get("storage", {}).items()}


def logs(entries):
    return [{"data": byte_string(log["data"]), "topics": [quantity(v) for v in log["topics"]]} for log in entries]


def host_events(trace, simple):
    """Supply GAS and immediate child replies. Match requests independently on replay."""
    kinds = {"CALL", "STATICCALL", "DELEGATECALL", "CALLCODE"}
    boundary = kinds | {"GAS", "CREATE", "CREATE2"}
    root = [op for op in simple["structLogs"] if op["depth"] == 1 and op["op"] in boundary]
    if not root:
        return []
    children = []
    if any(op["op"] in kinds for op in root):
        tree = trace({"tracer": "callTracer", "tracerConfig": {"withLog": True}})
        children = list(tree.get("calls", []))
        # The child is an outside input. Refuse to invent a journal for a stateful child.
        if any(child.get("calls") for child in children):
            raise NoReplay("nested child calls require a child journal for replay")
        if any(op["depth"] > 1 and (op["op"] in {"SSTORE","TSTORE","CREATE","CREATE2","SELFDESTRUCT"} or
                                    op["op"].startswith("LOG")) for op in simple["structLogs"]):
            raise NoReplay("a child writes state; a child journal is required for replay")
    events = []
    for step in root:
        op = step["op"]
        if op == "GAS":
            events.append({"kind": "gas", "gas": int(str(step["gas"]), 0) - int(str(step["gasCost"]), 0)})
        elif op in kinds:
            child = children.pop(0)
            if child["type"] != op:
                raise ValueError(f"child trace {child['type']} disagrees with {op}")
            events.append({"kind": op.lower(), "target": quantity(child["to"]), "value": quantity(child.get("value","0x0")),
                           "input": child["input"], "success": "error" not in child,
                           "output": child.get("output","0x")})
        else:
            raise ValueError(f"no recorded constructor reply for {op}")
    if children:
        raise ValueError("unconsumed child traces")
    return events


def capture(rpc, case):
    raw = case["raw"]
    account = rpc("eth_accounts")[0]
    sender = RAW if raw else account
    if raw:
        rpc("anvil_impersonateAccount", RAW)
        rpc("anvil_setBalance", RAW, "0x10000000000000000000000000")
    _, args, value, kind, expected = case["deploy"]
    creation = tx(rpc, {"from": sender, "data": case["bytecode"] + args[2:], "value": value, "gas": GAS})
    trace_opts = {"disableStorage": True, "disableMemory": True, "disableStack": True}
    def trace_tx(receipt, options):
        return rpc("debug_traceTransaction", receipt["transactionHash"], options)
    status, data = trace_outcome(trace_tx(creation, trace_opts))
    check_expected("constructor", kind, expected, status, data)
    if (quantity(creation["status"]) == 1) != (status in ("output", "stop")):
        raise ValueError("deployment receipt disagrees with trace")
    result = {"contract": case["contract"], "calls": [], "deployment": "success" if quantity(creation["status"]) else "revert"}
    if not quantity(creation["status"]):
        result["data"] = data
        return result
    address = creation["contractAddress"].lower()
    result["code"] = rpc("eth_getCode", address, "latest")
    prestate = {"tracer": "prestateTracer"}
    diff = {"tracer": "prestateTracer", "tracerConfig": {"diffMode": True}}
    changed = trace_tx(creation, diff)
    known = set(storage(changed["post"].get(address, {}))) | set(range(case["fields"]))
    result["address"] = quantity(address)
    for mode, calldata, value, kind, expected, label in case["steps"]:
        commit = mode in ("raw", "send")
        caller = sender if commit or raw or mode == "probe" else ZERO
        params = {"to": address, "data": calldata, "value": value, "from": caller}
        initial_block = rpc("eth_blockNumber")
        if commit:
            receipt = tx(rpc, {**params, "gas": GAS})
            def trace(options):
                return trace_tx(receipt, options)
            block_id = receipt["blockNumber"]
        else:
            # An omitted sender on ordinary typed eth_call is the zero address.
            def trace(options):
                return rpc("debug_traceCall", params, initial_block, options)
            block_id = initial_block
        simple = trace(trace_opts)
        status, data = trace_outcome(simple)
        # The node's outcome of such a call is kept; the comparison counts the call as unavailable.
        try:
            events_in, unreplayed = host_events(trace, simple), None
        except NoReplay as refusal:
            events_in, unreplayed = [], str(refusal)
        check_expected(label, kind, expected, status, data)
        success = status in ("output", "stop")
        if commit:
            if bool(quantity(receipt["status"])) != success:
                raise ValueError(f"{label}: receipt disagrees with opcode trace")
            events = logs(receipt["logs"])
        else:
            reply = rpc.reply("eth_call", params, initial_block)
            if success:
                if reply.get("result") != data:
                    raise ValueError(f"{label}: eth_call disagrees with opcode trace: {reply}")
            elif "error" not in reply or (status == "revert" and reply["error"].get("data") != data):
                raise ValueError(f"{label}: eth_call disagrees with revert trace: {reply}")
            tree = trace({"tracer": "callTracer", "tracerConfig": {"withLog": True}})
            events = logs(tree.get("logs", [])) if success else []
        # Use the node's journaled state diff, including construction and each prior send.
        before = trace(prestate)
        delta = trace(diff)
        pre = storage(delta["pre"].get(address, {}))
        post = storage(delta["post"].get(address, {}))
        slots = sorted(known | set(storage(before.get(address, {}))) | set(pre) | set(post))
        initial = {k: quantity(rpc("eth_getStorageAt", address, hex(k), initial_block)) for k in slots}
        final = {**initial, **dict.fromkeys(pre, 0), **post}
        if commit:
            known.update(slots)
            for k in slots:
                if quantity(rpc("eth_getStorageAt", address, hex(k), block_id)) != final[k]:
                    raise ValueError(f"{label}: trace differs from committed storage at {k}")
        block = rpc("eth_getBlockByNumber", block_id, False)
        balance = quantity(rpc("eth_getBalance", address, initial_block))
        balance_after = quantity(delta["post"].get(address, {}).get("balance", hex(balance)))
        if commit and balance_after != quantity(rpc("eth_getBalance", address, block_id)):
            raise ValueError(f"{label}: trace disagrees with committed account balance")
        frame = {"calldata": calldata, "value": quantity(value), "caller": quantity(caller),
                 "balance": balance,
                 "gasprice": quantity(receipt["effectiveGasPrice"]) if commit else 0,
                 "basefee": quantity(block["baseFeePerGas"]), "coinbase": quantity(block["miner"]),
                 "timestamp": quantity(block["timestamp"]), "number": quantity(block["number"]),
                 "prevrandao": quantity(block["mixHash"]), "gaslimit": quantity(block["gasLimit"]),
                 "chainid": quantity(rpc("eth_chainId")), "storage": [[k,v] for k,v in initial.items() if v],
                 "slots": slots, "host": events_in}
        outcome = {"status": status, "data": data, "logs": events, "balance": balance_after, "storage": [[k,final[k]] for k in slots]}
        call = {"mode": mode, "label": label, "input": frame, "compiled": outcome}
        if unreplayed:
            call["unreplayed"] = unreplayed
        result["calls"].append(call)
    return result


def store(path, value):
    raw = json.dumps(value, sort_keys=True, separators=(",", ":")).encode()
    path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as tmp:
        try:
            tmp.write(gzip.compress(raw, mtime=0))
            tmp.close()
            Path(tmp.name).replace(path)
        finally:
            Path(tmp.name).unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--fixture", help="record one fixture for diagnosis")
    args = parser.parse_args()
    if args.fixture and not args.output:
        parser.error("--fixture needs a separate --output path")
    build_resolver()
    inputs = [s for s in sources() if args.fixture is None or s.parent.name == args.fixture]
    if not inputs:
        parser.error("unknown fixture")
    if args.fixture is None:
        table = inventory()
    else:
        from corpus import emit
        table = {inputs[0].parent.name: emit(inputs[0])}
    store(args.output or BASE, compiled_record(inputs, table))


def compiled_record(inputs, table):
    record = {"format": 2, "inventory": table, "cases": {}}
    whole = [s for s in inputs if "writerError" not in table[s.parent.name] and not table[s.parent.name]["refused"]]

    def observe(source):
        case = compile_case(source)
        with node() as rpc:
            return rpc("web3_clientVersion"), capture(rpc, case)

    # Each deployment starts with its own node. Source-ordered calls share that node.
    with ThreadPoolExecutor(max_workers=3) as pool:
        for source, (client, observation) in zip(whole, pool.map(observe, whole)):
            if record.setdefault("client", client) != client:
                raise ValueError("inconsistent Anvil versions")
            name = source.parent.name
            record["cases"][name] = observation
            print(name, len(observation["calls"]), flush=True)
    return record


if __name__ == "__main__":
    main()
