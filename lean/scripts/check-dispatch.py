#!/usr/bin/env python3
"""Compare a native prepared dispatch fragment in the pinned execution context.

Set SOLCORE to the compiler. SOLCORE_RS names the solcore-rs checkout; without it, the
checkout is the directory two levels above SOLCORE's directory.
"""
import json
import os
import re
from pathlib import Path
import shutil
import subprocess
import tempfile
import sys

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[1]
TEST = ROOT / "Tests/Dispatch"
FIX = TEST / "fixtures"
sys.path.insert(0, str(ROOT / "scripts/producer-comparison"))
from run import checkout, full_input


def words(values):
    return b"".join(n.to_bytes(32, "big") for n in values)


def invocation(entry, case):
    data = bytes.fromhex(case.get("selector", case.get("raw", ""))) + words(case.get("words", []))
    if "revert" in case:
        outcome = {"revert": list(bytes.fromhex(case["revert"]))}
    elif "output" in case:
        outcome = {"output": list(words(case["output"]))}
    elif "returned" in case:
        outcome = {"returned": {"word": case["returned"]}}
    else:
        assert case["stop"]
        outcome = "stop"
    state = {"memorySize": 64, "memory": [[31, 21]], "storage": [[0, 15], [37, 22]],
             "transient": [[7, 8]], "returndata": [9], "logs": [{"topics": [2], "data": [3]}],
             "call": {"address": 1, "caller": 15, "calldata": list(data), "callvalue": case.get("value", 0)}}
    row = {"label": case["label"], "input": full_input({"entry": entry, "initial": state}), "outcome": outcome}
    if "refused" in case:
        row["refused"] = case["refused"]
    return row


RAW = re.compile(r'#\[raw\(0x([0-9a-f]*)((?:, [a-z]+ = (?:[0-9]+|"(?:[^"\\]|\\.)*"))*)\) -> (success|revert)\(0x([0-9a-f]*)\)\]')
FIELD = re.compile(r', ([a-z]+) = ([0-9]+|"(?:[^"\\]|\\.)*")')


def scenarios(path, refused):
    """The `#[raw(…)]` scenarios written in a source; `refused` maps a label to the evaluator's
    refusal of both programs on that input. An annotation this reader cannot take whole, a field
    other than `value` and `label`, or a refused label that names no single scenario stops the
    check."""
    text = path.read_text()
    found = list(RAW.finditer(text))
    if len(found) != text.count("#[raw("):
        read = {m.start() for m in found}
        at = [text.count("\n", 0, i) + 1 for i in (m.start() for m in re.finditer(r"#\[raw\(", text)) if i not in read]
        raise ValueError(f"{path}: raw annotations not read at lines {at}")
    cases = []
    for m in found:
        data, fields, kind, result = m.groups()
        case = {"raw": data}
        for name, value in FIELD.findall(fields):
            if name == "value":
                case["value"] = int(value)
            elif name == "label":
                case["label"] = json.loads(value)
            else:
                raise ValueError(f"{path}: raw annotation field {name} is not supported")
        case.setdefault("label", data[:8])
        if kind == "success":
            data = bytes.fromhex(result)
            case["output"] = [int.from_bytes(data[i:i + 32], "big") for i in range(0, len(data), 32)]
        else:
            case["revert"] = result
        if case["label"] in refused:
            case["refused"] = refused[case["label"]]
        cases.append(case)
    labels = [c["label"] for c in cases]
    unnamed = sorted(label for label in refused if labels.count(label) != 1)
    if unnamed:
        raise ValueError(f"{path}: refused labels name no single scenario: {', '.join(unnamed)}")
    return cases


def source(compiler_root, label):
    if label == "erc20":
        # Copies of examples that solcore-rs keeps (Tests/Fixtures/MiniERC20/README.md).
        return ROOT / "Tests/Fixtures/MiniERC20/erc20/main.sol"
    if label == "erc20-public":
        return ROOT / "Tests/Fixtures/MiniERC20/erc20-public/main.sol"
    if label == "ownable":
        return compiler_root / "tests/e2e/ownable/main.sol"
    if label == "returning":
        return ROOT / "Solcore/Prove/Load/Test/fixtures/returning/main.sol"
    if label == "abi_tuple_wire":
        return compiler_root / "tests/proofs/std-e2e/src/abi_tuple_wire.sol"
    return FIX / label / "main.sol"


def request(sources, cases, generated):
    projects = []
    for label, calls in cases.items():
        src, doc = sources[label], generated[label]
        if isinstance(calls, dict):
            calls = scenarios(src, calls["refused"])
        contract, = json.loads(doc.read_text())["contracts"]
        entry = contract.get("runtime", contract["name"] + ".main")
        if label not in ("alias", "variant"):
            covered = {case.get("selector", case.get("raw", "")[:8]) for case in calls}
            missing = [row["signature"] for row in contract["methods"] if row["selector"][2:] not in covered]
            if missing:
                raise ValueError(f"{label}: no execution case for {', '.join(missing)}")
        abi = None
        if src.parent.parent == FIX:
            abi_path, = doc.parent.glob("*.abi")
            abi = json.loads(abi_path.read_text())
        projects.append({"label": label, "source": str(src), "doc": str(doc), "plant": label == "controls",
                         "abi": abi, "cases": [invocation(entry, c) for c in calls]})
    return projects


def main():
    compiler = shutil.which(os.environ.get("SOLCORE", "solcore"))
    if not compiler:
        raise SystemExit("Set SOLCORE to the pinned compiler executable")
    compiler_root = checkout(Path(compiler).resolve())
    env = dict(os.environ, LAKE_NO_CACHE="true")
    subprocess.run(["lake", "build", "--wfail", "dispatchComparison"], env=env, cwd=TEST, check=True)
    with tempfile.TemporaryDirectory(dir=ROOT / ".lake", prefix="dispatch-") as tmp:
        tmp = Path(tmp)
        # Every document is written here from SolcoreSource/std, so that std's document and the
        # contracts' agree on std's hash.
        cases = json.loads((TEST / "cases.json").read_text())
        docs, sources = {}, {}
        for label in cases:
            out = tmp / label
            out.mkdir()
            src = source(compiler_root, label)
            if src.name != "main.sol":
                # A module of a larger project, compiled alone as the main module, as the native
                # side reads it.
                (tmp / "sources" / label).mkdir(parents=True)
                src = Path(shutil.copy(src, tmp / "sources" / label / "main.sol"))
            sources[label] = src
            subprocess.run([compiler, "--std-root", str(ROOT / "SolcoreSource/std"), "--abi", "--emit-sail",
                            "-o", out, src], env=env, check=True)
            docs[label] = out / "main.sail.json"
        out = tmp / "tuple-abi"
        out.mkdir()
        subprocess.run([compiler, "--std-root", str(ROOT / "SolcoreSource/std"), "--abi", "--emit-sail",
                        "-o", out, FIX / "tuple-abi/main.sol"], env=env, check=True)
        abis = tmp / "tuple-abi.json"
        abis.write_text(json.dumps({p.stem: json.loads(p.read_text()) for p in sorted(out.glob("*.abi"))}))
        manifest = tmp / "request.json"
        manifest.write_text(json.dumps(request(sources, cases, docs)))
        subprocess.run([TEST / ".lake/build/bin/dispatchComparison", ROOT / "SolcoreSource/std",
                        tmp / "manual/std.sail.json", manifest, FIX / "tuples/main.sol",
                        FIX / "tuple-abi/main.sol", abis],
                       cwd=ROOT, env=env, check=True)


if __name__ == "__main__":
    main()
