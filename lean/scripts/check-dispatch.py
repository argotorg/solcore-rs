#!/usr/bin/env python3
"""Compare a native prepared dispatch fragment in the pinned execution context.

Set SOLCORE to the compiler. SOLCORE_RS names the solcore-rs checkout; without it, the
checkout is the directory two levels above SOLCORE's directory.
"""
import json
import os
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
    return {"label": case["label"], "input": full_input({"entry": entry, "initial": state}), "outcome": outcome}


def request(compiler_root, generated):
    cases = json.loads((TEST / "cases.json").read_text())
    projects = []
    for label, calls in cases.items():
        if label == "erc20":
            # Copies of examples that solcore-rs keeps (Tests/Fixtures/MiniERC20/README.md).
            src = ROOT / "Tests/Fixtures/MiniERC20/erc20/main.sol"
            doc = ROOT / "Solcore/Prove/Load/Test/fixtures/128minierc20.sail.json"
        elif label == "erc20-public":
            base = ROOT / "Tests/Fixtures/MiniERC20/erc20-public"
            src, doc = base / "main.sol", base / "main.sail.json"
        elif label == "ownable":
            src = compiler_root / "tests/e2e/ownable/main.sol"
            doc = ROOT / "Solcore/Prove/Load/Test/fixtures/ownable.sail.json"
        elif label == "returning":
            base = ROOT / "Solcore/Prove/Load/Test/fixtures/returning"
            src, doc = base / "main.sol", base / "main.sail.json"
        else:
            src, doc = FIX / label / "main.sol", generated[label]
        contract, = json.loads(doc.read_text())["contracts"]
        entry = contract.get("runtime", contract["name"] + ".main")
        if label not in ("alias", "variant"):
            covered = {case.get("selector") for case in calls}
            missing = [row["signature"] for row in contract["methods"] if row["selector"][2:] not in covered]
            if missing:
                raise ValueError(f"{label}: no execution case for {', '.join(missing)}")
        abi = None
        if label in generated:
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
        docs = {}
        for label in ("manual", "controls", "values", "alias", "variant"):
            out = tmp / label
            out.mkdir()
            subprocess.run([compiler, "--std-root", str(ROOT / "SolcoreSource/std"), "--abi", "--emit-sail",
                            "-o", out, FIX / label / "main.sol"], env=env, check=True)
            docs[label] = out / "main.sail.json"
        manifest = tmp / "request.json"
        manifest.write_text(json.dumps(request(compiler_root, docs)))
        subprocess.run([TEST / ".lake/build/bin/dispatchComparison", ROOT / "SolcoreSource/std",
                        ROOT / "Solcore/Prove/Load/Test/fixtures/std.sail.json", manifest, FIX / "tuples/main.sol"],
                       cwd=ROOT, env=env, check=True)


if __name__ == "__main__":
    main()
