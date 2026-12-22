"""Compare independently recorded EVM calls to the executable SAIL reader/evaluator."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import gzip
import json
from pathlib import Path
import subprocess
import sys
import tempfile

from corpus import ROOT, WORK, compiler, emit, inventory, sources

BASE = ROOT / "Tests/Prove/evaluator-record.json.gz"
EXCEPTIONS = ROOT / "Tests/Prove/evaluator-exceptions.json"
RUNNER = ROOT / ".lake/build/bin/sail-runtime"
ENTRIES = Path(__file__).resolve().parent / "entries"


def execute(name, case):
    directory = WORK / name
    std = directory / "std.sail.json"
    if not std.exists():
        std = ROOT.parent / "crates/driver/tests/fixtures/sail/std.sail.json"
    args = [RUNNER, std, directory / "main.sail.json", case["contract"]]
    calls = case["calls"]
    # A call the record could not give the evaluator's replies for is not run.
    replayed = [c for c in calls if "unreplayed" not in c]
    inputs = [json.dumps(dict(c["input"], slots=[], code=case["code"], address=case["address"]))+"\n" for c in replayed]

    def invoke(lines, seconds):
        proc = subprocess.run(args, input="".join(lines), capture_output=True, text=True, timeout=seconds)
        if proc.returncode or proc.stderr.strip():
            raise RuntimeError(f"{name}: runner exited {proc.returncode}: {proc.stderr}")
        outputs = [json.loads(line) for line in proc.stdout.splitlines()]
        if len(outputs) != len(lines):
            raise ValueError(f"{name}: expected {len(lines)} results, received {len(outputs)}")
        return outputs
    try:
        ledger, *observed = invoke(['{"inspect":true}\n', *inputs], 90)
    except subprocess.TimeoutExpired:
        ledger, = invoke(['{"inspect":true}\n'], 30)
        observed = []
        for line in inputs:
            try:
                observed.extend(invoke([line], 30))
            except subprocess.TimeoutExpired:
                observed.append({"unavailable": "runtime call exceeded 30 seconds"})
    differences = []
    answers = iter(observed)
    for index, call in enumerate(calls, 1):
        if "unreplayed" in call:
            differences.append(dict(step=index, label=call["label"], unavailable=call["unreplayed"]))
            continue
        actual = next(answers)
        expected = dict(call["compiled"], hostUsed=len(call["input"].get("host", [])))
        # Both sides enumerate their own complete sparse map. The evaluator does
        # not receive the keys accessed by the compiled runtime.
        expected["storage"] = [kv for kv in expected["storage"] if kv[1]]
        if "unavailable" in actual:
            differences.append(dict(step=index, label=call["label"], unavailable=actual["unavailable"]))
        elif actual != expected:
            if expected.keys() != actual.keys():
                raise ValueError(f"{name}: invalid outcome shape: {actual}")
            differences.append(dict(step=index, label=call["label"],
                                    differs={k: [expected[k],actual[k]] for k in expected if actual[k] != expected[k]}))
    result = {}
    if ledger.get("leftOut") or ledger.get("readerError"):
        result.update(ledger)
    gaps = {}
    for row in differences:
        if "unavailable" in row:
            gaps.setdefault(row["unavailable"], []).append(row["step"])
        else:
            result.setdefault("differences", []).append(row)
    if gaps:
        result["unavailable"] = gaps
    return result


def entries():
    """Runtime entries the e2e corpus has none of. Each directory's `expected.json` gives the
    contract, the calls and the outcome of each: what the compiled runtime does, read from its
    code (the source's comment says how). Returns the number of calls."""
    calls = 0
    for directory in sorted(p for p in ENTRIES.iterdir() if p.is_dir()):
        spec = json.loads((directory / "expected.json").read_bytes())
        with tempfile.TemporaryDirectory() as tmp:
            proc = subprocess.run([compiler(), directory / "main.sol", "--std-root", ROOT.parent / "std",
                                   "--emit-sail", "--color", "never", "-o", tmp], capture_output=True, text=True)
            if proc.returncode:
                sys.exit(f"{directory.name}: the Rust compiler refused it: {proc.stderr.strip()}")
            lines = [json.dumps(dict(c["input"], slots=[])) + "\n" for c in spec["calls"]]
            run = subprocess.run([RUNNER, Path(tmp) / "std.sail.json", Path(tmp) / "main.sail.json", spec["contract"]],
                                 input="".join(lines), capture_output=True, text=True, timeout=60)
        if run.returncode or run.stderr.strip():
            sys.exit(f"{directory.name}: runner exited {run.returncode}: {run.stderr}")
        observed = [json.loads(line) for line in run.stdout.splitlines()]
        expected = [c["outcome"] for c in spec["calls"]]
        if observed != expected:
            sys.exit(f"{directory.name}: expected {json.dumps(expected)}, observed {json.dumps(observed)}")
        calls += len(expected)
    return calls


def recorded(current, wanted):
    """The inputs the record holds, and the names of those it does not. An input the record
    lacks is left out of the comparison; a recorded input that is gone, or whose source or
    documents differ, stops the run."""
    unrecorded = sorted(current.keys() - wanted.keys())
    kept = {name: value for name, value in current.items() if name in wanted}
    if kept != wanted:
        changes = sorted(name for name in wanted if kept.get(name) != wanted[name])
        sys.exit(f"writer inventory or source changed; regenerate the compiled record: {changes}")
    return kept, unrecorded


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", type=Path, default=BASE)
    parser.add_argument("--fixture", help="check a single e2e fixture")
    args = parser.parse_args()
    record = json.loads(gzip.decompress(args.record.read_bytes()))
    if record["format"] != 2:
        raise ValueError("unknown compiled record format")
    wanted = record["inventory"]
    cases = record["cases"]
    expected = json.loads(EXCEPTIONS.read_bytes())
    if args.fixture:
        source = next((s for s in sources() if s.parent.name == args.fixture), None)
        if source is None or args.fixture not in wanted:
            sys.exit(f"fixture missing from sources or compiled record: {args.fixture}")
        current = {args.fixture: emit(source)}
        wanted = {args.fixture: wanted[args.fixture]}
        cases = {n: c for n, c in cases.items() if n == args.fixture}
        expected = {n: v for n, v in expected.items() if n == args.fixture}
    else:
        current = inventory()
    current, unrecorded = recorded(current, wanted)
    whole = {k for k,v in current.items() if "writerError" not in v and not v["refused"]}
    if set(cases) != whole:
        sys.exit(f"incomplete compiled record: {sorted(set(cases) ^ whole)}")
    actual = {}
    with ThreadPoolExecutor(max_workers=4) as pool:
        results = pool.map(lambda pair: execute(*pair), cases.items())
        for name, result in zip(cases, results):
            if result:
                actual[name] = result
    if expected != actual:
        for name in sorted(expected.keys() | actual.keys()):
            if expected.get(name) != actual.get(name):
                print(json.dumps({"fixture":name, "expected":expected.get(name,{}), "observed":actual.get(name,{})}, sort_keys=True))
        sys.exit("evaluator comparison changed")
    seen = sum(len(case["calls"]) for case in cases.values())
    gaps = sum(len(steps) for case in actual.values() for steps in case.get("unavailable", {}).values())
    diffs = sum(len(case.get("differences", [])) for case in actual.values())
    print(f"{len(current)} inputs, {len(cases)} whole, {seen} calls: {seen-diffs-gaps} agree, {diffs} differ, {gaps} unavailable")
    if not args.fixture:
        print(f"{entries()} calls of the local runtime entries agree")
    if unrecorded:
        print(f"not in the compiled record and not compared: {', '.join(unrecorded)}")


if __name__ == "__main__":
    main()
