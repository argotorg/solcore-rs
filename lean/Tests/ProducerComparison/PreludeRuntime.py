"""Check public callable fixtures against their source directives and offline EVM bytecode."""
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
sys.dont_write_bytecode = True
sys.path.insert(0, str(ROOT / "scripts/evaluator"))
from corpus import WORK, emit
from vectors import build_resolver, compile_case


def check(fixture, count, refusals):
    source = Path(__file__).parent / "corpus/prelude" / fixture / "main.sol"
    inventory = emit(source)
    if inventory.get("writerError") or inventory["refused"]:
        raise ValueError(inventory)
    case = compile_case(source)
    calls = [step for step in case["steps"] if step[0] != "probe"]
    if len(calls) != count or any(step[3] != "success" for step in calls):
        raise ValueError(f"{fixture} should have {count} successful public-call directives")
    docs = WORK / source.parent.name
    request = "".join(json.dumps({"calldata": data}) + "\n" for _, data, *_ in calls)
    output = subprocess.run([ROOT / ".lake/build/bin/sail-runtime", docs / "std.sail.json",
                             docs / "main.sail.json", case["contract"]], input=request,
                            capture_output=True, text=True, check=True)
    outputs = [json.loads(line) for line in output.stdout.splitlines()]
    checks = []
    uncovered = []
    for (_, data, _, _, expected, method), result in zip(calls, outputs, strict=True):
        if method in refusals and result.get("unavailable") == refusals[method]:
            uncovered.append(f"{method} ({refusals[method]})")
        elif result.get("status") != "output" or result["data"] != expected:
            raise ValueError(f"{method}: expected {expected}, got {result}")
        checks.append(f'{{ (bool ok, bytes memory value) = target.call(hex"{data[2:]}"); '
                      f'require(ok && keccak256(value) == keccak256(hex"{expected[2:]}"), "{method}"); }}')

    with tempfile.TemporaryDirectory() as directory:
        project = Path(directory)
        (project / "test").mkdir()
        (project / "foundry.toml").write_text('[profile.default]\nevm_version = "osaka"\noffline = true\n')
        (project / "test/Public.t.sol").write_text(
            'pragma solidity ^0.8.0; contract Public { function testCalls() public { '
            f'bytes memory code = hex"{case["bytecode"][2:]}"; address target; '
            'assembly { target := create(0, add(code, 32), mload(code)) } require(target != address(0));\n'
            + "\n".join(checks) + "\n}}\n")
        subprocess.run(["forge", "test", "--offline", "--root", project, "--use", shutil.which("solc") or "solc"],
                       check=True)
    print(f"{fixture}: {len(calls)} EVM calls passed, {len(calls) - len(uncovered)} SAIL calls passed"
          + (f", unavailable: {', '.join(uncovered)}" if uncovered else ""))


if __name__ == "__main__":
    build_resolver()
    closure = 'Solcore.Prove.Eval.Refusal.notCovered "lambda"'
    check("callables", 6, {"firstClosure()": closure, "secondClosure()": closure})
    check("equal-givens", 1, {"example()": 'Solcore.Prove.Eval.Refusal.failed "binder arity"'})
