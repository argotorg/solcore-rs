"""Read the compiler's e2e sources and write generated files under lean/.lake/evaluator-parity/.

SOLCORE_RS defaults to the parent of lean/. SOLCORE overrides its target/debug/solcore.
"""
import concurrent.futures
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
WORK = ROOT / ".lake" / "evaluator-parity"


def compiler():
    return Path(os.environ.get("SOLCORE") or checkout() / "target/debug/solcore").resolve(strict=True)


def checkout():
    return Path(os.environ.get("SOLCORE_RS") or ROOT.parent).resolve()


def sources():
    directory = checkout() / "tests/e2e"
    files = sorted(directory.glob("*/main.sol"))
    if not files:
        raise ValueError(f"no e2e inputs in {directory}")
    return files


def refused(document):
    # Refusals can be nested inside a body, as well as on a top-level item.
    def walk(value):
        if isinstance(value, dict):
            if "refused" in value:
                yield str(value["refused"])
            for child in value.values():
                yield from walk(child)
        elif isinstance(value, list):
            for child in value:
                yield from walk(child)
    reasons = set(walk(document))
    for fn in document["functions"]:
        if not any(key in fn for key in ("body", "intrinsic", "refused")):
            reasons.add(f"{fn['name']}: function without a body or intrinsic marker")
    return sorted(reasons)


def source_digest(source):
    digest = hashlib.sha256()
    for path in sorted(source.parent.rglob("*.sol")):
        digest.update(str(path.relative_to(source.parent)).encode() + b"\0")
        digest.update(hashlib.sha256(path.read_bytes()).digest())
    return digest.hexdigest()


def emit(source):
    dest = WORK / source.parent.name
    dest.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=dest) as tmp:
        proc = subprocess.run([compiler(), source, "--std-root", checkout() / "std", "--emit-sail", "--color", "never", "-o", tmp],
                              capture_output=True, text=True)
        if proc.returncode:
            diagnostic = proc.stderr.strip() or proc.stdout.strip()
            return {"source": source_digest(source), "writerError": diagnostic.replace(str(source.parent), ".").replace(str(checkout()), "<rs>")}
        docs = {}
        for path in sorted(Path(tmp).glob("*.sail.json"), reverse=True):
            docs[path.name] = json.loads(path.read_bytes())
            path.replace(dest / path.name)
        for old in dest.glob("*.sail.json"):
            if old.name not in docs:
                old.unlink()
    if "main.sail.json" not in docs:
        raise ValueError(f"{source}: no main document")
    refusals = {name: reasons for name, doc in docs.items() if (reasons := refused(doc))}
    return {"source": source_digest(source), "hashes": {name: doc["hash"] for name, doc in docs.items()}, "refused": refusals}


def inventory():
    inputs = sources()
    with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
        return dict(zip((f.parent.name for f in inputs), pool.map(emit, inputs)))


if __name__ == "__main__":
    print(json.dumps(inventory(), indent=2, sort_keys=True))
