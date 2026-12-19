#!/usr/bin/env python3
"""Compare the native checker and SAIL reader on identical source snapshots.

Set SOLCORE to override target/debug/solcore in the repository root.
The SAIL writer uses std/ in that directory unless --std-root selects another directory.
The native std survey and source-based std profiles share those files. The default
compiler profile uses builtins. Replays use the recorded snapshot.
"""
import argparse
from collections import defaultdict
from functools import lru_cache
import hashlib
import json
import os
import re
from pathlib import Path
import shlex
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
from structure import compare, first, index, translate

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
from standard_sources import standard_paths

PKG = ROOT / "Tests/ProducerComparison"
BINS = {"compareNative": PKG / ".lake/native/bin/compareNative",
        "compareSail": PKG / ".lake/sail/bin/compareSail"}
CORPUS = PKG / "corpus"
WORK = ROOT / ".lake/producer-comparison"
SCRIPT = Path(__file__).resolve().relative_to(ROOT)
SCHEMA = "solcore.producer-comparison/1"


def dump(x):
    return json.dumps(x, sort_keys=True, separators=(",", ":"), ensure_ascii=False)


def save(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(dump(data) + "\n")


def inventory(root):
    return {p.relative_to(root).as_posix(): p.read_bytes().decode() for p in sorted(root.rglob("*.sol"))}


def standard_inventory(root):
    return {name: (root / name).read_bytes().decode() for name in standard_paths(root)}


def hashes(files):
    return {p: hashlib.sha256(s.encode()).hexdigest() for p, s in sorted(files.items())}


@lru_cache(maxsize=1)
def binary_digest(path):
    digest = hashlib.sha256()
    with path.open("rb") as binary:
        for chunk in iter(lambda: binary.read(1024 * 1024), b""):
            digest.update(chunk)
    return digest.hexdigest()


def write_sources(root, files):
    for name, text in files.items():
        path = root / name
        if Path(name).is_absolute() or ".." in Path(name).parts or not path.resolve().is_relative_to(root.resolve()):
            raise ValueError(f"source escapes snapshot directory: {name}")
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(text.encode())


def build_checked_std():
    """A full-source case is checked after std checked on its own, which the native worker reads
    from the tree's SolcoreSource.Checked, as the source commands do."""
    subprocess.run(["lake", "build", "--wfail", "SolcoreSourceChecked"], cwd=ROOT, check=True, stdout=sys.stderr)


def worker(binary, cwd, request, docs=(), timeout=None):
    try:
        proc = subprocess.run([BINS[binary], *docs], cwd=cwd, input=dump(request), capture_output=True,
                              text=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        return [{"status": "budgetExhausted", "reason": f"{binary} exceeded {timeout}s"}]
    if proc.returncode or proc.stderr:
        raise RuntimeError(f"{binary} failed ({proc.returncode}): {proc.stderr}\n{proc.stdout[-1000:]}")
    return [json.loads(s) for s in proc.stdout.splitlines()]


class Pair:
    def __init__(self, root, sources, entry, standard, compiler, profile="compiler"):
        if entry not in sources:
            raise ValueError(f"source entry absent from snapshot: {entry}")
        self.native, self.sail = root / "native", root / "sail"
        self.native.mkdir()
        self.sail.mkdir()
        write_sources(self.native / "src", sources)
        write_sources(self.sail / "src", sources)
        write_sources(self.sail / "std", standard)
        self.sources, self.standard = sources, standard
        self.compiler_digest = binary_digest(compiler)
        self.request = {"sources": list(inventory(self.native / "src").items()), "sourceEntry": entry,
                        "nativeProfile": profile}
        if profile in ("reachableStd", "fullSourceChecks", "fullSourceBodies", "fullSource", "sourcePrelude"):
            self.request["std"] = list(standard.items())
        self.writer = subprocess.run([compiler, "--std-root", "std", "--emit-sail", "-o", "docs",
                                      str(Path("src") / entry)], cwd=self.sail, capture_output=True, text=True)
        self.docs = []
        self.writer_hashes = {}
        self.impl_names = set()
        self.refused = {}
        self.native_rows = None
        self.written_names = set()
        self.native_runs = {}
        self.native_case_runs = {}
        self.trait_methods = set()
        if self.writer.returncode:
            return
        library = json.loads((self.sail / "docs/main.sail.json").read_bytes())
        self.written_names = {f["name"] for f in library["functions"]}
        self.trait_methods = {trait["name"] + "." + method["name"] for trait in library["traits"]
                              for method in trait["methods"]}
        self.refused = {f["name"]: f["refused"] for f in library["functions"] if "refused" in f}
        for name, originals in [("std", standard), ("main", sources)]:
            path = self.sail / f"docs/{name}.sail.json"
            doc = json.loads(path.read_bytes())
            self.impl_names.update(i["name"] for i in doc["impls"])
            stated = {item["path"]: item["hash"] for item in doc["sources"]}
            original_hash = hashes(originals)
            if any(original_hash.get(p) != h for p, h in stated.items()):
                raise ValueError(f"SAIL {name} source digest mismatch")
            if name == "std" and stated != original_hash:
                raise ValueError("SAIL std source inventory mismatch")
            self.writer_hashes[name] = doc["hash"]
            if name == "main" or library["depends"]:
                self.docs.append(path)

    def writer_error(self):
        message = (self.writer.stderr or self.writer.stdout).strip()
        return {"status": "writerRefusal", "reason": message.replace(str(self.sail) + os.sep, "")}

    def inspect_native(self):
        if self.native_rows is None:
            self.native_rows = worker("compareNative", self.native, dict(self.request, mode="structure"))
        return self.native_rows

    def files_for_ids(self):
        return {**{("std", k): v.encode() for k, v in self.standard.items()},
                **{("main", k): v.encode() for k, v in self.sources.items()}}

    def prepare_cases(self, cases):
        # Full-source headers can be shared across invocations of the same immutable snapshot.
        # Each invocation still supplies its entire initial state. Timed cases keep their own process.
        if self.request["nativeProfile"] != "sourcePrelude" or len(cases) < 2 or any("seconds" in c for c in cases):
            return
        rows = self.inspect_native()
        if rows and "status" in rows[0]:
            return
        ns, _ = index(rows, self.files_for_ids(), "native", self.impl_names)
        # The same invocation `execute` builds; the observations are kept by case.
        request = dict(self.request, mode="runMany", names=list(ns.items()),
                       invocations=[dict(full_input(c["input"]), inspectCapturedRead=c.get("inspectCapturedRead", False))
                                    for c in cases])
        outcomes = worker("compareNative", self.native, request)
        self.native_case_runs = {c["id"]: translate(result, ns, "native")
                                 for c, result in zip(cases, outcomes, strict=True)}

    def structure(self, out, std=False):
        if self.writer.returncode:
            return [], self.writer_error()
        if std:
            rows = worker("compareNative", self.native,
                          {"mode": "std", "std": list(self.standard.items())})
            docs = [self.sail / "docs/std.sail.json"]
        else:
            rows, docs = self.inspect_native(), self.docs
        if rows and "status" in rows[0]:
            return [], rows[0]
        other = worker("compareSail", self.sail, {"mode": "structure", "nativeProfile": self.request["nativeProfile"]}, docs)
        if other and "status" in other[0]:
            return [], other[0]
        for side, records in (("native", rows), ("sail", other)):
            (out / f"{side}-bodies.jsonl").write_text("".join(dump(r) + "\n" for r in records))
        raw = {n: s.encode() for n, s in (self.standard if std else self.sources).items()}
        return compare(rows, other, raw, self.files_for_ids())

    def check_source(self, entry):
        if self.native_rows is None:
            rows = worker("compareNative", self.native, dict(self.request, mode="sourceChecks", qualifiedNames=True))
            ids, _ = index([r for r in rows if r["kind"] == "id"], self.files_for_ids(), "native", self.impl_names)
            self.native_rows = [r for r in rows if r["kind"] != "id"]
            for r in self.native_rows:
                owner = r.get("owner")
                if owner in ids and r["entry"].startswith(owner + "."):
                    r["entry"] = ids[owner] + "." + r["name"]
        matches = [row for row in self.native_rows if row["entry"] == entry]
        if len(matches) != 1:
            raise ValueError(f"expected one written body for {entry}, found {len(matches)}")
        row, = matches
        native = {k: row[k] for k in ("status", "phase", "diagnostics", "isolatedFlow", "reason")}
        if self.writer.returncode:
            return native, self.writer_error()
        if row["kind"] == "signature" and entry in self.trait_methods:
            return native, {"status": "checkAccepted", "body": "signature"}
        if entry not in self.written_names:
            return native, {"status": "missingBody"}
        sail = {"status": "checkAccepted", "body": "emitted"}
        if entry in self.refused:
            sail.update(body="refused", reason=self.refused[entry])
        return native, sail

    def prepare_native_runs(self, cases):
        """Share a full-source body check across invocations of the same snapshot."""
        if self.request["nativeProfile"] != "fullSourceBodies" or any("seconds" in c for c in cases):
            return
        # The same invocation `execute` builds, so its lookup finds the batched observation.
        inputs = [dict(full_input(c["input"]), inspectCapturedRead=c.get("inspectCapturedRead", False)) for c in cases]
        # Resolve the worker's own declaration IDs, then run the checked bodies
        # in the same process. An early producer refusal supplies one observation.
        with tempfile.TemporaryFile(mode="w+") as errors, subprocess.Popen(
                [BINS["compareNative"], "--runs"], cwd=self.native, text=True,
                stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=errors) as proc:
            proc.stdin.write(dump(dict(self.request, mode="runs", invocations=inputs)) + "\n")
            proc.stdin.flush()
            rows, outputs, names = [], [], {}
            for line in proc.stdout:
                row = json.loads(line)
                if row.get("kind") == "endOfNames":
                    names, _ = index(rows, self.files_for_ids(), "native", self.impl_names)
                    proc.stdin.write(dump(list(names.items())) + "\n")
                    proc.stdin.close()
                    outputs = [json.loads(line) for line in proc.stdout]
                    break
                if row.get("status") == "producerRefusal":
                    outputs = [row]
                    break
                rows.append(row)
            code = proc.wait()
            errors.seek(0)
            diagnostics = errors.read()
            if code or diagnostics:
                raise RuntimeError(f"compareNative failed ({code}): {diagnostics}")
        if len(outputs) == 1 and outputs[0]["status"] == "producerRefusal":
            self.native_runs = {dump(i): outputs[0] for i in inputs}
            return
        if len(outputs) != len(inputs):
            raise ValueError("native worker did not return one observation per input")
        self.native_runs = {dump(i): translate(r, names, "native") for i, r in zip(inputs, outputs)}

    def execute(self, case):
        if self.request["nativeProfile"] == "fullSourceChecks":
            return self.check_source(case["input"]["entry"])
        invocation = dict(full_input(case["input"]), inspectCapturedRead=case.get("inspectCapturedRead", False))
        timeout = case.get("seconds")
        if case["id"] in self.native_case_runs:
            native = self.native_case_runs[case["id"]]
        elif dump(invocation) in self.native_runs:
            native = self.native_runs[dump(invocation)]
        else:
            rows = self.inspect_native()
            if rows and "status" in rows[0]:
                native = rows[0]
            else:
                ns, _ = index(rows, self.files_for_ids(), "native", self.impl_names)
                native, = worker("compareNative", self.native, dict(self.request, mode="run", names=list(ns.items()),
                                  invocation=invocation), timeout=timeout)
                native = translate(native, ns, "native")
        if self.writer.returncode:
            sail = self.writer_error()
        elif invocation["entry"] in self.refused:
            sail = {"status": "writerRefusal", "reason": self.refused[invocation["entry"]]}
        else:
            ctl = case.get("sailControl")
            sail, = worker("compareSail", self.sail, {"mode": "run", "nativeProfile": self.request["nativeProfile"],
                           "invocation": dict(invocation, control=ctl)},
                           self.docs, timeout)
            # Only nominal output type arguments and fault operands carry producer IDs.
            if contains_id(sail):
                ids = worker("compareSail", self.sail, {"mode": "structure", "nativeProfile": self.request["nativeProfile"]}, self.docs)
                ns, _ = index(ids, {}, "sail")
                sail = translate(sail, ns, "sail")
        return native, sail


def contains_id(x):
    return (isinstance(x, dict) and ("declId" in x or any(map(contains_id, x.values())))) or (
        isinstance(x, list) and any(map(contains_id, x)))


def fill(default, given):
    if not isinstance(default, dict):
        return given
    unknown = given.keys() - default.keys()
    if unknown:
        raise ValueError(f"unknown input fields: {sorted(unknown)}")
    return {k: fill(v, given[k]) if k in given else v for k, v in default.items()}


def full_input(obj):
    slots = {"storage": [], "transient": []}
    call = dict(address=0, caller=0, callvalue=0, calldata=[], origin=0, gasprice=0, code=[], depth=0)
    state = dict(slots, memory=[], memorySize=0, accounts=[], otherSlots=[], logs=[], returndata=[],
                 call=call, blockWords=[0]*8, blockhash=[], blobhash=[], cursor=0, gas=[], calls=[], creates=[])
    i = fill(dict(entry=None, args=[], types=[], evidence=[], initial=state), obj)
    s = i["initial"]
    account = dict(nonce=0, code=[], createdThisTransaction=False, pendingDeletion=False, balance=0)
    s["accounts"] = [[k, fill(account, v)] for k, v in s["accounts"]]
    s["otherSlots"] = [[k, fill(slots, v)] for k, v in s["otherSlots"]]
    for k in ("calls", "creates"):
        s[k] = [fill({"success": False, "bytes": [], "slots": [], "accounts": [], "logs": []}, v) for v in s[k]]
        for answer in s[k]:
            answer["slots"] = [[key, fill(slots, v)] for key, v in answer["slots"]]
    return dict(i, control=None)


def verdict(a, b):
    if a["status"] in ("checkAccepted", "checkRejected", "inferenceRefusal", "missingHeader"):
        if a["status"] == "checkAccepted" and b["status"] == "checkAccepted":
            return {"kind": "formsAcceptedByBoth", "nativeStatus": a["status"]}
        if a["status"] in ("inferenceRefusal", "missingHeader"):
            result = {"kind": a["status"], "sailStatus": b["status"]}
            if a["phase"] == "afterUnification":
                result["sourceChecks"] = "accepted"
            return result
        if b["status"] == "checkAccepted":
            return {"kind": "newCompileErrorAgainstPin"}
        return {"kind": b["status"], "nativeStatus": a["status"]}
    completed = {"executed", "uncertifiedState"}
    if a["status"] in completed and b["status"] in completed and a["outcome"] != b["outcome"]:
        x, y, path = a["outcome"], b["outcome"], ()
        if isinstance(x, dict) and isinstance(y, dict) and x.keys() == y.keys():
            path, x, y = first(x, y)
        return {"kind": "executionDifference", "path": ["outcome", *path], "native": x, "sail": y}
    for status in ("budgetExhausted", "writerRefusal", "producerRefusal", "readerRefusal",
                   "missingBody", "evaluatorRefusal", "noOutcome", "inputOrObservationRefusal", "uncertifiedState"):
        if status in (a["status"], b["status"]):
            return {"kind": status, "nativeStatus": a["status"], "sailStatus": b["status"]}
    if (a["status"], b["status"]) != ("executed", "executed"):
        raise ValueError("unknown execution status")
    if a["state"] != b["state"]:
        field = "state"
        path, x, y = first(a[field], b[field])
        if path[0] == "otherSlots" and len(path) == 2:
            empty = {"storage": {}, "transient": {}}
            rest, x, y = first(empty if x == {"absent": True} else x, empty if y == {"absent": True} else y)
            path += rest
        if isinstance(x, dict) and isinstance(y, dict):
            if "absent" in x and "before" in y:
                x, y = y["before"], y["after"]
            elif "absent" in y and "before" in x:
                x, y = x["after"], x["before"]
        return {"kind": "stateDifference", "path": [field, *path], "native": x, "sail": y}
    return {"kind": "agree"}


def check_subset(actual, expected):
    if isinstance(expected, dict):
        return isinstance(actual, dict) and all(k in actual and check_subset(actual[k], v) for k, v in expected.items())
    return actual == expected


@lru_cache(maxsize=1)
def lean_revision():
    return subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()


def record(pair, case, path, keep_going=False):
    a, b = pair.execute(case)
    summary = verdict(a, b)
    result = dict(native=a, sail=b, verdict=summary)
    replay = f"python3 {SCRIPT} --replay {shlex.quote(os.path.relpath(path, ROOT))}"
    data = dict(format=SCHEMA, leanRevision=lean_revision(), compilerSHA256=pair.compiler_digest,
                case=case, invocation=full_input(case["input"]),
                nativeProfile=pair.request["nativeProfile"], sourceEntry=pair.request["sourceEntry"], sources=pair.sources,
                standard=pair.standard, hashes=dict(main=hashes(pair.sources), std=hashes(pair.standard)),
                documents=pair.writer_hashes, result=result, replay=replay)
    save(path, data)
    print(dump({"case": case["id"], **summary, "replay": replay}), flush=True)
    if not check_subset(result, case.get("expect", {})):
        if not keep_going:
            raise ValueError(f"unexpected result for {case['id']}: {dump(result)}")
        print(dump({"unexpected": case["id"]}), flush=True)
        return None
    return data


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    mode = ap.add_mutually_exclusive_group()
    mode.add_argument("--structure-std", action="store_true")
    mode.add_argument("--check-observer", action="store_true", help="exercise map coverage on actual EVM opcodes")
    mode.add_argument("--project", type=Path, help="compare the structure of this source directory")
    mode.add_argument("--case", help="run one named corpus case")
    mode.add_argument("--case-file", type=Path, help="run a case manifest beside its source directories")
    mode.add_argument("--replay", type=Path)
    ap.add_argument("--source-entry", default="main.sol")
    ap.add_argument("--native-profile",
                    choices=("compiler", "reachableStd", "fullSourceBodies", "fullSource", "sourcePrelude"),
                    default="compiler",
                    help="workspace profile for --project (case manifests declare their own profile)")
    ap.add_argument("--std-root", type=Path)
    ap.add_argument("--out", type=Path, default=WORK)
    ap.add_argument("--keep-going", action="store_true",
                    help="run every case, print each unexpected result and fail at the end")
    args = ap.parse_args()
    compiler = Path(os.environ.get("SOLCORE") or ROOT.parent / "target/debug/solcore").resolve()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    # The producers share the immutable base dependency. Each writes its own object and binary tree.
    for producer, target in (("native", "compareNative"), ("sail", "compareSail")):
        subprocess.run(["lake", "--no-cache", "-R", f"-Kproducer={producer}", "build", "--wfail", target],
                       cwd=PKG, check=True, stdout=sys.stderr)
    if args.check_observer:
        for binary in BINS:
            worker(binary, out, {"mode": "observerTest"})
        print(dump({"observer": "passed"}))
        return
    with tempfile.TemporaryDirectory(dir=out) as tmp:
        tmp = Path(tmp)
        if args.replay:
            data = json.loads(args.replay.read_bytes())
            if data["format"] != SCHEMA or data["hashes"] != {"main": hashes(data["sources"]), "std": hashes(data["standard"])}:
                raise ValueError("invalid replay format or source hash")
            if data["invocation"] != full_input(data["case"]["input"]):
                raise ValueError("replay input or case defaults changed")
            if data["case"].get("nativeProfile") == "fullSource":
                build_checked_std()
            pair = Pair(tmp, data["sources"], data["sourceEntry"], data["standard"], compiler,
                        data["case"].get("nativeProfile", "compiler"))
            a, b = pair.execute(data["case"])
            actual = {"native": a, "sail": b, "verdict": verdict(a, b)}
            if actual != data["result"] or pair.writer_hashes != data["documents"]:
                raise ValueError(f"replay changed: {first(data['result'], actual)}")
            print(dump({"replayed": data["case"]["id"], **actual["verdict"]}))
            return
        std = standard_inventory(args.std_root or ROOT.parent / "std")
        if not std:
            raise ValueError("empty std source directory")
        if args.structure_std or args.project:
            if args.native_profile == "fullSource":
                build_checked_std()
            src = {"main.sol": "pragma solcore;\n"} if args.structure_std else inventory(args.project)
            pair = Pair(tmp, src, args.source_entry, std, compiler, args.native_profile)
            rows, summary = pair.structure(out, args.structure_std)
            path = out / "structure.jsonl"
            path.write_text("".join(dump(r) + "\n" for r in rows))
            summary = dict(summary, ledger=str(path), nativeProfile="stdBodySurvey" if args.structure_std else args.native_profile,
                           hashes={"main": hashes(src), "std": hashes(std)},
                           documents=pair.writer_hashes)
            save(out / "summary.json", summary)
            print(dump(summary))
            return
        manifest = args.case_file or CORPUS / "cases.json"
        cases = json.loads(manifest.read_bytes())
        groups = defaultdict(list)
        if len({c["id"] for c in cases}) != len(cases):
            raise ValueError("duplicate corpus case ID")
        for case in cases:
            case = {"seed": 0, **case}
            if type(case["seed"]) is not int:
                raise ValueError("case seed must be an integer")
            if not re.fullmatch(r"[A-Za-z0-9_-]+", case["id"]):
                raise ValueError("case ID must be a single filename component")
            if not args.case or args.case == case["id"]:
                groups[case["source"], case.get("sourceEntry", "main.sol"), case.get("nativeProfile", "compiler")].append(case)
        if not groups:
            raise ValueError("no matching cases")
        if any(profile == "fullSource" for _, _, profile in groups):
            build_checked_std()
        unexpected = []
        for i, ((source, entry, profile), selection) in enumerate(groups.items()):
            base = tmp / str(i)
            base.mkdir()
            pair = Pair(base, inventory(manifest.parent / source), entry, std, compiler, profile)
            pair.prepare_native_runs(selection)
            pair.prepare_cases(selection)
            for case in selection:
                if record(pair, case, out / (case["id"] + ".json"), args.keep_going) is None:
                    unexpected.append(case["id"])
        if unexpected:
            raise SystemExit(f"unexpected results: {', '.join(unexpected)}")


if __name__ == "__main__":
    main()
