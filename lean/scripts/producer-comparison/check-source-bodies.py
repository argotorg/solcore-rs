#!/usr/bin/env python3
"""Check written-body diagnostics and survey the pinned std with the native full-source checker."""
import argparse
from collections import Counter, defaultdict
import json
import os
from pathlib import Path
import subprocess
import sys

sys.dont_write_bytecode = True
from run import CORPUS, PKG, ROOT, WORK, inventory, worker

FIXTURES = CORPUS / "source-checks"


def run(standard, fixtures, std):
    sources = [("main.sol", "pragma solcore; import * from std;")]
    if not std:
        for name in fixtures:
            path = name.replace("-", "_") + ".sol"
            sources.append((path, (FIXTURES / name / "main.sol").read_text()))
    request = dict(mode="sourceChecks", standard=std, std=list(standard.items()), sources=sources,
                   sourceEntry="main.sol")
    return worker("compareNative", ROOT, request)


def check_pin(directory, expected):
    compiler = Path(os.environ.get("SOLCORE", ROOT.parent / "rs/target/debug/solcore")).resolve()
    for name, spec in expected.items():
        source = (directory / name / "main.sol").read_text()
        request = {"language": "Solcore", "sources": {"main.sol": {"content": source}},
                   "settings": {"solcore": {"entrypoint": "main.sol", "stage": "frontend"}}}
        proc = subprocess.run([compiler, "--standard-json"], input=json.dumps(request), text=True,
                              capture_output=True, check=True)
        errors = []
        for d in json.loads(proc.stdout)["errors"]:
            if d["severity"] == "error":
                location = d["sourceLocation"]
                if location["file"] != "main.sol":
                    raise ValueError(f"{name}: unexpected pin error in {location['file']}")
                errors.append([d["type"], location["start"], location["end"]])
        if sorted(errors, key=lambda d: (d[1], d[0])) != spec["pin"]:
            raise ValueError(f"{name}: different pinned compiler diagnostics: {errors}")


def fixtures_test(rows, expected):
    by_file = defaultdict(list)
    for row in rows:
        by_file[Path(row["file"]).stem.replace("_", "-")].append(row)
    if set(by_file) != set(expected):
        raise ValueError(f"fixture inventory differs: {set(by_file) ^ set(expected)}")
    phases = Counter()
    for name, spec in expected.items():
        bodies = by_file[name]
        if sorted(row["name"] for row in bodies) != sorted(spec["bodies"]):
            raise ValueError(f"{name}: written body inventory differs")
        errors = []
        for row in bodies:
            phases[row["phase"]] += 1
            key = row["name"]
            for d in row["diagnostics"] + row["isolatedFlow"]:
                errors.append([d["code"], *d["span"], *(d["related"] or [])])
            if row["status"] in ("missingHeader", "inferenceRefusal"):
                allowed = spec.get("upstream", {}).get(key)
                if allowed is None or allowed not in row["status"] + " " + row["reason"]:
                    raise ValueError(f"{name}.{key}: unrelated refusal: {row}")
        if sorted(errors, key=lambda d: d[1]) != spec["errors"]:
            raise ValueError(f"{name}: expected {spec['errors']}, got {errors}")
    print("Diagnostic ranges and written bodies passed.", dict(sorted(phases.items())))


def std_test(rows):
    header, *bodies = rows
    if header["kind"] != "headers":
        raise ValueError("missing strict header result")
    classes = Counter()
    observed_files = set()
    for row in bodies:
        observed_files.add(row["file"])
        if row["diagnostics"] or row["isolatedFlow"] or row["uncheckedPlaces"]:
            raise ValueError(f"std body requires attention: {row}")
        reason = row["reason"].removeprefix("Solcore.Frontend.SourceInference.Error.").splitlines()
        classes[reason[0] if reason else row["status"]] += 1
    pinned = set(inventory(ROOT / "SolcoreSource/std"))
    if set(header["files"]) != pinned or observed_files - pinned:
        raise ValueError(f"standard module inventory differs: {header['files']}, {observed_files}")
    if sum(row["status"] != "missingHeader" for row in bodies) != header["formable"]:
        raise ValueError("formable body inventory differs from the header catalog")
    print("Strict header errors:", len(header["errors"]))
    print("Written body results:", dict(sorted(classes.items())))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--std", action="store_true", help="run the whole-std survey instead of the fixtures")
    args = parser.parse_args()
    subprocess.run(["lake", "--no-cache", "-R", "-Kproducer=native", "build", "--wfail", "compareNative"],
                   cwd=PKG, check=True, stdout=sys.stderr)
    expected = json.loads((FIXTURES / "diagnostics.json").read_bytes())
    rows = run(inventory(ROOT / "SolcoreSource/std"), expected, args.std)
    WORK.mkdir(exist_ok=True, parents=True)
    ledger = WORK / ("std-source-checks.jsonl" if args.std else "source-checks.jsonl")
    ledger.write_text("".join(json.dumps(row, sort_keys=True) + "\n" for row in rows))
    if args.std:
        std_test(rows)
    else:
        fixtures_test(rows, expected)
        check_pin(FIXTURES, expected)
        print("Pinned compiler diagnostic ranges passed.")


if __name__ == "__main__":
    main()
