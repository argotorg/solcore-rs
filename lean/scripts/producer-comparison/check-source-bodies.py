#!/usr/bin/env python3
"""Check written-body diagnostics and survey std with the native full-source checker."""
import argparse
from collections import Counter, defaultdict
import json
import os
from pathlib import Path
import subprocess
import sys

sys.dont_write_bytecode = True
from run import CORPUS, PKG, ROOT, WORK, standard_inventory, worker

FIXTURES = CORPUS / "source-checks"


def module(name):
    # A prefix keeps a fixture named by a keyword (`comptime`) a module name.
    return "fixture_" + name.replace("-", "_")


def fixture_text(name, spec):
    # A fixture of the Rust compiler's own tests is read where they keep it.
    return (FIXTURES / spec.get("source", name) / "main.sol").read_text()


def run(standard, fixtures, std):
    entry = "pragma solcore; import * from std;"
    sources = []
    if not std:
        for name, spec in fixtures.items():
            sources.append((module(name) + ".sol", fixture_text(name, spec)))
        # Only the modules the entry reaches are checked. A qualified import reaches a fixture
        # without bringing its names into the entry's scope or another fixture's.
        entry += "".join(f" import {module(name)};" for name in fixtures)
    sources.insert(0, ("main.sol", entry))
    request = dict(mode="sourceChecks", standard=std, std=list(standard.items()), sources=sources,
                   sourceEntry="main.sol")
    return worker("compareNative", ROOT, request)


def check_compiler_diagnostics(expected):
    compiler = Path(os.environ.get("SOLCORE") or ROOT.parent / "target/debug/solcore").resolve()
    for name, spec in expected.items():
        source = fixture_text(name, spec)
        request = {"language": "Solcore", "sources": {"main.sol": {"content": source}},
                   "settings": {"solcore": {"entrypoint": "main.sol", "stage": "frontend"}}}
        proc = subprocess.run([compiler, "--standard-json"], input=json.dumps(request), text=True,
                              capture_output=True, check=True)
        errors = []
        for d in json.loads(proc.stdout)["errors"]:
            if d["severity"] == "error":
                location = d["sourceLocation"]
                if location["file"] != "main.sol":
                    raise ValueError(f"{name}: unexpected Rust compiler error in {location['file']}")
                errors.append([d["type"], location["start"], location["end"]])
        if sorted(errors, key=lambda d: (d[1], d[0])) != spec["compiler"]:
            raise ValueError(f"{name}: different Rust compiler diagnostics: {errors}")


def fixtures_test(rows, expected):
    by_file = defaultdict(list)
    for row in rows:
        by_file[Path(row["file"]).stem.removeprefix("fixture_").replace("_", "-")].append(row)
    if set(by_file) != set(expected):
        raise ValueError(f"fixture inventory differs: {set(by_file) ^ set(expected)}")
    phases = Counter()
    for name, spec in expected.items():
        bodies = by_file[name]
        if sorted(row["name"] for row in bodies) != sorted(spec["bodies"] + spec.get("headers", [])):
            raise ValueError(f"{name}: written body inventory differs")
        errors = []
        for row in bodies:
            phases[row["phase"]] += 1
            key = row["name"]
            for d in row["diagnostics"] + row["isolatedFlow"]:
                errors.append([d["code"], *d["span"], *(d["related"] or []),
                               *(offset for site in d.get("additionalRelated", []) for offset in site)])
            if row["status"] in ("missingHeader", "inferenceRefusal"):
                allowed = spec.get("refusals", {}).get(key)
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
        if row["diagnostics"] or row["isolatedFlow"]:
            raise ValueError(f"std body requires attention: {row}")
        reason = row["reason"].removeprefix("Solcore.Frontend.SourceInference.Error.").splitlines()
        classes[reason[0] if reason else row["status"]] += 1
    modules = set(standard_inventory(ROOT.parent / "std"))
    if set(header["files"]) != modules or observed_files - modules:
        raise ValueError(f"standard module inventory differs: {header['files']}, {observed_files}")
    if sum(row["status"] != "missingHeader" for row in bodies) != header["formable"]:
        raise ValueError("formable body inventory differs from the header catalog")
    # The rows come from std's written declarations, not from the header catalog, so a header
    # that stops forming leaves a missingHeader row here.
    if header["errors"]:
        raise ValueError(f"strict header errors: {header['errors']}")
    refused = [(row["entry"], row["status"]) for row in bodies if row["status"] != "checkAccepted"]
    if refused:
        raise ValueError(f"std bodies not accepted: {refused}")
    print("Unchanged native assembly blocks:", sum(row["unchangedAssemblyBlocks"] for row in bodies),
          "including", sum(row["closedAssemblyBlocks"] for row in bodies), "checked as closed blocks")
    print("Strict header errors:", len(header["errors"]))
    print("Written body results:", dict(sorted(classes.items())))


def golden_assemblies():
    std = ROOT / "Solcore/Prove/Load/Test/fixtures/std.sail.json"
    fixtures = ROOT / "Solcore/Prove/Load/Test/fixtures"
    returning = ROOT / "Solcore/Prove/Load/Test/fixtures/returning/main.sail.json"
    for path in (std, fixtures / "128minierc20.sail.json", fixtures / "ownable.sail.json", returning):
        document = json.loads(path.read_bytes())
        docs = [std, path] if path != std and document["depends"] else [path]

        def bodies(profile):
            rows = worker("compareSail", ROOT, {"mode": "structure", "nativeProfile": profile}, docs)
            if any("status" in row for row in rows):
                raise ValueError(f"{path.name} could not be read: {rows[-1]}")
            return {row["name"]: [form["assembly"] for node in row["source"]["nodes"]
                                  if "assembly" in (form := node.get("statement", {}).get("node", {}).get("form", {}))]
                    for row in rows if row["kind"] == "body"}

        before, after = bodies("compiler"), bodies("fullSource")
        if before != after or not any(before.values()):
            raise ValueError(f"{path.name}: different body inventory, captures or Yul trees")
        print(f"{path.name}: {sum(map(len, after.values()))} assembly blocks structurally equal")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--goldens", action="store_true", help="compare the four loaded assembly catalogs")
    modes.add_argument("--std", action="store_true", help="run the whole-std survey instead of the fixtures")
    args = parser.parse_args()
    if args.goldens:
        subprocess.run(["lake", "--no-cache", "-R", "-Kproducer=sail", "build", "--wfail", "compareSail"],
                       cwd=PKG, check=True, stdout=sys.stderr)
        golden_assemblies()
        return
    subprocess.run(["lake", "--no-cache", "-R", "-Kproducer=native", "build", "--wfail", "compareNative"],
                   cwd=PKG, check=True, stdout=sys.stderr)
    expected = json.loads((FIXTURES / "diagnostics.json").read_bytes())
    rows = run(standard_inventory(ROOT.parent / "std"), expected, args.std)
    WORK.mkdir(exist_ok=True, parents=True)
    ledger = WORK / ("std-source-checks.jsonl" if args.std else "source-checks.jsonl")
    ledger.write_text("".join(json.dumps(row, sort_keys=True) + "\n" for row in rows))
    if args.std:
        std_test(rows)
    else:
        fixtures_test(rows, expected)
        check_compiler_diagnostics(expected)
        print("Rust compiler diagnostic ranges passed.")


if __name__ == "__main__":
    main()
