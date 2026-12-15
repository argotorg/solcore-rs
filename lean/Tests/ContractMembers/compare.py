"""Compare independent native member bodies and whole-state runs with the pinned writer.

Set SOLCORE to the compiler. SOLCORE_RS names the solcore-rs checkout; without it, the checkout is
the directory two levels above SOLCORE's directory.
"""

import argparse
from collections import Counter
from copy import deepcopy
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
from corpus import cases, HERE, ROOT
sys.path.insert(0, str(ROOT / "scripts/producer-comparison"))
from run import full_input, verdict
from structure import body_diff, canonical, index, payload, tag, translate


def run(cmd, **opts):
    try:
        return subprocess.run(cmd, check=True, text=True, **opts)
    except subprocess.CalledProcessError as exc:
        if exc.stderr:
            print(exc.stderr, file=sys.stderr)
        raise


def write_json(path, data):
    path.write_text(json.dumps(data))


def get_rows(binary, docs, request):
    result = run([binary, *docs], input=json.dumps(request), capture_output=True)
    if result.stderr:
        raise RuntimeError(result.stderr)
    return [json.loads(line) for line in result.stdout.splitlines()]


def sail_cases(tmp, binary):
    for name, path, pinned, inputs in cases():
        if name in ("missing", "mapping-alias", "whole-mapping", "constructor-capture"):
            continue
        if pinned is None:
            work = tmp / name
            work.mkdir(exist_ok=True)
            (work / "main.sol").write_bytes(path.read_bytes())
            run([os.environ["SOLCORE"], "--std-root", ROOT / "SolcoreSource/std",
                 "--emit-sail", "-o", "docs", "main.sol"], cwd=work, capture_output=True)
            pinned = work / "docs/main.sail.json"
        doc = json.loads(pinned.read_bytes())
        source = next(s for s in doc["sources"] if s["path"] == "main.sol")
        assert source["hash"] == hashlib.sha256(path.read_bytes()).hexdigest(), path
        if name in ("private-main", "public-main"):
            contract, = doc["contracts"]
            assert "runtime" not in contract
            assert not any(f["name"].endswith(".$solcore$dispatch$main") for f in doc["functions"])
            expected = ["earlier", "main", "later"] if name == "public-main" else ["earlier", "later"]
            assert [r["function"].rsplit(".", 1)[1] for r in contract["methods"]] == expected
            assert contract["fallback"]["function"].endswith(".fallback")
            continue
        docs = [ROOT / "Solcore/Prove/Load/Test/fixtures/std.sail.json", pinned] if doc["depends"] else [pinned]
        write_json(tmp / (name + ".contracts"), doc["contracts"])
        rows = get_rows(binary, docs, [full_input(i) for i in inputs])
        write_json(tmp / (name + ".sail"), [r for r in rows if r["kind"] != "run"])
        ids, _ = index(rows, {}, "sail")
        results = [translate(r["result"], ids, "sail") for r in rows if r["kind"] == "run"]
        write_json(tmp / (name + ".runs"), results)


def scopes(native):
    current = None
    for line in native.read_text().splitlines():
        row = json.loads(line)
        if row["kind"] == "scope":
            if current is not None:
                yield current
            current = row, []
        elif row["kind"] == "error" and (current is None or current[0]["case"] != row["case"]):
            if current is not None:
                yield current
            current = row, []
        elif current is not None:
            current[1].append(row)
        else:
            raise ValueError(row)
    if current is not None:
        yield current


def known_body_difference(case, contract, name, diff, native, sail, ai, bi):
    """Classify measured differences. An unrelated form or ledger path fails the comparison."""
    suffix = name.split(contract + ".", 1)[1]
    if suffix == "constructor" and case in ("wide", "scoped", "single-init"):
        return "field initializer omitted by pin"
    if suffix.endswith("copy_arguments_for_constructor") and case in (
            "copy-binding", "scoped", "ctor-args", "single-init"):
        def bindings(row):
            block, = [s["node"]["form"]["assembly"]["block"] for n in row["source"]["nodes"]
                      if (s := n.get("statement")) and "assembly" in s["node"]["form"]]
            return [s["declare"][0] for s in block if "declare" in s], block[2]["assign"][0]
        ours, source = bindings(native)
        theirs, captured = bindings(sail)
        private = ("programSize", "argSize", "payloadOffset")
        assert ours == [{"yul": {"name": n}} for n in private]
        assert source == captured and theirs == [source] * 3
        def with_pin_bindings(v):
            if isinstance(v, dict):
                if v.get("yul", {}).get("name") in private:
                    return captured
                return {k: with_pin_bindings(x) for k, x in v.items()}
            return list(map(with_pin_bindings, v)) if isinstance(v, list) else v
        assert with_pin_bindings(canonical(native, ai, "native", normalize=True)) == canonical(sail, bi, "sail", normalize=True)
        return "SAIL copier captures private Yul names"
    if diff["class"] == "node form" and diff["path"][-1] == "binary":
        left = diff["native"]["expression"]["node"]["form"]["binary"]
        right = diff["sail"]["expression"]["node"]["form"]
        if case == "ownable" and suffix == "changeOwner" and left["operator"] == "equal" and right["methodCall"]["method"] == "eq":
            return "nominal equality"
    if case in ("erc20", "public") and suffix == "transferFrom":
        left = canonical(native, ai, "native", normalize=True)
        nodes = left["nodes"]
        groups = [i for i, node in enumerate(nodes) if tag(node) == "expression.group"]
        if len(groups) == 1:
            i, = groups
            group = payload(nodes[i])
            inner = group["form"]["group"]["inner"]["occurrence"]["index"]
            child = payload(nodes[inner])
            max_val = {"methodCall": {"trait": {"declaration": "std:std.Num"}, "method": "maxVal",
                                      "arguments": [], "typeArguments": []}}
            if (child["form"] == max_val and group["type"] == child["type"] and
                    not group["requirements"] and not group["coercions"] and group["localSchemeInstantiationStart"] is None):
                # Redirect the sole group to its child and compare the entire remaining graph and ledger.
                numbering = {j: j - int(j > i) for j in range(len(nodes))}
                numbering[i] = numbering[inner]
                del nodes[i]
                if translate(left, {}, "native", occurrences=numbering) == canonical(sail, bi, "sail", normalize=True):
                    return "parentheses around Num.maxVal()"
    if case in ("erc20", "public") and suffix == "mint" and diff["class"] == "requirements":
        left = canonical(native, ai, "native", normalize=True)
        right = canonical(sail, bi, "sail", normalize=True)
        for x, y in zip(left["requirements"], right["requirements"], strict=True):
            if x == y:
                continue
            a, b = [r["evidence"]["implementation"]["evidence"]["byImpl"] for r in (x, y)]
            assert a["goal"]["trait"]["declaration"]["id"]["declaration"] == "std:std.Num"
            assert b["premises"] == a["premises"] * 2
            b["premises"] = a["premises"]
        if left == right:
            return "implementation head superclass evidence"
    return None


def initialized_state(case, contract, pin):
    expected = deepcopy(pin)
    original = {"3": {"before": 0, "after": 41}} if case == "scoped" else {}
    assert pin["status"] == "executed" and pin["outcome"] == {"returned": "unit"}
    assert pin["state"]["storage"] == original
    writes = {"Wide": [(2, 0, 17)], "Scoped": [(0, 0, 49), (1, 49, 17), (2, 0, 9)],
              "DefaultInit": [(0, 0, 17)], "Shadow": [(0, 0, 9)], "Typed": [(0, 0, 17)],
              "Wrapped": [(0, 0, 17)]}
    for key, before, after in writes[contract]:
        expected["state"]["storage"][str(key)] = {"before": before, "after": after}
    return expected


def check_word_storage(tmp, binary, requests):
    """Run the same constructor sources with a closed, strictly checked storage vocabulary."""
    members = {
        "wide": ["Wide.preceding.ref", "Wide.tail.ref", "Wide.constructor", "Wide.read"],
        "scoped": ["Scoped.first.ref", "Scoped.later.ref", "Scoped.called.ref", "Scoped.argument.ref",
                   "Scoped.constructor", "Scoped.seed"],
    }
    request = tmp / "word-storage.json"
    write_json(request, [dict(r, members=members[r["label"]]) for r in requests if r["label"] in members])
    output = tmp / "word-storage.jsonl"
    with output.open("w") as out:
        run([binary, HERE / "word-storage", request, "--word-storage"], stdout=out)
    count = 0
    for head, rows in scopes(output):
        case, contract = head["case"], head["contract"]
        assert not any(r["kind"] in ("error", "refused", "dependency") for r in rows)
        got = [r for r in rows if r["kind"] == "run"]
        expected = json.loads((tmp / (case + ".runs")).read_bytes())
        for r, pin in zip(got, expected, strict=True):
            wanted = initialized_state(case, contract, pin) if r["entry"].endswith(".constructor") else pin
            assert verdict(r["result"], wanted)["kind"] == "agree", (r["entry"], r["result"], wanted)
            count += 1
    assert count == 4
    print("Closed word-storage fixture: all four whole-state observations agree")


def results(tmp, native, strict=False):
    corpus = {c[0]: c for c in cases()}
    sources = {("std", str(f.relative_to(ROOT / "SolcoreSource/std"))): f.read_bytes()
               for f in (ROOT / "SolcoreSource/std").rglob("*.sol")}
    errors = []
    visited = set()
    contracts = set()
    blocked = Counter()
    totals = Counter()
    for head, rows in scopes(native):
        name = head["case"]
        visited.add(name)
        _, path, _, inputs = corpus[name]
        if name in ("missing", "mapping-alias", "whole-mapping", "private-main", "public-main", "constructor-capture"):
            failures = [r for r in [head, *rows] if r["kind"] == "error"]
            if len(failures) != 1:
                raise AssertionError((name, failures))
            e, = failures
            if name in ("private-main", "public-main"):
                assert [path.read_bytes()[s:t].decode() for s, t in e["spans"]] == [
                    "earlier", "main", "fallback() payable {}", "main", "later", "main"]
            else:
                expected = {"missing": ("noMatchingOverload", "missing"),
                            "constructor-capture": ("unknownVariable", "argument"),
                            "mapping-alias": ("mappingInitializer", "entries"),
                            "whole-mapping": ("wholeMapping", "entries")}[name]
                s, t = e["span"]
                assert expected[0] in e["error"] and path.read_bytes()[s:t].decode() == expected[1], e
            pin = " (pinned writer emits the mixed surface)" if name in ("private-main", "public-main") else ""
            print(f"{name}: refused at source{pin}")
            continue
        other = json.loads((tmp / (name + ".sail")).read_bytes())
        bi, bb = index(other, {}, "sail")
        sources["main", "main.sol"] = path.read_bytes()
        ai, aa = index(rows, sources, "native", set(bi.values()))
        for dep in (r for r in rows if r["kind"] == "dependency"):
            key, method = dep["name"].rsplit("/", 1)
            target = ai.get(key, key)
            if not target.endswith("." + method):
                target += "." + method
            print(f"Std dependency {target}: {dep['reason'].splitlines()[0]}")
        contract = head["contract"]
        prefix = "main:main." + contract + "."
        assert (name, contract) not in contracts
        contracts.add((name, contract))
        metadata = next(c for c in json.loads((tmp / (name + ".contracts")).read_bytes())
                        if c["name"] + "." == prefix)
        assert head["runtime"] == metadata.get("runtime", prefix + "main")
        assert head["publicMembers"] == [m["function"] for m in metadata["methods"]]
        assert head["fallback"] == metadata.get("fallback")
        expected_names = {n for n in bb if n.startswith(prefix) and n != prefix + "$solcore$dispatch$main"}
        if set(aa) != expected_names:
            errors.append(f"{name} unpaired {set(aa)^expected_names}")
        classes = Counter()
        for n, a in aa.items():
            if n not in bb or a["kind"] != "body":
                errors.append(f'{name} {n} {a.get("reason", "missing body")}'); continue
            diff = body_diff(a, bb[n], ai, bi)
            if name == "single-init" and n == "main:main.Typed.constructor":
                ci, cb = index(json.loads((tmp / "typed-assignment.sail").read_bytes()), {}, "sail")
                explicit = body_diff(a, cb[n], ai, ci)
                assert explicit["class"] in ("equal", "normalized"), (n, explicit)
            if diff["class"] in ("equal", "normalized"):
                classes["agree"] += 1
                totals["bodies agree"] += 1
                continue
            why = known_body_difference(name, contract, n, diff, a, bb[n], ai, bi)
            if why is None:
                errors.append(f"{name} {n}: {diff['class']} at {diff.get('path')}")
            elif why != "field initializer omitted by pin":
                blocked[why] += 1
            classes[why or "unexpected"] += 1
        print(f"{name} {contract} bodies: {dict(classes)}")
        got = [r for r in rows if r["kind"] == "run"]
        pinned_runs = json.loads((tmp / (name + ".runs")).read_bytes())
        paired = [(i, v) for i, v in zip(inputs, pinned_runs, strict=True) if i["entry"].startswith(prefix)]
        assert len(got) == len(paired)
        for r, (i, b) in zip(got, paired, strict=True):
            entry = i["entry"]
            assert r["entry"] == entry
            a = translate(r["result"], ai, "native")
            is_init = name in ("wide", "scoped", "single-init") and entry.endswith(".constructor")
            expected = initialized_state(name, contract, b) if is_init else b
            if verdict(a, expected)["kind"] == "agree":
                totals["initializer states verified" if is_init else "executed observations agree"] += 1
                continue
            if entry == "main:main.Typed.constructor" and name in ("single-init", "typed-assignment"):
                control, = json.loads((tmp / "typed-assignment.runs").read_bytes())
                if a == control and a["status"] == "evaluatorRefusal" and '"literal outside a builtin integer type"' in a["reason"]:
                    blocked["nominal integer literal conversion"] += 1
                    continue
            if entry.endswith("constructor$start") or name == "copy-binding":
                for observation in (a, b):
                    assert observation["status"] == "evaluatorRefusal" and "objectLayoutUnavailable" in observation["reason"], observation
                blocked["object layout unavailable"] += 1
                continue
            if a["status"] == "evaluatorRefusal" and expected["status"] == "executed":
                reason = a["reason"]
                member = entry.removeprefix(prefix)
                needs_pair_size = (
                    name in ("erc20", "public") and member in {
                        "init", "owner.ref", "allowance.ref", "approve", "mint", "transferFrom", "run"}
                    or name == "wide" and member in {"tail.ref", "read", "constructor"}
                    or name == "scoped" and member == "constructor"
                )
                if (name == "ownable" and entry.endswith(".changeOwner") and '"operator method"' in reason) or (
                        needs_pair_size and '"method selection"' in reason):
                    blocked[reason] += 1
                    continue
            errors.append(f"{name} {entry}: {verdict(a, expected)}, native {a.get('reason')}, SAIL {b.get('reason')}")
        origins = [r for r in rows if r["kind"] == "origin"]
        expected_origins = {"wide": [1], "scoped": [0, 1, 2], "single-init": [0]}.get(name, [])
        assert [r["field"] for r in origins] == expected_origins
        assert all(r["name"] == "ContractFieldInitializer" for r in origins)
        assert len({r["root"] for r in origins}) == len(origins)
        declarations = []
        for r in origins:
            _, file, start, end = r["statement"]["sourceSpan"]
            assert file == "main.sol"
            declarations.append(path.read_bytes()[start:end].decode())
        by_contract = {"Wide": ["tail: word = 17"], "Scoped": ["first: word = later", "later: word = 17",
                       "called: word = seed()"], "DefaultInit": ["value: word = 17"],
                       "Shadow": ["value: word = seed()"], "Wrapped": ["value: uint256 = uint256(17)"]}
        if name == "single-init" and contract == "Typed":
            assert declarations == ["value: uint256 = 17"]
        else:
            assert declarations == by_contract.get(contract, [])
    if visited != set(corpus):
        errors.append(f"missing cases: {set(corpus)-visited}")
    expected_contracts = {
        (name, row["name"].removeprefix("main:main.")) for name in corpus
        if (metadata := tmp / (name + ".contracts")).is_file() and name not in ("private-main", "public-main")
        for row in json.loads(metadata.read_bytes())
    }
    assert contracts == expected_contracts, (contracts, expected_contracts)
    print("Checked:", dict(totals))
    print("Remaining:", dict(blocked))
    if strict and blocked:
        errors.append("Producer agreement incomplete")
    if errors:
        raise SystemExit("\n".join(errors))


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("--native", type=Path)
    p.add_argument("--sail", type=Path)
    p.add_argument("--require-agreement", action="store_true", help="also fail on the reported upstream differences and execution refusals")
    opts = p.parse_args()
    native = opts.native or HERE / ".lake/build/bin/memberCheck"
    sail = opts.sail or (HERE / ".lake/build/bin/memberSail")
    if not opts.native or not opts.sail:
        run(["lake", "build", "--wfail"], cwd=HERE)
    run(["lake", "env", "lean", "--run", str(HERE / "Strict.lean")], cwd=ROOT)
    with tempfile.TemporaryDirectory() as td:
        tmp = Path(td)
        request = tmp / "inputs.json"
        requests = [dict(label=n, path=str(path), runs=[full_input(i) for i in inputs])
                    for n, path, _, inputs in cases()]
        write_json(request, requests)
        with (tmp / "native.jsonl").open("w") as out:
            run([native, ROOT / "SolcoreSource/std", request], stdout=out)
        sail_cases(tmp, sail)
        check_word_storage(tmp, native, requests)
        results(tmp, tmp / "native.jsonl", opts.require_agreement)


if __name__ == "__main__":
    main()
