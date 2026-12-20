"""Compare native declaration plans with the SAIL writer's documents.

Both sides read std/ in the repository root.
Set SOLCORE to override target/debug/solcore in the repository root.
"""

import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory


ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
from standard_sources import standard_paths

SOLCORE = Path(os.environ.get("SOLCORE") or ROOT.parent / "target/debug/solcore").resolve()
STD = ROOT.parent / "std"
GOLDENS = ROOT.parent / "crates/driver/tests/fixtures/sail"
EXAMPLES = ROOT.parent / "examples"
RETURNING = ROOT.parent / "crates/driver/tests/fixtures/sail/returning/main.sol"


def same(label, actual, expected):
    if actual != expected:
        raise AssertionError(f"{label}\nnative: {actual!r}\nSAIL:   {expected!r}")


def source_hash(doc, source):
    digest = hashlib.sha256(source.read_bytes()).hexdigest()
    record = next(s for s in doc["sources"] if s["path"] == source.name)
    same(source, digest, record["hash"])


def check_derivations(doc):
    def walk(value):
        if isinstance(value, dict):
            yield value
            for child in value.values():
                yield from walk(child)
        elif isinstance(value, list):
            for child in value:
                yield from walk(child)

    # Generic is serialized as ordinary definitions. The other ADT
    # derivations have evidence tags or explicit derive targets.
    same("explicit derive attributes", [a["name"] for a in doc["adts"] if a["derives"]], [])
    others = [n["derived"] for n in walk(doc) if "derived" in n]
    same("other selected derivations", others, [])


def check_contract(row, doc, source):
    source_hash(doc, source)
    check_derivations(doc)
    for section in ("adts", "impls", "functions", "contracts"):
        native = [(name, origin) for kind, name, origin in row["declarations"] if kind == section]
        sail = [(item["name"], item.get("origin")) for item in doc[section]]
        same(f'{row["case"]} {section}', native, sail)
    contract, = doc["contracts"]
    same("entry links", row["entries"],
         {k: contract[k] for k in ("constructor", "deploy", "runtime", "fallback") if k in contract})
    # The contract row links a generated dispatch. A written runtime is an
    # ordinary function in this document and has no such link.
    same("effective runtime", row["effectiveRuntime"], contract.get("runtime", contract["name"] + ".main"))
    methods = contract["methods"]
    same("runtime methods", [(name, payable) for name, _, payable in row["methods"]],
         [(m["function"], m["payable"]) for m in methods])
    same("name types", [adt for _, adt, _ in row["methods"]],
         [i["head"]["main"]["adt"] for i in doc["impls"]])
    functions = {f["name"]: f for f in doc["functions"]}
    sig_strings = []
    for i in doc["impls"]:
        method, = i["methods"]
        body, = functions[method["function"]]["body"]
        sig_strings.append([i["name"], i["head"]["main"]["adt"], method["function"], body["value"]["value"]])
    same("SigString heads and method names", row["sigStrings"], sig_strings)
    fields = contract["fields"]
    def source_type(ty):
        if "adt" in ty:
            return [ty["adt"].split(".")[-1], [source_type(arg) for arg in ty["args"]]]
        return [ty["builtin"], []]

    same("field order", [name for name, _, _ in row["fields"]], [f["ref"] for f in fields])
    for i, (name, field, preceding) in enumerate(row["fields"]):
        expected = [f["ty"] for f in fields[:i]]
        same(name, field, source_type(fields[i]["ty"]))
        same(name, preceding, [source_type(t) for t in expected])
        slot = functions[name]["body"][0]["value"]["args"][0]
        same(name, [slot["callee"]["trait"], slot["callee"]["method"]], ["std:std.StorageSize", "size"])
        offset = {"builtin": "unit"}
        for ty in reversed(expected):
            offset = {"pair": [ty, offset]}
        same(name, slot["args"][0]["ty"], {"adt": "std:std.Proxy", "args": [offset]})
    print(f'{row["case"]}: declaration order, origins, dispatch rows and field prefixes match')


def term(node, pattern):
    """Read the writer's two encodings of a typed constructor tree."""
    ty = node["ty"]
    if node["k"] in ("var", "local"):
        same("field occurrence", node["k"], "var" if pattern else "local")
        same("field name", node["name"], f'f{node["local"]}')
        return [node["local"], ty, []]
    args = node.get("args", [])
    if node["k"] == "call":
        same("constructor application", pattern, False)
        node = node["callee"]
        same("callee type", node["ty"], {"fn": {"params": [a["ty"] for a in args], "ret": ty}})
    if node["k"] == "ctor":
        tag = [node["adt"], node["index"]]
    else:
        same("builtin constructor", node["k"], "builtinCtor")
        tag = node["name"]
    return [tag, ty, [term(a, pattern) for a in args]]


def check_generic(plans, doc):
    entries = [i for i in doc["impls"] if i.get("origin", {}).get("generated", {}).get("kind") == "DerivedGeneric"]
    funcs = [f for f in doc["functions"] if f.get("origin", {}).get("generated", {}).get("kind") == "DerivedGeneric"]
    same("instance order", [p["name"] for p in plans if "trait" in p], [i["name"] for i in entries])
    same("method order", [p["name"] for p in plans if "arms" in p], [f["name"] for f in funcs])
    by_name = {p["name"]: p for p in plans}
    for i in entries:
        p = by_name[i["name"]]
        same(p["name"], [p["trait"], p["main"], [p["rep"]]],
             [i["head"]["trait"], i["head"]["main"], i["head"]["args"]])
        same(p["name"], [p["origin"], p["typeParams"], [], [], False],
             [i["origin"], i["typeParams"], i["preds"], i["supers"], i["default"]])
        same(p["name"], i["methods"], [{"method": s, "function": p["name"] + "." + s} for s in ("from", "to")])
    for f in funcs:
        p = by_name[f["name"]]
        impl = by_name[f["name"].rsplit(".", 1)[0]]
        same(p["name"], [p["origin"], impl["typeParams"], [], [{"name": "x", "ty": p["param"], "comptime": False}], p["ret"]],
             [f["origin"], f["typeParams"], f["preds"], f["params"], f["ret"]])
        match, = f["body"]
        same(p["name"], [match["k"], match["scrutinees"]],
             ["match", [{"k": "param", "index": 0, "name": "x", "ty": p["param"]}]])
        arms = []
        for arm in match["arms"]:
            pattern, = arm["pats"]
            result, = arm["body"]
            same("return arm", result["k"], "return")
            arms.append([term(pattern, True), term(result["value"], False)])
        same(p["name"], p["arms"], arms)
    print("dispatch: Generic heads and both typed match bodies match for Contract, Method and Fallback")


def emit_main(source):
    with TemporaryDirectory() as scratch:
        subprocess.run([SOLCORE, "--std-root", STD, "--emit-sail", "-o", scratch, source],
                       check=True, cwd=scratch)
        return json.loads((Path(scratch) / "main.sail.json").read_bytes())


def check_local_data():
    corpus = ROOT / "Tests/ProducerComparison/corpus"
    fixtures = ROOT / "Tests/Prepared/fixtures/contract-data"
    prefix = "main:main."
    word = {"builtin": "word"}
    t = {"var": 0}

    def walk(value):
        if isinstance(value, dict):
            yield value
            for child in value.values():
                yield from walk(child)
        elif isinstance(value, list):
            for child in value:
                yield from walk(child)

    def substitute(value, args):
        if isinstance(value, list):
            return [substitute(x, args) for x in value]
        if isinstance(value, dict):
            if "var" in value:
                return args[value["var"]]
            return {k: substitute(x, args) for k, x in value.items()}
        return value

    def read(source):
        doc = emit_main(source)
        source_hash(doc, source)
        return doc

    def applications(source, counts):
        doc = read(source)
        adts = {a["name"]: a["typeParams"] for a in doc["adts"]}
        functions = {f["name"]: f for f in doc["functions"]}
        found = {}
        for definition in doc["adts"] + doc["functions"]:
            owner = definition["name"].removeprefix(prefix)
            for node in walk(definition):
                if node.get("k") == "fn" and node["name"] in functions:
                    callee = functions[node["name"]]
                    args = node["tyArgs"]
                    expected = [{"var": i} for i in range(len(callee["typeParams"]))]
                    if owner == "C.fromWord" and node["name"] == prefix + "C.make":
                        expected = [word]
                    same(owner + " arguments", args, expected)
                    signature = {"params": [p["ty"] for p in callee["params"]], "ret": callee["ret"]}
                    same(owner + " reference", node["ty"]["fn"], substitute(signature, args))
                if "k" in node or node.get("adt") not in adts:
                    continue
                found[owner] = found.get(owner, 0) + 1
                params = adts[node["adt"]]
                same(owner + " arity", len(node["args"]), len(params))
                if node["adt"].startswith(prefix + "Plain."):
                    same(owner, node["args"], [word])
                elif node["adt"].startswith(prefix + "Both."):
                    same(owner, params, ["t", "u", "a"])
                    same(owner, node["args"], [t, {"var": 1}, {"var": 2}])
                elif owner != "C.fromWord":
                    same(owner + " captured parameter", node["args"][:1], [t])
                    name = node["adt"].removeprefix(prefix)
                    if name == "C.Holder":
                        payload = {"adt": prefix + "C.Chain", "args": [t]} if owner in ("C.Chain", "C.isEnd") else word
                        same(owner, node["args"], [t, payload])
                    elif name in ("Box.Opt", "Box.Option"):
                        same(owner, node["args"], [t, word])
                    elif name in ("C.Ptr", "C.P"):
                        # The argument grows at the local slot behind Ptr and at
                        # the captured slot behind P. At the call u is word.
                        arg = word if owner == "C.main" else {"var": 1} if name == "C.Ptr" else t
                        nested = {"adt": prefix + "C.A", "args": [t, {"pair": [arg, word]}]}
                        same(owner, node["args"], [t, nested])
                    elif name == "C.A" and owner != "C.A" and "pair" not in node["args"][1]:
                        same(owner, node["args"], [t, word])
        same(str(source), found, counts)
        return doc, functions

    local = {"C.Chain": 2, "C.make": 3}
    doc, _ = applications(corpus / "local-data/main.sol", local)
    holder, chain = doc["adts"]
    same("captured parameters", holder["typeParams"], ["t", "a"])
    same("stored parameter", holder["ctors"][0]["fields"], [t])
    same("recursive field", chain["ctors"][1]["fields"],
         [{"adt": holder["name"], "args": [t, {"adt": chain["name"], "args": [t]}]}])
    for name, counts in {
        "contract_local_captured_parameter": {"C.Chain": 2, "C.use": 1, "C.main": 2},
        "contract_local_growing_behind_pointer": {"C.A": 2, "C.use": 1, "C.main": 9},
        "contract_local_growing_captured": {"C.A": 2, "C.use": 1, "C.main": 2},
        "contract_local_own_parameter": {"Box.get": 4, "Box.main": 3},
        "nested_generic_adt_constructor": {"Box.mk": 3},
    }.items():
        kind = "hir-ty/tests/fixtures/ok/typeck" if name.startswith("nested") else "hull/tests/fixtures/layouts"
        source = ROOT.parent / "crates" / kind / name / "main.sol"
        _, functions = applications(source, counts)
        if name == "contract_local_growing_behind_pointer":
            call = functions[prefix + "C.main"]["body"][0]["e"]
            result = {"adt": prefix + "C.A", "args": [t, word]}
            same("applied constructor", call["args"][0]["ty"], result)
            same("constructor result", call["args"][0]["callee"]["ty"]["fn"]["ret"], result)
    calls = {**local, "C.twice": 3, "C.fromWord": 3}
    for name, counts in [("applications", calls), ("both", {**calls, "C.isEnd": 6, "Both.first": 2, "Plain.make": 3})]:
        _, functions = applications(fixtures / name / "main.sol", counts)
        binding, = functions[prefix + "C.fromWord"]["body"]
        call = binding["init"]
        same("instantiated result", call["callee"]["ty"]["fn"]["ret"],
             {"adt": holder["name"], "args": [word, word]})
        for term in (binding, call):
            same("enclosing result", term["ty"], {"adt": holder["name"], "args": [t, word]})

    reason = "a field of a contract with type parameters"
    for case, omitted in {
        "access": ["get", "put", "constructor"], "shadow": [], "alias": [],
        "typed": ["get", "put", "getY", "putY"], "legacy": ["get", "put", "getY", "putY"],
    }.items():
        doc = read(fixtures / case / "main.sol")
        contract, = doc["contracts"]
        name = prefix + "C."
        same(case, contract, {"name": prefix + "C", "refused": reason, "constructor": name + "constructor",
                              "deploy": name + "$solcore$constructor$start", "methods": []})
        functions = doc["functions"]
        same(case + " helpers", [f["name"] for f in functions if f["name"].endswith((".ref", ".load", ".store"))], [])
        same(case + " omitted", {f["name"]: f.get("refused") for f in functions if "body" not in f},
             {name + member: reason for member in omitted})
        same(case + " conflicting bodies", [f["name"] for f in functions if "refused" in f and "body" in f], [])
    for case in ("closed", "plain", "module"):
        doc = read(fixtures / case / "main.sol")
        contract, = doc["contracts"]
        refs = {field["ref"] for field in contract["fields"]}
        same(case + " closed layout", "typeParams" in contract or "refused" in contract, False)
        same(case + " helpers", {f["name"]: f["typeParams"] for f in doc["functions"] if f["name"] in refs},
             {name: [] for name in refs})
        for node in walk(doc):
            if node.get("k") == "fn" and node["name"] in refs:
                same(case + " helper call", node["tyArgs"], [])


def check_source_rules():
    corpus = ROOT / "Tests/ProducerComparison/corpus"
    source = lambda case: corpus / case / "main.sol"
    expected = {"child-module": ["SC0128"], "qualifier-local": ["SC0121"],
                "qualifier-selected": ["SC0121"], "field-alias": ["SC0216", "SC0243"],
                "encoder-overlap": ["SC0218"], "decoder-overlap": ["SC0218", "SC0218"],
                "layout-overlap": ["SC0218"], "source-checks/foreign-mapping": ["SC0201"]}
    refusals = [(source(k), codes) for k, codes in expected.items()]
    layouts = ROOT.parent / "crates/hull/tests/fixtures/layouts"
    refusals += [(path, ["SC0261"]) for path in (ROOT / "Tests/Fixtures/RecursiveLayouts/base.sol",
                                                 layouts / "recursive_construction/main.sol",
                                                 layouts / "recursive_field_match/main.sol")]
    for path, codes in refusals:
        with TemporaryDirectory() as scratch:
            p = subprocess.run([SOLCORE, "--std-root", STD, "--color", "never", "--emit-sail", "-o",
                                scratch, path], capture_output=True, text=True, cwd=scratch)
            if not p.returncode or list(Path(scratch).glob("*.sail.json")):
                raise AssertionError(f"{path} must fail before publication")
            same(str(path), re.findall(r"error\[(SC\d{4})\]", p.stderr), codes)
    with TemporaryDirectory() as scratch:
        tuples = ROOT / "Tests/Dispatch/fixtures/tuples/main.sol"
        diagnostic = subprocess.run([SOLCORE, "--std-root", STD, "--color", "never", "--emit-sail",
                                     "-o", scratch, tuples], capture_output=True, text=True, cwd=scratch)
        missing = "bytes4 (its defining module must import `Generic` from std.Generic and `ABIDeriving` from std.ABIGeneric)"
        same("lookalike ABI parameter and method", diagnostic.stderr.count(missing), 2)
    keep = next(f for f in emit_main(source("local-alias"))["functions"] if f["name"].endswith(".keep"))
    same("alias argument and result", [keep["params"][0]["ty"], keep["ret"]], [{"var": 0}] * 2)
    own = emit_main(source("own-generic"))
    same("user Generic", [i["name"] for i in own["impls"]], ["main:main.impl#Generic<E,word>"])
    for case in ("hidden-encoder", "renamed-marker", "renamed-markers"):
        doc = emit_main(source(case))
        families = ["Generic", "AbiAttribs", "AbiEncode", "AbiDecode"]
        if case != "renamed-markers":
            families.append("MethodFields")
        prefix = "main:main.E.impl#"
        same(case, [i["name"] for i in doc["impls"]], [prefix + n for n in families])
        methods = {f["name"] for f in doc["functions"] if "body" in f}
        for method in ("Generic.from", "Generic.to", "AbiAttribs.isStatic", "AbiAttribs.headSize",
                       "AbiEncode.encodeInto", "AbiDecode.decode"):
            if prefix + method not in methods:
                raise AssertionError(f"{case} lacks {method}")


def main():
    run = subprocess.run(["lake", "env", "lean", "--run", "Tests/Prepared/Main.lean"],
                         cwd=ROOT, text=True, stdout=subprocess.PIPE)
    if run.returncode:
        raise SystemExit(run.stdout or run.returncode)
    rows = [json.loads(line) for line in run.stdout.splitlines()]
    docs = {
        "erc20": (GOLDENS / "128minierc20.sail.json", EXAMPLES / "erc20/src/main.sol"),
        "public": (EXAMPLES / "erc20-public/proofs/.solcore/Sol/main.sail.json", EXAMPLES / "erc20-public/src/main.sol"),
        "ownable": (GOLDENS / "ownable.sail.json", ROOT.parent / "tests/e2e/ownable/main.sol"),
        "returning": (GOLDENS / "returning/main.sail.json", RETURNING),
    }
    for name, (doc, source) in docs.items():
        row, = [r for r in rows if r["case"] == name]
        check_contract(row, json.loads(doc.read_bytes()), source)
        check_contract(row, emit_main(source), source)
    for name in ("asm-scope", "asm-string-escapes", "ignored-call-effects", "proxy-variant"):
        source = ROOT.parent / "tests/e2e" / name / "main.sol"
        doc = emit_main(source)
        same(f"{name} missing bodies", [f["name"] for f in doc["functions"] if "body" not in f], [])
        row, = [r for r in rows if r["case"] == name]
        check_contract(row, doc, source)
    with TemporaryDirectory() as scratch:
        (Path(scratch) / "main.sol").write_text("pragma solcore;\n")
        subprocess.run([SOLCORE, "--std-root", STD, "--emit-sail", "-o", scratch, "main.sol"],
                       check=True, cwd=scratch)
        std = json.loads((Path(scratch) / "std.sail.json").read_bytes())
    same("std sources", sorted((s["path"], s["hash"]) for s in std["sources"]),
         [(name, hashlib.sha256((STD / name).read_bytes()).hexdigest()) for name in standard_paths(STD)])
    unit_size = next(f for f in std["functions"] if f["name"] == "std:std.impl#StorageSize<()>.size")
    same("first field slot", unit_size["body"],
         [{"k": "return", "value": {"k": "lit", "int": "0", "ty": {"builtin": "word"}}}])
    check_local_data()
    check_source_rules()
    check_derivations(std)
    check_generic([r for r in rows if r["case"] == "dispatch"], std)
    print("field initializer order and scope, mapping guard and runtime conflict locations passed")
    print("scope, manual conflict, variant arms, member resolution and wide prefix passed")


if __name__ == "__main__":
    main()
