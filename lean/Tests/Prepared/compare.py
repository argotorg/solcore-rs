"""Compare native declaration plans with the SAIL writer's documents.

Both sides read the std in SolcoreSource/std; the compiler writes its std document from it.
Set SOLCORE to the compiler. SOLCORE_RS names the solcore-rs checkout; without it, the
checkout is the directory two levels above SOLCORE's directory.
"""

import hashlib
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


ROOT = Path(__file__).resolve().parents[2]
SOLCORE = Path(os.environ["SOLCORE"]).resolve()
RS = Path(os.environ["SOLCORE_RS"]).resolve() if os.environ.get("SOLCORE_RS") else SOLCORE.parents[2]
STD = ROOT / "SolcoreSource/std"
LOAD = ROOT / "Solcore/Prove/Load/Test/fixtures"
RETURNING = ROOT / "Solcore/Prove/Load/Test/fixtures/returning"
# Copies of examples that solcore-rs keeps (Tests/Fixtures/MiniERC20/README.md).
ERC20 = ROOT / "Tests/Fixtures/MiniERC20"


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
    holder = emit_main(ROOT / "Tests/ProducerComparison/corpus/local-data/main.sol")["adts"][0]
    same("captured parameters", holder["typeParams"], ["t", "a"])
    same("stored parameter", holder["ctors"][0]["fields"], [{"var": 0}])


def main():
    run = subprocess.run(["lake", "env", "lean", "--run", "Tests/Prepared/Main.lean", str(RS), str(STD)],
                         cwd=ROOT, text=True, stdout=subprocess.PIPE)
    if run.returncode:
        raise SystemExit(run.stdout or run.returncode)
    rows = [json.loads(line) for line in run.stdout.splitlines()]
    docs = {
        "erc20": (LOAD / "128minierc20.sail.json", ERC20 / "erc20/main.sol"),
        "public": (ERC20 / "erc20-public/main.sail.json", ERC20 / "erc20-public/main.sol"),
        "ownable": (LOAD / "ownable.sail.json", RS / "tests/e2e/ownable/main.sol"),
        "returning": (RETURNING / "main.sail.json", RETURNING / "main.sol"),
    }
    for name, (doc, source) in docs.items():
        row, = [r for r in rows if r["case"] == name]
        check_contract(row, json.loads(doc.read_bytes()), source)
        check_contract(row, emit_main(source), source)
    for name in ("asm-scope", "asm-string-escapes", "ignored-call-effects", "proxy-variant"):
        source = RS / "tests/e2e" / name / "main.sol"
        doc = emit_main(source)
        same(f"{name} missing bodies", [f["name"] for f in doc["functions"] if "body" not in f], [])
        row, = [r for r in rows if r["case"] == name]
        check_contract(row, doc, source)
    with TemporaryDirectory() as scratch:
        (Path(scratch) / "main.sol").write_text("pragma solcore;\n")
        subprocess.run([SOLCORE, "--std-root", STD, "--emit-sail", "-o", scratch, "main.sol"],
                       check=True, cwd=scratch)
        std = json.loads((Path(scratch) / "std.sail.json").read_bytes())
    for name in ("dispatch.sol", "Generic.sol", "std.sol"):
        source_hash(std, STD / name)
    unit_size = next(f for f in std["functions"] if f["name"] == "std:std.impl#StorageSize<()>.size")
    same("first field slot", unit_size["body"],
         [{"k": "return", "value": {"k": "lit", "int": "0", "ty": {"builtin": "word"}}}])
    check_local_data()
    check_derivations(std)
    check_generic([r for r in rows if r["case"] == "dispatch"], std)
    print("field initializer order and scope, mapping guard and runtime conflict locations passed")
    print("scope, manual conflict, variant arms, member resolution and wide prefix passed")


if __name__ == "__main__":
    main()
