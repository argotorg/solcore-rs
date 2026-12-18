#!/usr/bin/env python3
"""Check the SAIL writer's evidence even for bodies its reader cannot execute."""
import json
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
RS = Path(os.environ.get("SOLCORE_RS") or ROOT.parent).resolve()
COMPILER = Path(os.environ.get("SOLCORE") or RS / "target/debug/solcore").resolve()


def check(case, doc):
    functions = {row["name"]: row for row in doc["functions"]}
    impls = {row["name"]: row for row in doc["impls"]}

    def call(name):
        return functions[name]["body"][-1]["value"]["callee"]

    def instance(name, types=(), children=()):
        return {"impl": name, "tyArgs": [{"builtin": t} for t in types], "sub": list(children)}

    main = "main:main."
    given = {"given": 0}
    projected = {"super": {"of": given, "index": 0}}
    if case == "where":
        p = instance(main + "impl#P<word,bool>")
        flag = instance(main + "impl#Flag<bool>")
        assert call(main + "entry")["evidence"] == instance(main + "impl#Q<$0>", ["word", "bool"], [p, flag])
        assert call(main + "impl#Q<$0>.chosen")["evidence"] == {"given": 1}
    elif case == "numbered":
        first = main + "impl#Val<T>"
        second = first + "#1"
        assert [i["name"] for i in doc["impls"]] == [first, second]
        assert first + ".val" in functions and second + ".val" in functions
        assert call(main + "main")["evidence"] == instance(second)
    elif case == "duplicate":
        tag = instance(main + "impl#Tag<word>")
        assert call(main + "entry")["evidence"] == [tag, tag]
        assert call(main + "via")["evidence"] == given
    elif case == "own":
        entry = call(main + "entry")
        assert entry["evidence"] == instance(main + "impl#Probe<bool>")
        assert entry["own"] == [instance(main + "impl#Tag<word>"), instance(main + "impl#Flag<word>")]
        assert call(main + "impl#Probe<bool>.probe")["evidence"] == given
    elif case == "ordered":
        assert impls[main + "impl#Probe<$0>"]["supers"] == [projected]
        assert call(main + "need")["evidence"] == projected
        assert call(main + "entry")["evidence"]["sub"] == [instance(main + "impl#Leaf<word>")]
    elif case == "extension":
        assert impls["main:base.impl#Probe<$0>"]["supers"] == [given]
        assert call(main + "entry")["evidence"]["sub"] == [instance(main + "impl#Flag<Box>")]
        assert call("main:base.impl#Probe<$0>.probe")["evidence"] == given
    elif case == "header-where":
        p = instance(main + "impl#P<word,bool>")
        assert impls[main + "impl#Probe<word>"]["supers"] == [given]
        assert call(main + "entry")["evidence"]["sub"] == [instance(main + "impl#Flag<$0>", ["word", "bool"], [p])]
    elif case == "late":
        p = instance(main + "impl#P<$0,$1>", ["word", "bool"])
        fixed = instance(main + "impl#Fix<word,bool>")
        assert call(main + "entry")["evidence"] == [instance(main + "impl#Q<$0>", ["word", "bool"], [p, fixed])]
    elif case == "head":
        pair = instance(main + "impl#Shape<Pair>")
        box = {"impl": main + "impl#Shape<Box($0)>", "tyArgs": [{"var": 0}], "sub": [given]}
        assert call(main + "impl#Shape<Pair>.wide")["evidence"] == {"super": {"of": pair, "index": 0}}
        assert call(main + "impl#Shape<Pair>.even")["evidence"] == {"super": {"of": {"super": {"of": pair, "index": 0}}, "index": 0}}
        assert call(main + "impl#Shape<Box($0)>.wide")["evidence"] == {"super": {"of": box, "index": 0}}
        assert call(main + "impl#Mark<$0>.marked")["evidence"] == given
    elif case == "flag":
        assert call(main + "entry")["evidence"]["sub"] == [instance(main + "impl#Flag<word>")]
    elif case == "reexport":
        assert call(main + "entry")["evidence"] == instance("main:defs.impl#Flag<Box>")
    elif case == "default":
        assert call(main + "wordBox")["evidence"] == instance(main + "impl#T<Box($0)>", ["word"], [instance(main + "impl#Q<word>")])
        assert call(main + "plain")["evidence"] == instance(main + "impl#T<$0>", ["bool"])
    else:
        raise ValueError(f"no row assertions for {case}")


def main():
    refusals = {"no-pragma": "SC0214", "ambiguous": "SC0208", "unconstrained": "SC0208", "default-fail": "SC0207", "open-default": "SC0207",
                "unused": "SC0126", "superclass-default": "SC0248"}
    for source in sorted((HERE / "fixtures").iterdir()):
        with tempfile.TemporaryDirectory() as docs:
            writer = subprocess.run([COMPILER, "--std-root", ROOT / "SolcoreSource/std", "--emit-sail",
                                     "-o", docs, source / "main.sol"], cwd=source, capture_output=True, text=True)
            if source.name in refusals:
                assert writer.returncode != 0 and refusals[source.name] in writer.stderr, writer.stderr
            else:
                if writer.returncode:
                    raise RuntimeError(writer.stderr)
                check(source.name, json.loads((Path(docs) / "main.sail.json").read_bytes()))
        print(source.name, flush=True)


if __name__ == "__main__":
    main()
