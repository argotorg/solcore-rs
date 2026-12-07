"""Select leading directives, resolve them with the upstream parser, compile the chosen deployer."""
import re
import shutil
import tempfile
import os
from functools import lru_cache
from pathlib import Path
import subprocess

import json

from corpus import ROOT, WORK, compiler

TOKEN = re.compile(r'//[^\n]*|/\*[\s\S]*?\*/|"(?:\\.|[^"\\])*"|[\w$]+|[^\s]')
DIRECTIVE = re.compile(r"^(?://|/\*)\s*#\[")


def groups(source):
    tokens = list(TOKEN.finditer(source))
    comments, groups = [], []
    contract, depth = None, 0
    for i, token in enumerate(tokens):
        text = token[0]
        if text.startswith(("//", "/*")):
            if DIRECTIVE.match(text):
                comments.append(text)
            continue
        if text == "contract":
            contract = tokens[i + 1][0]
        if comments:
            if text not in ("contract", "function") or contract is None:
                raise ValueError(f"unexpected directive owner at {token.start()}: {text}")
            groups.append((contract, tokens[i + 1][0] if text == "function" else None, comments))
            comments = []
        depth += int(text == "{") - int(text == "}")
        if depth == 0 and text == "}":
            contract = None
    if comments or not groups or len({g[0] for g in groups}) != 1:
        raise ValueError("expected directives for one contract")
    return groups


def build_resolver():
    dest = WORK / "resolver"
    dest.mkdir(parents=True, exist_ok=True)
    # This upstream crate uses only std. Its sources and all compiler artifacts stay read-only.
    src = compiler().parents[2] / "crates/test-directives/src/lib.rs"
    with tempfile.TemporaryDirectory(dir=dest) as tmp:
        lib = Path(tmp) / "libdirectives.rlib"
        exe = Path(tmp) / "vectors"
        subprocess.run(["rustc", "--edition=2024", "--crate-name", "directives", "--crate-type=rlib", src, "-o", lib], check=True)
        subprocess.run(["rustc", "--edition=2024", ROOT / "scripts/evaluator/directives.rs", "--extern",
                        f"directives={lib}", "-o", exe], check=True)
        exe.replace(dest / "vectors")


def shapes(params):
    def shape(param):
        ty = param["type"]
        if ty == "tuple":
            parts = param["components"]
            return " ".join([f"tuple:{len(parts)}", *map(shape, parts)])
        return {"word": "word", "uint": "word", "uint256": "word", "()": "unit"}.get(ty, ty)
    return " ".join([str(len(params)), *map(shape, params)])


def abi_type(param):
    if param["type"] == "tuple":
        return "(" + ",".join(map(abi_type, param["components"])) + ")"
    return param["type"]


@lru_cache(None)
def selector(signature):
    cast = os.environ.get("CAST", Path.home() / ".foundry/bin/cast")
    return subprocess.check_output([cast, "sig", signature], text=True).strip()


def resolve(args, comments):
    return subprocess.run([WORK / "resolver/vectors", *args], input="\0".join(comments),
                          text=True, capture_output=True, check=True).stdout.splitlines()


def compile_case(source):
    dest = WORK / source.parent.name
    owners = groups(source.read_text())
    contract = owners[0][0]
    main = json.loads((dest / "main.sail.json").read_bytes())
    info, = [c for c in main["contracts"] if c["name"].split(".")[-1] == contract]
    with tempfile.TemporaryDirectory(dir=dest) as tmp:
        yul = Path(tmp) / "contract.yul"
        subprocess.run([compiler(), source, "--std-root", compiler().parents[2] / "std", "--abi", "--emit-yul-object", contract + "Deploy",
                        "--emit-yul=contract.yul", "-o", tmp], capture_output=True, check=True)
        solc = shutil.which("solc") or "/opt/homebrew/bin/solc"
        out = subprocess.run([solc, "--strict-assembly", "--optimize", "--evm-version", "osaka", "--bin", yul],
                             capture_output=True, text=True, check=True).stdout
        bytecode, = re.findall(r"^([0-9a-fA-F]+)$", out, re.M)
        abi = json.loads((Path(tmp) / (contract + ".abi")).read_bytes())
    steps = []
    deploy = ["deploy", "0x", "0x0", "success", "*"]
    for _, method, comments in owners:
        if method is None:
            lines = resolve(["scenario", contract], comments)
            deploy = lines.pop(0).split()
            for line in lines:
                *fields, label = line.split()
                steps.append(fields + [bytes.fromhex(label[2:]).decode()])
        else:
            fn, = [f for f in abi if f["type"] == "function" and f["name"] == method]
            signature = method + "(" + ",".join(map(abi_type, fn["inputs"])) + ")"
            lines = resolve(["method", signature, selector(signature), shapes(fn["inputs"]), shapes(fn["outputs"])], comments)
            steps.extend(line.split() + [signature] for line in lines)
    if deploy[3] == "success":
        known = {r["selector"] for r in info["methods"]}
        unknown = next(f"0x{n:08x}" for n in range(0xdeadbeef, 2**32) if f"0x{n:08x}" not in known)
        paid_data = next((step[1] for step in steps if step[1][:10] in known), unknown)
        steps.extend([["probe", "0x01", "0x0", "*", "*", "short"],
                      ["probe", unknown, "0x0", "*", "*", "unknown"],
                      ["probe", paid_data, "0x1", "*", "*", "nonzero value"]])
    return {"contract": info["name"], "fields": len(info["fields"]), "bytecode": "0x" + bytecode,
            "raw": owners[0][1] is None, "deploy": deploy, "steps": steps}
