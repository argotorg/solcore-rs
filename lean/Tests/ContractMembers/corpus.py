"""Native/SAIL contract entries, arguments and initial EVM states.

SOLCORE_RS names the solcore-rs checkout; without it, the checkout is the directory two levels
above SOLCORE's directory.
"""

import os
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
RS = (Path(os.environ["SOLCORE_RS"]).resolve() if os.environ.get("SOLCORE_RS")
      else Path(os.environ["SOLCORE"]).resolve().parents[2])
LOAD = ROOT / "Solcore/Prove/Load/Test/fixtures"
# Copies of examples that solcore-rs keeps (Tests/Fixtures/MiniERC20/README.md).
ERC20 = ROOT / "Tests/Fixtures/MiniERC20"
RETURNING = ROOT / "Solcore/Prove/Load/Test/fixtures/returning"


def word(n):
    return {"word": {"value": n}}


def nominal(name, n):
    return {"ctor": {"typeName": "std:std." + name, "name": name, "args": [word(n)]}}


def invoke(name, *args, caller=11, storage=(), value=0):
    return {"entry": "main:main." + name, "args": list(args),
            "initial": {"storage": [[72, 19], *storage], "transient": [[7, 8]],
                        "memorySize": 96, "memory": [[95, 230]],
                        "call": {"caller": caller, "callvalue": value}}}


def erc20():
    # keccak(wordBytes(4) ++ wordBytes(11)); and the allowance slot of 11 and 33.
    balance = 8510468079802029837089510780129620997311661672905898905991234280475039549316
    allowance = 29186594962473382617628168553442450627588328046433464288129138862580732373689
    def call(name, *args, **state):
        return invoke("MiniERC20." + name, *args, **state)
    src, dst, amt = nominal("address", 11), nominal("address", 22), nominal("uint256", 4)
    return [call("constructor"), call("init"), call("owner.ref"), call("allowance.ref"),
            call("approve", dst, amt), call("mint", amt, storage=[[1, 11]]),
            call("transferFrom", src, dst, amt, storage=[[balance, 8]]),
            call("transferFrom", src, dst, amt, caller=33, storage=[[balance, 8], [allowance, 6]]),
            call("transferFrom", src, dst, amt), call("run"),
            call("$solcore$constructor$copy_arguments_for_constructor"), call("$solcore$constructor$start")]


def cases():
    cases = [
        ("ownable", RS / "tests/e2e/ownable/main.sol", LOAD / "ownable.sail.json",
         [invoke("Ownable.constructor"), invoke("Ownable.$solcore$constructor$start"), invoke("Ownable.owner.ref"), invoke("Ownable.getOwner", storage=[[0, 11]]),
          invoke("Ownable.changeOwner", nominal("address", 22), storage=[[0, 11]]),
          invoke("Ownable.changeOwner", nominal("address", 22), storage=[[0, 99]])]),
        ("erc20", ERC20 / "erc20/main.sol", LOAD / "128minierc20.sail.json", erc20()),
        ("public", ERC20 / "erc20-public/main.sol", ERC20 / "erc20-public/main.sail.json", erc20()),
        ("returning", RETURNING / "main.sol", RETURNING / "main.sail.json",
         [invoke("Returning.constructor"), invoke("Returning.fallback"),
          invoke("Returning.$solcore$constructor$copy_arguments_for_constructor"), invoke("Returning.$solcore$constructor$start")])]
    local = {
        "wide": [invoke("Wide.tail.ref"), invoke("Wide.constructor"), invoke("Wide.read", storage=[[2, 123]])],
        "scoped": [invoke("Scoped.constructor", word(41), word(83), storage=[[1, 49]])],
        "single-init": [invoke("DefaultInit.constructor"), invoke("Shadow.constructor", word(83)),
                        invoke("Typed.constructor"), invoke("Wrapped.constructor")],
        "mapping": [invoke("ByKey.handle"), invoke("ByKey.setAndRead", word(7), word(19))],
        "typed-assignment": [invoke("Typed.constructor")],
        "copy-binding": [invoke("C.$solcore$constructor$copy_arguments_for_constructor")],
        "ctor-args": [invoke("Args.constructor", word(3), word(4), word(5))],
        "forward": [invoke("Forward.main"), invoke("Forward.visible")],
        "mapping-alias": [], "whole-mapping": [], "missing": [], "private-main": [],
        "public-main": [], "constructor-capture": []}
    return cases + [(n, HERE / "fixtures" / (n + ".sol"), None, inputs) for n, inputs in local.items()]
