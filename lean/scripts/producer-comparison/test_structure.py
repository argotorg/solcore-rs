"""Controls for identity, node order, payloads and ordered evidence."""
import sys
import unittest
from copy import deepcopy
sys.dont_write_bytecode = True
from structure import body_diff, function_arities, impl_type, index
from run import verdict


def body(owner, target):
    def occ(i):
        return {"occurrence": {"index": i, "owner": {"declId": owner}}}
    nodes = [
        {"statement": {"node": {"id": occ(0), "form": {"returnStmt": {"value": occ(1)}}}}},
        {"expression": {"node": {"id": occ(1), "form": {"reference": {"declaration": {"declId": target}}}}}},
    ]
    return {"owner": {"declId": owner}, "source": {"owner": {"declId": owner}, "inputs": [], "roots": [occ(0)], "nodes": nodes},
            "name": "main:main.f", "type": "word", "resultType": "word", "returnComptime": False,
            "requirements": ["first", "second"]}


class Structure(unittest.TestCase):
    def setUp(self):
        self.a, self.b = body("main:l#1", "main:r#1"), body("main:main#0", "main:main#1")
        self.ai = {"main:l#1": "main:l.f", "main:r#1": "main:r.f"}
        self.bi = {"main:main#0": "main:l.f", "main:main#1": "main:r.f"}

    def result(self):
        return body_diff(self.a, self.b, self.ai, self.bi)

    def test_local_names_and_refused_layout(self):
        rows = [{"kind": "id", "name": "main:main." + name, "key": str(i)}
                for i, name in enumerate(["C.Box", "D.Box", "C.get", "C"])]
        rows.extend({"kind": "refused", "qualified": True, "name": "main:main." + name,
                     "reason": "refused by the writer: a field of a contract with type parameters"}
                    for name in ("C.get", "C"))
        names, bodies = index(rows, {}, "native")
        self.assertEqual([names["0"], names["1"]], ["main:main.C.Box", "main:main.D.Box"])
        self.assertEqual(set(bodies), {"main:main.C", "main:main.C.get"})
        with self.assertRaises(ValueError):
            index(rows + [{"kind": "body", "name": "2/C.get"}], {}, "native")

    def test_same_index_in_different_modules(self):
        self.assertEqual(self.result()["class"], "equal")
        self.b = body("main:main#0", "main:main#0")
        self.assertEqual(self.result()["class"], "form operands")

    def test_occurrence_renumbering_and_store_order(self):
        self.b["source"]["nodes"].reverse()
        def renumber(x):
            if isinstance(x, dict):
                if "occurrence" in x:
                    x["occurrence"]["index"] += 10
                for v in x.values():
                    renumber(v)
            if isinstance(x, list):
                for v in x:
                    renumber(v)
        renumber(self.b)
        self.assertEqual(self.result()["class"], "normalized")

    def test_prelude_identities(self):
        rows = [dict(kind="id", key=str(i), impl=None, stem=stem, leaf=leaf)
                for i, (stem, leaf) in enumerate([
                    ("std:builtinsum.", "sum"), ("std:builtinsum.", "invokable"),
                    ("std:builtinsum.", "Str"), ("main:main.", "invokable"),
                    ("std:builtinsum.", "other")])]
        self.assertEqual(index(rows, {}, "native")[0], {
            "0": "prelude:sum", "1": "prelude:invokable", "2": "prelude:Str",
            "3": "main:main.invokable", "4": "std:builtinsum.other"})

    def test_evidence_order(self):
        self.b["requirements"].reverse()
        self.assertEqual(self.result()["class"], "requirements")

    def test_repeated_nodes_rejected(self):
        self.b["source"]["nodes"].append(deepcopy(self.b["source"]["nodes"][0]))
        with self.assertRaisesRegex(ValueError, "duplicate node"):
            self.result()

    def test_function_head_arity(self):
        w = {"constructor": {"id": {"builtin": {"type": "word"}}}}
        ty = {"function": {"parameter": {"product": {"left": w, "right": w}}, "result": w}}
        args = "word , word".split()
        def spelling(tokens):
            return impl_type(ty, {}, function_arities(["function", "(", *tokens, ")", "returns", "(", "word", ")"]))
        self.assertEqual(spelling(args), "fn(word,word)->word")
        self.assertEqual(spelling(["(", *args, ")"]), "fn((word,word))->word")
        stem = "main:main."
        r = {"kind": "id", "key": "m#1", "stem": stem, "file": "main.sol", "leaf": None,
             "impl": {"trait": "T", "parameters": [], "arguments": [[0, 1]],
                      "resolved": {"trait": {"builtin": {}}, "subject": ty, "arguments": []}}}
        names = [stem + "impl#T<" + f + ">" for f in (spelling(args), spelling(["(", *args, ")"]))]
        src = {("main", "main.sol"): b"F"}
        self.assertEqual(index([r], src, "native", names[:1])[0]["m#1"], names[0])
        numbered = [names[0], names[0] + "#1"]
        second = dict(r, key="m#2")
        self.assertEqual(list(index([r, second], src, "native", numbered)[0].values()), numbered)
        with self.assertRaisesRegex(ValueError, "ambiguous function arity"):
            index([r], src, "native", names)

    def test_equal_printed_heads(self):
        def row(i, stem="main:main."):
            return {"kind": "id", "key": f"{stem}/{i}", "stem": stem, "file": "main.sol",
                    "leaf": None, "impl": {"trait": "Val", "parameters": [], "arguments": [[0, 1]]}}
        rows = [row(1), row(2), row(3), row(4, "main:other.")]
        rows += [{"kind": "body", "name": r["key"] + "/val"} for r in rows]
        names, bodies = index(rows, {("main", "main.sol"): b"T"}, "native")
        heads = ["main:main.impl#Val<T>" + suffix for suffix in ("", "#1", "#2")]
        heads.append("main:other.impl#Val<T>")
        self.assertEqual(list(names.values()), heads)
        self.assertEqual(list(bodies), [h + ".val" for h in heads])

    def test_first_revert_byte(self):
        left = {"status": "executed", "outcome": {"revert": [1, 2]}}
        right = {"status": "executed", "outcome": {"revert": [1, 3]}}
        self.assertEqual(verdict(left, right), {"kind": "executionDifference",
                         "path": ["outcome", "revert", 1], "native": 2, "sail": 3})

    def test_incomplete_runs(self):
        for status in ("missingBody", "evaluatorRefusal", "budgetExhausted", "uncertifiedState"):
            result = {"status": status, "outcome": "stop"}
            self.assertEqual(verdict(result, result)["kind"], status)


if __name__ == "__main__":
    unittest.main()
