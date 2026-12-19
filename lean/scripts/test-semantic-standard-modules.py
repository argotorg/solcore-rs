#!/usr/bin/env python3
"""Tests for standard-modules.py: how it reads export blocks, re-exports and declarations, and the generated Lean
tables against std/."""

import importlib.util
from pathlib import Path
import sys
import unittest

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parent.parent
SPEC = importlib.util.spec_from_file_location("standard_modules", ROOT / "scripts/standard-modules.py")
standard = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(standard)


def library(**sources: str):
    return standard.Library({f"{path.replace('__', '/')}.sol": text for path, text in sources.items()})


class ReadingTests(unittest.TestCase):
    def test_module_names_follow_the_file_paths(self):
        self.assertEqual(standard.module_name("std/std.sol"), "std")
        self.assertEqual(standard.module_name("std/opcodes.sol"), "std.opcodes")
        self.assertEqual(standard.module_name("std/unchecked/signed.sol"), "std.unchecked.signed")

    def test_exports_carry_their_namespaces_and_constructors_are_no_items(self):
        modules = library(std__std="""pragma solcore;
export { f, T(*), C, E, P(A) };
function f(x: word) returns (word) { return x; }
enum T { T(word), Other }
trait C<a> { function method(x: a) returns (a); }
struct E { x: word }
enum P { A, B }
impl C<word> { function method(x: word) returns (word) { return x; } }
""")
        self.assertEqual(modules.exports("std"),
                         [("f", "function"), ("T", "type"), ("C", "trait"), ("E", "type"), ("P", "type")])

    def test_a_conversion_and_its_opaque_type_share_a_name(self):
        modules = library(std__std="""pragma solcore;
export { T };
struct T { x: word; }
function T(x: word) returns (T) { return T.T(x); }
""")
        self.assertEqual(modules.exports("std"), [("T", "type"), ("T", "function")])
        self.assertEqual(modules.details("std")["T"], ("std", "T", []))

    def test_nested_declarations_comments_and_strings_do_not_count(self):
        modules = library(std__std="""pragma solcore;
// function commented(x: word) returns (word)
export { g };
/* trait Hidden<a> {} */
function g(x: word) returns (word) {
    let s = "function inString() {";
    return x;
}
""")
        self.assertEqual(modules.module("std").declarations, {"g": ["function"]})
        self.assertEqual(modules.exports("std"), [("g", "function")])

    def test_reexports_and_imported_names_take_their_origin_namespace(self):
        modules = library(
            std__a="pragma solcore;\nexport { x, Y };\n"
                   "function x(v: word) returns (word) { return v; }\ntrait Y<a> {}\n",
            std__b="pragma solcore;\nimport { x as z } from std.a;\nexport { z };\nexport std.a.{ Y };\n",
            std__c="pragma solcore;\nimport * from std.a hiding { x };\nexport { Y };\nexport std.a.*;\n")
        self.assertEqual(modules.exports("std.b"), [("z", "function"), ("Y", "trait")])
        self.assertEqual(modules.exports("std.c"), [("Y", "trait"), ("x", "function")])

    def test_exports_carry_their_origins_and_the_constructors_they_show(self):
        modules = library(
            std__a="pragma solcore;\nexport { x, T(*), U, V(B) };\n"
                   "function x(v: word) returns (word) { return v; }\n"
                   "enum T { T(word), Other(memory<word>, word) }\nenum U { U }\nenum V { A, B }\n",
            std__b="pragma solcore;\nimport { x as z, T } from std.a;\nexport { z, T(*) };\n"
                   "export std.a.{ U, V(*) };\n",
            std__c="pragma solcore;\nexport std.a.*;\n")
        self.assertEqual(modules.module("std.a").constructors,
                         {"T": ["T", "Other"], "U": ["U"], "V": ["A", "B"]})
        self.assertEqual(modules.details("std.a"), {"x": ("std.a", "x", []), "T": ("std.a", "T", ["T", "Other"]),
                                                    "U": ("std.a", "U", []), "V": ("std.a", "V", ["B"])})
        self.assertEqual(modules.details("std.b"), {"z": ("std.a", "x", []), "T": ("std.a", "T", ["T", "Other"]),
                                                    "U": ("std.a", "U", []), "V": ("std.a", "V", ["B"])})
        self.assertEqual(modules.details("std.c"), modules.details("std.a"))
        text = standard.render({f"{name.replace('.', '/')}.sol": text for name, text in {
            "std/std": "pragma solcore;\nexport std.a.{ x, T(*) };\n",
            "std/a": "pragma solcore;\nexport { x, T(*) };\nfunction x(v: word) returns (word) { return v; }\n"
                     "enum T { T(word), Other }\n",
            "std/opcodes": "pragma solcore;\nexport { add };\n"
                           "function add(x: word, y: word) returns (word) { return x; }\n"}.items()})
        self.assertIn('(["std"], [\n      ("x", ["std", "a"], "x"), ("T", ["std", "a"], "T")])]', text)
        self.assertIn('(["std"], [\n      ("T", ["T", "Other"])]),\n'
                      '  (["std", "a"], [\n      ("T", ["T", "Other"])])]', text)

    def test_exported_traits_carry_their_methods_and_a_default_body_does_not_count(self):
        sources = {
            "std/std.sol": "pragma solcore;\nexport { L, E };\n"
                           "trait L<a> { function length(x: a) returns (word); function pop(x: a); }\n"
                           "trait E<a> {}\ntrait Hidden<a> { function h(x: a) returns (word); }\n"
                           "default impl<a> L<a> { function length(x: a) returns (word) {\n"
                           "  function inner() returns (word) { return 1; } return 2; }\n"
                           "  function pop(x: a) {} }\n",
            "std/opcodes.sol": "pragma solcore;\nexport { add };\n"
                               "function add(x: word, y: word) returns (word) { return x; }\n"}
        modules = standard.Library(sources)
        self.assertEqual(modules.module("std").methods, {"L": ["length", "pop"], "E": [], "Hidden": ["h"]})
        text = standard.render(sources)
        self.assertIn('def standardTraitMethodsByModule :\n    List (List String × List (String × List String)) := [\n'
                      '  (["std"], [\n      ("L", ["length", "pop"])])]', text)

    def test_a_constructor_a_type_does_not_show_fails(self):
        modules = library(std__a="pragma solcore;\nexport { T };\nenum T { A }\n",
                          std__b="pragma solcore;\nexport std.a.{ T(A) };\n")
        with self.assertRaises(standard.StandardError):
            modules.details("std.b")

    def test_forms_it_does_not_read_fail(self):
        undeclared = library(std__std="pragma solcore;\nexport { missing };\n")
        with self.assertRaises(standard.StandardError):
            undeclared.exports("std")
        module_export = library(std__std="pragma solcore;\nexport std.other;\n",
                                std__other="pragma solcore;\nexport { f };\n"
                                           "function f(x: word) returns (word) { return x; }\n")
        with self.assertRaises(standard.StandardError):
            module_export.exports("std")
        missing_source = library(std__std="pragma solcore;\nexport std.nowhere.{ f };\n")
        with self.assertRaises(standard.StandardError):
            missing_source.exports("std")

    def test_rendering_keeps_the_opcodes_apart_and_every_line_within_one_hundred(self):
        text = standard.render({
            "std/empty.sol": "pragma solcore;\n",
            "std/std.sol": "pragma solcore;\nexport { f };\nfunction f(x: word) returns (word) { return x; }\n",
            "std/opcodes.sol": "pragma solcore;\nexport { add, mload };\n"
                               "function add(x: word, y: word) returns (word) { return x; }\n"
                               "function mload(p: word) returns (word) { return p; }\n"})
        self.assertIn('def standardOpcodeNames : List String :=\n  ["add", "mload"]', text)
        self.assertIn('(["std"], [\n      ("f", .function)]),', text)
        self.assertIn('(["std", "empty"], [])]', text)
        self.assertNotIn('"opcodes"], [', text)
        self.assertTrue(all(len(line) <= 100 for line in text.splitlines()))


class DigestTests(unittest.TestCase):
    def test_digests_name_each_integer_module_by_its_path_under_the_root(self):
        contents = {path: path.encode() for path in standard.INTEGER_MODULES}
        text = standard.render_digests(contents)
        self.assertIn('("unchecked/signed.sol",', text)
        self.assertIn('"' + __import__("hashlib").sha256(b"std/std.sol").hexdigest() + '"', text)
        self.assertEqual(text.count('.sol",'), len(standard.INTEGER_MODULES))
        self.assertTrue(all(len(line) <= 100 for line in text.splitlines()))

    def test_a_missing_integer_module_is_an_error(self):
        with self.assertRaises(standard.StandardError):
            standard.render_digests({"std/std.sol": b""})


class StandardTests(unittest.TestCase):
    def test_the_lean_tables_match_std(self):
        sources = standard.read_sources()
        expected = standard.render({path: data.decode() for path, data in sources.items()})
        self.assertEqual(standard.TARGET.read_text(), expected,
                         "StandardModules.lean differs from std/. Run standard-modules.py --write")

    def test_the_digests_match_std(self):
        contents = {path: (ROOT.parent / path).read_bytes() for path in standard.INTEGER_MODULES}
        self.assertEqual(standard.DIGESTS.read_text(), standard.render_digests(contents),
                         "StandardSourceDigests.lean differs from std/. Run standard-modules.py --write")

    def test_the_check_reports_a_match(self):
        self.assertEqual(standard.main(["--check"]), 0)


if __name__ == "__main__":
    unittest.main()
