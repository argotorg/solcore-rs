"""Build the Rust compiler's diagnostic index from its registry and renderers.

Usage: python3 scripts/error-index.py [--check]
"""

import argparse
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CRATES = ROOT / "crates"
OUTPUT = ROOT / "docs/diagnostics.md"
STAGES = {
    "parser": "Parsing",
    "hir": "Name resolution",
    "nameres": "Module resolution",
    "hir-ty": "Type checking",
    "driver": "Driver (SAIL emission)",
    "specialize": "Specialization",
    "hull": "Hull checking",
}

STRING = r'"(?:[^"\\]|\\.)*"'
DEFINITION = re.compile(r"""pub const (\w+):\s*&'static str\s*=\s*"(SC\d{4})";""")
CODE = re.compile(r'\.with_code\(\s*(?:(?:\w+::)*DiagnosticCode::(\w+)|"(SC\d{4})")\s*,?\s*\)')
KIND_CODE = re.compile(r'\.with_code\(\s*self\.kind\.code\(\)\s*,?\s*\)')
BUILDER = re.compile(r'\bDiagnostic::(error|warning|note|help)\(\s*')
MESSAGE = re.compile(rf'(?:format!\(\s*)?({STRING}|[\w.]+)')
VARIANT = r'Self::(\w+)(?:\s*\{[^{}]*\})?'


def source(path):
    text = path.read_text(encoding="utf-8")
    text = re.split(r"(?m)^#\[cfg\(test\)\]\s*mod tests\s*\{", text, maxsplit=1)[0]
    return re.sub(r"(?m)^[ \t]*//.*", "", text)


def function(text, name):
    """Read a rustfmt function through the closing brace at its indentation."""
    match = re.search(rf"^( *)[^\n]*\bfn {name}\(.*?^\1\}}", text, re.M | re.S)
    if not match:
        sys.exit(f"Cannot find the renderer {name}()")
    return match[0]


def headline(literal):
    # The renderers use ordinary Rust strings with JSON-compatible escapes.
    text = json.loads(re.sub(r"\\\n\s*", "", literal), strict=False)
    return text.split("\n", 1)[0]


def message_argument(text, start):
    match = MESSAGE.match(text, start)
    if not match:
        sys.exit(f"Cannot read message near {text[start:start + 60]!r}")
    return match[1]


def parser_messages(constructor):
    """The parser stores its messages before attaching a code at lowering."""
    text = "\n".join(source(p) for p in sorted((CRATES / "parser/src").rglob("*.rs")))
    for call in re.finditer(rf"(?:{constructor})\(\s*[^,]+,\s*", text):
        arg = message_argument(text, call.end())
        if arg.startswith('"'):
            yield arg
        elif arg == "msg.clone":
            # RichReason::Custom forwards the message passed to Rich::custom.
            continue
        elif arg.endswith("_message"):
            body = function(text, arg)
            yield from re.findall(rf'format!\(\s*({STRING})', body)
            yield from re.findall(rf'({STRING})\.to_owned\(\)', body)
        elif arg.isupper():
            yield re.search(rf"const {arg}:\s*&str\s*=\s*({STRING})", text)[1]
        else:
            sys.exit(f"Cannot read parser message {arg}")


def direct_rows(text, stage):
    """Pair each with_code call with the diagnostic builder it follows."""
    start = 0
    for site in CODE.finditer(text):
        context = text[start:site.start()]
        start = site.end()
        builders = list(BUILDER.finditer(context))
        if not builders:
            sys.exit(f"Cannot find a diagnostic builder for {site[0]}")
        builder = builders[-1]
        arg = message_argument(context, builder.end())
        if arg == "error.message":
            messages = parser_messages("ParsedError::new|Rich::custom")
        elif arg == "problem.message":
            messages = parser_messages("PragmaSolcoreProblem::new")
        elif arg == "message":
            # The type checker selects the headline by expression position.
            binding = context.rpartition("let message =")[2]
            messages = re.findall(rf'format!\(\s*({STRING})', binding)
            if not messages:
                sys.exit(f"Cannot find the message binding for {site[0]}")
        elif arg.startswith('"'):
            messages = [arg]
        else:
            sys.exit(f"Cannot read the message for {site[0]}")
        for literal in messages:
            yield site[1] or site[2], builder[1], headline(literal), stage


def kind_rows(text, stage):
    """Join code() and Display by variant, including shared arms and nested choices."""
    codes = {}
    for patterns, name in re.findall(r'(Self::[^=]+)=>\s*\{?\s*DiagnosticCode::(\w+)',
                                     function(text, "code")):
        for variant in re.findall(VARIANT, patterns):
            codes[variant] = name

    lower = function(text, "lower")
    warnings = set()
    if "Diagnostic::warning(" in lower:
        warnings = set(re.findall(VARIANT, function(text, "is_warning")))
    if "Diagnostic::error(" not in lower or not warnings <= codes.keys():
        sys.exit(f"Cannot determine severity for {stage}")

    arms = re.split(VARIANT + r"\s*=>", function(text, "fmt"))
    for variant, body in zip(arms[1::2], arms[2::2]):
        messages = re.findall(rf'write!\(\s*f,\s*({STRING})', body)
        if variant not in codes or not messages:
            sys.exit(f"Cannot read {stage} diagnostic {variant}")
        name = codes.pop(variant)
        level = "warning" if variant in warnings else "error"
        for literal in messages:
            yield name, level, headline(literal), stage
    if codes:
        sys.exit(f"Missing {stage} messages for {', '.join(codes)}")


def renderers():
    # Attribute shared renderers to each stage that calls them.
    resolver = CRATES / "hir/src/nameres/diagnostic.rs"
    definitions = source(resolver)
    helpers = {name: function(definitions, name)
               for name in re.findall(r"pub fn (hidden_\w+_diagnostic)\(", definitions)}
    for path in sorted(CRATES.glob("*/src/**/*.rs")):
        crate, _, *parts = path.relative_to(CRATES).parts
        if "tests" in parts or path.name == "tests.rs":
            continue
        text = source(path)
        for name, body in helpers.items():
            if path == resolver:
                text = text.replace(body, "")
            if name + "(" in text:
                text += "\n" + body
        if not CODE.search(text) and not KIND_CODE.search(text):
            continue
        stage = STAGES[crate]
        if crate == "hull" and "emit" in parts:
            stage = "Hull emission"
        if crate == "hir-ty" and "contract" in parts:
            stage = "Type checking (contracts)"
        yield from direct_rows(text, stage)
        if KIND_CODE.search(text):
            yield from kind_rows(text, stage)


def diagnostics():
    registry = dict(DEFINITION.findall(source(CRATES / "hir/src/diag/code.rs")))
    rows = set()
    used = set()
    for name, level, message, stage in renderers():
        used.add(name)
        code = registry.get(name, name)
        if not re.fullmatch(r"SC\d{4}", code):
            sys.exit(f"Unknown diagnostic code {name}")
        rows.add((code, level, message, stage))

    missing = [name for name, code in registry.items() if name not in used and code not in used]
    if missing:
        sys.exit(f"No diagnostic renderer for {', '.join(missing)}")
    return sorted(rows)


HEADER = """\
# Compiler diagnostics

Look up the code from the Rust compiler’s output in the table below.
A code can appear more than once when the message, severity or stage differs.
The Rust compiler fills in placeholders such as `{name}` and `{}` when it reports a diagnostic.

Generated by [`python3 scripts/error-index.py`](../scripts/error-index.py).

| Code | Severity | Message (first line) | Stage |
| --- | --- | --- | --- |
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--check", action="store_true", help="fail if docs/diagnostics.md differs")
    args = parser.parse_args()
    lines = [HEADER]
    for code, level, message, stage in diagnostics():
        message = message.replace("|", r"\|")
        lines.append(f"| `{code}` | {level} | {message} | {stage} |\n")
    result = "".join(lines).encode("utf-8")
    if args.check:
        if not OUTPUT.is_file() or OUTPUT.read_bytes() != result:
            sys.exit("docs/diagnostics.md is missing or out of date. Run python3 scripts/error-index.py")
        print("docs/diagnostics.md matches the Rust compiler sources")
    else:
        OUTPUT.write_bytes(result)
        print("Wrote docs/diagnostics.md")


if __name__ == "__main__":
    main()
