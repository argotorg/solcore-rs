"""Check that no syntax of std's proofs reserves an ordinary word for its importers.

Usage: python3 check-syntax-atoms.py [--fix] <dir or file>...

A directory's files under `.lake` or a `Test` directory (which no project imports) are skipped.

A word atom in a `syntax`, `elab` or `macro` declaration ("named", "via") becomes a keyword in
every file that imports it (or, for a `scoped` one, that opens its namespace): a user's
`let named := ...` then fails to parse. Such an atom after the declaration's first must be
non-reserved, `&" named "`, unless Lean already reserves the word (`KEYWORDS`). The first atom
names the command or tactic. A `notation` cannot use `&`, so a word atom in a notation that is
not `local` is reported too: make it `local`, or a definition. `local` declarations reach no
importer and are skipped, and so are std's notations for its types (`NOTATIONS`). `--fix` adds the `&` to the flagged atoms of `syntax`, `elab` and
`macro` declarations and changes nothing else.
"""

import re
import sys
from pathlib import Path

# Words Lean itself reserves: an importer cannot bind them anyway.
KEYWORDS = {
    "at", "by", "do", "else", "for", "from", "fun", "have", "if", "in", "let", "show", "then",
    "using", "where", "with", "deriving", "generalizing",
}
# `as` ends a term in most commands (`solcore_prepare <term> as <name>`), where only a reserved
# atom stops the term parser; it is not a variable name in practice.
KEYWORDS.add("as")
# std's scoped notations for its types, used as names by projects that open `StdLaws` (or
# `StdLaws.StdTypes`), and `AtEntry`'s `std`. A project declaring the same name gets an ambiguity; a
# new notation is `local` unless files share it.
NOTATIONS = {"uintTy", "addressTy", "storedAt", "abiBytes32Ty", "boolTy", "bytes4Ty",
             "wordTy", "stringTy", "bytes32Ty", "bytesTy", "std"}
WORD = re.compile(r"[A-Za-z_][A-Za-z0-9_']*")
HEAD = re.compile(
    r"^(?P<indent>\s*)(?:@\[[^\]]*\]\s*)?(?P<mods>(?:(?:scoped|local|private|protected)\s+)*)"
    r"(?P<kind>syntax|elab|macro|notation|infixl|infixr|infix|prefix|postfix)\b"
)
ATOM = re.compile(r'(?P<amp>&?)"(?P<text>[^"\\]*)"')


def head_end(lines, start, kind):
    """The line index where the declaration's head ends: ` : <category>` or `=>`."""
    for i in range(start, min(start + 8, len(lines))):
        text = lines[i] if i > start else lines[i][HEAD.match(lines[i]).end():]
        if "=>" in text or (kind in ("syntax", "elab") and re.search(r"\s:\s*[a-z]", text)):
            return i
    return start


def scan(path, fix):
    lines = path.read_text().split("\n")
    problems, changed = [], False
    for start, line in enumerate(lines):
        m = HEAD.match(line)
        if not m or "local" in m.group("mods").split():
            continue
        kind = m.group("kind")
        end = head_end(lines, start, kind)
        first = True
        for i in range(start, end + 1):
            text = lines[i]
            cut = text.find("=>")
            if kind in ("syntax", "elab"):
                colon = re.search(r"\s:\s*[a-z]", text)
                if colon and (cut < 0 or colon.start() < cut):
                    cut = colon.start()
            region = text if cut < 0 else text[:cut]
            offset = m.end() if i == start else 0
            pieces, pos = [], 0
            for a in ATOM.finditer(region, offset):
                word = a.group("text").strip()
                lead = first and kind in ("syntax", "elab", "macro")
                first = False
                if lead or a.group("amp") or not WORD.fullmatch(word) or word in KEYWORDS:
                    continue
                if kind not in ("syntax", "elab", "macro") and word in NOTATIONS:
                    continue
                if kind in ("syntax", "elab", "macro") and fix:
                    pieces.append(region[pos:a.start()] + "&" + a.group(0))
                    pos = a.end()
                else:
                    problems.append(f"{path}:{i + 1}: the word atom \"{word}\" of a {kind} is reserved for importers")
            if pieces:
                lines[i] = "".join(pieces) + region[pos:] + text[len(region):]
                changed = True
    if changed:
        path.write_text("\n".join(lines))
    return problems


def main(argv):
    fix = "--fix" in argv
    paths = [Path(a) for a in argv if a != "--fix"]
    problems = []
    for root in paths:
        files = [root] if root.is_file() else sorted(
            p for p in root.rglob("*.lean") if ".lake" not in p.parts and "Test" not in p.parts)
        for f in files:
            problems += scan(f, fix)
    if problems:
        sys.exit("\n".join(problems))
    print("no syntax reserves an ordinary word")


main(sys.argv[1:])
