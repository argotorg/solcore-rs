"""Check that `scripts/std-coverage.txt` lists exactly std's bodies without a law in std's proofs.

Usage: python3 std-coverage.py <laws.json> <std.sail.json> <list> [--write]

<laws.json> is what `scripts/std-coverage.lean` prints in std's proofs: each body that a law
reaches, with the laws. The list sorts the bodies without a law into three sections:

- `command`: a command proves the law at each type or contract a project names (a tab, then
  the command), so std's proofs alone have none;
- `compile-time`: the compiler folds the body and no run reaches it;
- `unreachable`: no program can call the body (a tab, then why: the compiler refuses every
  instance its `where` needs);
- `open`: no law yet.

The check fails when a body without a law is missing from the list (a law was lost, or std
gained a body) or when the list names a body that has a law now. `--write` rewrites the list:
it drops the bodies that have a law, keeps the others in their sections, and puts new ones
under `open`. A table per module is printed either way.
"""

import json
import sys
from collections import Counter
from pathlib import Path

SECTIONS = ("command", "compile-time", "unreachable", "open")
HEADER = """\
# std's bodies without a law in std's proofs, as `scripts/std-coverage.py` checks it.
# `command`: a command proves the law where a project uses the body (body, a tab, the command).
# `compile-time`: the compiler folds the body; no run reaches it.
# `unreachable`: no program can call the body (body, a tab, why).
# `open`: no law yet.
# After adding laws, run the check with --write to drop the bodies that have one.
"""


def read_list(path):
    entries = {}
    section = None
    for number, line in enumerate(Path(path).read_text().splitlines(), 1):
        if not line or line.startswith("# "):
            continue
        if line.startswith("## "):
            section = line[3:].strip()
            if section not in SECTIONS:
                sys.exit(f"{path}:{number}: unknown section {section!r}")
            continue
        if section is None:
            sys.exit(f"{path}:{number}: entry before any section")
        body, _, note = line.partition("\t")
        if body in entries:
            sys.exit(f"{path}:{number}: {body} listed twice")
        entries[body] = (section, note)
    return entries


def write_list(path, entries):
    out = [HEADER]
    for section in SECTIONS:
        out.append(f"## {section}")
        for body in sorted(b for b, (s, _) in entries.items() if s == section):
            note = entries[body][1]
            out.append(f"{body}\t{note}" if note else body)
        out.append("")
    Path(path).write_text("\n".join(out))


def main():
    args = [a for a in sys.argv[1:] if a != "--write"]
    write = "--write" in sys.argv[1:]
    if len(args) != 3:
        sys.exit(__doc__)
    laws_path, document_path, list_path = args
    laws = json.loads(Path(laws_path).read_text())
    document = json.loads(Path(document_path).read_text())
    bodies = [f["name"].split(":", 1)[1] for f in document["functions"] if "body" in f]
    body_set = set(bodies)

    covered = set()
    for name in laws:
        # A type's constructor function is `T.function` in Lean and `T` in the document.
        if name not in body_set and name.endswith(".function") and name[: -len(".function")] in body_set:
            name = name[: -len(".function")]
        if name in body_set:
            covered.add(name)

    without = body_set - covered
    listed = read_list(list_path)
    missing = sorted(without - listed.keys())
    proved = sorted(b for b in listed if b not in without)

    by_module = {}
    for body in bodies:
        module = body.split(".", 1)[0]
        row = by_module.setdefault(module, Counter())
        row["bodies"] += 1
        if body in covered:
            row["law"] += 1
        else:
            row[listed.get(body, ("open", ""))[0]] += 1
    print(f"{'module':16} {'bodies':>6} {'law':>5} {'command':>7} {'compile':>7} {'unreach':>7} {'open':>5}")
    total = Counter()
    for module in sorted(by_module, key=lambda m: -by_module[m]["bodies"]):
        row = by_module[module]
        total.update(row)
        print(f"{module:16} {row['bodies']:6} {row['law']:5} {row['command']:7} {row['compile-time']:7} {row['unreachable']:7} {row['open']:5}")
    print(f"{'all':16} {total['bodies']:6} {total['law']:5} {total['command']:7} {total['compile-time']:7} {total['unreachable']:7} {total['open']:5}")

    if write:
        entries = {b: listed.get(b, ("open", "")) for b in without}
        write_list(list_path, entries)
        print(f"{list_path}: {len(proved)} bodies dropped (a law now), {len(missing)} added under open")
        return
    if missing or proved:
        for body in missing:
            print(f"no law, not listed: {body}", file=sys.stderr)
        for body in proved:
            print(f"listed, has a law now: {body}", file=sys.stderr)
        sys.exit(f"{list_path} differs from std's proofs; run std-coverage.py with --write after checking")


if __name__ == "__main__":
    main()
