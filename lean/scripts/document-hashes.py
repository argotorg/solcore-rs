"""Check the hashes that Lean sources state for the Rust compiler's SAIL test documents.

    python3 -B scripts/document-hashes.py            report each stated hash that differs
    python3 -B scripts/document-hashes.py --write    state each document's hash

A `solcore_load` or `solcore_load_project` command names a document and states its hash. The
loader's tests read the documents the driver's tests keep in `crates/driver/tests/fixtures/sail`,
so a hash stated for one of them follows the document. Run `--write` after regenerating them.
"""

from pathlib import Path
import json
import re
import sys

LEAN = Path(__file__).resolve().parents[1]
DOCUMENTS = LEAN.parent / "crates/driver/tests/fixtures/sail"
COMMAND = re.compile(r'(\bfrom\s+"([^"\n]+\.sail\.json)"\s+hash\s+")([^"\n]*)(")')


def sources():
    for directory in ("Solcore", "Tests"):
        yield from sorted((LEAN / directory).rglob("*.lean"))


def main(arguments):
    if arguments not in ([], ["--write"]):
        sys.exit(__doc__)
    stale = []
    for source in sources():
        text = source.read_text(encoding="utf-8")

        def stated(match):
            document = (source.parent / match.group(2)).resolve()
            if DOCUMENTS not in document.parents:
                return match.group(0)
            actual = json.loads(document.read_bytes())["hash"]
            if actual != match.group(3):
                stale.append(f"{source.relative_to(LEAN.parent)}: "
                             f"{document.relative_to(LEAN.parent)} has hash {actual}")
            return match.group(1) + actual + match.group(4)

        updated = COMMAND.sub(stated, text)
        if arguments and updated != text:
            source.write_text(updated, encoding="utf-8")
    if stale and not arguments:
        sys.exit("\n".join(stale) + "\nRun python3 -B lean/scripts/document-hashes.py --write")
    print(f"{len(stale)} stated hashes updated" if arguments
          else "The stated hashes of the driver's SAIL documents are current")


if __name__ == "__main__":
    main(sys.argv[1:])
