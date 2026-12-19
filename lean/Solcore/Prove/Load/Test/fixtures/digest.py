"""Compute a hand-made SAIL fixture's digest as the Rust compiler's writer and the Lean loader do.

    python3 -I digest.py FILE...           print each file's digest and whether its header states it
    python3 -I digest.py --write FILE...   state each file's digest in its header, in place

The digest is the SHA-256 of the document without its top-level `hash`, written compactly with
object members ordered by name, printable ASCII as is and every other character as lowercase
`\\uXXXX` UTF-16 units. `--write` replaces only the header's `"hash": "…"` line, so a file keeps
its layout. A fixture another depends on states the new digest in its dependent's `depends`, and
the dependent is written after it.
"""

import hashlib
import json
import re
import sys


def digest(document):
    body = {key: value for key, value in document.items() if key != "hash"}
    text = json.dumps(body, sort_keys=True, separators=(",", ":"), ensure_ascii=True)
    return hashlib.sha256(text.replace("\x7f", "\\u007f").encode("ascii")).hexdigest()


def main(arguments):
    write = arguments[:1] == ["--write"]
    for path in arguments[1:] if write else arguments:
        with open(path, encoding="utf-8") as file:
            text = file.read()
        document = json.loads(text)
        value = digest(document)
        if write and document["hash"] != value:
            header = re.compile(r'^(\s*"hash":\s*)"' + re.escape(document["hash"]) + '"', re.M)
            text, count = header.subn(lambda m: m.group(1) + '"' + value + '"', text, count=1)
            if count != 1 or json.loads(text)["hash"] != value:
                sys.exit(f"{path}: no header hash line to replace")
            with open(path, "w", encoding="utf-8") as file:
                file.write(text)
        print(f"{path}: {value} {'stated' if json.loads(text)['hash'] == value else 'differs'}")


if __name__ == "__main__":
    main(sys.argv[1:])
