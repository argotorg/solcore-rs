"""Check that docs/proving.md quotes examples/tutorial exactly.

Usage: python3 check-tutorial-excerpts.py <docs/proving.md> <examples/tutorial> <std/proofs>

Each fenced block tagged `lean` must occur verbatim in one of the project's Lean files under
`proofs/` (not the generated `.solcore`) or of std's proofs under `StdProofs/`, and each block
tagged `solidity` in `src/main.sol`. Blocks with another tag are not checked.
"""

import re
import sys
from pathlib import Path

doc, project, std = map(Path, sys.argv[1:4])
lean = [p.read_text() for p in sorted((project / "proofs").rglob("*.lean")) if ".solcore" not in p.parts and ".lake" not in p.parts]
lean += [p.read_text() for p in sorted((std / "StdProofs").rglob("*.lean"))]
sources = {"lean": lean, "solidity": [(project / "src" / "main.sol").read_text()]}
blocks = re.findall(r"^```(\w+)\n(.*?)^```$", doc.read_text(), re.M | re.S)
checked = 0
for lang, text in blocks:
    if lang not in sources:
        continue
    if not any(text in source for source in sources[lang]):
        sys.exit(f"{doc}: this {lang} block is not in {project} or {std}:\n{text}")
    checked += 1
print(f"{checked} quoted blocks of {doc.name} match {project.name}")
