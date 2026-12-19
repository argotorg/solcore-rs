"""Full-source std modules in the order read by StandardWorkspace.readStandard."""

from pathlib import Path


def standard_paths(root: Path) -> list[str]:
    def visit(directory):
        for path in directory.iterdir():
            if path.is_dir():
                if path.name != "proofs" and not path.name.startswith("."):
                    yield from visit(path)
            elif path.suffix == ".sol" and path.is_file():
                yield path.relative_to(root).as_posix()

    return sorted(visit(root))
