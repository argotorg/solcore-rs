#!/usr/bin/env python3
"""Exercise the compiled source loader, Lake dependencies and a downstream proof offline."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
from time import monotonic

ROOT = Path(__file__).resolve().parents[1]
FIXTURES = ROOT / "Tests/SourceWorkspace"
TEMPLATE = ROOT / "templates/source-project"


def build(proofs, stage, target=None, expected_error=None, std_root=None):
    start = monotonic()
    cmd = ["lake", "--no-cache", "--no-ansi", "build", "--wfail"]
    if target:
        cmd.append(target)
    env = dict(os.environ)
    env.pop("SOLCORE_SOURCE_STD_ROOT", None)
    if std_root is not None:
        env["SOLCORE_SOURCE_STD_ROOT"] = str(std_root)
    p = subprocess.run(cmd, cwd=proofs, env=env, text=True, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT)
    if expected_error is None:
        if p.returncode:
            raise RuntimeError(p.stdout)
    elif not p.returncode or expected_error not in p.stdout:
        raise RuntimeError(f"expected {expected_error!r}\n{p.stdout}")
    print(f"{stage}: {monotonic() - start:.2f}s", flush=True)
    return p.stdout


def observe(proofs, names):
    # Read the compiled downstream module in a fresh process after every change.
    expected = json.dumps(names.split(","))
    code = f'import Main\nexample : namesReadByProof = {expected} := rfl\n'
    subprocess.run(["lake", "env", "lean", "--stdin"], cwd=proofs, input=code,
                   text=True, check=True)


def project(tmp):
    package = tmp / "project"
    shutil.copytree(TEMPLATE, package)
    proofs = package / "proofs"
    cfg = proofs / "lakefile.lean"
    cfg.write_text(cfg.read_text().replace('"../../solcore-lean"', json.dumps(str(ROOT))))
    return proofs


def check(tmp):
    proofs = project(tmp)
    src = proofs.parent / "src"
    sol = proofs / "Sol"
    shutil.copyfile(FIXTURES / "Imports.lean", sol / "Main.lean")
    build(proofs, "shipped std and project import scopes")
    shutil.copyfile(TEMPLATE / "proofs/Sol/Main.lean", sol / "Main.lean")
    shutil.copyfile(FIXTURES / "Checked.lean", proofs / "Main.lean")
    build(proofs, "shipped std checked project")
    observe(proofs, "main.identity")
    std = ROOT / ".lake/build/lib/lean/SolcoreSource/Std.olean"
    std_stamp = std.stat().st_mtime_ns
    checked = ROOT / ".lake/build/lib/lean/SolcoreSource/Checked.olean"
    checked_stamp = checked.stat().st_mtime_ns
    proof = proofs / ".lake/build/lib/lean/Main.olean"
    stamp = proof.stat().st_mtime_ns
    entry = src / "main.sol"
    shipped = entry.read_text()
    entry.write_text(shipped + "\nfunction shipped() returns (word) { return 2; }\n")
    build(proofs, "shipped std edit")
    assert proof.stat().st_mtime_ns != stamp, "shipped std edit: stale downstream olean"
    assert checked.stat().st_mtime_ns == checked_stamp, "shipped std edit: checked std again"
    assert std.stat().st_mtime_ns == std_stamp, "shipped std edit: rebuilt shipped std"
    observe(proofs, "main.identity,main.shipped")
    entry.write_text(shipped)
    # std is checked once, in SolcoreSource.Checked; an edit of the project forms and checks only
    # the project's headers and bodies. The stages below run on a one-function std of the
    # project's own (`Sol/Std.lean`).

    shutil.copyfile(FIXTURES / "SmallStd.lean", sol / "Std.lean")
    # The one-function std is checked, not published, so the project is loaded without the
    # template's publication.
    (sol / "Main.lean").write_text("".join(
        line for line in (TEMPLATE / "proofs/Sol/Main.lean").read_text().splitlines(keepends=True)
        if not line.startswith("solcore_publish_project_source")))
    shutil.copyfile(FIXTURES / "Checked.lean", proofs / "Main.lean")
    entry.write_text(entry.read_text().replace("return x;", "return id(x);"))

    # main.sol imports neither this helper nor the files added below, so the checked project keeps
    # only main's bodies; an edit of any of the project's files still rebuilds the downstream module.
    helper = src / "lib" / "base.sol"
    helper.parent.mkdir()
    helper.write_text("pragma solcore; function first(x: word) returns (word) { return x; }\n")
    build(proofs, "cold checked project")
    local_std = proofs / ".lake/build/lib/lean/Sol/Std.olean"
    local_stamp = local_std.stat().st_mtime_ns
    stamp = proof.stat().st_mtime_ns
    observe(proofs, "main.identity")
    build(proofs, "warm checked project")
    assert proof.stat().st_mtime_ns == stamp, "warm build re-elaborated the proof"

    def changed(stage, names):
        nonlocal stamp
        build(proofs, stage)
        assert proof.stat().st_mtime_ns != stamp, f"{stage}: stale downstream olean"
        assert std.stat().st_mtime_ns == std_stamp, f"{stage}: rebuilt shipped std"
        assert local_std.stat().st_mtime_ns == local_stamp, f"{stage}: rebuilt project std loader"
        stamp = proof.stat().st_mtime_ns
        observe(proofs, names)

    helper.write_text(helper.read_text().replace("first(", "second("))
    changed("edit", "main.identity")
    helper.write_text(helper.read_text().replace(" function ", "\tfunction "))
    changed("whitespace edit", "main.identity")
    extra = src / "z.sol"
    extra.write_text("pragma solcore; function extra() returns (word) { return 1; }\n")
    changed("add", "main.identity")
    # Both names sort last. A directory trace containing only the bytes misses this.
    renamed = src / "zz.sol"
    extra.rename(renamed)
    changed("rename", "main.identity")
    renamed.unlink()
    changed("delete", "main.identity")
    manifest = proofs.parent / "solcore.toml"
    manifest.write_text(manifest.read_text() + "\n# amended\n")
    changed("project manifest edit", "main.identity")

    entry.write_text(entry.read_text().replace("return id(x);", "return missing(x);"))
    build(proofs, "bad body", expected_error="missing")

    # Use a copy so the supplied external std can be changed without touching the pin.
    external = tmp / "external-std"
    shutil.copytree(ROOT / "SolcoreSource/std", external)
    shutil.copyfile(TEMPLATE / "proofs/Sol/Std.lean", sol / "Std.lean")
    build(proofs, "explicit std root", "Sol.Std", std_root=external)
    f = external / "std.sol"
    f.write_bytes(f.read_bytes() + b"\n")
    build(proofs, "explicit std digest mismatch", "Sol.Std", "expected std SHA-256", external)
    shutil.copyfile(ROOT / "SolcoreSource/std/std.sol", f)
    f = external / "unchecked/unsigned.sol"
    f.rename(f.with_name("UnsignedRenamed.sol"))
    build(proofs, "explicit std path mismatch", "Sol.Std", "std source set differs", external)


if __name__ == "__main__":
    (ROOT / ".lake").mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=ROOT / ".lake") as scratch:
        try:
            check(Path(scratch))
        finally:
            build(ROOT, "shipped std", "SolcoreSource")
