"""Exercise the proof scripts up to the first source check, without a compiler or Lean."""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]


@unittest.skipUnless(os.name == "posix", "requires Bash and symlinks")
class ProofPaths(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve() / "combined repo"
        for name in ("scripts/check-proofs.sh", "lean/scripts/check-std-proofs.sh",
                     "lean/lakefile.lean", "lean/lean-toolchain", "std/proofs/lean-toolchain"):
            dest = self.root / name
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(ROOT / name, dest)
        binary = self.root / "target/debug/solcore"
        binary.parent.mkdir(parents=True)
        binary.write_text("#!/bin/sh\nexit 99\n")
        binary.chmod(0o755)
        (self.root / "scripts/check-syntax-atoms.py").write_text("""
import os, sys
from pathlib import Path
root = Path(__file__).resolve().parents[1]
assert "SOLCORE_LEAN" not in os.environ
assert "SOLCORE_STD" not in os.environ
assert os.environ["LAKE_NO_CACHE"] == "true"
assert Path(sys.argv[2]) == root / "lean/Solcore/Prove/Tactic"
link, = root.glob("check-proofs.*/lean")
assert link.resolve() == root / "lean"
sys.exit(42)
""")

    def invoke(self, *args):
        env = dict(os.environ, TMPDIR=str(self.root), SOLCORE_STD="/other", SOLCORE_LEAN="/other")
        env.pop("SOLCORE", None)
        return subprocess.run(["bash", self.root / "lean/scripts/check-std-proofs.sh", *args],
                              cwd=self.root.parent, env=env, text=True, capture_output=True)

    def test_clean_copy_uses_this_checkout_and_cleans_up(self):
        result = self.invoke()
        self.assertEqual(result.returncode, 42, result.stderr)
        self.assertFalse(list(self.root.glob("check-proofs.*")))

    def test_toolchain_drift_stops_before_source_checks(self):
        (self.root / "lean/lean-toolchain").write_text("other\n")
        self.assertEqual(self.invoke().returncode, 1)

    def test_missing_library_reports_the_lakefile_beside_std(self):
        lakefile = self.root / "lean/lakefile.lean"
        lakefile.unlink()
        result = self.invoke()
        self.assertEqual(result.returncode, 1)
        self.assertIn(f"Missing {lakefile}", result.stderr)

    def test_clean_refuses_uncommitted_files(self):
        subprocess.run(["git", "init", "-q"], cwd=self.root, check=True)
        result = self.invoke("--clean")
        self.assertEqual(result.returncode, 1)
        self.assertIn("--clean requires a clean checkout", result.stderr)
