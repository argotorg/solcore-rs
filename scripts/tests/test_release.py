"""Offline release safety tests: no compilers, credentials or external writes."""

import argparse
from contextlib import redirect_stdout
import importlib.util
import io
import json
from pathlib import Path
import subprocess
import tarfile
import tempfile
import unittest
from unittest.mock import patch

SPEC = importlib.util.spec_from_file_location("release", Path(__file__).parents[1] / "release.py")
release = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(release)


class BundleTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.metadata = {"version": "0.1.0", "commit": "a" * 40}

    def bundle(self, name, asset="linux.tar.gz", contents=b"binary", metadata=None):
        folder = self.root / name
        folder.mkdir()
        path = folder / asset
        path.write_bytes(contents)
        metadata = metadata or self.metadata
        release.seal(folder, metadata, [(path, "native", metadata)])
        return folder

    def test_detects_tampered_binary_and_manifest(self):
        bundle = self.bundle("one")
        (bundle / "linux.tar.gz").write_bytes(b"broken")
        with self.assertRaisesRegex(release.ReleaseError, "Corrupt asset"):
            release.verify_bundle(bundle)
        bundle = self.bundle("two")
        data = release.read_json(bundle / "manifest.json")
        data["version"] = "0.2.0"
        release.write_json(bundle / "manifest.json", data)
        with self.assertRaises(release.ReleaseError):
            release.verify_bundle(bundle)

    def test_collects_platforms_but_rejects_different_commits(self):
        first = self.bundle("linux")
        second = self.bundle("mac", "mac.tar.gz")
        output = self.root / "combined"
        release.collect(argparse.Namespace(bundles=[first, second], output=output))
        self.assertEqual(set(release.verify_bundle(output)["assets"]), {"linux.tar.gz", "mac.tar.gz"})
        different = self.bundle("other", metadata=dict(self.metadata, commit="b" * 40))
        failed = self.root / "failed"
        with self.assertRaisesRegex(release.ReleaseError, "different versions/commits"):
            release.collect(argparse.Namespace(bundles=[first, different], output=failed))
        self.assertFalse(failed.exists())

    def test_conflicting_duplicate_assets_are_not_overwritten(self):
        first = self.bundle("one")
        second = self.bundle("two", contents=b"other binary")
        with self.assertRaisesRegex(release.ReleaseError, "same asset"):
            release.collect(argparse.Namespace(bundles=[first, second], output=self.root / "out"))

    def test_duplicate_identical_assets_can_be_collected(self):
        first = self.bundle("one")
        second = self.bundle("two")
        release.collect(argparse.Namespace(bundles=[first, second], output=self.root / "out"))
        self.assertEqual(len(release.verify_bundle(self.root / "out")["assets"]), 1)

    def test_rejects_unsafe_asset_paths_even_with_matching_checksums(self):
        bundle = self.bundle("one")
        data = release.read_json(bundle / "manifest.json")
        data["assets"]["../escape"] = data["assets"].pop("linux.tar.gz")
        release.write_json(bundle / "manifest.json", data)
        with self.assertRaisesRegex(release.ReleaseError, "Invalid asset"):
            release.verify_bundle(bundle)

    def test_checksums_must_cover_exact_manifest(self):
        bundle = self.bundle("one")
        with (bundle / "SHA256SUMS").open("a") as stream:
            stream.write("a" * 64 + "  unlisted.tar.gz\n")
        with self.assertRaisesRegex(release.ReleaseError, "exact release manifest"):
            release.verify_bundle(bundle)

    def test_archive_is_stable_and_includes_hidden_deployment_config(self):
        source = self.root / "files"
        source.mkdir()
        (source / ".npmrc").write_text("ignore-scripts=true\n")
        (source / "solcore").write_bytes(b"exe")
        (source / "solcore").chmod(0o755)
        first, second = self.root / "one.tar.gz", self.root / "two.tar.gz"
        for path in (first, second):
            release.pack_tree(source, path, "solcore", 1234567890)
        self.assertEqual(first.read_bytes(), second.read_bytes())
        extracted = self.root / "extracted"
        release.unpack(first, extracted)
        self.assertEqual((extracted / "solcore" / ".npmrc").read_text(), "ignore-scripts=true\n")
        self.assertTrue((extracted / "solcore" / "solcore").stat().st_mode & 0o100)

    def test_archive_cannot_escape_extraction_directory(self):
        archive = self.root / "evil.tar.gz"
        with tarfile.open(archive, "w:gz") as stream:
            info = tarfile.TarInfo("../escape")
            info.size = 4
            stream.addfile(info, io.BytesIO(b"evil"))
        with self.assertRaises(tarfile.FilterError):
            release.unpack(archive, self.root / "destination")
        self.assertFalse((self.root / "escape").exists())


class PublicationTests(unittest.TestCase):
    def setUp(self):
        self.metadata = {"version": "0.1.0", "commit": "a" * 40}
        self.args = argparse.Namespace(repo="org/project", bundle="bundle")

    def test_remote_tag_mismatch_stops_publication(self):
        with patch.object(release, "remote_tag", return_value={}), patch.object(release, "run", return_value="b" * 40):
            with self.assertRaisesRegex(release.ReleaseError, "another commit"):
                release.check_remote_tag("org/project", "v0.1.0", "a" * 40)

    def test_published_release_is_never_clobbered(self):
        with patch.object(release, "github_context", return_value=(self.metadata, "v0.1.0")), \
                patch.object(release, "remote_release", return_value={"isDraft": False}), \
                patch.object(release, "run") as run:
            with self.assertRaisesRegex(release.ReleaseError, "already public"):
                release.stage_github(self.args)
            run.assert_not_called()

    def test_failed_remote_asset_verification_prevents_publication(self):
        with patch.object(release, "github_context", return_value=(self.metadata, "v0.1.0")), \
                patch.object(release, "check_remote_tag"), \
                patch.object(release, "verify_remote", side_effect=release.ReleaseError("checksum differs")), \
                patch.object(release, "run") as run:
            with self.assertRaisesRegex(release.ReleaseError, "checksum differs"):
                release.publish_github(self.args)
            run.assert_not_called()

    def test_prerelease_never_becomes_latest(self):
        metadata = dict(self.metadata, version="0.1.0-rc.1")
        with patch.object(release, "github_context", return_value=(metadata, "v0.1.0-rc.1")), \
                patch.object(release, "check_remote_tag"), patch.object(release, "verify_remote"), \
                patch.object(release, "run") as run:
            release.publish_github(self.args)
            self.assertIn("--latest=false", run.call_args.args)
            self.assertIn("--prerelease=true", run.call_args.args)

    def test_playground_default_is_dry_run_and_never_rebuilds(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            payload = root / "payload"
            (payload / "dist").mkdir(parents=True)
            release.write_json(payload / "dist" / "release.json", self.metadata)
            bundle = root / "bundle"
            bundle.mkdir()
            archive = bundle / "web.tar.gz"
            release.pack_tree(payload, archive, "solcore-playground-v0.1.0", 1234567890)
            release.seal(bundle, self.metadata, [(archive, "playground", self.metadata)])
            args = argparse.Namespace(bundle=bundle, execute=False)
            with patch.object(release, "run") as run, patch.object(release, "node_version"):
                release.deploy_playground(args)
                commands = [call.args for call in run.call_args_list]
                self.assertEqual(commands, [("npm", "ci", "--include=dev", "--ignore-scripts"),
                                            ("npm", "run", "deploy:check")])
            args.execute = True
            with patch.object(release, "run") as run, patch.object(release, "node_version"):
                release.deploy_playground(args)
                self.assertEqual(run.call_args.args, ("npm", "run", "deploy"))


class VersionTests(unittest.TestCase):
    def test_accepts_semver_and_rejects_ambiguous_tags(self):
        for value in ("0.1.0", "1.2.3-rc.1", "1.0.0-alpha.0"):
            release.validate_version(value)
        for value in ("v0.1.0", "01.2.3", "1.2", "1.2.3-01", "1.2.3+build", "1.2.3/escape"):
            with self.subTest(value=value), self.assertRaises(release.ReleaseError):
                release.validate_version(value)

    def test_bump_updates_cargo_and_npm_lockfiles_without_updating_dependencies(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "Cargo.toml").write_text(
                '[workspace]\nmembers = ["crates/fixture"]\nresolver = "3"\n'
                '[workspace.package]\nversion = "0.1.0"\n')
            crate = root / "crates" / "fixture"
            (crate / "src").mkdir(parents=True)
            (crate / "src" / "lib.rs").write_text("")
            (crate / "Cargo.toml").write_text(
                '[package]\nname = "solcore-release-fixture"\nversion.workspace = true\nedition = "2024"\n')
            (root / "playground").mkdir()
            release.write_json(root / "playground" / "package.json", {"version": "0.1.0"})
            release.write_json(root / "playground" / "package-lock.json", {
                "version": "0.1.0", "packages": {"": {"version": "0.1.0"},
                "../crates/wasm/pkg": {"version": "0.1.0"},
                "node_modules/example": {"version": "7.8.9", "integrity": "unchanged"}}})
            with patch.object(release, "ROOT", root):
                release.set_version("0.2.0-rc.1")
                self.assertEqual(release.check_versions(root), "0.2.0-rc.1")
                with (root / "Cargo.lock").open("rb") as stream:
                    lock = release.tomllib.load(stream)
                self.assertEqual(lock["package"][0]["version"], "0.2.0-rc.1")
                npm_lock = release.read_json(root / "playground" / "package-lock.json")
                self.assertEqual(npm_lock["packages"]["../crates/wasm/pkg"]["version"], "0.2.0-rc.1")
                self.assertEqual(npm_lock["packages"]["node_modules/example"],
                                 {"version": "7.8.9", "integrity": "unchanged"})


class NativeTests(unittest.TestCase):
    """Run native packaging with stand-ins for the compiler and Lake."""

    LOADERS = ("proofs/.solcore/Sol/Main.lean", "proofs/.solcore/StdProofs/.solcore/SolStd/Std.lean")
    STD_MODULES = {"lean": ["Solcore/Prove/Project/Load"],
                   "std/proofs": ["StdProofs", "StdProofs/Law", "SolStd/Std"]}
    EXTRA_MODULES = ["Solcore/Abi/StaticWord", "Solcore/Core/Host"]
    MODULES = dict(STD_MODULES, lean=STD_MODULES["lean"] + EXTRA_MODULES)

    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        work = Path(self.temp.name)
        self.root = work / "source"
        self.payload = work / "solcore-v0.1.0-x86_64-unknown-linux-gnu"
        self.output = work / "bundle"
        self.output.mkdir()
        self.metadata = {"version": "0.1.0", "commit": "a" * 40}
        for name, text in {
            "LICENSE": "license\n",
            "README.md": "readme\n",
            "std/std.sol": "pragma solcore;\n",
            "std/proofs/lean-toolchain": "leanprover/lean4:v4.37.0\n",
            "lean/lean-toolchain": "leanprover/lean4:v4.37.0\n",
            "lean/lake-manifest.json": '{"packages": []}\n',
            "lean/Tests/Example/lake-manifest.json": '{"packages": [{"dir": "../.."}]}\n',
            "lean/lakefile.lean": "import Lake\n",
            "lean/Solcore.lean": "import Lean\n",
            "lean/Solcore/Abi/StaticWord.lean": "import Solcore.Core.Host\n",
            "lean/Solcore/Core/Host.lean": "",
            "lean/Solcore/Prove/Project/Load.lean": "",
            "lean/scripts/check-project-proofs.lean": "import Lean.Replay\n",
        }.items():
            (self.root / name).parent.mkdir(parents=True, exist_ok=True)
            (self.root / name).write_text(text)
        binaries = work / "target" / "x86_64-unknown-linux-gnu" / "release"
        binaries.mkdir(parents=True)
        for binary in ("solcore", "solcore-driver", "solcore-lsp", "solcore-fmt"):
            (binaries / binary).write_bytes(b"exe")
        self.env = {"CARGO_TARGET_DIR": str(work / "target"), "SOLCORE_STD": str(work / "elsewhere")}
        self.commands = []
        self.lake_version = "Lake version 5.0.0-src+abc1234 (Lean version 4.37.0)"
        self.no_build_status = 0
        self.project_inputs = []
        self.project_stdout = "✔ [10/12] Built Sol.Main (1.5s)\n"
        self.project_stderr = "✔ [12/12] Built Main (1.2s)\nsolcore prove: built 1 proof file\n"
        self.project_status = 0
        self.literal_stdout = self.project_stdout
        self.literal_stderr = self.project_stderr
        self.literal_status = 0
        self.restore_std_directory = False
        self.writes = True
        self.project_setup = None

    def module_files(self, module):
        paths = (f"lib/lean/{module}.olean", f"lib/lean/{module}.ilean", f"ir/{module}.c", f"ir/{module}.c.hash")
        files = {path: path for path in paths}
        if module == "SolStd/Std":
            files["lib/lean/SolStd/Std.olean"] = str(self.payload / "std/proofs/.solcore/SolStd")
        return files

    def module_trace(self, source):
        lean = self.payload.parent / ".elan/toolchains/leanprover--lean4---v4.37.0/bin/lean"
        library = self.payload / "lean/.lake/build/lib/lean"
        return {
            "synthetic": False,
            "schemaVersion": "2025-09-10",
            "outputs": {"o": ["d618c128a0abf160.olean"], "m": False,
                        "i": "da4c5ffea08c6fc9.ilean", "c": "710131c22bb50a6e.c"},
            "log": [{"message": f".> LEAN_PATH={library} {lean} {source} --json", "level": "trace"}],
            "inputs": [
                ["deps", [["imports", [["Solcore.Prove.Load:importAllArts", "576b02d8524b77f1"]]]]],
                ["libs", [["import dynlibs", "00000000000006bb"]]],
                [str(source), "93550bd55449dbc4"],
                ["options", [["-DwarningAsError=true", "a61e1d61617d04e8"]]],
            ],
            "depHash": "c4d65ca4a9bc677a",
        }

    def fake_module(self, name, module):
        imported = self.payload / "lean/.lake/build/lib/lean/Solcore/Prove/Load.olean"
        build = self.payload / name / ".lake/build"
        for path, contents in self.module_files(module).items():
            file = build / path
            file.parent.mkdir(parents=True, exist_ok=True)
            file.write_text(contents)
        source = f".solcore/{module}" if module == "SolStd/Std" else module
        trace = self.module_trace(f"{self.payload}/{name}/{source}.lean")
        (build / f"lib/lean/{module}.trace").write_text(json.dumps(trace))
        release.write_json(build / f"ir/{module}.setup.json",
                           {"importArts": {"Solcore.Prove.Load": [[str(imported)]]}})

    def fake_builds(self):
        for name, modules in self.STD_MODULES.items():
            package = self.payload / name
            lake = package / ".lake"
            for module in modules:
                self.fake_module(name, module)
            (lake / "config").mkdir()
            (lake / "config/lakefile.olean").write_text(str(self.payload))
            (lake / "package-overrides.json").write_text(str(self.payload))
            (package / "lake-manifest.json").write_text(str(self.payload))
        generated = self.payload / "std/proofs/.solcore/SolStd"
        generated.mkdir(parents=True)
        (generated / "Std.lean").write_text("loader\n")
        (generated / "std.sail.json").write_text("{}")

    def fake_run(self, command, *, cwd, env, text, stdout, stderr):
        self.commands.append((command, Path(cwd), env))
        out, err, status = "", "", 0
        if command == ["rustc", "-vV"]:
            out = "rustc 1.0.0\nhost: x86_64-unknown-linux-gnu"
        elif command == ["lake", "--version"]:
            if isinstance(self.lake_version, Exception):
                raise self.lake_version
            out = self.lake_version
        elif Path(command[0]).name == "solcore" and command[1:] == ["--version"]:
            out = "solcore 0.1.0"
        elif command[1] == "new":
            project = Path(command[2])
            project.mkdir()
            (project / "solcore.toml").write_text('[package]\nname = "example"\n')
            (project / "src").mkdir()
            (project / "src/main.sol").write_text("template source\n")
            (project / "proofs").mkdir()
            (project / "proofs/Main.lean").write_text("template proof\n")
        elif command[1:] == ["prove"] and cwd == self.payload / "std":
            self.fake_builds()
            out = "✔ [1/2] Built Solcore.Prove.Project.Load\n✔ [2/2] Built StdProofs\n"
        elif command[:3] == ["lake", "build", "--no-build"]:
            lake = cwd / ".lake"
            self.assertEqual([p.name for p in lake.iterdir()], ["build"])
            self.assertFalse(list((lake / "build").rglob("*.setup.json")))
            trace = release.read_json(lake / "build/lib/lean/Solcore/Abi/StaticWord.trace")
            self.assertEqual(trace["log"], [])
            (lake / "config").mkdir()
            (lake / "config/lakefile.olean").write_text(str(self.payload))
            (cwd / "lake-manifest.json").write_text(str(self.payload))
            status = self.no_build_status
        elif command[:2] == ["lake", "build"]:
            self.assertTrue((cwd / ".lake/config").is_dir())
            for module in self.EXTRA_MODULES:
                self.fake_module("lean", module)
        elif command[1:] == ["prove"]:
            self.assertEqual((cwd / "solcore.toml").read_text(), '[package]\nname = "example"\n')
            self.assertFalse((self.payload / "std/proofs/.solcore").exists())
            self.assertFalse((self.payload / "std/proofs/lake-manifest.json").exists())
            self.project_inputs.append(((cwd / "src/main.sol").read_text(), (cwd / "proofs/Main.lean").read_text()))
            if len(self.project_inputs) == 1:
                for name, modules in self.MODULES.items():
                    build = self.payload / name / ".lake/build"
                    self.assertEqual([p.name for p in build.parent.iterdir()], ["build"])
                    self.assertFalse(list(build.rglob("*.setup.json")))
                    for module in modules:
                        trace = release.read_json(build / f"lib/lean/{module}.trace")
                        self.assertEqual(trace["log"], [])
                        self.assertTrue(trace["inputs"][2][0].startswith("/solcore/"))
                if self.project_setup:
                    self.project_setup.write_text(str(self.payload))
                if self.restore_std_directory:
                    (self.payload / "std/proofs/.solcore").mkdir()
                out, err, status = self.project_stdout, self.project_stderr, self.project_status
            else:
                out, err, status = self.literal_stdout, self.literal_stderr, self.literal_status
            # Loading the library can write configuration files again.
            (self.payload / "lean/.lake/lakefile.olean").write_text(str(self.payload))
            (self.payload / "lean/lake-manifest.json").write_text(str(self.payload))
            if self.writes:
                for path in self.LOADERS:
                    (Path(cwd) / path).parent.mkdir(parents=True, exist_ok=True)
                    (Path(cwd) / path).write_text("loader\n")
        if stderr == subprocess.STDOUT:
            out += err
        return subprocess.CompletedProcess(command, status, out if stdout == subprocess.PIPE else None)

    def build(self):
        with patch.object(subprocess, "run", side_effect=self.fake_run), \
                patch.object(release, "rust_checks") as checks, redirect_stdout(io.StringIO()) as self.log:
            try:
                return release.build_native(self.root, self.output, self.metadata, 1234567890, self.env, False)
            finally:
                self.rust_checked = checks.called

    def test_release_json_records_one_source_commit_and_the_shared_toolchain(self):
        [(archive, kind, info)] = self.build()
        self.assertEqual(kind, "native")
        self.assertEqual(info["commit"], self.metadata["commit"])
        self.assertEqual(set(info), {*self.metadata, "target", "rustc", "e2e", "lean_toolchain",
                                    "built_lean_modules", "built_std_proof_files"})
        self.assertEqual(info["lean_toolchain"], "leanprover/lean4:v4.37.0")
        self.assertEqual(info["built_lean_modules"], len(self.MODULES["lean"]))
        self.assertEqual(info["built_std_proof_files"], 3)
        extracted = self.root.parent / "extracted"
        release.unpack(archive, extracted)
        name = "solcore-v0.1.0-x86_64-unknown-linux-gnu"
        self.assertEqual(release.read_json(extracted / name / "release.json"), info)
        self.assertEqual((extracted / name / "std" / "proofs" / "lean-toolchain").read_text().strip(),
                         info["lean_toolchain"])
        for path in ("lean-toolchain", "lakefile.lean", "Solcore.lean", "scripts/check-project-proofs.lean"):
            self.assertEqual((extracted / name / "lean" / path).read_bytes(),
                             (self.root / "lean" / path).read_bytes())

    def test_archive_keeps_both_builds_and_only_snapshot_manifests(self):
        [(archive, _, _)] = self.build()
        extracted = self.root.parent / "extracted"
        release.unpack(archive, extracted)
        payload = extracted / self.payload.name
        for name, modules in self.MODULES.items():
            lake = payload / name / ".lake"
            self.assertEqual([p.name for p in lake.iterdir()], ["build"])
            for module in modules:
                for path, contents in self.module_files(module).items():
                    self.assertEqual((lake / "build" / path).read_text(), contents)
        self.assertFalse((payload / "std/proofs/.solcore").exists())

        def manifests(root):
            return {p.relative_to(root): p.read_bytes() for p in root.rglob("lake-manifest.json")}

        self.assertEqual(manifests(payload), manifests(self.root))
        with tarfile.open(archive) as contents:
            self.assertEqual({entry.mtime for entry in contents}, {1234567890})
            names = contents.getnames()
            self.assertEqual(names, sorted(names, key=Path))

    def test_archive_omits_setup_files_and_preserves_trace_dependencies(self):
        [(archive, _, _)] = self.build()
        extracted = self.root.parent / "extracted"
        release.unpack(archive, extracted)
        payload = extracted / self.payload.name
        for name, modules in self.MODULES.items():
            build = payload / name / ".lake/build"
            self.assertFalse(list(build.rglob("*.setup.json")))
            for module in modules:
                trace = release.read_json(build / f"lib/lean/{module}.trace")
                source = f".solcore/{module}" if module == "SolStd/Std" else module
                expected = self.module_trace(f"/solcore/{name}/{source}.lean")
                expected["log"] = []
                self.assertEqual(list(trace), list(expected))
                self.assertEqual(list(trace["outputs"]), list(expected["outputs"]))
                self.assertEqual(trace, expected)

    def test_only_stds_loader_in_the_archive_contains_the_payload_path(self):
        [(archive, _, _)] = self.build()
        paths = {bytes(self.payload), bytes(self.payload.resolve())}
        with tarfile.open(archive) as contents:
            matches = []
            for entry in contents:
                path = Path(entry.name).relative_to(self.payload.name)
                if entry.isfile() and any(path.is_relative_to(f"{name}/.lake/build") for name in self.MODULES):
                    data = contents.extractfile(entry).read()
                    if any(prefix in data for prefix in paths):
                        matches.append(path.as_posix())
        self.assertEqual(matches, ["std/proofs/.lake/build/lib/lean/SolStd/Std.olean"])

    def test_removing_paths_twice_changes_no_bytes(self):
        self.fake_builds()

        def files():
            return {path: path.read_bytes() for path in self.payload.rglob("*") if path.is_file()}

        release.remove_proof_paths(self.payload)
        first = files()
        release.remove_proof_paths(self.payload)
        self.assertEqual(files(), first)

    def test_removes_both_payload_spellings_from_escaped_trace_strings(self):
        payload = self.root / ".." / "café"
        path = payload / "lean/.lake/build/lib/lean/Solcore.trace"
        path.parent.mkdir(parents=True)
        trace = self.module_trace(f"{payload}/lean/Solcore.lean")
        trace["inputs"][0][1].append([f"source {payload.resolve()}/lean/Solcore.lean", "93550bd55449dbc4"])
        path.write_text(json.dumps(trace))
        release.remove_proof_paths(payload)
        inputs = release.read_json(path)["inputs"]
        self.assertEqual(inputs[2][0], "/solcore/lean/Solcore.lean")
        self.assertEqual(inputs[0][1][-1][0], "source /solcore/lean/Solcore.lean")

    def test_allows_stds_loader_with_or_without_the_payload_path(self):
        path = self.payload / "std/proofs/.lake/build/lib/lean/SolStd/Std.olean"
        path.parent.mkdir(parents=True)
        for contents in (bytes(self.payload), b"loader"):
            path.write_bytes(contents)
            release.check_proof_paths(self.payload)

    def test_reports_the_count_and_up_to_five_built_files_with_paths(self):
        payload = self.root / ".." / self.payload.name
        build = payload / "lean/.lake/build/lib/lean"
        (build / "SolStd").mkdir(parents=True)
        (build / "SolStd/Std.olean").write_bytes(bytes(payload))
        for index in range(5):
            path = payload if index % 2 else payload.resolve()
            (build / f"File{index}.olean").write_bytes(b"\xff" + bytes(path) + b"\x00")
        with self.assertRaises(release.ReleaseError) as caught:
            release.check_proof_paths(payload)
        message = str(caught.exception)
        self.assertIn("6 total", message)
        self.assertIn("lean/.lake/build/lib/lean/File0.olean", message)
        self.assertEqual(message.count(".olean"), 5)

    def test_reports_a_json_file_with_escaped_path_separators(self):
        setup = self.payload / "lean/.lake/build/ir/Solcore.setup.json"
        setup.parent.mkdir(parents=True)
        setup.write_text(json.dumps({"oleans": [r"C:\work\payload\lean\Solcore.olean"]}))
        with patch.object(release, "payload_paths", return_value=[r"C:\work\payload"]):
            with self.assertRaisesRegex(release.ReleaseError, "Solcore.setup.json"):
                release.check_proof_paths(self.payload)

    def test_stops_if_the_template_writes_a_path_back(self):
        self.project_setup = self.payload / "std/proofs/.lake/build/ir/StdProofs.setup.json"
        with self.assertRaisesRegex(release.ReleaseError, "StdProofs.setup.json"):
            self.build()
        self.assertFalse((self.payload / "release.json").exists())
        self.assertFalse(list(self.output.iterdir()))

    def test_proving_targets_include_root_files_and_exclude_test_components(self):
        for name in ("Abi.lean", "Evm/TestCase.lean", "Evm/Tests.lean", "Prove/Project/Test/Load.lean"):
            path = self.root / "lean/Solcore" / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.touch()
        self.assertEqual(release.proving_targets(self.root), [
            "+Solcore.Abi", "+Solcore.Abi.StaticWord", "+Solcore.Evm.TestCase", "+Solcore.Prove.Project.Load"])

    def test_missing_proving_sources_reject_an_empty_target_list(self):
        with self.assertRaisesRegex(release.ReleaseError, "No proving modules"):
            release.proving_targets(self.payload)

    def test_builds_std_and_checks_the_proving_modules_before_the_template(self):
        self.build()
        self.assertEqual(self.commands[1][:2], (["lake", "--version"], self.root / "std/proofs"))
        self.assertEqual(self.commands[2][0][:2], ["cargo", "build"])
        [(std, std_root, std_env), build, check, (create, parent, create_env), (command, cwd, env), literal] = [
            entry for entry in self.commands if entry[0][1] in ("new", "prove") or entry[0][:2] == ["lake", "build"]]
        compiler = str(self.payload / "solcore")
        self.assertEqual(std, [compiler, "prove"])
        self.assertEqual(std_root, self.payload / "std")
        targets = ["+Solcore.Abi.StaticWord", "+Solcore.Prove.Project.Load"]
        self.assertEqual(build, (["lake", "build", *targets], self.payload / "lean", std_env))
        self.assertEqual(check, (["lake", "build", "--no-build", *targets], self.payload / "lean", std_env))
        self.assertEqual(create, [compiler, "new", str(cwd)])
        self.assertEqual(parent, cwd.parent)
        self.assertEqual(command, [compiler, "prove"])
        self.assertEqual(literal, (command, cwd, env))
        self.assertFalse(cwd.is_relative_to(self.root.parent))
        for process_env in (std_env, create_env, env):
            self.assertNotIn("SOLCORE_STD", process_env)
            self.assertEqual(process_env["LAKE_NO_CACHE"], "true")

    def test_proves_the_template_then_a_uint256_literal(self):
        self.build()
        template, (source, proof) = self.project_inputs
        self.assertEqual(template, ("template source\n", "template proof\n"))
        self.assertTrue(source.startswith("pragma solcore;\n\nimport * from std;\nimport * from std.dispatch;"))
        self.assertIn("count: uint256;", source)
        self.assertIn("function read() public returns (uint256) {\n        return count;", source)
        self.assertIn("function bump() public {\n        count = count + 1;", source)
        self.assertEqual(proof, "import StdProofs\nimport Sol.Main\n")

    def test_stops_before_the_literal_if_the_template_restores_stds_directory(self):
        self.restore_std_directory = True
        with self.assertRaisesRegex(release.ReleaseError, r"std/proofs/\.solcore.*must not find its document"):
            self.build()
        self.assertEqual(len(self.project_inputs), 1)
        self.assertFalse(list(self.output.iterdir()))

    def test_rejects_a_library_build_on_stdout_when_proving_the_literal(self):
        self.literal_stdout += "✔ [42/50] Built Solcore.Prove.Load (1.1s)\n"
        with self.assertRaisesRegex(release.ReleaseError, "rebuilt Solcore.Prove.Load"):
            self.build()
        self.assertFalse(list(self.output.iterdir()))

    def test_rejects_a_std_loader_build_on_stderr_when_proving_the_literal(self):
        self.literal_stderr += "✔ [42/50] Built SolStd.Std (1.1s)\n"
        with self.assertRaisesRegex(release.ReleaseError, "rebuilt SolStd.Std"):
            self.build()
        self.assertFalse(list(self.output.iterdir()))

    def test_literal_failure_shows_the_log_and_stops_before_packing(self):
        self.literal_status = 1
        self.literal_stderr = "could not load Sol.Main\n"
        with self.assertRaises(subprocess.CalledProcessError):
            self.build()
        self.assertIn("could not load Sol.Main", self.log.getvalue())
        self.assertFalse(list(self.output.iterdir()))

    def test_stale_proving_module_stops_packaging(self):
        self.no_build_status = 3
        with self.assertRaisesRegex(release.ReleaseError, "lake build --no-build"):
            self.build()
        self.assertFalse((self.payload / "release.json").exists())
        self.assertFalse(list(self.output.iterdir()))

    def test_missing_ir_is_an_incomplete_build(self):
        self.fake_builds()
        (self.payload / "lean/.lake/build/ir/Solcore/Prove/Project/Load.c").unlink()
        with self.assertRaisesRegex(release.ReleaseError, "Incomplete proof build"):
            release.proof_counts(self.payload)

    def test_rejects_a_library_build_on_stdout(self):
        self.project_stdout += "✔ [42/50] Built Solcore.Prove.Project.Load (1.1s)\n"
        with self.assertRaisesRegex(release.ReleaseError, "rebuilt Solcore.Prove.Project.Load"):
            self.build()
        self.assertFalse(list(self.output.iterdir()))

    def test_rejects_a_std_build_on_stderr(self):
        self.project_stderr += "✔ [42/50] Built StdProofs.Law (1.1s)\n"
        with self.assertRaisesRegex(release.ReleaseError, "rebuilt StdProofs.Law"):
            self.build()
        self.assertFalse(list(self.output.iterdir()))

    def test_checks_module_roots_and_stds_loader(self):
        for module in ("Solcore", "SolcoreSource.Std", "StdProofs", "SolStd.Std"):
            with self.subTest(module=module), self.assertRaisesRegex(release.ReleaseError, module):
                release.check_proof_output(f"Built {module}\n")
        release.check_proof_output("Built Sol.Main\nBuilt Main\nBuilt StdProofsExample\n")

    def test_project_failure_shows_the_log_and_stops_before_packing(self):
        self.project_status = 1
        self.project_stderr = "proof check failed\n"
        with self.assertRaises(subprocess.CalledProcessError):
            self.build()
        self.assertIn("proof check failed", self.log.getvalue())
        self.assertFalse(list(self.output.iterdir()))

    def test_project_requires_both_loaders(self):
        self.writes = False
        with self.assertRaisesRegex(release.ReleaseError, "did not write proofs/.solcore/Sol/Main.lean"):
            self.build()
        self.assertFalse(list(self.output.iterdir()))

    def test_requires_the_pinned_lean_from_lake_before_rust_checks(self):
        for result in (FileNotFoundError(), subprocess.CalledProcessError(1, "lake"),
                       "Lake version 4.37.0 (Lean version 4.37.00)", "Lake version 4.37.0"):
            self.lake_version = result
            with self.subTest(result=result), self.assertRaisesRegex(
                    release.ReleaseError, "leanprover/lean4:v4.37.0.*elan"):
                self.build()
            self.assertFalse(self.rust_checked)

    def test_toolchains_must_be_present_valid_and_equal_before_building(self):
        path = self.root / "lean" / "lean-toolchain"
        for text in ("", "one two", "one\ntwo"):
            path.write_text(text)
            with self.subTest(text=text), self.assertRaisesRegex(release.ReleaseError, "one toolchain"):
                release.proof_toolchain(self.root)
        path.write_text("leanprover/lean4:v4.32.0\n")
        with self.assertRaisesRegex(release.ReleaseError, "different toolchains"):
            self.build()
        self.assertFalse(self.rust_checked)
        path.unlink()
        with self.assertRaisesRegex(release.ReleaseError, "Missing lean/lean-toolchain"):
            self.build()
        self.assertFalse(self.rust_checked)


class SnapshotTests(unittest.TestCase):
    def test_preparation_uses_only_committed_sources_and_rejects_dirty_rebuild(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "repo"
            root.mkdir()
            (root / "Cargo.toml").write_text('[workspace.package]\nversion = "0.1.0"\n')
            (root / "playground").mkdir()
            (root / "crates").mkdir()
            release.write_json(root / "playground" / "package.json", {"version": "0.1.0"})
            release.write_json(root / "playground" / "package-lock.json",
                               {"version": "0.1.0", "packages": {"": {"version": "0.1.0"}}})
            (root / "releases").mkdir()
            (root / "releases" / "v0.1.0.md").write_text("Initial release\n")
            for command in (("init", "--quiet"), ("add", "."),
                            ("-c", "user.name=Release test", "-c", "user.email=test@example.invalid",
                             "commit", "--quiet", "-m", "Release fixture")):
                subprocess.run(["git", *command], cwd=root, check=True)
            (root / ".env").write_text("DO_NOT_DISTRIBUTE=secret\n")
            output = Path(tmp) / "bundle"
            args = argparse.Namespace(output=output, components=[], e2e=False)
            with patch.object(release, "ROOT", root):
                release.prepare(args)
                manifest = release.verify_bundle(output)
                source = next(name for name, info in manifest["assets"].items() if info["kind"] == "source")
                extracted = Path(tmp) / "extracted"
                release.unpack(output / source, extracted)
                self.assertFalse(list(extracted.rglob(".env")))
                self.assertEqual((extracted / "solcore-v0.1.0" / "releases" / "v0.1.0.md").read_text(),
                                 "Initial release\n")
                (root / "releases" / "v0.1.0.md").write_text("Uncommitted change\n")
                args.output = Path(tmp) / "dirty"
                with self.assertRaisesRegex(release.ReleaseError, "Commit tracked changes"):
                    release.prepare(args)
                self.assertFalse(args.output.exists())


if __name__ == "__main__":
    unittest.main()
