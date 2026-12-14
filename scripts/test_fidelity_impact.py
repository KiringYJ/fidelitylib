"""Tests for local migration impact planning."""

import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from dag_traversal import _parse_all_imports
from fidelity_impact import _plan


class ImportBatchTests(unittest.TestCase):
    def test_strict_parsing_rejects_partial_results(self):
        entry = {
            "errors": ["unexpected token «不完整»"],
            "result": {"imports": [{"module": "Mathlib.Seed"}]},
        }
        result = subprocess.CompletedProcess([], 0, json.dumps({"imports": [entry]}), "")
        path = Path("Mathlib/測試.lean")
        with patch("dag_traversal.subprocess.run", return_value=result) as run:
            with self.assertRaisesRegex(RuntimeError, "unexpected token"):
                _parse_all_imports([path], Path("."), strict=True)
        self.assertEqual(run.call_args.kwargs["input"], str(path))
        self.assertEqual(run.call_args.kwargs["encoding"], "utf-8")


class ImpactTests(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.git("init", "--quiet")
        self.write("Mathlib/Seed.lean", "")
        self.write("Mathlib/Old.lean", "")
        self.write("Mathlib/Gone.lean", "")
        self.write("Mathlib/Direct.lean", "import Mathlib.Seed")
        self.write("Mathlib/OldUser.lean", "import Mathlib.Old")
        self.write("Mathlib/GoneUser.lean", "import Mathlib.Gone")
        self.write("Mathlib/Leaf.lean", "import Mathlib.Direct")
        self.write("Mathlib.lean", "import Mathlib.Leaf")
        self.write("MathlibTest/UmbrellaUser.lean", "import Mathlib")
        self.write("MathlibTest/UmbrellaIndirect.lean", "import MathlibTest.UmbrellaUser")
        self.write("FidelityTest/Focused.lean", "import Mathlib.Seed")
        self.write(".gitignore", "/.lake/\n/Mathlib/Ignored.lean\n")
        self.write("lean-toolchain", "old")
        self.git("add", ".")
        self.git("commit", "--quiet", "-m", "test fixture")
        self.parser = self.enterContext(patch("fidelity_impact._parse_all_imports"))
        self.parser.side_effect = self.parse_fixture_imports

    def parse_fixture_imports(self, paths, _root, *, strict):
        self.assertTrue(strict)
        fixtures = {
            "Mathlib/Direct.lean": ["Mathlib.Seed"],
            "Mathlib/OldUser.lean": ["Mathlib.Old"],
            "Mathlib/GoneUser.lean": ["Mathlib.Gone"],
            "Mathlib/Leaf.lean": ["Mathlib.Direct"],
            "Mathlib.lean": ["Mathlib.Leaf"],
            "MathlibTest/UmbrellaUser.lean": ["Mathlib"],
            "MathlibTest/UmbrellaIndirect.lean": ["MathlibTest.UmbrellaUser"],
            "FidelityTest/Focused.lean": ["Mathlib.Seed"],
            "Mathlib/New.lean": ["Mathlib.Seed"],
        }
        return {path: fixtures.get(path.as_posix(), []) for path in paths}

    def git(self, *args):
        result = subprocess.run(
            ["git", "-c", "user.name=Fixture", "-c", "user.email=fixture@example.com",
             "-c", "commit.gpgsign=false", *args],
            cwd=self.root, check=True, capture_output=True,
        )
        return result.stdout.decode().strip()

    def write(self, name, contents):
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(contents, encoding="utf-8")

    def test_git_changes_include_rename_deletion_and_untracked_sources(self):
        self.git("mv", "Mathlib/Old.lean", "Mathlib/Renamed.lean")
        (self.root / "Mathlib/Gone.lean").unlink()
        self.write("Mathlib/Seed.lean", "def example := 1\n")
        self.write("Mathlib/New.lean", "import Mathlib.Seed")
        self.write("Mathlib/Ignored.lean", "import Mathlib.Seed")
        self.write(".lake/packages/local/Mathlib/Vendored.lean", "import Mathlib.Seed")
        report = _plan(self.root, "HEAD", [], 2)
        self.assertEqual(report["changed"], [
            "Mathlib.Gone", "Mathlib.New", "Mathlib.Old", "Mathlib.Renamed", "Mathlib.Seed",
        ])
        self.assertEqual(report["missing"], ["Mathlib.Gone", "Mathlib.Old"])
        self.assertTrue({"Mathlib.OldUser", "Mathlib.GoneUser"} <= set(report["affected"]))
        self.assertTrue({"MathlibTest.UmbrellaIndirect", "Mathlib.Leaf"} <= set(report["affected"]))
        self.assertEqual(report["consumers"], ["Mathlib.Direct", "Mathlib.GoneUser"])
        self.assertFalse(report["broad"])

    def test_explicit_modules_ignore_git_changes_and_exclude_umbrella_consumers(self):
        self.write("lean-toolchain", "new")
        self.write("Mathlib/Gone.lean", "-- edited")
        report = _plan(self.root, "invalid-base", ["Mathlib.Seed"], 10)
        self.assertEqual(report["changed"], ["Mathlib.Seed"])
        self.assertEqual(report["affected_count"], 6)
        self.assertEqual(report["consumers"], [
            "Mathlib.Direct", "FidelityTest.Focused", "Mathlib.Leaf",
        ])
        self.assertFalse(report["broad"])

    def test_broad_configuration_change(self):
        self.write("lean-toolchain", "new")
        report = _plan(self.root, "HEAD", [], 4)
        self.assertTrue(report["broad"])
        self.assertEqual(report["broad_paths"], ["lean-toolchain"])
        self.assertEqual(report["consumers"], [])

    def test_base_can_be_an_earlier_commit(self):
        base = self.git("rev-parse", "HEAD")
        self.write("Mathlib/Seed.lean", "-- edited")
        self.git("add", "Mathlib/Seed.lean")
        self.git("commit", "--quiet", "-m", "edit seed")
        self.assertEqual(_plan(self.root, base, [], 0)["changed"], ["Mathlib.Seed"])
        self.assertEqual(_plan(self.root, "HEAD", [], 0)["changed"], [])

    def test_import_failure_cannot_produce_an_incomplete_plan(self):
        self.parser.side_effect = RuntimeError("invalid Lean header")
        with self.assertRaisesRegex(RuntimeError, "invalid Lean header"):
            _plan(self.root, "HEAD", ["Mathlib.Seed"], 10)


if __name__ == "__main__":
    unittest.main()
