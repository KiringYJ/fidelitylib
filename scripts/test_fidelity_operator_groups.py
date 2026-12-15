"""Check coverage and evidence reuse for companion operator audits."""

import contextlib
import io
import json
from pathlib import Path
import subprocess
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from operator_fidelity_packages import (
    AUDITOR, AuditReuse, batch_basis, main, plan_batches, run_audit, saved_batches,
)


PACKAGE = "MathlibTest"
A, B, C, D, E = (f"{PACKAGE}.{name}" for name in "ABCDE")


def collision(source: Path) -> bytes:
    return f"{source}:1:0: error: import Example failed, environment already contains 'f' from X\n".encode()


class OperatorGroupTests(unittest.TestCase):
    def test_partition_reconciles_additions_removals_and_unchanged_groups(self):
        previous = saved_batches(PACKAGE, {"batches": [
            {"modules": [A, B]}, {"modules": [C]}, {"modules": [D]},
        ]})
        self.assertEqual(plan_batches((A, B, C, E), previous), [(A, B), (C,), (E,)])
        self.assertEqual(plan_batches((B, E), previous), [(B,), (E,)])
        self.assertEqual(plan_batches((E,), previous), [(E,)])

    def test_missing_or_malformed_partition_uses_current_modules(self):
        for payload in (
            None, {}, {"batches": "broken"}, {"batches": [{}]}, {"batches": [{"modules": []}]},
            {"batches": [{"modules": [A]}, {"modules": [A]}]},
            {"batches": [{"modules": [A, "FidelityTest.Foreign"]}]},
        ):
            with self.subTest(payload=payload):
                self.assertEqual(plan_batches((A, B), saved_batches(PACKAGE, payload)), [(A, B)])

    def test_batch_reuse_keeps_report_and_checks_all_inputs(self):
        keys = {A: "a", B: "b", C: "c", AUDITOR: "support"}
        report = b"Auditing test declarations.\n"
        with tempfile.TemporaryDirectory() as directory, contextlib.redirect_stdout(io.StringIO()):
            root = Path(directory)
            with patch("operator_fidelity_packages.subprocess.run") as lean:
                lean.return_value = subprocess.CompletedProcess([], 0, report)
                original = AuditReuse({}, "basis", keys.get)
                self.assertTrue(run_audit(PACKAGE, (A, B), root, PACKAGE, "plugin", original))
                self.assertTrue(run_audit(PACKAGE, (C,), root, PACKAGE, "plugin", original))
                self.assertEqual((original.hits, original.misses), (0, 2))
                previous = saved_batches(PACKAGE, {"batches": original.completed})
                for log in root.glob("*.log"):
                    log.unlink()

                keys[B] = "changed-b"
                lean.reset_mock()
                updated = AuditReuse(previous, "basis", keys.get)
                self.assertTrue(run_audit(PACKAGE, (A, B), root, PACKAGE, "plugin", updated))
                self.assertTrue(run_audit(PACKAGE, (C,), root, PACKAGE, "plugin", updated))
                self.assertEqual((updated.hits, updated.misses), (1, 1))
                lean.assert_called_once()
                self.assertEqual(len(list(root.glob("*.log"))), 2)
                self.assertTrue(all(log.read_bytes() == report for log in root.glob("*.log")))

                keys[AUDITOR] = "changed-support"
                self.assertTrue(run_audit(PACKAGE, (C,), root, PACKAGE, "plugin", updated))
                self.assertEqual((updated.hits, updated.misses), (1, 2))

    def test_batch_without_valid_evidence_runs_fresh(self):
        report = b"Audited.\n"
        with tempfile.TemporaryDirectory() as directory, contextlib.redirect_stdout(io.StringIO()):
            root = Path(directory)
            with patch("operator_fidelity_packages.subprocess.run") as lean:
                lean.return_value = subprocess.CompletedProcess([], 0, report)
                original = AuditReuse({}, "basis", lambda module: module)
                self.assertTrue(run_audit(PACKAGE, (A,), root, PACKAGE, "plugin", original))
                previous = saved_batches(PACKAGE, {"batches": original.completed})
                new_basis = AuditReuse(previous, "other-basis", lambda module: module)
                self.assertTrue(run_audit(PACKAGE, (A,), root, PACKAGE, "plugin", new_basis))
                incomplete = AuditReuse(previous, "basis", lambda module: None)
                self.assertTrue(run_audit(PACKAGE, (A,), root, PACKAGE, "plugin", incomplete))
                previous[(A,)]["report"] = "not base64"
                corrupted = AuditReuse(previous, "basis", lambda module: module)
                self.assertTrue(run_audit(PACKAGE, (A,), root, PACKAGE, "plugin", corrupted))
                self.assertEqual(lean.call_count, 4)

    def test_basis_requires_context_and_actual_plugin_bytes(self):
        with tempfile.TemporaryDirectory() as directory:
            plugin = Path(directory) / "plugin"
            plugin.write_bytes(b"plugin version 1")
            with patch.dict("os.environ", {"FIDELITY_CACHE_CONTEXT": "invalid"}):
                self.assertIsNone(batch_basis(str(plugin)))
            with patch.dict("os.environ", {"FIDELITY_CACHE_CONTEXT": "a" * 64}):
                original = batch_basis(str(plugin))
                self.assertIsNotNone(original)
                plugin.write_bytes(b"plugin version 2")
                self.assertNotEqual(batch_basis(str(plugin)), original)
                plugin.unlink()
                self.assertIsNone(batch_basis(str(plugin)))

    def test_only_pure_import_collisions_split_and_each_leaf_is_retained(self):
        def run(args, **kwargs):
            source = Path(args[-1])
            if f"import {A}\nimport {B}\n" in source.read_text(encoding="utf-8"):
                return subprocess.CompletedProcess(args, status, collision(source) + extra)
            return subprocess.CompletedProcess(args, 0, b"Audited.\n")

        with tempfile.TemporaryDirectory() as directory, contextlib.redirect_stdout(io.StringIO()):
            root = Path(directory)
            for status, extra, expected in (
                (1, b"", True), (1, b"error: audit failed\n", False),
                (1, b"unrecognized extra output\n", False), (2, b"", False),
            ):
                with self.subTest(status=status, extra=extra):
                    reuse = AuditReuse({}, None, lambda module: None)
                    with patch("operator_fidelity_packages.subprocess.run", side_effect=run) as lean:
                        self.assertEqual(run_audit(PACKAGE, (A, B), root, PACKAGE, "plugin", reuse),
                                         expected)
                        self.assertEqual(lean.call_count, 3 if expected else 1)
                        self.assertEqual(reuse.completed, [{"modules": [A]}, {"modules": [B]}]
                                         if expected else [])

    def test_cli_rediscovers_modules_and_saves_only_successful_packages(self):
        cache = {}
        dependencies = {module: module for module in (A, B, C, AUDITOR)}
        reuse_module = SimpleNamespace(
            load_cache=lambda name, key: cache.get((name, key)),
            save_cache=lambda name, key, payload: cache.update({(name, key): payload}),
            module_key=dependencies.get,
        )
        audits = []

        def run(args, **kwargs):
            if "query" in args:
                return subprocess.CompletedProcess(args, 0, json.dumps("plugin"))
            source = Path(args[-1])
            modules = tuple(line.removeprefix("import ") for line in source.read_text(
                encoding="utf-8").splitlines() if line.startswith(f"import {PACKAGE}."))
            audits.append(modules)
            if modules == (A, B):
                return subprocess.CompletedProcess(args, 1, collision(source))
            if C in modules and dependencies[C] == "broken":
                return subprocess.CompletedProcess(args, 1, b"error: failed audit\n")
            return subprocess.CompletedProcess(args, 0, b"Audited.\n")

        with tempfile.TemporaryDirectory() as directory, contextlib.redirect_stdout(io.StringIO()):
            root = Path(directory)
            (root / "plugin").write_bytes(b"plugin")
            tests = root / PACKAGE
            tests.mkdir()
            for name in ("A", "B"):
                (tests / f"{name}.lean").touch()

            with (patch("operator_fidelity_packages.ROOT", root),
                  patch("operator_fidelity_packages.subprocess.run", side_effect=run),
                  patch.dict("sys.modules", fidelity_reuse=reuse_module),
                  patch.dict("os.environ", CI="", GITHUB_ACTIONS="", FIDELITY_CACHE_CONTEXT="a" * 64,
                             FIDELITY_CACHE_READ=str(root), FIDELITY_CACHE_WRITE=str(root)),
                  patch("sys.argv", ["operator_fidelity_packages.py", "--reuse", PACKAGE])):
                self.assertEqual(main(), 0)
                self.assertEqual(audits, [(A, B), (A,), (B,)])
                audits.clear()
                self.assertEqual(main(), 0)
                self.assertEqual(audits, [])

                (tests / "B.lean").unlink()
                (tests / "C.lean").touch()
                self.assertEqual(main(), 0)
                self.assertEqual(audits, [(C,)])

                successful = cache.copy()
                audits.clear()
                dependencies[C] = "broken"
                self.assertEqual(main(), 1)
                self.assertEqual(audits, [(C,)])
                self.assertEqual(cache, successful)

                audits.clear()
                dependencies[C] = "fixed"
                with patch("sys.argv", ["operator_fidelity_packages.py", PACKAGE]):
                    self.assertEqual(main(), 0)
                self.assertEqual(audits, [(A, C)])
                self.assertEqual(cache, successful)

                audits.clear()
                with patch.dict("os.environ", FIDELITY_CACHE_WRITE=""):
                    self.assertEqual(main(), 0)
                self.assertEqual(audits, [(A, C)])
                self.assertEqual(cache, successful)

                audits.clear()
                with patch.dict("os.environ", CI="true"):
                    self.assertEqual(main(), 0)
                self.assertEqual(audits, [(A, C)])
                self.assertEqual(cache, successful)


if __name__ == "__main__":
    unittest.main()
