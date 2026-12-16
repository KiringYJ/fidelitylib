"""Check isolation, live coverage, and local reuse of companion operator audits."""

from contextlib import redirect_stderr, redirect_stdout
import hashlib
from io import StringIO
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

import fidelity_reuse as cache
import operator_fidelity_packages as audit


A = "MathlibTest.A"
B = "MathlibTest.Nested.B"
C = "MathlibTest.C"


def receipt(module, owners=3, total=5):
    return f"Verified {module}: {owners} declarations, {total} including Mathlib support\n".encode()


class OperatorModuleTests(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.executable = self.root / "operatorFidelityModule"
        self.executable.write_bytes(b"worker version 1")
        self.evidence = self.root / "evidence"
        self.reports = self.root / ".lake" / "operator-fidelity-packages"
        self.coverage = self.reports / "coverage.json"
        self.keys = {module: module for module in (A, B, C, audit.AUDITOR)}
        self.outcomes = {}
        self.enterContext(patch.dict(os.environ, {
            "CI": "", "GITHUB_ACTIONS": "",
            "FIDELITY_CACHE_CONTEXT": "a" * 64,
            "FIDELITY_CACHE_READ": str(self.evidence),
            "FIDELITY_CACHE_WRITE": str(self.evidence),
        }))
        self.enterContext(patch.object(audit, "module_key", self.keys.get))
        self.enterContext(patch.object(audit, "ROOT", self.root))
        self.enterContext(patch.object(
            audit, "worker_environment", return_value=(self.executable, {"LEAN_PATH": "test"}),
        ))
        self.worker = self.enterContext(patch.object(audit.subprocess, "run", side_effect=self.run_worker))

    def source(self, module):
        path = self.root.joinpath(*module.split(".")).with_suffix(".lean")
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text("module\n", encoding="utf-8")
        return path

    def run_worker(self, args, **kwargs):
        executable, module = args
        self.assertEqual(Path(executable), self.executable)
        self.assertEqual(kwargs["cwd"], self.root)
        self.assertEqual(kwargs["env"]["LEAN_PATH"], "test")
        success = receipt(module, 0, 0) if "." not in module else receipt(module)
        code, report = self.outcomes.get(module, (0, success))
        return subprocess.CompletedProcess(args, code, report)

    def run_cli(self, *args, status=0):
        self.worker.reset_mock()
        output = StringIO()
        with (
            patch.object(sys, "argv", ["operator_fidelity_packages.py", *args]),
            redirect_stdout(output),
            redirect_stderr(output),
        ):
            result = audit.main()
        self.assertEqual(result, status, output.getvalue())
        return [call.args[0][1] for call in self.worker.call_args_list]

    def test_default_isolates_every_companion_module_including_umbrella_roots(self):
        expected = (
            "Archive", "Archive.Examples.One", "Counterexamples", "Counterexamples.Example",
            "Wanted", "Wanted.Example", A, B, "FidelityTest.Linter.OperatorFidelityAdditional",
        )
        for module in (
            *expected, "FidelityTest.Linter.OperatorFidelity",
            "FidelityTest.Linter.OperatorFidelityFull", "Mathlib.Unrelated",
        ):
            self.source(module)
        (self.root / "Archive" / "README.md").touch()
        self.assertCountEqual(self.run_cli("--jobs", "3"), expected)
        rows = json.loads(self.coverage.read_bytes())
        self.assertCountEqual([row["module"] for row in rows], expected)
        for row in rows:
            owners, support = (3, 2) if "." in row["module"] else (0, 0)
            self.assertEqual((row["owners"], row["support"], row["reused"]), (owners, support, False))
            report = (self.reports / row["report"]).read_bytes()
            self.assertEqual(report, receipt(row["module"], owners, owners + support))
            self.assertEqual(row["sha256"], hashlib.sha256(report).hexdigest())

    def test_green_exit_requires_valid_receipt_and_failed_import_is_never_retried(self):
        self.source(A)
        self.source(B)
        for code, report in (
            (0, b""),
            (0, receipt(B)),
            (0, receipt(A, 6, 5)),
            (0, receipt(A, -1, 5)),
            (0, receipt(A) + b"incomplete audit\n"),
            (1, b"error: import Example failed, environment already contains 'f' from X\n"),
            (1, receipt(A)),
        ):
            with self.subTest(code=code, report=report):
                self.outcomes.clear()
                self.assertCountEqual(self.run_cli("MathlibTest"), [A, B])
                self.assertTrue(self.coverage.exists())
                self.outcomes[A] = (code, report)
                self.assertCountEqual(self.run_cli("MathlibTest", status=1), [A, B])
                self.assertFalse(self.coverage.exists())

    def test_reuse_uses_live_sources_and_publishes_reports_for_cached_modules(self):
        path_a = self.source(A)
        self.source(B)
        self.assertCountEqual(self.run_cli("--reuse", "MathlibTest"), [A, B])
        for log in self.reports.glob("*.log"):
            log.unlink()
        self.assertEqual(self.run_cli("--reuse", "MathlibTest"), [])
        self.assertCountEqual([log.read_bytes() for log in self.reports.glob("*.log")],
                              [receipt(A), receipt(B)])

        path_a.unlink()
        self.source(C)
        self.assertEqual(self.run_cli("--reuse", "MathlibTest"), [C])
        rows = json.loads(self.coverage.read_bytes())
        self.assertCountEqual([(row["module"], row["reused"]) for row in rows], [(B, True), (C, False)])

    def test_reuse_invalidates_only_changed_module_until_worker_or_context_changes(self):
        self.source(A)
        self.source(B)
        self.assertCountEqual(self.run_cli("--reuse", "MathlibTest"), [A, B])
        self.keys[A] = "A with new transitive artifact"
        self.assertEqual(self.run_cli("--reuse", "MathlibTest"), [A])
        self.executable.write_bytes(b"worker version 2")
        self.assertCountEqual(self.run_cli("--reuse", "MathlibTest"), [A, B])
        os.environ["FIDELITY_CACHE_CONTEXT"] = "b" * 64
        self.assertCountEqual(self.run_cli("--reuse", "MathlibTest"), [A, B])
        self.keys[audit.AUDITOR] = "auditor with new transitive artifact"
        self.assertCountEqual(self.run_cli("--reuse", "MathlibTest"), [A, B])
        self.assertEqual(self.run_cli("--reuse", "MathlibTest"), [])

    def test_corrupt_module_cache_is_a_miss(self):
        self.source(A)
        self.assertEqual(self.run_cli("--reuse", "MathlibTest"), [A])
        [entry] = self.evidence.rglob("*.json")
        self.source(B)
        self.assertEqual(self.run_cli("--reuse", "MathlibTest"), [B])
        entry.write_bytes(b"corrupt cache data")
        self.assertEqual(self.run_cli("--reuse", "MathlibTest"), [A])
        self.assertEqual(self.run_cli("--reuse", "MathlibTest"), [])

    def test_cached_report_still_requires_receipt_for_its_module(self):
        self.source(A)
        with patch.object(audit, "save_cache", wraps=cache.save_cache) as save:
            self.assertEqual(self.run_cli("--reuse", "MathlibTest"), [A])
            name, key, _ = save.call_args.args
        cache.save_cache(name, key, {"report": receipt(B).decode()})
        self.assertEqual(self.run_cli("--reuse", "MathlibTest"), [A])

    def test_unavailable_module_key_cannot_reuse_or_record_a_pass(self):
        self.source(A)
        self.source(B)
        self.assertCountEqual(self.run_cli("--reuse", "MathlibTest"), [A, B])
        del self.keys[A]
        self.assertEqual(self.run_cli("--reuse", "MathlibTest"), [A])
        self.assertEqual(self.run_cli("--reuse", "MathlibTest"), [A])

    def test_ci_never_reads_or_writes_reuse_evidence(self):
        self.source(A)
        self.assertEqual(self.run_cli("--reuse", "MathlibTest"), [A])
        for variable in ("CI", "GITHUB_ACTIONS"):
            with (
                self.subTest(variable=variable),
                patch.dict(os.environ, {variable: "true"}),
                patch.object(audit, "load_cache") as read,
                patch.object(audit, "save_cache") as write,
            ):
                self.assertEqual(self.run_cli("--reuse", "MathlibTest"), [A])
                read.assert_not_called()
                write.assert_not_called()


if __name__ == "__main__":
    unittest.main()
