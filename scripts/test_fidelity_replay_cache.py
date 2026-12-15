"""Local reuse must preserve the live priority audit and its two evidence policies."""

from contextlib import redirect_stderr, redirect_stdout
from io import StringIO
import json
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import fidelity_reuse as reuse
import priority_independence_audit as audit


class ReplayCacheTest(unittest.TestCase):
    def setUp(self) -> None:
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.cache = self.root / "cache"
        self.enterContext(patch.dict(os.environ, {
            "FIDELITY_CACHE_CONTEXT": "a" * 64, "FIDELITY_CACHE_READ": str(self.cache),
            "FIDELITY_CACHE_WRITE": str(self.cache),
        }))
        for var in ("CI", "GITHUB_ACTIONS"):
            os.environ.pop(var, None)
        for name in ("lean-toolchain", "lakefile.lean", "Auditor.lean", "Collector.olean", "Core.olean"):
            (self.root / name).write_bytes(b"original")
        self.work = [
            {"path": module + ".lean", "module": module, "targets": ["Library"], "package": ".",
             "invocation": "lake-module"}
            for module in ("A", "B")
        ]
        for entry in self.work:
            (self.root / entry["path"]).write_bytes(b"module\n")
        self.version = "Lean test"
        self.keys = {"A": "1" * 64, "B": "2" * 64}
        self.captured = []
        self.unknown = set()
        self.failures = set()
        self.inventory_calls = 0
        self.enterContext(patch.multiple(
            audit, ROOT=self.root, AUDIT_INPUTS=["Auditor.lean"], CERTIFIED=("A.lean", "B.lean"),
            FIRST_WAVE=("A.lean", "B.lean"), executable=self.execute, warm_setup=self.setup_module,
            existing_workspace_command=lambda cwd, *args: ["lean", *args],
        ))
        self.enterContext(patch.object(reuse, "module_key", self.keys.get))

    def setup_module(self, cwd, source, version):
        artifact = "Collector" if source == audit.COLLECTOR else "Core"
        setup = {"name": Path(source).stem, "importArts": {artifact: [[str(self.root / (artifact + ".olean"))]]}}
        return setup, ["lakefile.lean"]

    def execute(self, args, **kwargs):
        if args == ["lean"]:
            self.inventory_calls += 1
            return json.dumps({"schema_version": audit.WORKLIST_SCHEMA_VERSION, "files": self.work})
        if args[0] == "git":
            return "A.lean\0B.lean\0"
        if args == ["lean", "--version"]:
            return self.version
        self.assertEqual(args[1], "--run-existing")
        path = args[-3]
        module = Path(path).stem
        self.captured.append(module)
        commands = [{"key": "0:6:0", "coverage": "unknown" if module in self.unknown else "no-choice",
                     "reason": "test coverage"}]
        audit.save_json(self.root / args[-1], {
            "schema_version": 1, "module": module, "path": path, "reached_end": True,
            "errors": ["frontend failed"] if module in self.failures else [], "native_queries": [{"count": 3}],
            "commands": commands, "command_verdicts": commands, "sites": [], "site_verdicts": [],
            "producers": [], "producer_verdicts": [], "cast_sites": [], "cast_captures": [], "cast_verdicts": [],
            "postponed_evidence": [], "application_evidence": [],
        })
        return ""

    def run_audit(self, *scope, status=0, fresh=False):
        self.captured.clear()
        stdout, stderr = StringIO(), StringIO()
        with redirect_stdout(stdout), redirect_stderr(stderr):
            result = audit.main([*(scope or ["--certified"]), *([] if fresh else ["--reuse"])])
        self.assertEqual(result, status, stderr.getvalue())
        self.output = stdout.getvalue() + stderr.getvalue()
        return list(self.captured)

    def test_reuses_individual_reports_and_reruns_inventory_handoffs_and_gate(self):
        self.assertEqual(self.run_audit(), ["A", "B"])
        os.environ["FIDELITY_CACHE_WRITE"] = str(self.root / "next")
        with (
            patch.object(audit, "check_gate", wraps=audit.check_gate) as gate,
            patch.object(audit, "check_native_applications", wraps=audit.check_native_applications) as handoff,
        ):
            self.assertEqual(self.run_audit(), [])
            gate.assert_called_once()
            self.assertEqual(handoff.call_count, 2)
        self.assertEqual(self.inventory_calls, 2)
        self.assertIn("3 raw native query traces", self.output)
        os.environ["FIDELITY_CACHE_READ"] = os.environ["FIDELITY_CACHE_WRITE"]
        self.assertEqual(self.run_audit(), [])
        self.keys["A"] = "3" * 64
        self.assertEqual(self.run_audit(), ["A"])
        self.work[1]["targets"] = ["Another"]
        self.assertEqual(self.run_audit(), ["B"])
        self.keys["B"] = None
        self.assertEqual(self.run_audit(), ["B"])
        self.work.pop()
        self.assertEqual(self.run_audit(status=1), [])
        self.assertIn("differs from current Git sources", self.output)

    def test_fingerprints_original_inputs_and_rejects_damaged_evidence(self):
        self.run_audit()
        original = next(self.root.glob(".lake/priority-independence/audit-*/0/capture.json"))
        original.write_bytes(original.read_bytes() + b" ")
        self.assertEqual(self.run_audit(), ["A"])
        original_b = original.parents[1] / "1"
        (original_b / "compiler.txt").unlink()
        self.assertEqual(self.run_audit(), ["B"])
        (self.root / "A.lean").write_bytes(b"module\r\n")
        self.assertEqual(self.run_audit(), ["A"])
        for name in ("lakefile.lean", "Core.olean", "Collector.olean", "Auditor.lean", "lean-toolchain"):
            with self.subTest(name=name):
                (self.root / name).write_bytes(b"changed")
                self.assertEqual(self.run_audit(), ["A", "B"])
        self.version = "Another Lean"
        self.assertEqual(self.run_audit(), ["A", "B"])
        os.environ["FIDELITY_CACHE_CONTEXT"] = "b" * 64
        self.assertEqual(self.run_audit(), ["A", "B"])
        next(self.cache.rglob("*.json")).write_bytes(b"{}")
        self.assertEqual(len(self.run_audit()), 1)

    def test_diagnostics_retain_gaps_and_never_promote_evidence(self):
        self.unknown.add("A")
        with patch.object(audit, "CERTIFIED", ()):
            for expected in (["A", "B"], []):
                self.assertEqual(self.run_audit("--in-progress", "--report-only"), expected)
                self.assertIn("unknown command", self.output)
                self.assertIn("no certifications issued", self.output)
        self.assertEqual(self.run_audit(status=1), ["A", "B"])
        self.assertIn("inventory coverage is unknown", self.output)
        self.unknown.clear()
        self.assertEqual(self.run_audit(), ["A", "B"])

    def test_failed_diagnostic_run_never_publishes_a_partial_result(self):
        self.failures.add("B")
        with patch.object(audit, "CERTIFIED", ()):
            self.run_audit("--in-progress", "--report-only", status=1)
            self.assertIn("frontend failed", self.output)
            self.failures.clear()
            self.assertEqual(self.run_audit("--in-progress", "--report-only"), ["A", "B"])

    def test_explicit_local_regular_scopes_only(self):
        self.run_audit()
        self.assertEqual(self.run_audit(fresh=True), ["A", "B"])
        for var in ("CI", "GITHUB_ACTIONS"):
            with patch.dict(os.environ, {var: "true"}):
                self.assertEqual(self.run_audit(), ["A", "B"])
        for var in ("FIDELITY_CACHE_CONTEXT", "FIDELITY_CACHE_READ", "FIDELITY_CACHE_WRITE"):
            with patch.dict(os.environ, {var: ""}):
                self.assertEqual(self.run_audit(), ["A", "B"])
        for scope in (["--all", "--shard-count", "2", "--shard-index", "0"], ["--path", "A.lean"],
                      ["--in-progress"], ["--first-wave"], ["--inventory-only"]):
            with self.subTest(scope=scope), self.assertRaises(SystemExit):
                self.run_audit(*scope)
