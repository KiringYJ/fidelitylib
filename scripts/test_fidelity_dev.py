"""Exercise real CLI processes in disposable repositories."""

import json
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import time
import unittest

from fidelity_dev import progress


class DevTests(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        scripts = self.root / "scripts"
        scripts.mkdir()
        for name in ("fidelity_dev.py", "fidelity_build_annotations.py"):
            shutil.copy(Path(__file__).with_name(name), scripts)
        (scripts / "fidelity_impact.py").write_text("def plan(*args): raise AssertionError\n")
        (scripts / "fidelity_checks.py").write_text("""
import sys
def module_name(s): return s
def check_steps(*args): raise AssertionError
def verify_steps():
    return [('first', [sys.executable, 'task.py']), ('last', [sys.executable, '-c', 'pass'])]
""")
        (self.root / ".gitignore").write_text("/.lake/\n")
        self.task = self.root / "task.py"
        self.task.write_text("print('initial')\n")
        self.git("init", "-q")
        self.git("add", ".")
        self.git("commit", "-qm", "fixture")

    def git(self, *args):
        subprocess.run(["git", "-c", "user.name=Fixture", "-c", "user.email=test@example.org",
                        "-c", "commit.gpgsign=false", *args], cwd=self.root, check=True,
                       capture_output=True)

    def cli(self, *args, success=True):
        result = subprocess.run([sys.executable, "-B", "scripts/fidelity_dev.py", *args],
                                cwd=self.root, timeout=30, capture_output=True, encoding="utf-8")
        if success:
            self.assertEqual(result.returncode, 0, result.stderr)
        return result

    def status(self):
        return json.loads(self.cli("status", "--json").stdout)

    def test_staleness_after_edits_and_staging(self):
        self.assertEqual(self.status(), {})
        self.cli("verify")
        self.assertEqual(self.status()["state"], "passed")
        self.task.write_text("print('different')\n")
        self.assertEqual(self.status()["state"], "stale")
        self.cli("verify")
        self.git("add", "task.py")
        self.assertTrue(self.status()["stale"])
        self.cli("verify")
        (self.root / "New.lean").write_text("def x := 0\n")
        self.assertTrue(self.status()["stale"])

    def test_failure_keeps_exit_code_and_remaining_work(self):
        self.task.write_text("print('error: A.lean:3:0: bad')\nraise SystemExit(17)\n")
        self.assertEqual(self.cli("verify", success=False).returncode, 17)
        record = self.status()
        self.assertEqual(record["state"], "failed")
        self.assertEqual(record["diagnostics"], ["error: A.lean:3:0: bad"])
        self.assertEqual(record["remaining"], ["first", "last"])
        self.assertEqual(record["completed"], [])

    def test_raw_line_endings_and_independent_run_logs(self):
        self.git("config", "core.autocrlf", "input")
        self.task.write_bytes(b"print('initial')\n")
        self.cli("verify")
        original = self.status()
        self.task.write_bytes(b"print('initial')\r\n")
        self.assertTrue(self.status()["stale"])
        self.cli("verify")
        self.assertNotEqual(self.status()["log"], original["log"])
        self.assertTrue((self.root / original["log"]).exists())


    def test_background_lock_live_output_and_mid_run_edit(self):
        self.task.write_text("""
from pathlib import Path
import time
print("error: A.lean:5:0: live", flush=True)
for _ in range(300):
    if Path(".lake/release").exists(): break
    time.sleep(0.1)
""")
        self.cli("verify", "--background")
        try:
            record = self.status()
            for _ in range(30):
                if record["diagnostics"]:
                    break
                time.sleep(0.1)
                record = self.status()
            self.assertEqual(record["state"], "running")
            self.assertTrue(record["diagnostics"])
            self.assertNotEqual(self.cli("verify", success=False).returncode, 0)
            (self.root / "New.lean").write_text("def x := 1\n")
        finally:
            (self.root / ".lake/release").touch()
            for _ in range(50):
                record = self.status()
                if record["state"] != "running":
                    break
                time.sleep(0.1)
        self.assertEqual(record["state"], "stale")
        self.assertEqual(record["exit_code"], 2)

    def test_orphan_status_is_not_success(self):
        self.cli("verify")
        path = self.root / ".lake/fidelity-dev/verify.json"
        record = json.loads(path.read_text())
        record["state"] = "running"
        path.write_text(json.dumps(record))
        self.assertEqual(self.status()["state"], "interrupted")

    def test_lake_progress(self):
        log = self.root / "build.log"
        log.write_text("⚠ [1/4] Replaying Mathlib.Warning\nℹ [2/4] Building Mathlib.Info\n"
                       "✔ [2/4] Built Mathlib.X (1s)\n✖ [3/4] Building Mathlib.Y\n"
                       "Y.lean:1:0: error: failure\n", encoding="utf-8")
        result = progress(log)
        self.assertEqual(result["built"], ["Mathlib.X"])
        self.assertEqual(result["failed"], ["Mathlib.Info", "Mathlib.Warning", "Mathlib.Y"])
        self.assertEqual(result["jobs"], "3/4")
        self.assertEqual(result["diagnostics"], ["Y.lean:1:0: error: failure"])


if __name__ == "__main__":
    unittest.main()
