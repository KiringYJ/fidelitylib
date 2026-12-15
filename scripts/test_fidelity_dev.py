"""Exercise real CLI processes in disposable repositories."""

import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import time
import unittest
from unittest.mock import patch

import fidelity_dev
from fidelity_dev import progress


class DevTests(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        scripts = self.root / "scripts"
        scripts.mkdir()
        for name in ("fidelity_dev.py", "fidelity_build_annotations.py", "fidelity_impact.py", "dag_traversal.py"):
            shutil.copy(Path(__file__).with_name(name), scripts)
        (scripts / "fidelity_checks.py").write_text("""
import sys
import fidelity_impact
fidelity_impact._parse_all_imports = lambda paths, root, strict: {p: [] for p in paths}
def module_name(s): return s
def check_steps(changed, consumers):
    return [('build-changed', [sys.executable, 'task.py', '--iofail', *changed])]
def verify_steps():
    return [('first', [sys.executable, 'task.py']), ('last', [sys.executable, '-c', 'pass'])]
""")
        (self.root / ".gitignore").write_text("/.lake/\n")
        (self.root / "AGENTS.md").write_text("initial guide\n")
        (self.root / "Mathlib").mkdir()
        self.source = self.root / "Mathlib" / "Foo.lean"
        self.source.write_text("def foo := 1\n")
        self.task = self.root / "task.py"
        self.task.write_text("print('initial')\n")
        self.git("init", "-q")
        self.git("add", ".")
        self.git("commit", "-qm", "fixture")

    def git(self, *args):
        subprocess.run(["git", "-c", "user.name=Fixture", "-c", "user.email=test@example.org",
                        "-c", "commit.gpgsign=false", *args], cwd=self.root, check=True,
                       capture_output=True)

    def cli(self, *args, success=True, env=None):
        result = subprocess.run([sys.executable, "-B", "scripts/fidelity_dev.py", *args],
                                cwd=self.root, timeout=30, capture_output=True, encoding="utf-8", env=env)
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
        before = self.status()
        self.git("add", "task.py")
        staged = self.status()
        self.assertEqual(staged["state"], "passed")
        self.assertNotEqual(staged["git_current"]["index"], before["git_current"]["index"])
        (self.root / "AGENTS.md").write_text("changed guide\n")
        self.git("commit", "-qm", "documentation only", "--", "AGENTS.md")
        current = self.status()
        self.assertFalse(current["stale"])
        self.assertNotEqual(current["git_start"]["head"], current["git_current"]["head"])
        (self.root / "New.lean").write_text("def x := 0\n")
        self.assertTrue(self.status()["stale"])

    def test_stage_and_commit_docs_during_verify(self):
        self.source.write_text("def foo := 2\n")
        self.task.write_text("""
from pathlib import Path
import subprocess
Path('AGENTS.md').write_text('new guide\\n')
subprocess.run(['git', 'add', 'Mathlib/Foo.lean'], check=True)
subprocess.run(['git', '-c', 'user.name=Fixture', '-c', 'user.email=test@example.org',
                '-c', 'commit.gpgsign=false', 'commit', '-qm', 'guide', '--', 'AGENTS.md'], check=True)
""")
        self.cli("verify")
        record = self.status()
        self.assertEqual(record["state"], "passed")
        self.assertNotEqual(record["git_start"]["head"], record["git_end"]["head"])
        self.assertNotEqual(record["git_start"]["index"], record["git_end"]["index"])
        self.assertEqual(record["git_end"], record["git_current"])

    def test_verification_rechecks_both_whitespace_boundaries(self):
        self.cli("verify")
        guide = self.root / "AGENTS.md"
        guide.write_text("bad  \n")
        self.assertEqual(self.status()["state"], "stale")
        self.git("add", "AGENTS.md")
        guide.write_text("clean\n")
        self.assertEqual(self.status()["state"], "stale")
        self.git("add", "AGENTS.md")
        self.assertEqual(self.status()["state"], "passed")
        self.task.write_text("from pathlib import Path\nPath('AGENTS.md').write_text('bad  \\n')\n")
        self.assertNotEqual(self.cli("verify", success=False).returncode, 0)
        self.assertNotEqual(self.status()["state"], "passed")

    def test_inventory_environment_and_document_boundaries(self):
        new = self.root / "New.lean"
        new.write_text("def foo := 3\n")
        self.cli("verify")
        self.git("add", "New.lean")
        self.assertTrue(self.status()["stale"])
        self.cli("verify")
        self.git("rm", "--cached", "-q", "New.lean")
        self.assertTrue(new.exists())
        self.assertTrue(self.status()["stale"])
        self.git("add", "New.lean")
        self.assertFalse(self.status()["stale"])
        self.source.unlink()
        self.assertTrue(self.status()["stale"])
        self.source.write_text("def foo := 1\n")
        for filename in ("scripts/README.md", "Mathlib/AGENTS.md", "lake-manifest.json"):
            path = self.root / filename
            path.write_text("changed\n")
            self.assertTrue(self.status()["stale"], filename)
            path.unlink()
        env = {**os.environ, "LEAN_NUM_THREADS": "unusual"}
        self.assertTrue(json.loads(self.cli("status", "--json", env=env).stdout)["stale"])
        self.assertFalse(self.status()["stale"])

    def test_git_selected_scope_changes_but_explicit_scope_survives(self):
        self.source.write_text("def foo := 2\n")
        self.task.write_text("print('new task')\n")
        self.cli("check", "--limit", "0")
        self.git("add", "Mathlib/Foo.lean")
        self.assertFalse(self.status()["stale"])
        self.git("commit", "-qm", "unchanged target selection", "--", "task.py")
        self.assertFalse(self.status()["stale"])
        self.git("commit", "-qm", "no working byte change")
        self.assertTrue(self.status()["stale"])
        self.source.write_text("def foo := 3\n")
        self.cli("check", "Mathlib.Foo")
        self.git("commit", "-qam", "same explicit target")
        self.assertFalse(self.status()["stale"])

    def test_old_record_cannot_confirm_a_pass(self):
        self.cli("verify")
        path = self.root / ".lake/fidelity-dev/verify.json"
        record = json.loads(path.read_text())
        record.pop("schema_version", None)
        path.write_text(json.dumps(record))
        self.assertEqual(self.status()["state"], "stale")

    def test_verify_retry_fresh_ci_and_stale_publication(self):
        scripts = self.root / "scripts"
        shutil.copy(Path(__file__).with_name("fidelity_reuse.py"), scripts)
        (scripts / "priority_independence_audit.py").write_text("AUDIT_INPUTS = ()\n")
        (self.root / "lean-toolchain").touch()
        with (scripts / "fidelity_reuse.py").open("a") as f:
            f.write("\ndef context(excluded): return (ROOT / 'lean-toolchain').read_text() or 'initial'\n")
        with (scripts / "fidelity_checks.py").open("a") as f:
            f.write("""
def verify_steps():
    return [('priority-gate-tests', [sys.executable, 'task.py']),
            ('test', [sys.executable, '-c', "import pathlib,sys;sys.exit(int(pathlib.Path('.lake/fail').exists()))"])]
""")
        env = {k: v for k, v in os.environ.items() if k not in ("CI", "GITHUB_ACTIONS")}
        self.task.write_text("""
from pathlib import Path
with Path('.lake/calls').open('a') as f: f.write('X')
if Path('.lake/edit').exists(): Path('Mathlib/Foo.lean').write_text('changed')
""")
        state = self.root / ".lake"
        state.mkdir(exist_ok=True)
        (state / "fail").touch()
        self.assertEqual(self.cli("verify", success=False, env=env).returncode, 1)
        failed = json.loads((state / "fidelity-dev/verify.json").read_bytes())
        (state / "fail").unlink()
        self.cli("verify", env=env)
        retry = json.loads((state / "fidelity-dev/verify.json").read_bytes())
        self.assertEqual(retry["reused"], {"priority-gate-tests": failed["id"]})
        self.assertEqual(set(retry["seconds"]), {"priority-gate-tests", "test"})
        self.cli("verify", env={**env, "CI": "true"})
        self.cli("verify", "--fresh", env=env)
        self.assertEqual((state / "calls").read_text(), "XXX")
        (self.root / "lean-toolchain").write_text("changed")
        (state / "edit").touch()
        self.assertEqual(self.cli("verify", success=False, env=env).returncode, 2)
        (state / "edit").unlink()
        self.cli("verify", env=env)
        self.assertEqual((state / "calls").read_text(), "XXXXX")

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

    def test_windows_status_contention_retries_and_surfaces_persistent_errors(self):
        record = {"operation": "verify", "started": 1, "id": "new"}
        path = self.root / "verify.json"
        with (
            patch.object(fidelity_dev, "STATE", self.root),
            patch("fidelity_dev.time.sleep"),
            patch("fidelity_dev.os") as platform,
            patch.object(Path, "replace", side_effect=[PermissionError(), None]) as publish,
        ):
            platform.name = "nt"
            fidelity_dev.save(record)
            self.assertEqual(publish.call_count, 2)
            contents = path.with_suffix(".tmp").read_text(encoding="utf-8")
            with patch.object(Path, "read_text", side_effect=[PermissionError(), contents]):
                self.assertEqual(fidelity_dev.read("verify"), record)
            publish.side_effect = PermissionError()
            with self.assertRaises(PermissionError):
                fidelity_dev.save(record)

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
