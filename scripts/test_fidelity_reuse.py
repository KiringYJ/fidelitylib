"""Exercise successful, interrupted and invalidated local verification steps."""

import io
import json
import os
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch
import uuid

import fidelity_reuse as reuse


class VerificationTests(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(TemporaryDirectory()))
        self.lib = self.root / ".lake/build/lib/lean"
        self.lib.mkdir(parents=True)
        self.enterContext(patch.multiple(reuse, ROOT=self.root, LIB=self.lib, CACHE=self.root / "reuse"))
        self.enterContext(patch.dict(reuse.STEP_MODULES, {"fixture": ("A",)}))
        self.calls = []
        for name in ("A", "B", "Other"):
            (self.root / (name + ".lean")).write_bytes(b"module")
            (self.lib / (name + ".olean")).write_bytes(b"olean")
        self.setup = self.root / ".lake/build/ir/A.setup.json"
        self.setup.parent.mkdir()
        self.setup.write_text(json.dumps({
            "name": "A", "plugins": [], "dynlibs": [],
            "importArts": {"B": [[str(self.lib / "B.olean")]]},
        }))

    def verify(self, fresh=False, basis="context", finish=True, code=0, command="check"):
        run = reuse.Verification(uuid.uuid4().hex, basis, fresh)
        record = {"reused": {}}

        def execute(cmd):
            self.calls.append(cmd)
            return code

        result = run.run("fixture", [command], execute, record, io.BytesIO())
        self.assertEqual(result, code)
        if finish:
            run.publish()
        return bool(record["reused"])

    def test_scope_and_content_invalidation(self):
        self.assertFalse(self.verify())
        (self.root / "Other.lean").write_bytes(b"unrelated")
        self.assertTrue(self.verify())
        for path in (self.root / "A.lean", self.root / "B.lean", self.lib / "B.olean",
                     self.lib / "B.olean.private", self.lib / "A.ir", self.lib / "A.olean"):
            path.write_bytes(b"changed")
            self.assertFalse(self.verify(), path)
            self.assertTrue(self.verify())
        self.assertFalse(self.verify(command="stricter"))
        self.assertFalse(self.verify(command="stricter", basis="new configuration"))

    def test_tracked_deletion_is_distinct_from_empty_and_unlisted(self):
        script = self.root / "test.py"
        script.touch()
        original = reuse.input_files({script})
        script.unlink()
        removed = reuse.input_files({script})
        self.assertNotEqual(removed, original)
        self.assertNotEqual(removed, reuse.input_files(set()))
        script.touch()
        self.assertEqual(reuse.input_files({script}), original)

    def test_transient_search_path_and_tool_replacement(self):
        directory = self.root / "tools"
        directory.mkdir()
        executable = directory / ("lean.exe" if os.name == "nt" else "lean")
        executable.write_bytes(b"first")
        executable.chmod(0o755)
        with patch.dict(os.environ, PATH=str(directory)):
            initial = reuse.command_inputs()
            self.assertIsNotNone(initial["lean"])
            os.environ["PATH"] = str(self.root) + os.pathsep + str(directory)
            self.assertEqual(reuse.command_inputs(), initial)
            executable.write_bytes(b"other")
            self.assertNotEqual(reuse.command_inputs(), initial)

    def test_no_pass_from_failure_stale_run_or_missing_artifact(self):
        self.assertFalse(self.verify(finish=False))
        self.assertFalse(self.verify())
        self.assertFalse(self.verify(fresh=True, code=7))
        self.assertFalse(self.verify())
        self.assertTrue(self.verify())
        (self.lib / "B.olean").unlink()
        self.assertFalse(self.verify())
        self.assertFalse(self.verify())
        self.setup.write_text("truncated")
        self.assertFalse(self.verify())

    def test_integrity_and_fresh_override(self):
        self.assertFalse(self.verify())
        self.assertTrue(self.verify())
        self.assertFalse(self.verify(fresh=True))
        base = reuse.CACHE / "fixture"
        current = base / (base / "current").read_text() / "pass.json"
        obj = json.loads(current.read_bytes())
        obj["checksum"] = "0" * 64
        current.write_text(json.dumps(obj))
        self.assertFalse(self.verify())
        (base / "current").write_bytes(b"../outside")
        self.assertFalse(self.verify())

    def test_live_checks_and_audit_subprocess_generation(self):
        observed = []

        def invoke(cmd, env=None):
            observed.append(cmd)
            if env:
                with patch.dict(os.environ, env):
                    self.assertEqual(reuse.load_cache("test.json", "key"), previous)
                    reuse.save_cache("test.json", "key", {"n": i})
            return 0

        for i in range(3):
            previous = {"n": 0} if i == 1 else None
            run = reuse.Verification(uuid.uuid4().hex, "context", i == 2)
            for label in ("diff-check", "build-mathlib", "test", "priority-certified"):
                run.run(label, [label], invoke, {}, io.BytesIO())
            run.publish()
        self.assertEqual(observed, [["diff-check"], ["build-mathlib"], ["test"],
                                    ["priority-certified", "--reuse"]] * 3)


if __name__ == "__main__":
    unittest.main()
