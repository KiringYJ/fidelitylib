"""Regression tests for the admission manifest and its trusted review."""

import contextlib
import io
import json
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import proof_policy as audit
import review_proof_policy as review


class ProofPolicyTests(unittest.TestCase):
    def setUp(self):
        self.base = {"roots": {"A": "a", "B": "b"}, "dependencies": {"old": ["A"]}}

    def test_root_changes_and_growth_require_review(self):
        candidate = {"roots": {"A": "different", "B": "b", "false": "f"},
                     "dependencies": {"old": ["B", "A"]}}
        reasons, unknown = review.compare(self.base, candidate)
        self.assertEqual(len(reasons), 3)
        self.assertEqual(unknown, [])
        self.assertTrue(any("old" in r and "B" in r for r in reasons))

    def test_only_newly_conditional_names_need_the_base_environment(self):
        candidate = {"roots": {"B": "b"},
                     "dependencies": {"A": ["B"], "new": ["B"], "was_proved": ["B"]}}
        self.assertEqual(review.compare(self.base, candidate), ([], ["new", "was_proved"]))

    def test_independent_completion_and_reductions(self):
        richer = {"roots": self.base["roots"], "dependencies": {"old": ["A", "B"]}}
        self.assertEqual(review.compare(richer, self.base), ([], []))
        self.assertEqual(review.compare(self.base, {"roots": {}, "dependencies": {}}), ([], []))
        self.assertEqual(review.compare(self.base, self.base), ([], []))

    def test_current_owner_approval(self):
        def vote(state, who="owner", commit="head"):
            return {"state": state, "user": {"login": who}, "commit_id": commit}
        yes = vote("APPROVED")
        self.assertTrue(review.approved([yes, vote("COMMENTED")], "owner", "head"))
        for votes in ([], [vote("APPROVED", "other")], [vote("APPROVED", commit="past")],
                      [yes, vote("CHANGES_REQUESTED")], [yes, vote("DISMISSED")]):
            self.assertFalse(review.approved(votes, "owner", "head"))

    def test_owner_push_is_scoped_to_main(self):
        with tempfile.TemporaryDirectory() as tmp:
            event = Path(tmp) / "push.json"
            event.write_text("{}")
            with patch.dict(os.environ, GITHUB_EVENT_NAME="push", GITHUB_EVENT_PATH=str(event),
                            GITHUB_REPOSITORY_OWNER="owner", GITHUB_ACTOR="owner",
                            GITHUB_REF="refs/heads/main"):
                self.assertTrue(review.owner_approved())
                os.environ["GITHUB_REF"] = "refs/heads/topic"
                self.assertFalse(review.owner_approved())
                os.environ.update(GITHUB_REF="refs/heads/main", GITHUB_ACTOR="contributor")
                self.assertFalse(review.owner_approved())

    def test_same_change_cannot_authorize_itself(self):
        proposal = {"roots": {**self.base["roots"], "nonsense": "new"},
                    "dependencies": {"everything": ["nonsense"]}}
        with tempfile.TemporaryDirectory() as tmp, patch.dict(
                os.environ, RUNNER_TEMP=tmp, GITHUB_OUTPUT=str(Path(tmp) / "output"),
                GITHUB_SHA="candidate"), patch.object(Path, "read_bytes",
                return_value=json.dumps(self.base).encode()), patch.object(
                review.subprocess, "check_output", side_effect=[json.dumps(proposal), b""]), \
                patch.object(review, "owner_approved", return_value=False), \
                contextlib.redirect_stdout(io.StringIO()):
            with self.assertRaisesRegex(SystemExit, "owner"):
                review.main()
            self.assertFalse((Path(tmp) / "output").exists())

    def test_local_proposal_is_not_hosted_authority(self):
        with tempfile.TemporaryDirectory() as tmp, patch.dict(os.environ, {}, clear=True), \
                patch.object(audit, "POLICY", Path(tmp) / "policy.json"), \
                contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()):
            audit.check_manifest(self.base, True)
            audit.check_manifest(self.base, False)
            with self.assertRaises(SystemExit):
                audit.check_manifest({"roots": {"fake": "x"}, "dependencies": {}}, False)
            os.environ.update(GITHUB_ACTIONS="true", GITHUB_SHA="head")
            with self.assertRaises(SystemExit):
                audit.check_manifest(self.base, True)
            with patch.object(audit.subprocess, "check_output", return_value=b"{}"):
                with self.assertRaises(SystemExit):
                    audit.check_manifest(self.base, False)

    def test_missing_evidence_and_duplicates(self):
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp)
            for names in (["A"], ["A", "A"]):
                (p / "report.json").write_text(json.dumps({"roots": names, "dependencies": []}))
                if len(names) == 2:
                    for i in range(2):
                        (p / f"root-{i}").write_bytes(b"statement")
                with self.assertRaises((OSError, ValueError)):
                    audit.read_report(p)
