"""Regression tests for the active workflow admission boundary."""

from pathlib import Path
import tempfile
import unittest

from check_fidelity_workflows import WORKFLOWS, check_workflows


class WorkflowInventoryTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.addCleanup(self.temporary.cleanup)
        self.repository = Path(self.temporary.name)
        self.workflows = self.repository / ".github" / "workflows"
        self.workflows.mkdir(parents=True)
        for name in WORKFLOWS:
            (self.workflows / name).touch()

    def test_reviewed_inventory_passes(self):
        self.assertEqual(check_workflows(self.repository), [])

    def test_upstream_additions_fail_for_both_extensions(self):
        for extension in ("yml", "yaml", "YML"):
            with self.subTest(extension=extension):
                added = self.workflows / f"new-upstream-bot.{extension}"
                added.touch()
                self.assertEqual(
                    check_workflows(self.repository),
                    [f"Unreviewed active workflow: {added.name}"],
                )
                added.unlink()

    def test_removing_a_required_check_fails(self):
        (self.workflows / "fidelity-ci.yml").unlink()
        self.assertEqual(
            check_workflows(self.repository),
            ["Missing required workflow: fidelity-ci.yml"],
        )

    def test_replacing_a_required_workflow_reports_both_changes(self):
        (self.workflows / "fidelity-ci.yml").rename(self.workflows / "build.yml")
        self.assertEqual(
            check_workflows(self.repository),
            ["Unreviewed active workflow: build.yml", "Missing required workflow: fidelity-ci.yml"],
        )


if __name__ == "__main__":
    unittest.main()
