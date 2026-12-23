"""Regression tests for the migration check scopes."""

import sys
import unittest

from fidelity_checks import check_steps, module_name, scoped_source, verify_steps


class FidelityChecksTests(unittest.TestCase):
    def test_changed_modules_are_audited_before_consumer_builds(self):
        changed = ["Mathlib/Data/Set/Accumulate.lean", "Mathlib.Data.Set.Accumulate"]
        consumers = ["Mathlib\\Data\\Set\\Accumulate.lean", "Mathlib.Data.Set.Dissipate"]
        steps = check_steps(changed, consumers)
        self.assertEqual([name for name, _ in steps], [
            "build-changed", "operator-fidelity", "priority-certified",
            "build-consumers", "environment-lint", "text-lint",
        ])
        self.assertEqual(steps[0][1][-2:], ["--iofail", "Mathlib.Data.Set.Accumulate"])
        self.assertEqual(steps[1][1][-2:], ["operator-fidelity", "Mathlib.Data.Set.Accumulate"])
        self.assertEqual(steps[3][1][-2:], ["--iofail", "Mathlib.Data.Set.Dissipate"])

    def test_certified_and_in_progress_replay_use_different_strictness(self):
        certified = "Mathlib/Data/Set/Accumulate.lean"
        pending = "Mathlib/Algebra/Algebra/Field.lean"
        steps = dict(check_steps([certified, pending], []))
        self.assertNotIn("--report-only", steps["priority-certified"])
        self.assertEqual(steps["priority-certified"][-2:], ["--path", certified])
        self.assertEqual(steps["priority-in-progress"][-3:], ["--report-only", "--path", pending])

    def test_dedicated_negative_audit_fixture_still_builds(self):
        module = "FidelityTest.Linter.OperatorFidelity"
        steps = dict(check_steps([module], []))
        self.assertEqual(steps["build-changed"][-1], module)
        self.assertNotIn("operator-fidelity", steps)

    def test_no_changed_modules_does_not_select_repository_wide_checks(self):
        self.assertEqual(check_steps([], []), [])
        steps = dict(check_steps([], ["Mathlib.Data.Set.Accumulate"]))
        self.assertEqual(set(steps), {"build-consumers"})

    def test_module_names_cannot_insert_lean_commands_or_options(self):
        for value in ("../Other.lean", "--help", "Mathlib.X\n#check Nat", "C:/Mathlib/X.lean"):
            with self.subTest(value=value), self.assertRaises(ValueError):
                module_name(value)

    def test_scoped_audit_imports_private_declarations(self):
        module = "Mathlib.Data.Set.Accumulate"
        source = scoped_source("operator-fidelity", module)
        self.assertTrue(source.startswith(f"import {module}\n"))
        self.assertIn(f"#operator_fidelity with_proofs in {module}\n", source)

    def test_verify_keeps_lean_audits_and_checks_without_hosted_steps(self):
        steps = dict(verify_steps())
        self.assertIn("FidelityAudit", steps["build-libraries"])
        self.assertLess(list(steps).index("build-libraries"), list(steps).index("proof-admission"))
        self.assertEqual(steps["proof-admission"], [
            "lake", "--no-cache", "env", sys.executable, "-B", "scripts/proof_policy.py",
        ])
        self.assertIn("scripts/operator_fidelity_packages.py", steps["companion-operator-fidelity"])
        self.assertEqual(steps["priority-certified"][-1], "--certified")
        self.assertEqual(steps["priority-in-progress"][-2:], ["--in-progress", "--report-only"])
        self.assertEqual(steps["generated-imports"][-2:], ["mk_all", "--check"])
        self.assertEqual(steps["diff-check"], ["git", "diff", "--check"])
        for argv in steps.values():
            if argv[0] == "lake":
                self.assertIn("--no-cache", argv)
            self.assertNotIn("get", argv)
            self.assertNotIn("--fresh", argv)


if __name__ == "__main__":
    unittest.main()
