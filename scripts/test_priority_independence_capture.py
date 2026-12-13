"""Regression tests for diagnostics and query observations in a live Lean replay."""

from __future__ import annotations

from copy import deepcopy
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from priority_independence_audit import existing_workspace_command
from priority_independence_gate import (
    SITE_FIELDS, GateError, check_cast_handoff, check_native_applications, check_postponed_handoff, keyed,
)


ROOT = Path(__file__).resolve().parents[1]


class PriorityIndependenceCaptureTest(unittest.TestCase):
    def replay(self, source: Path, setup: Path, report: Path) -> dict:
        result = subprocess.run([
            "lake", "env", "lean", "--run", "scripts/priority_independence_capture.lean",
            str(source), str(setup), str(report),
        ], cwd=ROOT, encoding="utf-8", capture_output=True)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        observed = json.loads(report.read_text(encoding="utf-8"))
        self.assertTrue(observed["reached_end"])
        return observed

    def replay_module(self, source_name: str, directory: Path) -> dict:
        result = subprocess.run(existing_workspace_command(ROOT, "--setup-existing", source_name), cwd=ROOT,
                                encoding="utf-8", capture_output=True)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        setup = directory / "setup.json"
        setup.write_text(json.dumps(json.loads(result.stdout)["setup"]), encoding="utf-8")
        return self.replay(ROOT / source_name, setup, directory / "capture.json")

    def test_collects_diagnostics_and_queries_before_eof_resets_the_log(self) -> None:
        with tempfile.TemporaryDirectory(prefix="priority-diagnostics-") as temporary:
            directory = Path(temporary)
            source = directory / "Source.lean"
            setup = directory / "setup.json"
            report = directory / "capture.json"
            source.write_text(
                "#check missingPriorityAuditName\n"
                "namespace AuditDiagnostics\n"
                "def witnessed : Nat := 17\n"
                "inductive Carrier where | token\n"
                "instance : OfNat Carrier 17 := ⟨.token⟩\n"
                "def selected : Carrier := 17\n"
                "end AuditDiagnostics\n",
                encoding="utf-8",
            )
            setup.write_text(json.dumps({
                "name": "PriorityDiagnostics",
                "isModule": False,
                "importArts": {},
                "options": {},
                "dynlibs": [],
                "plugins": [],
            }), encoding="utf-8")
            observed = self.replay(source, setup, report)
            self.assertTrue(any("missingPriorityAuditName" in error for error in observed["errors"]))
            self.assertTrue(any(
                item["declaration"] == "AuditDiagnostics.witnessed" for item in observed["producers"]
            ))
            self.assertGreater(sum(query["count"] for query in observed["native_queries"]), 0)
            self.assertEqual([(site["kind"], site["outcome"]) for site in observed["site_verdicts"]],
                             [("native-numeral", "accepted")])
            receipts = {r["declaration"]: r["command"] for r in observed["producer_verdicts"]}
            covered = {r["key"]: r["coverage"] for r in observed["command_verdicts"]}
            self.assertEqual(covered[receipts["AuditDiagnostics.witnessed"]], "unknown")
            self.assertEqual(covered[receipts["AuditDiagnostics.selected"]], "sites")

    def test_native_cast_frame_survives_a_missing_handoff(self) -> None:
        with tempfile.TemporaryDirectory() as temporary:
            directory = Path(temporary)
            source = directory / "MissingCast.lean"
            source.write_text(
                "import Mathlib.Lean.Elab.PriorityIndependent.CastEvidence\n"
                "open Mathlib.Elab.PriorityIndependent\n"
                "/-- error: priority-independent coercion: incomplete evidence: "
                "expected a local rational value and a rigid local target type -/\n"
                "#guard_msgs in\n"
                "attribute [local term_elab Lean.Parser.Term.typeAscription] elabRecordedRationalCast in\n"
                "example (n : Nat) : Nat := (n : Nat)\n", encoding="utf-8",
            )
            setup = directory / "setup.json"
            setup.write_text(json.dumps({"name": "MissingCast", "isModule": False, "importArts": {},
                                         "options": {}, "dynlibs": [], "plugins": []}), encoding="utf-8")
            report = self.replay(source, setup, directory / "report.json")
            self.assertEqual(report["errors"], [])
            self.assertEqual(len(report["cast_sites"]), 1)
            self.assertEqual([(site["kind"], site["outcome"]) for site in report["sites"]],
                             [("rational-cast", "unknown")])
            self.assertEqual(report["cast_captures"], [])
            self.assertEqual(report["cast_verdicts"], [])
            with self.assertRaisesRegex(GateError, "cast captures: missing keys"):
                check_cast_handoff(report)

    def test_algebra_declarations_keep_their_proofs_in_the_checked_bodies(self) -> None:
        with tempfile.TemporaryDirectory(prefix="priority-algebra-module-") as temporary:
            observed = self.replay_module("Mathlib/Algebra/Algebra/Defs.lean", Path(temporary))
        self.assertEqual(observed["errors"], [])
        for name in (
            "Algebra.toModule", "Algebra.compHom", "Algebra.compHom_smul_def",
            "Algebra.compHom_algebraMap_eq", "Algebra.compHom_algebraMap_apply",
            "Algebra.linearMap", "Algebra.id", "RingHom.toAlgebra'", "RingHom.toAlgebra",
            "RingHom.smul_toAlgebra'", "RingHom.smul_toAlgebra", "toAlgebra_algebraMap",
            "Algebra.ofModule'", "Algebra.ofModule", "algebraMap.smul", "algebraMap.smul'",
            "IsUnital.toAlgebra", "Algebra.algebra_ext", "Algebra.algebra_ext_iff",
        ):
            with self.subTest(declaration=name):
                output, = (item for item in observed["producers"] if item["declaration"] == name)
                command = output["command"]
                for field in ("producers", "producer_verdicts"):
                    siblings = [item for item in observed[field] if item["command"] == command]
                    self.assertEqual(siblings, [output])
                verdict, = (row for row in observed["command_verdicts"] if row["key"] == command)
                self.assertEqual(verdict["coverage"], "no-choice")

    def test_fintype_recursion_accounts_for_both_native_equations(self) -> None:
        name = "Mathlib/Data/Fintype/Basic.lean"
        with tempfile.TemporaryDirectory() as temporary:
            observed = self.replay_module(name, Path(temporary))
        self.assertEqual(observed["errors"], [])
        source = (ROOT / name).read_bytes().replace(b"\r\n", b"\n")
        owner = "seqOfForallFinsetExistsAux"
        outputs = {p["declaration"]: p for p in observed["producers"]}
        equation = outputs[owner + ".eq_1"]["command"]
        self.assertNotEqual(equation, outputs[owner]["command"])
        start, end, _ = map(int, equation.split(":"))
        self.assertEqual(source[start:end].decode().strip(), "explicit_nat_fix_eq " + owner)
        expected = {owner + ".eq_1", owner + ".eq_def"}
        self.assertEqual({n for n, p in outputs.items() if p["command"] == equation}, expected)
        receipts = {p["declaration"]: p for p in observed["producer_verdicts"]}
        for declaration in expected | {owner}:
            self.assertEqual(receipts[declaration], outputs[declaration])

    def test_cancellation_and_unit_producers_match_their_source_commands(self) -> None:
        with tempfile.TemporaryDirectory(prefix="priority-simp-iff-") as temporary:
            observed = self.replay_module("Mathlib/Algebra/GroupWithZero/Defs.lean", Path(temporary))
        self.assertEqual(observed["errors"], [])
        outputs = {item["declaration"]: item for item in observed["producers"]}
        receipts = {item["declaration"]: item for item in observed["producer_verdicts"]}
        coverage = {item["key"]: item["coverage"] for item in observed["command_verdicts"]}
        expected = {
            "mul_eq_mul_left_iff": {"mul_eq_mul_left_iff._simp_1"},
            "mul_eq_mul_right_iff": {"mul_eq_mul_right_iff._simp_1"},
            "IsLeftCancelMulZero.to_noZeroDivisors": set(),
            "IsRightCancelMulZero.to_noZeroDivisors": set(),
            "Units.mk0": set(),
            "Units.val_mk0": set(),
        }
        for name, helpers in expected.items():
            with self.subTest(declaration=name):
                command = outputs[name]["command"]
                siblings = {n for n, item in outputs.items() if item["command"] == command}
                self.assertEqual(siblings, {name} | helpers)
                self.assertEqual(coverage[command], "no-choice")
                for declaration in siblings:
                    self.assertEqual(receipts[declaration], outputs[declaration])
        for owner, field, theorem in (
            ("IsLeftCancelMulZero", "mul_left_cancel_of_ne_zero", "isLeftCancelMulZero_iff"),
            ("IsRightCancelMulZero", "mul_right_cancel_of_ne_zero", "isRightCancelMulZero_iff"),
            ("NoZeroDivisors", "eq_zero_or_eq_zero_of_mul_eq_zero", "noZeroDivisors_iff"),
        ):
            with self.subTest(generated=theorem):
                command = outputs[owner]["command"]
                family = {owner, theorem}
                family.update(f"{owner}.{suffix}" for suffix in (
                    "mk", "mk._flat_ctor", "rec", "recOn", "casesOn", field,
                ))
                self.assertEqual(coverage[command], "no-choice")
                self.assertEqual({n for n, item in outputs.items() if item["command"] == command}, family)
                for declaration in family:
                    self.assertEqual(receipts[declaration], outputs[declaration])
        equivalence = outputs["isCancelMulZero_iff"]
        self.assertNotEqual(equivalence["command"], outputs["IsCancelMulZero"]["command"])
        self.assertEqual(receipts[equivalence["declaration"]], equivalence)
        self.assertEqual(coverage[equivalence["command"]], "no-choice")
        for owner in (
            "MulZeroClass", "IsCancelMulZero", "SemigroupWithZero", "MulZeroOneClass",
            "MonoidWithZero", "CommMonoidWithZero", "GroupWithZero", "CommGroupWithZero",
        ):
            with self.subTest(inherited=owner):
                command = outputs[owner]["command"]
                self.assertEqual(coverage[command], "no-choice")
                family = {n for n, item in outputs.items() if item["command"] == command}
                self.assertIn(owner + ".mk._flat_ctor", family)
                if owner != "IsCancelMulZero":
                    self.assertTrue({owner + "." + suffix for suffix in (
                        "noConfusion", "mk.noConfusion", "noConfusionType",
                    )}.issubset(family))
                for declaration in family:
                    self.assertEqual(receipts[declaration], outputs[declaration])

    def test_generated_size_numerals_see_the_original_instance_scope(self) -> None:
        source = (
            "module\nimport Mathlib.Algebra.Group.Pi.Basic\n"
            "import Mathlib.Lean.Elab.PriorityIndependent.ExplicitTheorems\n"
            "public section\nuniverse u\n"
            "structure Before (α : Type u) where\n"
            "  apply : field_type% (α) [] .{u} α → α end_field\n"
            "section\nlocal instance (priority := 1) otherOne : OfNat Nat 1 := ⟨Nat.zero⟩\n"
            "structure Contested (α : Type u) where\n"
            "  apply : field_type% (α) [] .{u} α → α end_field\n"
            "end\n"
            "structure After (α : Type u) where\n"
            "  apply : field_type% (α) [] .{u} α → α end_field\n"
            "structure Family (α : Type u)\n"
            "    (family : field_type% (α) [] .{u} α → Prop end_field) where\n"
            "  apply : field_type% (α family) [] .{u} α → α end_field\n"
            "structure UncheckedFamily (α : Type u) (family : α → Prop) where\n"
            "  apply : field_type% (α family) [] .{u} α → α end_field\n"
            "class FieldGate (n : Nat) where\n  value : Bool\n"
            "local instance (priority := 1) alternative [FieldGate 0] : OfNat Nat 1 := ⟨Nat.zero⟩\n"
            "structure Conditional (α : Type u) where\n"
            "  gate : field_type% (α) [] .{u} ∀ n : Nat, FieldGate n end_field\n"
            "example : sizeOf (Conditional.mk (α := Nat) fun _ => ⟨true⟩) = Nat.succ Nat.zero := rfl\n"
            "attribute [local instance 3000] alternative\n"
            "structure Raised (α : Type u) where\n"
            "  gate : field_type% (α) [] .{u} ∀ n : Nat, FieldGate n end_field\n"
            "example : sizeOf (Raised.mk (α := Nat) fun _ => ⟨true⟩) = Nat.zero := rfl\n"
        )
        with tempfile.TemporaryDirectory() as temporary:
            directory = Path(temporary)
            file, setup = directory / "SizeNumerals.lean", directory / "setup.json"
            file.write_text(source, encoding="utf-8")
            setup.write_text(json.dumps({"name": "SizeNumerals", "isModule": True, "importArts": {},
                                         "options": {}, "dynlibs": [], "plugins": []}), encoding="utf-8")
            report = self.replay(file, setup, directory / "report.json")
        self.assertEqual(report["errors"], [])
        outputs = {item["declaration"]: item["command"] for item in report["producers"]}
        coverage = {item["key"]: item["coverage"] for item in report["command_verdicts"]}
        self.assertEqual(coverage[outputs["Family"]], "sites")
        self.assertEqual(coverage[outputs["UncheckedFamily"]], "unknown")
        rows = [site for site in report["sites"] if site["kind"] == "generated-sizeof-numeral"]
        self.assertEqual([site["outcome"] for site in rows],
                         ["accepted"] * 2 + ["ambiguous"] * 2 + ["accepted"] * 4 + ["ambiguous"] * 4)
        for i, name in enumerate(("Before", "Contested", "After", "Family", "Conditional", "Raised")):
            for j, suffix in enumerate(("._sizeOf_1", ".mk.sizeOf_spec")):
                row = rows[2 * i + j]
                self.assertEqual(row["producer"], f'{row["command"]}/{name}{suffix}')
                start, end, ordinal = map(int, row["key"].split(":"))
                self.assertEqual((source.encode()[start:end], ordinal), (name.encode(), j))

    def test_ordinary_native_application_preserves_each_erased_instance_slot(self) -> None:
        text = (
            "module\nimport Mathlib.Lean.Elab.PriorityIndependent.NativeApplications\n"
            "private class Choice (α : Type) where tag : Nat\n"
            "set_option linter.overlappingInstances false in\n"
            "private def readBoth {α : Type} [_p : Choice α] [_q : Choice α] (_x : α) : Nat := 7\n"
            "private def kept [Choice Nat] (n : Nat) : Nat := readBoth n\n"
            "private instance : Choice Nat := ⟨42⟩\n"
            "private def conflicted [Choice Nat] (n : Nat) : Nat := readBoth n\n"
        )
        source = text.encode("utf-8")
        with tempfile.TemporaryDirectory() as temporary:
            directory = Path(temporary)
            target = directory / "ActualNative.lean"
            target.write_bytes(source)
            setup = directory / "setup.json"
            setup.write_text(json.dumps({"name": "ActualNative", "isModule": True, "importArts": {},
                                         "options": {}, "dynlibs": [], "plugins": []}), encoding="utf-8")
            report = self.replay(target, setup, directory / "capture.json")
        self.assertEqual(report["errors"], [])
        sites = keyed(report["sites"], SITE_FIELDS, ("command", "key"), "term sites")
        entries = report["application_evidence"]
        check_native_applications("ActualNative.lean", source, sites, entries)
        self.assertEqual([r["evidence"]["status"] for r in entries],
                         ["coherent", "coherent", "ambiguous", "ambiguous"])
        self.assertEqual([r["evidence"]["slot"] for r in entries], [1, 2, 1, 2])
        self.assertNotEqual(entries[0]["evidence"]["instance_hole"], entries[1]["evidence"]["instance_hole"])
        for r in entries:
            self.assertEqual([a["written"] for a in r["evidence"]["later_arguments"]], ["n"])
        with self.assertRaisesRegex(GateError, "missing or unexpected native application evidence"):
            check_native_applications("ActualNative.lean", source, sites, entries[1:])
        corrupt = deepcopy(entries)
        corrupt[1]["evidence"]["instance_hole"] = entries[0]["evidence"]["instance_hole"]
        with self.assertRaisesRegex(GateError, "mismatched native slot, hole"):
            check_native_applications("ActualNative.lean", source, sites, corrupt)

    def test_postponed_query_retains_the_independently_written_inputs(self) -> None:
        source_name = "FidelityTest/Elab/PriorityIndependentPostponed.lean"
        source = (ROOT / source_name).read_bytes().replace(b"\r\n", b"\n")
        with tempfile.TemporaryDirectory() as temporary:
            report = self.replay_module(source_name, Path(temporary))
        self.assertEqual(report["errors"], [])
        sites = keyed(report["sites"], SITE_FIELDS, ("command", "key"), "term sites")
        entries = report["postponed_evidence"]
        check_postponed_handoff(source_name, source, sites, entries)
        self.assertEqual(len(entries), 4)
        for entry in entries:
            start, end, _ = map(int, entry["key"].split(":"))
            if source[start:end] == b"readPermuted writtenUnit writtenBool":
                evidence = entry["evidence"]
                break
        else:
            self.fail("missing source receipt for the permuted application")
        self.assertEqual([arg["parameter"] for arg in evidence["later_arguments"]], [1, 0])
        self.assertEqual([arg["written"] for arg in evidence["later_arguments"]],
                         ["writtenUnit", "writtenBool"])
        self.assertNotEqual(evidence["original_goal"], evidence["fixed_goal"])
        with self.assertRaisesRegex(GateError, "postponements: missing keys"):
            check_postponed_handoff(source_name, source, sites, entries[1:])
        corrupt = deepcopy(entries)
        first = corrupt[0]["evidence"]
        first["later_arguments"][0]["hole"] = first["instance_hole"]
        with self.assertRaisesRegex(GateError, "repeated or invalid input hole"):
            check_postponed_handoff(source_name, source, sites, corrupt)

    def test_cancellation_proof_types_do_not_fix_the_multiplication_dictionary(self) -> None:
        source_name = "CancellationProjection.lean"
        # The original ordinary applications are retained as a negative control.
        source = (
            "module\nimport Mathlib.Algebra.GroupWithZero.Defs\n"
            "variable {M₀ : Type u} [Mul M₀] [Zero M₀] {a b c : M₀}\n"
            "theorem left [IsLeftCancelMulZero M₀] (ha : a ≠ 0) (h : a * b = a * c) : b = c :=\n"
            "  IsLeftCancelMulZero.mul_left_cancel_of_ne_zero ha h\n"
            "theorem right [IsRightCancelMulZero M₀] (hb : b ≠ 0) (h : a * b = c * b) : a = c :=\n"
            "  IsRightCancelMulZero.mul_right_cancel_of_ne_zero hb h\n"
        ).encode("utf-8")
        with tempfile.TemporaryDirectory() as temporary:
            directory = Path(temporary)
            target = directory / source_name
            target.write_bytes(source)
            setup = directory / "setup.json"
            setup.write_text(json.dumps({"name": "CancellationProjection", "isModule": True, "importArts": {},
                                         "options": {}, "dynlibs": [], "plugins": []}), encoding="utf-8")
            report = self.replay(target, setup, directory / "capture.json")
        self.assertEqual(report["errors"], [])
        sites = keyed(report["sites"], SITE_FIELDS, ("command", "key"), "term sites")
        entries = report["application_evidence"]
        check_native_applications(source_name, source, sites, entries)
        expected = {
            b"IsLeftCancelMulZero.mul_left_cancel_of_ne_zero ha h",
            b"IsRightCancelMulZero.mul_right_cancel_of_ne_zero hb h",
        }
        for row in entries:
            start, end, slot = map(int, row["key"].split(":"))
            if source[start:end] not in expected:
                continue
            expected.remove(source[start:end])
            evidence = row["evidence"]
            self.assertEqual(slot, 3)
            self.assertEqual(evidence["status"], "unknown")
            self.assertIn("no coherent proof of predecessor Mul", evidence["diagnostic"])
            self.assertEqual(len(evidence["later_arguments"]), 6)
            broken = deepcopy(row)
            args = broken["evidence"]["later_arguments"]
            args.append(deepcopy(args[0]))
            with self.assertRaisesRegex(GateError, "repeated constraint from the same written argument"):
                check_native_applications(source_name, source, sites,
                                          [broken if current is row else current for current in entries])
        self.assertEqual(expected, set())

    def test_rational_cast_handoff_at_the_written_ascriptions(self) -> None:
        fixtures = {
            "FidelityTest/Elab/HistoricalRationalCast.lean": ["ambiguous", "coherent"],
            "FidelityTest/Elab/PriorityIndependent.lean": ["coherent", "ambiguous-prerequisite"],
        }
        for source_name, expected in fixtures.items():
            with self.subTest(source=source_name), tempfile.TemporaryDirectory() as temporary:
                observed = self.replay_module(source_name, Path(temporary))
                self.assertEqual(observed["errors"], [])
                sites = keyed(observed["sites"], SITE_FIELDS, ("command", "key"), "term sites")
                check_cast_handoff(observed, sites)

                self.assertEqual([verdict["evidence"]["outcome"]
                                  for verdict in observed["cast_verdicts"]], expected)
                for verdict in observed["cast_verdicts"]:
                    decision = verdict["evidence"]
                    if decision["outcome"] == "coherent":
                        self.assertEqual(decision["ambient"], "coherent")
                        self.assertIsNone(decision["ambient_diagnostic"])
                    else:
                        self.assertEqual(decision["ambient"], "ambiguous")
                self.assertEqual(len(observed["cast_sites"]), len(expected))
                source = (ROOT / source_name).read_bytes().replace(b"\r\n", b"\n")
                for site in observed["cast_sites"]:
                    self.assertEqual(source[site["start"]:site["end"]], b"(q : K)")
                    self.assertEqual(sites[site["command"], site["key"]]["kind"], "rational-cast")
                for capture in observed["cast_captures"]:
                    local_instances = {row["class"] for row in capture["evidence"]["local_instances"]}
                    self.assertIn("DivisionRing", local_instances)
                    self.assertIn("CharZero", local_instances)
                if expected[0] == "ambiguous":
                    for capture in observed["cast_captures"]:
                        routes = {step for outcome in capture["evidence"]["outcomes"]
                                  for step in outcome["route"]}
                        self.assertIn("instCoeHTCTRatOfRatCast", routes)
                        self.assertIn("HistoricalAlgebraMap.coeHTCT", routes)
                    for missing in ("cast_captures", "cast_verdicts"):
                        with self.subTest(missing=missing), self.assertRaises(GateError):
                            check_cast_handoff({**observed, missing: observed[missing][1:]})
                else:
                    routes = {step for outcome in observed["cast_captures"][0]["evidence"]["outcomes"]
                              for step in outcome["route"]}
                    self.assertIn("instCoeHTCTRatOfRatCast", routes)
                    self.assertNotIn("HistoricalAlgebraMap.coeHTCT", routes)
                    conflict = observed["cast_verdicts"][1]["evidence"]["prerequisite"]
                    self.assertNotEqual(conflict["left"], conflict["right"])
                    self.assertTrue(any(step["candidate"].endswith("castWithIgnoredChoice")
                                        for step in conflict["path"]))

    def test_cast_rejection_requires_its_original_diagnostic_assertion(self) -> None:
        name = "FidelityTest/Elab/HistoricalRationalCast.lean"
        original = (ROOT / name).read_text(encoding="utf-8")
        guard = original.index("#guard_msgs in")
        doc = original.rindex("/--", 0, guard)
        after_guard = guard + len("#guard_msgs in")
        with tempfile.TemporaryDirectory() as temporary:
            directory = Path(temporary)
            original_report = self.replay_module(name, directory)
            self.assertEqual(original_report["errors"], [])
            decision = original_report["cast_verdicts"][0]["evidence"]
            self.assertEqual(decision["assertion"]["occurrence"], decision["occurrence"])
            original_sites = keyed(original_report["sites"], SITE_FIELDS, ("command", "key"), "term sites")
            check_cast_handoff(original_report, original_sites, original.encode("utf-8"))
            suppressed = directory / "SuppressedFixture.lean"
            for replacement in ("#guard_msgs (drop error) in",
                                "/-- error: -/\n#guard_msgs (substring := true) in"):
                with self.subTest(guard=replacement):
                    suppressed.write_text(original[:doc] + replacement + original[after_guard:], encoding="utf-8")
                    observed = self.replay(suppressed, directory / "setup.json", directory / "suppressed.json")
                    self.assertEqual(observed["errors"], [])
                    decision = observed["cast_verdicts"][0]["evidence"]
                    self.assertEqual(decision["ambient"], "ambiguous")
                    self.assertNotIn("assertion", decision)
                    sites = keyed(observed["sites"], SITE_FIELDS, ("command", "key"), "term sites")
                    cast = observed["cast_sites"][0]
                    self.assertEqual(sites[cast["command"], cast["key"]]["outcome"], "ambiguous")
                    check_cast_handoff(observed, sites, suppressed.read_bytes().replace(b"\r\n", b"\n"))


if __name__ == "__main__":
    unittest.main()
