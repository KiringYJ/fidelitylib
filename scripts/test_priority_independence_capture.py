"""Regression tests for diagnostics and query observations in a live Lean replay."""

from __future__ import annotations

import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from priority_independence_audit import check_cast_handoff
from priority_independence_gate import GateError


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
            self.assertEqual([receipt["declaration"] for receipt in observed["producer_verdicts"]],
                             ["AuditDiagnostics.selected"])

    def test_rational_cast_handoff_at_the_written_ascriptions(self) -> None:
        fixtures = {
            "FidelityTest/Elab/HistoricalRationalCast.lean": ["ambiguous", "coherent"],
            "FidelityTest/Elab/PriorityIndependent.lean": ["coherent"],
        }
        for source_name, expected in fixtures.items():
            with self.subTest(source=source_name), tempfile.TemporaryDirectory() as temporary:
                result = subprocess.run(["lake", "setup-file", source_name], cwd=ROOT,
                                        encoding="utf-8", capture_output=True)
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                directory = Path(temporary)
                setup = directory / "setup.json"
                setup.write_text(result.stdout, encoding="utf-8")
                observed = self.replay(ROOT / source_name, setup, directory / "capture.json")
                self.assertEqual(observed["errors"], [])
                check_cast_handoff(observed)

                self.assertEqual([verdict["evidence"]["outcome"]
                                  for verdict in observed["cast_verdicts"]], expected)
                self.assertEqual(len(observed["cast_sites"]), len(expected))
                source = (ROOT / source_name).read_bytes().replace(b"\r\n", b"\n")
                for site in observed["cast_sites"]:
                    self.assertEqual(source[site["start"]:site["end"]], b"(q : K)")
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


if __name__ == "__main__":
    unittest.main()
