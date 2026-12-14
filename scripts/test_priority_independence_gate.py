"""Regression tests for the priority-independence evidence join."""

from __future__ import annotations

from copy import deepcopy
from contextlib import redirect_stderr, redirect_stdout
from io import StringIO
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

import priority_independence_audit as audit
from priority_independence_gate import (
    EVIDENCE_SCHEMA_VERSION, WORKLIST_SCHEMA_VERSION, GateError, check_gate, evidence_fingerprint, handoff_digest,
)


class PriorityIndependencePlanTest(unittest.TestCase):
    def setUp(self) -> None:
        self.first_wave = patch.object(audit, "FIRST_WAVE", ())
        self.first_wave.start()
        self.addCleanup(self.first_wave.stop)
        self.worklist = {}
        self.headers = []
        self.packages = [self.package(".")]

    @staticmethod
    def package(name: str, *dependencies: str) -> dict:
        return {"package": name, "loaded": True, "workspace_dependencies": list(dependencies),
                "unresolved_path_dependencies": []}

    def add_source(self, path: str, module: str, *imports: str, package: str = ".",
                   errors: tuple[str, ...] = ()) -> None:
        self.worklist[path] = {"path": path, "package": package, "module": module, "targets": ["Library"],
                               "invocation": "lake-module" if package == "." else "nested-lake", "note": None}
        self.headers.append({"path": path, "imports": list(imports), "errors": list(errors)})

    def plan(self, *claims: str) -> dict:
        return audit.migration_plan(self.worklist, self.headers, self.packages, claims)

    def test_layers_cross_partitions_and_keep_claims_distinct_from_dependency_order(self) -> None:
        root, data = "Mathlib/Init.lean", "Mathlib/Data/Nat.lean"
        first_wave, suite = "Mathlib/Algebra/Field.lean", "FidelityTest/Example.lean"
        self.add_source(first_wave, "Mathlib.Algebra.Field", "Mathlib.Data.Nat")
        self.add_source(suite, "FidelityTest.Example", "Mathlib.Algebra.Field")
        self.add_source(data, "Mathlib.Data.Nat", "Mathlib.Init", "Batteries.Data", "Batteries.Data")
        self.add_source(root, "Mathlib.Init", "Init")
        with patch.object(audit, "FIRST_WAVE", (first_wave,)):
            plan = self.plan(f"999={data}")
            self.worklist = dict(reversed(tuple(self.worklist.items())))
            self.headers.reverse()
            self.assertEqual(self.plan(f"999={data}"), plan)
            with self.assertRaisesRegex(GateError, "multiple migration claims"):
                self.plan(f"999={first_wave}")
        self.assertEqual(plan["layers"], [[root], [data], [first_wave], [suite]])
        files = {entry["path"]: entry for entry in plan["files"]}
        self.assertEqual((files[first_wave]["partition"], files[first_wave]["issue"]), ("first-wave", 271))
        self.assertEqual((files[data]["partition"], files[data]["issue"]), ("foundations-and-data", 999))
        self.assertEqual(files[data]["out_of_worklist_imports"], ["Batteries.Data"])
        self.assertIsNone(files[suite]["issue"])
        self.assertEqual(plan["summary"]["unclaimed"], 2)

    def test_reports_unassigned_and_missing_first_wave_paths(self) -> None:
        self.add_source("Mathlib/Future/Example.lean", "Mathlib.Future.Example")
        self.add_source("Mathlib/Basic.lean", "Mathlib.Basic")
        self.add_source("Mathlib/Tactic.lean", "Mathlib.Tactic")
        self.add_source("Archive.lean", "Archive")
        with patch.object(audit, "FIRST_WAVE", ("Mathlib/Algebra/Missing.lean",)):
            plan = self.plan()
        self.assertEqual(plan["missing_first_wave"], ["Mathlib/Algebra/Missing.lean"])
        self.assertEqual(plan["unscheduled"], ["Mathlib/Basic.lean", "Mathlib/Future/Example.lean"])
        self.assertEqual(plan["summary"]["partition_counts"],
                         {"Archive": 1, "tooling-and-support": 1, "unassigned": 2})
        with self.assertRaisesRegex(GateError, "outside the worklist"):
            self.plan("41=Mathlib/DoesNotExist.lean")

    def test_partial_headers_preserve_known_edges_and_block_only_affected_files(self) -> None:
        root, damaged, user = "Mathlib/Init.lean", "Mathlib/Data/Damaged.lean", "Mathlib/Data/User.lean"
        self.add_source(root, "Mathlib.Init")
        self.add_source(damaged, "Mathlib.Data.Damaged", "Mathlib.Init", "Mathlib.Future.Missing",
                        errors=("failed to parse header",))
        self.add_source(user, "Mathlib.Data.User", "Mathlib.Data.Damaged")
        plan = self.plan()
        files = {entry["path"]: entry for entry in plan["files"]}
        self.assertEqual(plan["layers"], [[root]])
        self.assertEqual(plan["unscheduled"], [damaged, user])
        self.assertEqual(files[damaged]["dependencies"], [root])
        self.assertEqual(files[damaged]["unresolved_imports"][0]["module"], "Mathlib.Future.Missing")
        self.assertEqual(files[user]["blocking_dependencies"], [damaged])
        self.headers.pop()
        with self.assertRaisesRegex(GateError, "planning headers differ from the worklist"):
            self.plan()

    def test_uses_native_owner_context_and_reports_visible_module_collisions(self) -> None:
        self.packages.append(self.package("DownstreamTest"))
        root, nested = "Mathlib/Data/Shared.lean", "DownstreamTest/Shared.lean"
        user = "DownstreamTest/User.lean"
        self.add_source(root, "Shared")
        self.add_source(nested, "Shared", package="DownstreamTest")
        self.add_source(user, "User", "Shared", package="DownstreamTest")
        plan = self.plan()
        files = {entry["path"]: entry for entry in plan["files"]}
        self.assertEqual(files[user]["dependencies"], [nested])
        self.assertEqual(plan["module_collisions"], {"Shared": [nested, root]})
        self.packages[-1] = self.package("DownstreamTest", ".")
        plan = self.plan()
        files = {entry["path"]: entry for entry in plan["files"]}
        self.assertEqual(plan["unscheduled"], [user])
        self.assertEqual(files[user]["unresolved_imports"], [
            {"module": "Shared", "reason": "multiple visible worklist modules", "paths": [nested, root]},
        ])

    def test_keeps_cycles_and_their_dependents_visible_without_scheduling_them(self) -> None:
        paths = [f"Mathlib/Logic/{module}.lean" for module in "ABCD"]
        self.add_source(paths[0], "A", "B")
        self.add_source(paths[1], "B", "A")
        self.add_source(paths[2], "C", "B")
        self.add_source(paths[3], "D")
        plan = self.plan()
        self.assertEqual(plan["layers"], [[paths[3]]])
        self.assertEqual(set(plan["dependency_cycle"]), set(paths[:2]))
        self.assertEqual(plan["unscheduled"], paths[:3])

    def test_reports_unresolved_native_package_dependencies(self) -> None:
        self.packages[0]["unresolved_path_dependencies"] = ["unloaded"]
        self.packages.append(self.package("DownstreamTest", "."))
        nested = "DownstreamTest/Simple.lean"
        self.add_source(nested, "Simple", package="DownstreamTest")
        plan = self.plan()
        self.assertEqual(plan["unscheduled"], [nested])
        self.assertIn("Path dependency unloaded", plan["package_problems"]["."][0])
        self.assertIn("Dependency package . has unresolved planning problems.",
                      plan["files"][0]["planning_errors"])

    def test_blocks_all_package_cycles_even_if_their_sources_have_no_import_cycle(self) -> None:
        packages = [f"scripts/{name}" for name in "ABCD"]
        for name, partner in zip(packages, "BADC"):
            self.packages.append(self.package(name, f"scripts/{partner}"))
            self.add_source(f"{name}/Module.lean", f"Module{name[-1]}", package=name)
        plan = self.plan()
        self.assertEqual(plan["unscheduled"], [f"{name}/Module.lean" for name in packages])
        self.assertEqual(set(plan["package_problems"]), set(packages))
        self.assertTrue(any("Lake package dependency cycle" in error
                            for errors in plan["package_problems"].values() for error in errors))

    def test_planning_cli_requires_exact_git_inventory_and_never_replays_files(self) -> None:
        path = "Mathlib/Init.lean"
        self.add_source(path, "Mathlib.Init", "Init")
        native = json.dumps({"schema_version": WORKLIST_SCHEMA_VERSION, "files": list(self.worklist.values()),
                             "headers": self.headers, "packages": self.packages})
        for tracked, code in ((f"{path}\0", 0), (f"{path}\0Missing.lean\0", 1)):
            stdout, stderr = StringIO(), StringIO()
            with (
                patch.object(audit, "existing_workspace_command", return_value=["native-plan"]) as command,
                patch.object(audit, "executable", side_effect=[native, tracked]),
                patch.object(audit, "capture") as capture,
                redirect_stdout(stdout), redirect_stderr(stderr),
            ):
                self.assertEqual(audit.main(["--plan"]), code)
                command.assert_called_once_with(audit.ROOT, "--planning-inventory")
                capture.assert_not_called()
            if code:
                self.assertIn("Missing.lean", stderr.getvalue())
            else:
                self.assertEqual(json.loads(stdout.getvalue())["kind"], "priority-independence-migration-plan")


class PriorityIndependenceGateTest(unittest.TestCase):
    def setUp(self) -> None:
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        self.worklist = self.root / "worklist.json"
        self.expected = self.root / "expected.json"
        self.shard = self.root / "verdict.json"
        self.audit_inputs = ["Auditor.lean"]
        self.write("lean-toolchain", "leanprover/lean4:v4.34.0")
        self.write("Auditor.lean", "def auditorVersion := 1")
        self.write("lakefile.lean", "import Lake")
        self.write("Core.olean", "compiled import")
        self.work = []
        self.expected_files = []
        self.verdicts = []
        self.add_source("A", "def α := (0 : Nat)\n", b"(0 : Nat)", producer="Alpha.inst")
        self.add_source("B", "#check (1 : Nat)\n", b"(1 : Nat)")

    def write(self, name: str, text: str) -> None:
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(text.encode("utf-8"))

    def add_source(self, module: str, source: str, site_text: bytes, *,
                   producer: str | None = None) -> None:
        path = f"{module}.lean"
        self.write(path, source)
        data = source.replace("\r\n", "\n").encode("utf-8")
        start = data.index(site_text)
        command = f"0:{len(data.rstrip())}:0"
        site = f"{start}:{start + len(site_text)}:0"
        work = {
            "path": path, "package": ".", "module": module, "targets": [module], "invocation": "lake-module",
        }
        coverage = [{"key": command, "coverage": "sites", "reason": None}]
        sites = [{
            "command": command, "key": site, "kind": "coercion",
            "outcome": "accepted", "diagnostic": None, "producer": "p0" if producer else None,
        }]
        producers = [{"key": "p0", "command": command, "declaration": producer}] if producer else []
        expected = {
            "path": path, "invocation_reason": None, "empty_reason": None,
            "arguments": ["lean", path], "configuration": ["lakefile.lean"], "imports": ["Core.olean"],
            "commands": coverage, "sites": sites, "producers": producers, "cast_sites": [],
        }
        verdict = {key: deepcopy(expected[key]) for key in ("path", "commands", "sites", "producers")}
        verdict.update(cast_captures=[], cast_verdicts=[], postponed_evidence=[], application_evidence=[])
        expected["handoff_sha256"] = handoff_digest(verdict)
        verdict["fingerprint"] = evidence_fingerprint(self.root, work, expected, self.audit_inputs)
        self.work.append(work)
        self.expected_files.append(expected)
        self.verdicts.append(verdict)

    def refresh_fingerprint(self, index: int) -> None:
        self.verdicts[index]["fingerprint"] = evidence_fingerprint(
            self.root, self.work[index], self.expected_files[index], self.audit_inputs,
        )

    def write_report(self, path: Path, rows: list) -> None:
        version = WORKLIST_SCHEMA_VERSION if path == self.worklist else EVIDENCE_SCHEMA_VERSION
        path.write_text(json.dumps({"schema_version": version, "files": rows}), encoding="utf-8")

    def write_reports(self) -> None:
        self.write_report(self.worklist, self.work)
        self.write_report(self.expected, self.expected_files)
        self.write_report(self.shard, self.verdicts)

    def run_gate(self, *selected: str, extra_shard: Path | None = None) -> int:
        self.write_reports()
        shards = [self.shard] if extra_shard is None else [self.shard, extra_shard]
        return check_gate(self.root, self.worklist, self.expected, shards, self.audit_inputs, selected)

    def capture_report(self) -> dict:
        expected = self.expected_files[0]
        verdict = self.verdicts[0]
        return {
            "schema_version": 1, "module": "A", "path": "A.lean", "reached_end": True,
            "errors": [], "native_queries": [],
            "commands": deepcopy(expected["commands"]), "sites": deepcopy(expected["sites"]),
            "producers": deepcopy(expected["producers"]),
            "command_verdicts": deepcopy(verdict["commands"]), "site_verdicts": deepcopy(verdict["sites"]),
            "producer_verdicts": deepcopy(verdict["producers"]),
            "cast_sites": [], "cast_captures": [], "cast_verdicts": [], "postponed_evidence": [],
            "application_evidence": [],
        }

    def cast_report(self) -> dict:
        report = self.capture_report()
        diagnostic = "definitionally distinct casts"
        message = f"error: {diagnostic}"
        doc = f"/-- {message} -/"
        source = f"{doc}\n#guard_msgs in\nexample : Nat := (0 : Nat)\n"
        self.write("A.lean", source)
        start = source.index("(0 : Nat)")
        end = start + len("(0 : Nat)")
        command, key = f"0:{len(source.rstrip())}:0", f"{start}:{end}:0"
        for field in ("commands", "command_verdicts"):
            report[field][0]["key"] = command
        for field in ("producers", "producer_verdicts"):
            report[field][0]["command"] = command
        for field in ("sites", "site_verdicts"):
            report[field][0].update(key=key, command=command, kind="rational-cast", outcome="rejected",
                                    diagnostic=diagnostic)
        report["cast_sites"] = [{"key": key, "command": command, "start": start, "end": end}]
        report["cast_captures"] = [{
            "key": key, "command": command, "evidence": {
                "occurrence": "_uniq.0", "source": "ℚ", "target": "K", "native": "Rat.cast q",
                "exporting": False, "namespace": "Demo", "open_decls": ["Rat"],
                "locals": [{"id": "_q", "name": "q", "type": "ℚ"}], "local_instances": [],
                "outcomes": [
                    {"route": ["RatCastRoute"], "value": "Rat.cast q", "type": "K"},
                    {"route": ["AlgebraMapRoute"], "value": "algebraMap ℚ K q", "type": "K"},
                ],
            },
        }]
        report["cast_verdicts"] = [{
            "key": key, "command": command, "evidence": {
                "occurrence": "_uniq.0", "outcome": "ambiguous", "diagnostic": diagnostic,
                "ambient": "ambiguous", "ambient_diagnostic": None,
                "assertion": {"occurrence": "_uniq.0", "start": 0, "end": len(doc), "expected": message,
                              "substring": False},
            },
        }]
        return report

    def ingest_capture(self, report: dict, *, stale_collector: bool = False) -> None:
        self.write("lake-manifest.json", "{}")
        self.write("Collector.olean", "compiled collector import")
        directory = Path(tempfile.mkdtemp(dir=self.root)) / "capture"

        def warm_setup(cwd: Path, source: str, version: str) -> tuple[dict, list[str]]:
            self.assertEqual((cwd, version), (self.root, "Lean test"))
            if source == "A.lean":
                setup = {"name": "A", "importArts": {"Core": [["Core.olean"]]}}
            else:
                self.assertEqual(source, audit.COLLECTOR)
                if stale_collector:
                    raise GateError("collector import target is out-of-date and needs to be rebuilt")
                setup = {"name": "_unknown", "importArts": {"Collector": [[str(self.root / "Collector.olean")]]}}
            return setup, ["lake-manifest.json"]

        def executable(arguments: list[str], *, cwd: Path) -> str:
            self.assertEqual(cwd, self.root)
            self.assertFalse(stale_collector, "replay used stale collector imports")
            self.assertEqual(arguments[1:7], ["--run-existing", f"--root={self.root}",
                                               f"--setup={directory / 'collector-setup.json'}",
                                               "--run", audit.COLLECTOR, "A.lean"])
            self.write(arguments[-1], json.dumps(report))
            return ""

        with (
            patch.object(audit, "ROOT", self.root),
            patch.object(audit, "AUDIT_INPUTS", self.audit_inputs),
            patch.object(audit, "executable", executable),
            patch.object(audit, "warm_setup", warm_setup),
            patch.object(audit, "existing_workspace_command", lambda cwd, *args: ["lean", *args]),
        ):
            self.expected_files[0], self.verdicts[0], *_ = audit.capture(self.work[0], directory, "Lean test")

    def test_root_capture_binds_collector_and_subject_imports_and_rejects_stale_collector(self) -> None:
        with self.assertRaisesRegex(GateError, "collector import target is out-of-date"):
            self.ingest_capture(self.capture_report(), stale_collector=True)
        self.ingest_capture(self.capture_report())
        expected = self.expected_files[0]
        self.assertEqual(expected["imports"], ["Collector.olean", "Core.olean"])
        self.assertTrue(any(file.endswith("/collector-setup.json") for file in expected["configuration"]))
        self.assertEqual(self.run_gate(), 2)
        self.write("Collector.olean", "changed collector import")
        with self.assertRaisesRegex(GateError, "stale evidence fingerprint"):
            self.run_gate()

    def test_root_capture_validates_postponed_stream_during_ingestion(self) -> None:
        report = self.capture_report()
        report["sites"][0]["kind"] = "postponed-instance"
        with self.assertRaisesRegex(GateError, "postponements: missing keys"):
            self.ingest_capture(report)

    def test_whole_worklist_and_exact_named_subset(self) -> None:
        self.assertEqual(self.run_gate(), 2)
        self.verdicts.pop()
        self.assertEqual(self.run_gate("A.lean"), 1)
        with self.assertRaisesRegex(GateError, r"selected verdicts: missing keys .*B\.lean"):
            self.run_gate()

    def write_audit_shard(self, index: int, count: int = 2, *, omitted: bool = False) -> Path:
        directory = self.root / f"run-{index}"
        directory.mkdir()
        self.write_report(directory / "expected.json", [] if omitted else [self.expected_files[index]])
        self.write_report(directory / "verdict.json", [] if omitted else [self.verdicts[index]])
        audit.save_json(directory / "inventory.json", {"schema_version": WORKLIST_SCHEMA_VERSION,
                                                        "files": list(reversed(self.work))})
        audit.complete_shard(directory, index, count, "Lean test")
        return directory

    def verify_audit_shards(self, *directories: Path, compiler: str = "Lean test") -> int:
        with patch.object(audit, "ROOT", self.root), patch.object(audit, "AUDIT_INPUTS", self.audit_inputs):
            return audit.verify_shards(directories, {entry["path"]: entry for entry in self.work}, compiler)

    def test_audit_shard_partition_is_complete_and_order_independent(self) -> None:
        paths = ["E.lean", "C.lean", "A.lean", "D.lean", "B.lean"]
        partitions = [audit.shard_paths(paths, index, 3) for index in range(3)]
        self.assertEqual(partitions, [["A.lean", "D.lean"], ["B.lean", "E.lean"], ["C.lean"]])
        self.assertEqual(partitions, [audit.shard_paths(reversed(paths), index, 3) for index in range(3)])
        for index, count in [(0, 0), (0, 6), (-1, 2), (2, 2)]:
            with self.subTest(index=index, count=count), self.assertRaises(GateError):
                audit.shard_paths(paths, index, count)

    def test_aggregation_checks_all_shards_in_any_order(self) -> None:
        first, second = self.write_audit_shard(0), self.write_audit_shard(1)
        self.assertEqual(self.verify_audit_shards(second, first), 2)
        with self.assertRaisesRegex(GateError, "missing audit shard indices: \\[1\\]"):
            self.verify_audit_shards(first)
        with self.assertRaisesRegex(GateError, "duplicate audit shard index 0"):
            self.verify_audit_shards(first, first)
        with self.assertRaisesRegex(GateError, "different Lean compiler"):
            self.verify_audit_shards(first, second, compiler="Lean other")
        self.write("Core.olean", "rebuilt import")
        with self.assertRaisesRegex(GateError, "stale evidence fingerprint"):
            self.verify_audit_shards(first, second)

    def test_aggregation_rejects_omitted_evidence_in_an_otherwise_complete_partition(self) -> None:
        first, second = self.write_audit_shard(0), self.write_audit_shard(1, omitted=True)
        with self.assertRaisesRegex(GateError, r"missing expected inventory .*B\.lean"):
            self.verify_audit_shards(first, second)

    def test_aggregation_rejects_a_changed_live_worklist(self) -> None:
        first, second = self.write_audit_shard(0), self.write_audit_shard(1)
        self.work[0]["targets"] = ["Other"]
        with self.assertRaisesRegex(GateError, "differs from the live Lake worklist"):
            self.verify_audit_shards(first, second)

    def test_aggregation_rejects_mixed_partition_counts(self) -> None:
        first, second = self.write_audit_shard(0, count=1), self.write_audit_shard(1)
        with self.assertRaisesRegex(GateError, "different partition counts"):
            self.verify_audit_shards(first, second)

    def test_aggregation_checks_the_shards_actual_path_assignment(self) -> None:
        first, second = self.write_audit_shard(0), self.write_audit_shard(1)
        audit.complete_shard(first, 1, 2, "Lean test")
        audit.complete_shard(second, 0, 2, "Lean test")
        with self.assertRaisesRegex(GateError, r"missing expected inventory .*A\.lean"):
            self.verify_audit_shards(first, second)

    def test_aggregation_rejects_unverified_or_modified_records(self) -> None:
        first, second = self.write_audit_shard(0), self.write_audit_shard(1)
        self.write_report(second / "verdict.json", [])
        with self.assertRaisesRegex(GateError, "changed since shard verification"):
            self.verify_audit_shards(first, second)
        (second / audit.SHARD_RECEIPT).unlink()
        with self.assertRaisesRegex(GateError, "no completed strict audit"):
            self.verify_audit_shards(first, second)

    def test_aggregation_revalidates_completed_audit_evidence(self) -> None:
        self.expected_files[1]["commands"][0].update(coverage="unknown")
        self.verdicts[1]["commands"][0].update(coverage="unknown")
        self.refresh_fingerprint(1)
        first, second = self.write_audit_shard(0), self.write_audit_shard(1)
        with self.assertRaisesRegex(GateError, "inventory coverage is unknown"):
            self.verify_audit_shards(first, second)

    def test_audit_cli_receipts_require_strict_shard_success(self) -> None:
        def executable(arguments: list[str], *, cwd: Path | None = None) -> str:
            if arguments == ["inventory"]:
                return json.dumps({"schema_version": WORKLIST_SCHEMA_VERSION, "files": self.work})
            if arguments[0] == "git":
                return "\0".join([*(entry["path"] for entry in self.work), ""])
            self.assertEqual(arguments, ["lean", "--version"])
            return "Lean test"

        output = self.root / "runs"
        command = ["--all", "--shard-count", "2", "--shard-index", "0", "--output", str(output)]
        with (
            patch.object(audit, "ROOT", self.root),
            patch.object(audit, "AUDIT_INPUTS", self.audit_inputs),
            patch.object(audit, "existing_workspace_command", return_value=["inventory"]),
            patch.object(audit, "executable", executable),
            patch.object(audit, "capture", return_value=(self.expected_files[0], self.verdicts[0], 0, 0)) as capture,
            patch("builtins.print"),
        ):
            self.assertEqual(audit.main([*command, "--report-only"]), 0)
            self.assertEqual(list(output.glob(f"*/{audit.SHARD_RECEIPT}")), [])
            self.assertEqual(audit.main(command), 0)
            self.assertEqual(len(list(output.glob(f"*/{audit.SHARD_RECEIPT}"))), 1)
            self.assertEqual([call.args[0]["path"] for call in capture.call_args_list], ["A.lean", "A.lean"])

    def test_frontend_anchors_are_normalized_but_raw_source_bytes_are_bound(self) -> None:
        source = "-- comment\r\ndef α := 0\r\n"
        self.add_source("Windows", source, "α".encode("utf-8"))
        self.assertEqual(self.run_gate(), 3)
        self.write("Windows.lean", source.replace("\r\n", "\n"))
        with self.assertRaisesRegex(GateError, r"Windows\.lean: stale evidence fingerprint"):
            self.run_gate()

    def run_scope(self, certified: tuple[str, ...], *args: str,
                  broken: str | None = None) -> tuple[int, list[str], str]:
        inventory = json.dumps({"schema_version": WORKLIST_SCHEMA_VERSION, "files": self.work})
        seen = []

        def capture(work, directory, version):
            seen.append(work["path"])
            if work["path"] == broken:
                raise GateError("frontend stopped before end of input")
            i = self.work.index(work)
            return self.expected_files[i], self.verdicts[i], 0, 0

        stderr = StringIO()
        with (
            patch.object(audit, "ROOT", self.root),
            patch.object(audit, "AUDIT_INPUTS", self.audit_inputs),
            patch.object(audit, "FIRST_WAVE", ("A.lean", "B.lean")),
            patch.object(audit, "CERTIFIED", certified),
            patch.object(audit, "existing_workspace_command", return_value=["inventory"]),
            patch.object(audit, "executable", side_effect=[inventory, "A.lean\0B.lean\0", "Lean test"]),
            patch.object(audit, "capture", side_effect=capture),
            redirect_stdout(StringIO()), redirect_stderr(stderr),
        ):
            status = audit.main(list(args))
        return status, seen, stderr.getvalue()

    def test_admission_moves_replay_into_strict_scope_without_changing_first_wave(self) -> None:
        admitted = ("B.lean",)
        self.verdicts[0]["producers"] = []
        status, paths, errors = self.run_scope(admitted, "--in-progress", "--report-only")
        self.assertEqual((status, paths), (0, ["A.lean"]))
        self.assertIn("missing producer receipt", errors)
        self.assertEqual(self.run_scope(admitted, "--certified")[:2], (0, ["B.lean"]))
        self.assertEqual(self.run_scope(admitted, "--first-wave")[:2], (1, ["A.lean", "B.lean"]))
        admitted += ("A.lean",)
        self.assertEqual(self.run_scope(admitted, "--in-progress", "--report-only")[:2], (0, []))
        status, paths, errors = self.run_scope(admitted, "--certified")
        self.assertEqual((status, paths), (1, ["B.lean", "A.lean"]))
        self.assertIn("missing keys", errors)

    def test_diagnostic_replay_rejects_collection_failures(self) -> None:
        status, paths, errors = self.run_scope(("A.lean",), "--in-progress", "--report-only",
                                               broken="B.lean")
        self.assertEqual((status, paths), (1, ["B.lean"]))
        self.assertIn("frontend stopped", errors)

    def test_certified_sources_cannot_be_skipped(self) -> None:
        for scope in ((), ("A.lean", "A.lean"), ("missing.lean",)):
            with self.subTest(scope=scope):
                self.assertEqual(self.run_scope(scope, "--certified")[:2], (1, []))
        with self.assertRaises(SystemExit) as error:
            self.run_scope(("A.lean",), "--certified", "--report-only")
        self.assertEqual(error.exception.code, 2)

    def test_first_wave_reports_gaps_in_each_source_before_strict_rejection(self) -> None:
        # Command offsets are normalized UTF-8 bytes, even in a CRLF checkout.
        prefix, body = "-- α\r\n", "def α := (0 : Nat)"
        self.write("A.lean", prefix + body + "\r\n")
        start = len(prefix.replace("\r\n", "\n").encode())
        key = f"{start}:{start + len(body.encode())}:1"
        for row in (self.expected_files[0], self.verdicts[0]):
            row["commands"][0].update(key=key, coverage="unknown", reason="Unresolved declaration")
            row["sites"] = []
        self.expected_files[0]["producers"][0]["command"] = key
        self.verdicts[0]["producers"] = []
        # An observer that misses a slot records it in the inventory without a verdict.
        self.expected_files[0]["sites"].append({
            "command": key, "key": "16:25:0", "kind": "native-application-instance",
            "outcome": "unknown", "diagnostic": "Missing creation", "producer": "p0",
        })
        for row in (self.expected_files[1], self.verdicts[1]):
            row["sites"][0].update(outcome="ambiguous", diagnostic="Two casts")
        for i in range(2):
            self.refresh_fingerprint(i)
        inventory = json.dumps({"schema_version": WORKLIST_SCHEMA_VERSION, "files": self.work})
        captures = [(self.expected_files[i], self.verdicts[i], 1 - i, 0) for i in range(2)]
        stderr = StringIO()
        with (
            patch.object(audit, "ROOT", self.root),
            patch.object(audit, "AUDIT_INPUTS", self.audit_inputs),
            patch.object(audit, "FIRST_WAVE", ("A.lean", "B.lean")),
            patch.object(audit, "existing_workspace_command", return_value=["inventory"]),
            patch.object(audit, "executable", side_effect=[inventory, "A.lean\0B.lean\0", "Lean test"]),
            patch.object(audit, "capture", side_effect=captures),
            redirect_stdout(StringIO()), redirect_stderr(stderr),
        ):
            self.assertEqual(audit.main(["--first-wave"]), 1)
        errors = stderr.getvalue()
        self.assertIn("A.lean:2:1: 1 unknown command", errors)
        self.assertIn("Unresolved declaration", errors)
        self.assertIn("A.lean:2:1: 1 missing producer receipt", errors)
        self.assertIn("Alpha.inst", errors)
        self.assertIn("A.lean:2:10: 1 unknown site", errors)
        self.assertIn("Missing creation", errors)
        self.assertIn("B.lean:1:8: 1 ambiguous site", errors)
        self.assertIn("Two casts", errors)
        self.assertIn("site inventory outcome is unknown", errors)

    def test_named_subset_does_not_drop_missing_path(self) -> None:
        self.expected_files.pop()
        self.verdicts.pop()
        with self.assertRaisesRegex(GateError, r"missing expected inventory .*B\.lean"):
            self.run_gate("A.lean", "B.lean")
        with self.assertRaisesRegex(GateError, r"unknown worklist paths: .*Missing\.lean"):
            self.run_gate("Missing.lean")

    def test_unresolved_nested_worklist_note_blocks_only_if_selected(self) -> None:
        self.work[0]["note"] = None
        self.refresh_fingerprint(0)
        self.work.append({
            "path": "nested/Example.lean", "package": "nested", "module": None, "targets": [],
            "invocation": "nested-lake", "note": "The nested Lake configuration could not be loaded.",
        })
        with self.assertRaisesRegex(GateError, r"nested/Example\.lean: unresolved worklist invocation"):
            self.run_gate()
        self.verdicts.pop()
        self.assertEqual(self.run_gate("A.lean"), 1)

    def test_new_site_omission_in_an_otherwise_valid_shard(self) -> None:
        expected = self.expected_files[0]
        new_site = deepcopy(expected["sites"][0])
        new_site["key"] = new_site["key"].removesuffix(":0") + ":1"
        expected["sites"].append(new_site)
        self.refresh_fingerprint(0)
        with self.assertRaisesRegex(GateError, r"A\.lean: sites: missing keys"):
            self.run_gate()

    def test_duplicate_file_verdict_across_shards(self) -> None:
        extra = self.root / "extra.json"
        self.write_report(extra, [self.verdicts[0]])
        with self.assertRaisesRegex(GateError, r"A\.lean: duplicate verdict record"):
            self.run_gate(extra_shard=extra)

    def test_size_function_and_specification_require_distinct_numerals(self) -> None:
        self.add_source("C", "structure Box where\n  f : Nat → Nat\n", b"Box")
        expected, verdict = self.expected_files[-1], self.verdicts[-1]
        origin = expected["sites"][0]
        outputs, sites = [], []
        for ordinal, suffix in enumerate(("._sizeOf_1", ".mk.sizeOf_spec")):
            name = "Test.Box" + suffix
            outputs.append({"command": origin["command"], "key": name, "declaration": name})
            sites.append({**origin, "kind": "generated-sizeof-numeral", "producer": name,
                          "key": origin["key"].rsplit(":", 1)[0] + f":{ordinal}"})
        for row in (expected, verdict):
            row.update(sites=deepcopy(sites), producers=deepcopy(outputs))
        self.refresh_fingerprint(-1)
        self.assertEqual(self.run_gate(), 3)
        for row in (expected, verdict):
            row["sites"][0]["producer"], row["sites"][1]["producer"] = (
                row["sites"][1]["producer"], row["sites"][0]["producer"])
        self.refresh_fingerprint(-1)
        with self.assertRaisesRegex(GateError, "wrong source or producer occurrence"):
            self.run_gate()
        for row in (expected, verdict):
            row["sites"] = deepcopy(sites[:1])
        self.refresh_fingerprint(-1)
        with self.assertRaisesRegex(GateError, "missing generated SizeOf numeral"):
            self.run_gate()

    def test_duplicate_command_site_and_producer_keys(self) -> None:
        for name in ("commands", "sites", "producers"):
            with self.subTest(name=name):
                rows = self.verdicts[0][name]
                rows.append(deepcopy(rows[0]))
                with self.assertRaisesRegex(GateError, "duplicate key"):
                    self.run_gate()
                rows.pop()

    def test_expected_rejection_requires_actual_matching_diagnostic(self) -> None:
        self.ingest_capture(self.cast_report())
        observed = self.verdicts[0]["sites"][0]
        observed["diagnostic"] = None
        with self.assertRaisesRegex(GateError, "verdict does not match expected outcome or diagnostic"):
            self.run_gate()
        observed["diagnostic"] = "different Lean error"
        with self.assertRaisesRegex(GateError, "verdict does not match expected outcome or diagnostic"):
            self.run_gate()
        self.expected_files[0]["sites"][0]["diagnostic"] = None
        self.refresh_fingerprint(0)
        with self.assertRaisesRegex(GateError, "cast verdict differs from its source site"):
            self.run_gate()

    def test_generic_rejection_without_a_verified_diagnostic_assertion_fails(self) -> None:
        for item in (self.expected_files[1], self.verdicts[1]):
            item["sites"][0].update(outcome="rejected", diagnostic="unknown name")
        self.refresh_fingerprint(1)
        with self.assertRaisesRegex(GateError, "missing a verified original diagnostic assertion"):
            self.run_gate()

    def test_producer_must_exist_and_match_its_declared_output(self) -> None:
        producer = self.verdicts[0]["producers"].pop()
        with self.assertRaisesRegex(GateError, r"A\.lean: producers: missing keys"):
            self.run_gate()
        self.verdicts[0]["producers"].append(producer)
        producer["declaration"] = "Unrelated.inst"
        with self.assertRaisesRegex(GateError, "verdict does not match expected declaration"):
            self.run_gate()
        self.expected_files[0]["producers"].clear()
        self.refresh_fingerprint(0)
        with self.assertRaisesRegex(GateError, "missing producer 'p0'"):
            self.run_gate()

    def test_site_cannot_borrow_a_producer_from_another_command(self) -> None:
        source = (self.root / "A.lean").read_bytes()
        second = b"def beta := (1 : Nat)"
        self.write("A.lean", (source + second + b"\n").decode("utf-8"))
        command = f"{len(source)}:{len(source) + len(second)}:1"
        start = len(source) + second.index(b"(")
        expected = self.expected_files[0]
        expected["commands"].append({"key": command, "coverage": "sites", "reason": None})
        expected["sites"].append({**expected["sites"][0], "command": command,
                                  "key": f"{start}:{len(source) + len(second)}:0", "producer": "p1"})
        expected["producers"].append({"key": "p1", "command": command, "declaration": "beta"})
        for field in ("commands", "sites", "producers"):
            self.verdicts[0][field] = deepcopy(expected[field])
        self.refresh_fingerprint(0)
        self.assertEqual(self.run_gate(), 2)

        expected["sites"][0]["producer"] = "p1"
        self.verdicts[0]["sites"][0]["producer"] = "p1"
        self.refresh_fingerprint(0)
        with self.assertRaisesRegex(GateError, "producer 'p1' belongs to a different command"):
            self.run_gate()

    def test_capture_keeps_producer_inventory_when_observed_receipt_is_omitted(self) -> None:
        report = self.capture_report()
        self.ingest_capture(report)
        self.assertEqual(self.run_gate(), 2)
        report["producer_verdicts"].clear()
        for coverage in ("sites", "unknown"):
            with self.subTest(coverage=coverage):
                report["command_verdicts"][0]["coverage"] = coverage
                self.ingest_capture(report)
                self.assertEqual(self.expected_files[0]["producers"], report["producers"])
                self.assertEqual(self.verdicts[0]["producers"], [])
                with self.assertRaisesRegex(GateError, r"A\.lean: producers: missing keys .*p0"):
                    self.run_gate()

    def test_capture_rejects_missing_or_malformed_producer_streams(self) -> None:
        for field in ("producers", "producer_verdicts"):
            with self.subTest(field=field):
                report = self.capture_report()
                del report[field]
                with self.assertRaisesRegex(GateError, f"capture is missing the {field} array"):
                    self.ingest_capture(report)
                report[field] = None
                with self.assertRaisesRegex(GateError, f"{field}: expected an array"):
                    self.ingest_capture(report)
                report[field] = [{"key": "p0", "command": "0:1:0", "declaration": ""}]
                with self.assertRaisesRegex(GateError, f"{field}: p0: declaration"):
                    self.ingest_capture(report)

    def test_cast_handoff_rejects_omission_before_merging_verdicts(self) -> None:
        self.ingest_capture(self.cast_report())
        for field in ("cast_captures", "cast_verdicts"):
            with self.subTest(field=field):
                report = self.cast_report()
                report[field].clear()
                with self.assertRaisesRegex(GateError, rf"{field.replace('_', ' ')}: missing keys"):
                    self.ingest_capture(report)
                del report[field]
                with self.assertRaisesRegex(GateError, f"capture is missing the {field} array"):
                    self.ingest_capture(report)

    def test_shard_must_retain_the_observed_cast_and_its_verdict(self) -> None:
        report = self.cast_report()
        self.ingest_capture(report)
        self.assertEqual(self.run_gate(), 2)
        self.assertEqual(self.expected_files[0]["cast_sites"], report["cast_sites"])
        for field in ("cast_captures", "cast_verdicts"):
            self.verdicts[0][field] = []
            with self.subTest(field=field), self.assertRaisesRegex(GateError, "missing keys"):
                self.run_gate()
            self.verdicts[0][field] = deepcopy(report[field])
        self.verdicts[0]["cast_verdicts"][0]["evidence"]["diagnostic"] = "unrelated failure"
        with self.assertRaisesRegex(GateError, "guard does not assert this cast diagnostic"):
            self.run_gate()

    def test_unasserted_ambiguity_is_not_an_intentional_rejection(self) -> None:
        report = self.cast_report()
        del report["cast_verdicts"][0]["evidence"]["assertion"]
        with self.assertRaisesRegex(GateError, "cast verdict differs from its source site"):
            self.ingest_capture(report)
        for field in ("sites", "site_verdicts"):
            report[field][0]["outcome"] = "ambiguous"
        self.ingest_capture(report)
        with self.assertRaisesRegex(GateError, "ambiguous: definitionally distinct casts"):
            self.run_gate()

    def test_assertion_must_belong_to_the_original_occurrence_and_guard(self) -> None:
        report = self.cast_report()
        assertion = report["cast_verdicts"][0]["evidence"]["assertion"]
        assertion["occurrence"] = "_other"
        with self.assertRaisesRegex(GateError, "assertion has a different occurrence or source range"):
            self.ingest_capture(report)
        assertion["occurrence"] = "_uniq.0"
        source = self.root / "A.lean"
        self.write("A.lean", source.read_text(encoding="utf-8").replace("#guard_msgs in", "#guard_panic in"))
        with self.assertRaisesRegex(GateError, "not followed by the asserted #guard_msgs"):
            self.ingest_capture(report)

    def test_unknown_parent_retains_the_source_cast_and_its_diagnostic(self) -> None:
        report = self.cast_report()
        for field in ("commands", "command_verdicts"):
            report[field][0].update(coverage="unknown", reason="other source choices still need evidence")
        for change in ("diagnostic", "omission"):
            broken = deepcopy(report)
            if change == "diagnostic":
                broken["sites"][0]["diagnostic"] = "an error from another command"
            else:
                broken["sites"] = []
            with self.subTest(change=change), self.assertRaisesRegex(GateError, "source site"):
                self.ingest_capture(broken)

    def test_cast_local_instance_must_belong_to_the_captured_scope(self) -> None:
        report = self.cast_report()
        report["cast_captures"][0]["evidence"]["local_instances"] = [{"id": "_other", "class": "RatCast"}]
        with self.assertRaisesRegex(GateError, "missing from the original context"):
            self.ingest_capture(report)

    def test_coherent_native_routes_cannot_approve_an_unresolved_ambient_cast(self) -> None:
        report = self.cast_report()
        decision = report["cast_verdicts"][0]["evidence"]
        del decision["assertion"]
        decision.update(outcome="coherent", diagnostic=None, ambient="unknown",
                        ambient_diagnostic="unexcluded implicit cast")
        report["cast_captures"][0]["evidence"]["outcomes"].pop()
        for field in ("sites", "site_verdicts"):
            report[field][0].update(outcome="unknown", diagnostic=decision["ambient_diagnostic"])
        self.ingest_capture(report)
        with self.assertRaisesRegex(GateError, "site inventory outcome is unknown"):
            self.run_gate()
        report["sites"][0].update(outcome="accepted", diagnostic=None)
        with self.assertRaisesRegex(GateError, "cast verdict differs from its source site"):
            self.ingest_capture(report)

    def test_saved_cast_values_cannot_be_replaced_after_live_checking(self) -> None:
        self.ingest_capture(self.cast_report())
        self.assertEqual(self.run_gate(), 2)
        self.verdicts[0]["cast_captures"][0]["evidence"]["outcomes"][0]["value"] = "a different typed expression"
        with self.assertRaisesRegex(GateError, "saved handoff differs"):
            self.run_gate()

    def test_cast_handoff_requires_matching_source_and_lean_occurrences(self) -> None:
        report = self.cast_report()
        report["cast_sites"][0]["start"] += 1
        with self.assertRaisesRegex(GateError, "invalid byte anchor"):
            audit.check_cast_handoff(report)
        report = self.cast_report()
        report["cast_captures"][0]["command"] = "0:1:1"
        with self.assertRaisesRegex(GateError, "different command key"):
            audit.check_cast_handoff(report)
        report = self.cast_report()
        report["cast_verdicts"][0]["evidence"]["occurrence"] = "_uniq.1"
        with self.assertRaisesRegex(GateError, "different Lean occurrence key"):
            audit.check_cast_handoff(report)

    def test_cast_handoff_requires_completed_outcomes_and_observed_diagnostics(self) -> None:
        report = self.cast_report()
        capture = report["cast_captures"][0]["evidence"]
        verdict = report["cast_verdicts"][0]["evidence"]
        capture["outcomes"][0]["type"] = ""
        with self.assertRaisesRegex(GateError, "outcome type"):
            audit.check_cast_handoff(report)
        capture["outcomes"][0]["type"] = "K"
        verdict["diagnostic"] = None
        with self.assertRaisesRegex(GateError, "observed ambiguity diagnostic"):
            audit.check_cast_handoff(report)
        capture["outcomes"].pop()
        with self.assertRaisesRegex(GateError, "ambiguous verdict requires two completed outcomes"):
            audit.check_cast_handoff(report)
        verdict["outcome"] = "coherent"
        verdict["ambient"] = "coherent"
        del verdict["assertion"]
        audit.check_cast_handoff(report)
        verdict["outcome"] = "unknown"
        with self.assertRaisesRegex(GateError, "unsupported cast verdict"):
            audit.check_cast_handoff(report)

    def test_cast_handoff_preserves_unknown_command_status(self) -> None:
        report = self.cast_report()
        report["commands"][0]["coverage"] = "unknown"
        report["command_verdicts"][0]["coverage"] = "unknown"
        self.ingest_capture(report)
        self.assertEqual(self.verdicts[0]["commands"][0]["coverage"], "unknown")
        with self.assertRaisesRegex(GateError, "inventory coverage is unknown"):
            self.run_gate()

    def test_auditor_only_change_invalidates_all_prior_verdicts(self) -> None:
        self.assertEqual(self.run_gate(), 2)
        self.write("Auditor.lean", "def auditorVersion := 2")
        with self.assertRaisesRegex(GateError, "stale evidence fingerprint"):
            self.run_gate()
        self.refresh_fingerprint(0)
        with self.assertRaisesRegex(GateError, r"B\.lean: stale evidence fingerprint"):
            self.run_gate()
        self.refresh_fingerprint(1)
        self.assertEqual(self.run_gate(), 2)

    def test_current_source_toolchain_configuration_and_import_bytes_are_bound(self) -> None:
        for name in ("A.lean", "lean-toolchain", "lakefile.lean", "Core.olean"):
            with self.subTest(name=name):
                original = (self.root / name).read_bytes()
                self.write(name, original.decode("utf-8") + "\n")
                with self.assertRaisesRegex(GateError, "stale evidence fingerprint"):
                    self.run_gate()
                (self.root / name).write_bytes(original)
        self.expected_files[0]["arguments"].append("-Dauditor.enabled=true")
        with self.assertRaisesRegex(GateError, "stale evidence fingerprint"):
            self.run_gate()

    def test_warm_unaudited_input_fails(self) -> None:
        self.write(".lake/build/lib/lean/B.olean", "warm compiled input")
        self.write(".lake/build/lib/lean/B.trace", "successful non-audited build")
        self.verdicts.pop()
        with self.assertRaisesRegex(GateError, r"selected verdicts: missing keys .*B\.lean"):
            self.run_gate()

    def test_missing_import_does_not_fall_back_to_old_fingerprint(self) -> None:
        (self.root / "Core.olean").unlink()
        with self.assertRaisesRegex(GateError, r"Core\.olean: missing evidence file"):
            self.run_gate()

    def test_empty_command_inventory_requires_a_reason(self) -> None:
        self.write("A.lean", "-- file has only comments\n")
        for report in (self.expected_files, self.verdicts):
            for key in ("commands", "sites", "producers"):
                report[0][key].clear()
        self.refresh_fingerprint(0)
        with self.assertRaisesRegex(GateError, "reason for empty command inventory"):
            self.run_gate()
        self.expected_files[0]["empty_reason"] = "Parser observed comments only"
        self.refresh_fingerprint(0)
        self.assertEqual(self.run_gate(), 2)

    def test_no_choice_and_standalone_require_explicit_reasons(self) -> None:
        expected = self.expected_files[0]
        self.work[0]["invocation"] = "standalone"
        expected["commands"][0].update({"coverage": "no-choice", "reason": None})
        expected["sites"].clear()
        expected["producers"].clear()
        self.verdicts[0].update({key: deepcopy(expected[key]) for key in ("commands", "sites", "producers")})
        self.refresh_fingerprint(0)
        with self.assertRaisesRegex(GateError, "standalone invocation reason"):
            self.run_gate()
        expected["invocation_reason"] = "This example is outside the Lake module targets"
        self.refresh_fingerprint(0)
        with self.assertRaisesRegex(GateError, "no-choice command .* reason"):
            self.run_gate()
        reason = "Parser observed a declaration with no choice sites"
        expected["commands"][0]["reason"] = self.verdicts[0]["commands"][0]["reason"] = reason
        self.refresh_fingerprint(0)
        self.assertEqual(self.run_gate(), 2)

    def test_unknown_command_and_site_outcomes_fail(self) -> None:
        for files in (self.verdicts, self.expected_files):
            for name, field, message in (
                ("commands", "coverage", "coverage is unknown"), ("sites", "outcome", "outcome is unknown"),
            ):
                with self.subTest(files=files is self.verdicts, name=name):
                    old = files[0][name][0][field]
                    files[0][name][0][field] = "unknown"
                    with self.assertRaisesRegex(GateError, message):
                        self.run_gate()
                    files[0][name][0][field] = old

    def test_site_span_must_anchor_within_command(self) -> None:
        # A's Greek letter lies at bytes 4 and 5. Byte 5 is not a character boundary.
        self.expected_files[0]["sites"][0]["key"] = "5:6:0"
        with self.assertRaisesRegex(GateError, "splits UTF-8 data"):
            self.run_gate()
        self.expected_files[0]["commands"][0]["key"] = "0:6:0"
        self.expected_files[0]["producers"][0]["command"] = "0:6:0"
        self.expected_files[0]["sites"][0].update({"command": "0:6:0", "key": "10:13:0"})
        with self.assertRaisesRegex(GateError, "site lies outside its command"):
            self.run_gate()

    def test_cli_fails_closed(self) -> None:
        self.verdicts.pop()
        self.write_reports()
        script = Path(__file__).with_name("priority_independence_gate.py")
        result = subprocess.run([
            sys.executable, str(script), "--root", str(self.root), "--inventory", str(self.worklist),
            "--expected", str(self.expected), "--verdict", str(self.shard), "--audit-input", "Auditor.lean",
        ], capture_output=True, text=True, check=False)
        self.assertEqual(result.returncode, 1)
        self.assertIn("B.lean", result.stderr)


if __name__ == "__main__":
    unittest.main()
