"""Exercise nested priority-independence replay with the pinned Lake toolchain."""

from __future__ import annotations

from copy import deepcopy
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import priority_independence_audit as audit
from priority_independence_gate import GateError


class PriorityIndependenceInvocationTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.lean_version = audit.executable(["lean", "--version"]).strip()

    def setUp(self) -> None:
        scratch = audit.ROOT / ".lake"
        scratch.mkdir(exist_ok=True)
        temporary = tempfile.TemporaryDirectory(prefix="priority nested ", dir=scratch)
        self.addCleanup(temporary.cleanup)
        self.directory = Path(temporary.name)
        self.package = self.directory / "owner"
        self.package.mkdir()
        self.write("lakefile.toml", 'name = "priority_nested"\n[[lean_lib]]\nname = "Probe"\n')

    def write(self, path: str, contents: str) -> None:
        source = self.package / path
        source.parent.mkdir(parents=True, exist_ok=True)
        source.write_text(contents, encoding="utf-8")

    def work(self, path: str = "Probe.lean", module: str = "Probe",
             targets: list[str] | None = None) -> dict:
        return {
            "path": audit.relative(self.package / path), "package": audit.relative(self.package),
            "module": module, "targets": ["Probe"] if targets is None else targets,
            "invocation": "nested-lake", "note": None,
        }

    def test_replays_native_nested_module_with_its_local_dependency(self) -> None:
        self.write("Probe/Local.lean", "module\n@[expose] public def nestedValue : Nat := 713\n")
        self.write("Probe.lean", "module\nimport Probe.Local\nexample : nestedValue = 713 := rfl\n")
        audit.executable(["lake", "build", "Probe.Local"], cwd=self.package)
        work = self.work()
        with patch.dict("os.environ", {"LEAN_PATH": str(audit.ROOT / ".lake/build/lib/lean")}):
            expected, _, _, _ = audit.capture(work, self.directory / "replay", self.lean_version)
        setup = json.loads((self.directory / "replay/setup.json").read_text(encoding="utf-8"))
        report = json.loads((self.directory / "replay/capture.json").read_text(encoding="utf-8"))
        self.assertEqual(setup["package"], "priority_nested")
        self.assertIn("Probe.Local", setup["importArts"])
        self.assertNotIn("Mathlib.Lean.Elab.PriorityIndependent", setup["importArts"])
        self.assertEqual(report["module"], "Probe")
        self.assertTrue(report["reached_end"])
        self.assertEqual(report["errors"], [])
        for file in ("lakefile.toml", "lake-manifest.json"):
            self.assertIn(audit.relative(self.package / file), expected["configuration"])
        self.assertTrue(any(path.endswith("/Probe/Local.olean") for path in expected["imports"]))

    def test_rejects_runner_module_and_target_collisions(self) -> None:
        self.write("lakefile.toml", '''name = "priority_nested"
[[lean_lib]]
name = "Inner"
srcDir = "Sub"
roots = ["Probe"]
[[lean_lib]]
name = "Outer"
roots = ["Sub.Probe"]
''')
        self.write("Sub/Probe.lean", "module\n")
        work = self.work("Sub/Probe.lean", targets=["Inner", "Outer"])
        with self.assertRaisesRegex(GateError, "conflicting Lake module names"):
            audit.nested_module_setup(work, work["path"], self.lean_version)
        self.assertFalse((self.package / "lake-manifest.json").exists())

    def test_nested_subject_cannot_import_the_collectors_root_library(self) -> None:
        self.write("Probe.lean", "module\nimport Mathlib.Init\n")
        with patch.dict("os.environ", {"LEAN_PATH": str(audit.ROOT / ".lake/build/lib/lean")}):
            with self.assertRaisesRegex(GateError, r"Mathlib(?:\.Init)?"):
                audit.capture(self.work(), self.directory / "replay", self.lean_version)

    def test_rejects_live_target_and_module_mismatch_before_setup(self) -> None:
        self.write("Probe.lean", "module\n")
        for work in (self.work(module="Other"), self.work(targets=["Other"])):
            with self.subTest(work=work), self.assertRaisesRegex(GateError, "module or targets differ"):
                audit.nested_module_setup(work, work["path"], self.lean_version)
        self.assertFalse((self.package / "lake-manifest.json").exists())

    def test_rejects_paths_outside_package_and_different_toolchains(self) -> None:
        outside = self.directory / "Outside.lean"
        outside.write_text("module\n", encoding="utf-8")
        work = self.work()
        with self.assertRaisesRegex(GateError, "source lies outside its owning package"):
            audit.nested_module_setup(work, audit.relative(outside), self.lean_version)
        self.write("Probe.lean", "module\n")
        self.write("lean-toolchain", "leanprover/lean4:v0.0.0-invalid\n")
        with patch.object(audit, "executable") as executable:
            with self.assertRaisesRegex(GateError, "selects a different Lean toolchain"):
                audit.nested_module_setup(work, work["path"], self.lean_version)
            executable.assert_not_called()

    def test_missing_manifest_with_dependencies_fails_without_materialization(self) -> None:
        self.write("lakefile.toml", '''name = "priority_nested"
[[require]]
name = "unavailable"
path = "../missing"
[[lean_lib]]
name = "Probe"
''')
        self.write("Probe.lean", "module\n")
        work = self.work()
        with self.assertRaisesRegex(GateError, "dependencies but no resolved manifest"):
            audit.nested_module_setup(work, work["path"], self.lean_version)
        self.assertFalse((self.package / "lake-manifest.json").exists())

    def test_existing_manifest_cannot_hide_a_changed_local_dependency_path(self) -> None:
        config = '''name = "priority_nested"
[[require]]
name = "local_dependency"
path = "{directory}"
[[lean_lib]]
name = "Probe"
'''
        self.write("lakefile.toml", config.format(directory="old"))
        self.write("Probe.lean", "module\nimport Dependency\n")
        for path in ("old", "new"):
            self.write(f"{path}/lakefile.toml", 'name = "local_dependency"\n[[lean_lib]]\nname = "Dependency"\n')
            self.write(f"{path}/Dependency.lean", "module\n")
        audit.executable(["lake", "build", "Probe"], cwd=self.package)
        work = self.work()
        _, setup, _ = audit.nested_module_setup(work, work["path"], self.lean_version)
        self.assertIn("Dependency", setup["importArts"])
        manifest = self.package / "lake-manifest.json"
        original = manifest.read_bytes()
        self.write("lakefile.toml", config.format(directory="new"))
        with self.assertRaisesRegex(GateError, "manifest out of date: local path of dependency"):
            audit.nested_module_setup(work, work["path"], self.lean_version)
        self.assertEqual(manifest.read_bytes(), original)
        self.assertFalse((self.package / "new/.lake/build").exists())

    def test_warm_setup_cannot_use_an_olean_built_before_its_import_changed(self) -> None:
        self.write("Probe/Local.lean", "module\npublic def collectorRevision : Nat := 1\n")
        self.write("Probe.lean", "module\nimport Probe.Local\n")
        audit.executable(["lake", "build", "Probe.Local"], cwd=self.package)
        setup, _ = audit.warm_setup(self.package, "Probe.lean", self.lean_version)
        self.assertIn("Probe.Local", setup["importArts"])
        artifact = self.package / ".lake/build/lib/lean/Probe/Local.olean"
        prior = artifact.read_bytes()
        self.write("Probe/Local.lean", "module\npublic def collectorRevision : Nat := 529\n")
        with self.assertRaisesRegex(GateError, "target is out-of-date and needs to be rebuilt"):
            audit.warm_setup(self.package, "Probe.lean", self.lean_version)
        self.assertEqual(artifact.read_bytes(), prior)

    def test_standalone_setup_matches_the_original_stock_run_frontend(self) -> None:
        self.write("Tool.lean", '''import Lean

open Lean Elab Command in
run_cmd do
  unless (← getEnv).mainModule == `Tool do throwError "wrong standalone module name"
  if Compiler.compiler.postponeCompile.get (← getOptions) then
    throwError "standalone frontend postponed compilation"

def main : IO Unit := pure ()
''')
        audit.executable(["lake", "env", "lean", "--run", "Tool.lean"], cwd=self.package)
        editor, _ = audit.warm_setup(self.package, "Tool.lean", self.lean_version)
        self.assertEqual(editor["name"], "_unknown")
        setup, _, evidence = audit.standalone_run_setup(self.package, "Tool.lean", self.lean_version)
        self.assertEqual(setup["name"], "Tool")
        self.assertNotIn("package", setup)
        self.assertIs(setup["options"]["compiler.postponeCompile"], False)
        stock_deps = audit.executable(["lake", "env", "lean", "--deps", "Tool.lean"], cwd=self.package)
        self.assertEqual(evidence["direct_imports"], stock_deps.splitlines())
        self.write("editor-setup.json", json.dumps(editor))
        with self.assertRaisesRegex(GateError, "wrong standalone module name"):
            audit.executable(["lake", "env", "lean", "--setup=editor-setup.json", "Tool.lean"], cwd=self.package)
        self.write("run-setup.json", json.dumps(setup))
        audit.executable(["lake", "env", "lean", "--setup=run-setup.json", "Tool.lean"], cwd=self.package)

    def test_standalone_check_keeps_stock_compiler_options(self) -> None:
        self.write("Tool.lean", '''import Lean

open Lean Elab Command in
run_cmd do
  unless (← getEnv).mainModule == `Tool do throwError "wrong standalone module name"
  if Compiler.compiler.postponeCompile.get (← getOptions) then
    throwError "wrong compiler option in ordinary elaboration"
''')
        stock = ["lake", "env", "lean"]
        audit.executable([*stock, "Tool.lean"], cwd=self.package)
        setup, _, evidence = audit.standalone_setup(
            self.package, self.lean_version, "--setup-standalone-check", "Tool.lean",
        )
        self.assertEqual(evidence["module"], "Tool")
        self.assertNotIn("compiler.postponeCompile", setup["options"])
        self.write("check-setup.json", json.dumps(setup))
        audit.executable([*stock, "--setup=check-setup.json", "Tool.lean"], cwd=self.package)

    def test_direct_run_uses_module_header_and_explicit_source_root(self) -> None:
        self.write("Tool.lean", '''module

public import Lean

open Lean Elab Command in
run_cmd do
  unless (← getEnv).mainModule == `Tool do throwError "wrong standalone module name"
  unless (← getEnv).header.isModule do throwError "expected module visibility"

public def main : IO Unit := pure ()
''')
        source = self.package / "Tool.lean"
        audit.executable(["lean", "--run", source.name], cwd=self.package)
        setup, configuration, evidence = audit.standalone_setup(
            audit.ROOT, self.lean_version, "--setup-direct-run", str(source), str(self.package),
        )
        self.assertEqual(configuration, [])
        self.assertEqual(evidence["module"], "Tool")
        self.assertTrue(setup["isModule"])
        self.assertIs(setup["options"]["compiler.postponeCompile"], False)
        self.assertEqual(setup["importArts"], {})
        self.write("direct-setup.json", json.dumps(setup))
        audit.executable(["lean", "--setup=direct-setup.json", "--run", source.name], cwd=self.package)

    def test_replays_a_native_lake_configuration_in_its_own_package(self) -> None:
        self.write("lakefile.lean", '''import Lake

open Lake DSL Lean Elab Command

package configProbe

run_cmd do
  let env ← getEnv
  unless env.mainModule == `lakefile do throwError "wrong Lake configuration module"
  unless (Lake.dirExt.getState env).map System.FilePath.normalize == some (← IO.currentDir).normalize do
    throwError "Lake configuration did not retain its owning directory"
  unless (Lake.optsExt.getState env).isSome do throwError "Lake configuration options missing"
''')
        source = audit.relative(self.package / "lakefile.lean")
        work = {**self.work("lakefile.lean"), "module": None, "targets": [], "invocation": "lake-config"}
        replay = self.directory / "config-replay"
        expected, _, _, _ = audit.capture(work, replay, self.lean_version)
        report = json.loads((replay / "capture.json").read_text(encoding="utf-8"))
        self.assertTrue(report["reached_end"])
        self.assertEqual(report["module"], "lakefile")
        self.assertEqual(report["lake_package"], "configProbe")
        self.assertEqual(report["errors"], [])
        self.assertIn(source, expected["configuration"])

    def test_standalone_frontend_requires_current_owner_evidence(self) -> None:
        self.write("Tool.lean", "def main : IO Unit := pure ()\n")
        self.write("usage.md", "The old invocation was removed.\n")
        work = {**self.work("Tool.lean"), "package": ".", "module": None, "targets": [], "invocation": "standalone"}
        evidence = audit.relative(self.package / "usage.md")
        with (
            patch.object(audit, "STANDALONE_RUNS", {work["path"]: (evidence, "lake env lean --run Tool.lean")}),
            patch.object(audit, "AUDIT_INPUTS", ()),
            patch.object(audit, "standalone_run_setup") as setup,
        ):
            with self.assertRaisesRegex(GateError, "no longer documents the verified invocation"):
                audit.capture(work, self.directory / "replay", self.lean_version)
            setup.assert_not_called()

    def test_standalone_setup_rejects_a_registered_lake_module(self) -> None:
        self.write("Probe.lean", "def marker := 1\n")
        with self.assertRaisesRegex(GateError, "standalone source now belongs to a Lake module"):
            audit.standalone_run_setup(self.package, "Probe.lean", self.lean_version)

    def test_replays_documented_unicode_extractor_without_running_main(self) -> None:
        source = "scripts/extract-unique-nonascii.lean"
        invocation = audit.existing_workspace_command(audit.ROOT)
        inventory = json.loads(audit.executable(invocation, cwd=audit.ROOT))
        work = next(row for row in inventory["files"] if row["path"] == source)
        self.assertEqual(work["invocation"], "standalone")
        self.assertIsNone(work["module"])
        executable = audit.executable
        output = []

        def observe(arguments: list[str], *, cwd: Path | None = None) -> str:
            stdout = executable(arguments, cwd=cwd)
            if "--run-existing" in arguments:
                output.append(stdout)
            return stdout

        replay = self.directory / "replay"
        with patch.object(audit, "executable", observe):
            expected, _, _, _ = audit.capture(work, replay, self.lean_version)
        report = json.loads((replay / "capture.json").read_text(encoding="utf-8"))
        self.assertTrue(report["reached_end"])
        self.assertEqual(report["path"], source)
        self.assertTrue(any(producer["declaration"] == "main" for producer in report["producers"]))
        self.assertIn(f"lake env lean --run {source}", expected["invocation_reason"])
        self.assertIn(source, expected["configuration"])
        self.assertEqual(len(output), 1)
        self.assertNotIn("Manually excluded these characters", output[0])

    def test_manifest_cannot_rematerialize_an_existing_non_checkout(self) -> None:
        self.write("lakefile.toml", '''name = "priority_nested"
[[require]]
name = "unavailable"
git = "https://example.invalid/no-fetch"
rev = "main"
[[lean_lib]]
name = "Probe"
''')
        self.write("Probe.lean", "module\nimport Unavailable\n")
        self.write(".lake/packages/unavailable/keep", "existing data")
        self.write("lake-manifest.json", json.dumps({
            "version": "1.1.0", "packagesDir": ".lake/packages", "lakeDir": ".lake", "name": "priority_nested",
            "packages": [{"type": "git", "url": "https://example.invalid/no-fetch", "subDir": None,
                          "scope": "", "rev": "0" * 40, "name": "unavailable", "inputRev": "main",
                          "configFile": "lakefile.toml", "manifestFile": "lake-manifest.json", "inherited": False}],
        }))
        work = self.work()
        with self.assertRaisesRegex(GateError, "dependency unavailable has no existing checkout"):
            audit.nested_module_setup(work, work["path"], self.lean_version)
        self.assertEqual((self.package / ".lake/packages/unavailable/keep").read_text(), "existing data")

    def test_rejects_unverified_standalone_and_configuration_invocations(self) -> None:
        self.write("Probe.lean", "def marker := 1\n")
        for invocation, diagnostic in (
            ("standalone", "no verified standalone invocation"),
            ("lake-config", "not the owning workspace's configuration source"),
        ):
            with self.subTest(invocation=invocation), patch.object(audit, "executable") as executable:
                work = {**self.work(), "invocation": invocation}
                with self.assertRaisesRegex(GateError, diagnostic):
                    audit.capture(work, self.directory / "unverified", self.lean_version)
                executable.assert_not_called()


class PriorityIndependencePrerequisiteTest(unittest.TestCase):
    def setUp(self) -> None:
        key, command = "4:16:0", "0:20:0"
        self.path = [{"candidate": "localChoice", "isLocal": True, "argument": 0}]
        branch = {
            "route": ["SomeCast"], "type": "K", "value": "0",
            "prerequisites": [{"path": self.path, "value": "dictionary", "type": "Instance K"}],
        }
        self.outcomes = [branch, deepcopy(branch)]
        self.decision = {
            "occurrence": "_uniq.0", "outcome": "ambiguous-prerequisite", "diagnostic": "nested ambiguity",
            "ambient": "ambiguous", "ambient_diagnostic": None,
            "prerequisite": {"path": deepcopy(self.path), "left": 0, "right": 1},
        }
        self.report = {
            "path": "Probe.lean", "commands": [{"key": command, "coverage": "unknown", "reason": None}],
            "cast_sites": [{"key": key, "command": command, "start": 4, "end": 16}],
            "cast_captures": [{"key": key, "command": command, "evidence": {
                "occurrence": "_uniq.0", "source": "ℚ", "target": "K", "locals": [], "native": "0",
                "outcomes": self.outcomes, "exporting": False, "namespace": "Probe",
                "open_decls": [], "local_instances": [],
            }}],
            "cast_verdicts": [{"key": key, "command": command, "evidence": self.decision}],
        }

    def test_prerequisite_witness_joins_branches_even_with_equal_rendered_values(self) -> None:
        audit.check_cast_handoff(self.report)

    def test_prerequisite_witness_requires_distinct_indices_and_observed_path(self) -> None:
        witness = self.decision["prerequisite"]
        witness["right"] = 0
        with self.assertRaisesRegex(GateError, "two distinct completed branch indices"):
            audit.check_cast_handoff(self.report)
        witness["right"] = 1
        self.outcomes[1]["prerequisites"].clear()
        with self.assertRaisesRegex(GateError, "path is absent from a referenced branch"):
            audit.check_cast_handoff(self.report)

    def test_prerequisite_paths_require_typed_steps_and_unique_branch_keys(self) -> None:
        self.path[0]["argument"] = True
        with self.assertRaisesRegex(GateError, "natural argument index"):
            audit.check_cast_handoff(self.report)
        self.path[0]["argument"] = 0
        self.outcomes[0]["prerequisites"] *= 2
        with self.assertRaisesRegex(GateError, "duplicate prerequisite path"):
            audit.check_cast_handoff(self.report)


if __name__ == "__main__":
    unittest.main()
