#!/usr/bin/env python3
"""Collect priority-independence evidence by replaying selected Lake sources."""

from __future__ import annotations

import argparse
from collections.abc import Iterable, Sequence
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True

from priority_independence_gate import (
    DEPRECATION_TOOL,
    GateError,
    InputDigests,
    check_cast_handoff,
    check_evidence,
    check_gate,
    check_native_applications,
    check_postponed_handoff,
    deprecation_history_fingerprint,
    EVIDENCE_SCHEMA_VERSION,
    evidence_fingerprint,
    file_rows,
    file_sha256,
    handoff_digest,
    index_producers,
    index_worklist,
    keyed,
    load_files,
    load_json,
    record,
    repo_path,
    sha256,
    SITE_FIELDS,
    unique_json_keys,
    WORKLIST_SCHEMA_VERSION,
)


ROOT = Path(__file__).resolve().parents[1]
COLLECTOR = "scripts/priority_independence_capture.lean"
INVENTORY = "scripts/priority_independence_inventory.lean"
SHARD_RECEIPT = "shard.json"
SHARD_FILES = ("inventory.json", "expected.json", "verdict.json")
AUDIT_INPUTS = (
    "scripts/priority_independence_audit.py",
    COLLECTOR,
    INVENTORY,
    "Mathlib/Lean/Elab/PriorityIndependent.lean",
    "Mathlib/Lean/Elab/PriorityIndependent/Aliases.lean",
    "Mathlib/Lean/Elab/PriorityIndependent/Attributes.lean",
    "Mathlib/Lean/Elab/PriorityIndependent/CastEvidence.lean",
    "Mathlib/Lean/Elab/PriorityIndependent/DeprecatedModules.lean",
    "Mathlib/Lean/Elab/PriorityIndependent/ExplicitTheorems.lean",
    "Mathlib/Lean/Elab/PriorityIndependent/Inductives.lean",
    "Mathlib/Lean/Elab/PriorityIndependent/NativeApplications.lean",
    "Mathlib/Lean/Elab/PriorityIndependent/Opens.lean",
    "Mathlib/Lean/Elab/PriorityIndependent/Options.lean",
    "Mathlib/Lean/Elab/PriorityIndependent/Parser.lean",
    "Mathlib/Lean/Elab/PriorityIndependent/Postponed.lean",
    "Mathlib/Lean/Elab/PriorityIndependent/Producers.lean",
    "Mathlib/Lean/Elab/PriorityIndependent/NativeInstances.lean",
    "Mathlib/Tactic/Translate/PriorityIndependent.lean",
)
FIRST_WAVE = tuple(
    f"Mathlib/{module.replace('.', '/')}.lean"
    for module in (
        "Algebra.Algebra.Field",
        "Algebra.Algebra.Rat",
        "Algebra.Algebra.Defs",
        "Algebra.GroupWithZero.Defs",
        "Algebra.Order.Field.Basic",
        "Algebra.Module.Basic",
        "LinearAlgebra.TensorProduct.Defs",
        "Order.Basic",
        "Order.Filter.Basic",
        "Data.Fintype.Basic",
        "Topology.UniformSpace.UniformConvergenceTopology",
        "MeasureTheory.Measure.Basic",
        "Analysis.Normed.Field.Basic",
        "CategoryTheory.Functor.Basic",
    )
)

# These root invocations are stated by the script or used by its owning regression.
# The command marker must still be present when the route is selected.
STANDALONE_RUNS = {
    "scripts/extract-unique-nonascii.lean": (
        "scripts/extract-unique-nonascii.lean",
        "curl $URL | lake env lean --run scripts/extract-unique-nonascii.lean",
    ),
    COLLECTOR: (
        "scripts/test_priority_independence_capture.py",
        '"lake", "env", "lean", "--run", "scripts/priority_independence_capture.lean",',
    ),
}
STANDALONE_CHECKS = {
    "scripts/export_crossrefs.lean": (
        "scripts/export_crossrefs.lean",
        "lake env lean scripts/export_crossrefs.lean",
    ),
    DEPRECATION_TOOL: (
        ".github/upstream-workflows/build_template.yml",
        f"lake env lean {DEPRECATION_TOOL}",
    ),
}
COMMAND_RANGE = "scripts/find_command_range.lean"
COMMAND_RANGE_OWNER = "scripts/nightly-testing-checklist.lean"
COMMAND_RANGE_MARKERS = (
    'let helperSrc := "scripts/find_command_range.lean"',
    'let helperDst := s!"{dir}/find_command_range.lean"',
    'let _ ← IO.Process.output { cmd := "cp", args := #[helperSrc, helperDst] }',
    'let helperArgs := #["env", "lean", "--run", "find_command_range.lean", file,',
    'let r ← IO.Process.output { cmd := "lake", args := helperArgs, cwd := dir }',
)


def executable(arguments: list[str], *, cwd: Path | None = None,
               environment: dict[str, str] | None = None) -> str:
    env = None
    if cwd is not None or environment is not None:
        # Let the owning Lake workspace construct its own Lean import paths.
        env = {key: value for key, value in os.environ.items()
               if key.upper() not in {"LEAN_PATH", "LEAN_SRC_PATH"}}
        env.update(environment or {})
    result = subprocess.run(arguments, cwd=ROOT if cwd is None else cwd, env=env,
                            encoding="utf-8", capture_output=True)
    if result.returncode:
        details = (result.stderr + "\n" + result.stdout).strip()
        raise GateError(f"{' '.join(arguments)} failed ({result.returncode})\n{details[-2500:]}")
    return result.stdout


def relative(path: str | Path) -> str:
    try:
        return (ROOT / path).resolve().relative_to(ROOT.resolve()).as_posix()
    except ValueError:
        raise GateError(f"an audit input is outside the workspace: {path}") from None


def save_json(path: Path, value: object) -> None:
    path.write_text(json.dumps(value, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")


def shard_paths(paths: Iterable[str], index: int, count: int) -> list[str]:
    ordered = sorted(paths)
    if (type(index) is not int or type(count) is not int or not 1 <= count <= len(ordered)
            or not 0 <= index < count):
        raise GateError("a shard needs 1 <= count <= worklist size and 0 <= index < count")
    return ordered[index::count]


def complete_shard(directory: Path, index: int, count: int, lean_version: str) -> None:
    """Record the complete strict replay after all files in its partition pass."""
    pending = directory / (SHARD_RECEIPT + ".tmp")
    save_json(pending, {
        "schema_version": 1,
        "shard_index": index,
        "shard_count": count,
        "lean_version": lean_version,
        "files": {name: file_sha256(directory / name) for name in SHARD_FILES},
    })
    pending.replace(directory / SHARD_RECEIPT)


def verify_shards(directories: Sequence[Path], live_worklist: dict[str, dict], lean_version: str) -> int:
    """Verify a whole worklist from independent strict audit runs."""
    shards = {}
    partition_count = None
    for directory in directories:
        directory = ROOT / relative(directory)
        receipt_path = directory / SHARD_RECEIPT
        if not receipt_path.is_file():
            raise GateError(f"{relative(directory)}: no completed strict audit shard")
        receipt = record(load_json(receipt_path), {
            "schema_version", "shard_index", "shard_count", "lean_version", "files",
        }, str(receipt_path))
        if type(receipt["schema_version"]) is not int or receipt["schema_version"] != 1:
            raise GateError(f"{relative(directory)}: unsupported shard schema version")
        if receipt["lean_version"] != lean_version:
            raise GateError(f"{relative(directory)}: audit shard used a different Lean compiler")
        index, count = receipt["shard_index"], receipt["shard_count"]
        selected = shard_paths(live_worklist, index, count)
        if partition_count is not None and count != partition_count:
            raise GateError("audit shards come from different partition counts")
        partition_count = count
        if index in shards:
            raise GateError(f"duplicate audit shard index {index}")
        files = record(receipt["files"], set(SHARD_FILES), f"{relative(directory)}: shard file digests")
        digests = {key: sha256(value, f"{relative(directory)}: {key}") for key, value in files.items()}
        shards[index] = (directory, selected, digests)

    if partition_count is None:
        raise GateError("no completed audit shards supplied")
    if missing := set(range(partition_count)) - shards.keys():
        raise GateError(f"missing audit shard indices: {sorted(missing)}")

    verified = 0
    inputs = InputDigests(ROOT)
    for index in range(partition_count):
        directory, selected, digests = shards[index]
        inventory, expected, verdict = SHARD_FILES
        worklist = index_worklist(load_files(directory / inventory, WORKLIST_SCHEMA_VERSION, digests[inventory]))
        if live_worklist != worklist:
            raise GateError(f"{relative(directory)}: audit shard differs from the live Lake worklist")
        verified += check_evidence(
            live_worklist,
            load_files(directory / expected, EVIDENCE_SCHEMA_VERSION, digests[expected]),
            load_files(directory / verdict, EVIDENCE_SCHEMA_VERSION, digests[verdict]),
            inputs, AUDIT_INPUTS, selected, exact_expected=True,
        )
    return verified


def setup_inputs(setup: dict, base: Path | None = None, *, require_absolute: bool = False) -> list[str]:
    base = ROOT if base is None else base
    paths = []
    for components in setup.get("importArts", {}).values():
        for component in components:
            paths.extend(path for path in component if path)
    paths.extend(setup.get("dynlibs", []))
    for plugin in setup.get("plugins", []):
        paths.append(plugin if isinstance(plugin, str) else plugin["path"])
    if require_absolute and any(not Path(path).is_absolute() for path in paths):
        raise GateError("collector setup contains artifacts relative to a different package")
    return sorted({relative(base / path) for path in paths})


def lake_native_library(cwd: Path) -> Path:
    prefix = Path(executable(["lean", "--print-prefix"], cwd=cwd).strip())
    if os.name == "nt":
        library = prefix / "bin/libLake_shared.dll"
    else:
        suffix = "dylib" if sys.platform == "darwin" else "so"
        library = prefix / f"lib/lean/libLake_shared.{suffix}"
    if not library.is_file():
        raise GateError(f"cannot locate the pinned Lake native library: {library}")
    return library


def existing_workspace_command(cwd: Path, *args: str) -> list[str]:
    library = lake_native_library(cwd)
    bootstrap = ["--bootstrap", str(ROOT)] if cwd != ROOT else []
    return ["lean", f"--load-dynlib={library}", f"--root={ROOT}", "--run", str(ROOT / INVENTORY), *bootstrap, *args]


def warm_setup(cwd: Path, source: str, lean_version: str) -> tuple[dict, list[str]]:
    command = existing_workspace_command(cwd, "--setup-existing", source)
    native = json.loads(executable(command, cwd=cwd))
    if native["lean_version"] != lean_version:
        raise GateError(f"{source}: owning Lake environment runs a different Lean compiler")
    return native["setup"], [relative(file) for file in native["configuration"]]


def standalone_run_setup(cwd: Path, source: str, lean_version: str) -> tuple[dict, list[str], dict]:
    return standalone_setup(cwd, lean_version, "--setup-standalone-run", source)


def standalone_setup(cwd: Path, lean_version: str, *args: str) -> tuple[dict, list[str], dict]:
    command = existing_workspace_command(cwd, *args)
    native = json.loads(executable(command, cwd=cwd))
    if native["lean_version"] != lean_version:
        raise GateError(f"{args[1]}: standalone invocation runs a different Lean compiler")
    return native["setup"], [relative(file) for file in native["configuration"]], native["standalone_evidence"]


def lake_config_setup(work: dict, lean_version: str) -> tuple[Path, dict, list[str]]:
    source = work["path"]
    owner = work["package"]
    package = ROOT if owner == "." else (ROOT / repo_path(owner, "Lake configuration owner")).resolve()
    if relative(package / "lakefile.lean") != source or work["module"] is not None or work["targets"]:
        raise GateError(f"{source}: not the owning workspace's configuration source")
    native = json.loads(executable(existing_workspace_command(package, "--setup-lake-config", "lakefile.lean"),
                                   cwd=package))
    configuration = [relative(file) for file in native["configuration"]]
    context = native["lake_context"]
    if (native["lean_version"] != lean_version or Path(context["lake_package_directory"]).resolve() != package
            or native["setup"]["name"] != "lakefile" or configuration != [source]):
        raise GateError(f"{source}: native Lake configuration does not match the tracked worklist")
    local_toolchain = package / "lean-toolchain"
    if local_toolchain.is_file() and local_toolchain != ROOT / "lean-toolchain":
        configuration.append(relative(local_toolchain))
    return package, native["setup"] | context, configuration


def nested_module_setup(work: dict, source: str, lean_version: str) -> tuple[Path, dict, list[str]]:
    """Resolve a native module with the Lake configuration and compiler of its owning package."""
    package = (ROOT / repo_path(work["package"], "nested package")).resolve()
    relative(package)
    subject = (ROOT / source).resolve()
    try:
        local_source = subject.relative_to(package).as_posix()
    except ValueError:
        raise GateError(f"{source}: source lies outside its owning package") from None
    if not subject.is_file() or relative(subject) != source:
        raise GateError(f"{source}: missing source or source path resolves to a different file")

    root_toolchain = ROOT / "lean-toolchain"
    toolchain = next((directory / "lean-toolchain" for directory in (package, *package.parents)
                      if directory.is_relative_to(ROOT.resolve()) and (directory / "lean-toolchain").is_file()),
                     root_toolchain)
    if toolchain.read_text(encoding="utf-8").strip() != root_toolchain.read_text(encoding="utf-8").strip():
        raise GateError(f"{source}: owning package selects a different Lean toolchain")
    if executable(["lean", "--version"], cwd=package).strip() != lean_version:
        raise GateError(f"{source}: owning package runs a different Lean compiler")

    identity = json.loads(executable(existing_workspace_command(package, "--describe-module", local_source),
                                     cwd=package))
    if (Path(identity["directory"]).resolve() != package or identity["module"] != work["module"] or
            sorted(identity["targets"]) != sorted(work["targets"])):
        raise GateError(f"{source}: live Lake module or targets differ from the tracked worklist")

    config, manifest = (Path(identity[field]).resolve() for field in ("config", "manifest"))
    if not config.is_relative_to(package) or not manifest.is_relative_to(package):
        raise GateError(f"{source}: the owning Lake configuration or manifest lies outside its package")
    if identity["dependency_count"] and not manifest.is_file():
        raise GateError(f"{source}: owning Lake package has dependencies but no resolved manifest")
    input_bytes = {file: file.read_bytes() for file in (config, manifest, toolchain) if file.is_file()}
    setup, configuration = warm_setup(package, local_source, lean_version)
    if setup["name"] != work["module"] or setup.get("package") != identity["package"]:
        raise GateError(f"{source}: Lake setup module or package identity differs from the inventory "
                        f"({setup['name']!r}, {setup.get('package')!r})")
    if any(file.read_bytes() != contents for file, contents in input_bytes.items()):
        raise GateError(f"{source}: owning Lake inputs changed while resolving the module")

    if relative(config) not in configuration or manifest.is_file() and relative(manifest) not in configuration:
        raise GateError(f"{source}: Lake setup did not use the expected configuration or manifest")
    if toolchain != root_toolchain:
        configuration.append(relative(toolchain))
    return package, setup, configuration


def capture(work: dict, directory: Path, lean_version: str) -> tuple[dict, dict, int, int]:
    path = repo_path(work["path"], "worklist path")
    if note := work.get("note"):
        raise GateError(f"{path}: unresolved worklist invocation: {note}")
    invocation = work["invocation"]
    standalone = invocation == "standalone"
    route = STANDALONE_RUNS.get(path) if standalone else None
    check_route = STANDALONE_CHECKS.get(path) if standalone else None
    copied_helper = standalone and path == COMMAND_RANGE
    inventory_script = standalone and path == INVENTORY
    if invocation not in {"lake-module", "nested-lake", "lake-config"} and not (
            route or check_route or copied_helper or inventory_script):
        raise GateError(f"{path}: no verified {invocation} invocation for source replay")

    source_file = ROOT / path
    if relative(source_file) != path:
        raise GateError(f"{path}: source path resolves to a different file")
    source_bytes = source_file.read_bytes()
    auditor_bytes = {name: (ROOT / name).read_bytes() for name in AUDIT_INPUTS}
    nested = invocation == "nested-lake"
    lake_config = invocation == "lake-config"
    invocation_reason = None
    original_arguments = []
    environment = {}
    native_flags = []
    owner = None
    source_argument = str(source_file) if nested or lake_config else path
    directory.mkdir()
    if nested:
        package, setup, configuration = nested_module_setup(work, path, lean_version)
    elif lake_config:
        package, setup, configuration = lake_config_setup(work, lean_version)
        native_flags = [f"--load-dynlib={lake_native_library(package)}"]
        invocation_reason = f"Fresh native root configuration load in {work['package']}."
    elif standalone:
        if work["package"] != "." or work["module"] is not None or work["targets"]:
            raise GateError(f"{path}: documented standalone invocation differs from the Lake worklist")
        if route or check_route:
            owner, marker = route or check_route
            markers = (marker,)
        elif copied_helper:
            owner, markers = COMMAND_RANGE_OWNER, COMMAND_RANGE_MARKERS
        if owner is not None:
            owner_bytes = (ROOT / owner).read_bytes()
            lines = {line.strip() for line in owner_bytes.decode("utf-8").splitlines()}
            if not set(markers) <= lines:
                raise GateError(f"{path}: owning source {owner} no longer documents the verified invocation")

        package = ROOT
        if route:
            setup, configuration, standalone_evidence = standalone_run_setup(package, path, lean_version)
            original_arguments = ["lake", "env", "lean", "--run", path]
            invocation_reason = f"Root {' '.join(original_arguments)}, documented in {owner}."
        elif check_route:
            if path == DEPRECATION_TOOL:
                deprecation_history_fingerprint(ROOT)
            setup, configuration, standalone_evidence = standalone_setup(
                ROOT, lean_version, "--setup-standalone-check", path,
            )
            original_arguments = ["lake", "env", "lean", path]
            invocation_reason = f"Root {' '.join(original_arguments)}, documented in {owner}."
            if path == "scripts/export_crossrefs.lean":
                environment = {"CROSSREFS_OUT": str(directory / "crossrefs.json"), "CROSSREFS_COMMIT": "unknown"}
                invocation_reason += " Its report is directed to the audit directory."
        elif copied_helper:
            package = directory
            source_argument = source_file.name
            staged = directory / source_argument
            staged.write_bytes(source_bytes)
            setup, configuration, standalone_evidence = standalone_setup(
                ROOT, lean_version, "--setup-direct-run", str(staged), str(directory),
            )
            configuration.append(relative(staged))
            original_arguments = ["lake", "env", "lean", "--run", source_argument, "<file>", "<line>", "<column>"]
            invocation_reason = (f"The invocation in {owner} runs an exact copy at the target workspace root. "
                                 "Its imports resolve exclusively to the pinned compiler in this replay.")
        else:
            original_arguments = existing_workspace_command(ROOT)
            native_flags = original_arguments[1:2]
            setup, configuration, standalone_evidence = standalone_setup(
                ROOT, lean_version, "--setup-direct-run", str(source_file), str(ROOT),
            )
            invocation_reason = "The inventory runs directly with the pinned Lean and Lake native library."

        if owner is not None:
            configuration.append(owner)
        invocation_reason += " Only the frontend is replayed."
    else:
        if work["package"] != ".":
            raise GateError(f"{path}: root Lake invocation has a nested owning package")
        package = ROOT
        setup, configuration = warm_setup(package, path, lean_version)
        if setup["name"] != work["module"]:
            raise GateError(f"{path}: Lake module name differs from the inventory")
    collector_setup, collector_configuration = warm_setup(ROOT, COLLECTOR, lean_version)
    setup_file = directory / "setup.json"
    collector_setup_file = directory / "collector-setup.json"
    report_file = directory / "capture.json"
    compiler_file = directory / "compiler.txt"
    save_json(setup_file, setup)
    save_json(collector_setup_file, collector_setup)
    compiler_file.write_text(lean_version + "\n", encoding="utf-8")

    imports = sorted(set(setup_inputs(setup, package)) | set(setup_inputs(collector_setup, require_absolute=True)))
    configuration = sorted(set(configuration) | set(collector_configuration))
    configuration += [relative(setup_file), relative(collector_setup_file), relative(compiler_file)]
    if standalone:
        standalone_file = directory / "standalone-invocation.json"
        save_json(standalone_file, {
            "cwd": relative(package), "original_arguments": original_arguments, "environment": environment,
            "documentation": owner, "evidence": standalone_evidence,
        })
        configuration.append(relative(standalone_file))
    external_cwd = nested or copied_helper or lake_config
    subject_arguments = [str(file) if external_cwd else relative(file) for file in (setup_file, report_file)]
    collector_arguments = [*native_flags, f"--root={ROOT}", f"--setup={collector_setup_file}", "--run",
                           str(ROOT / COLLECTOR) if external_cwd else COLLECTOR,
                           *(["--lake-config"] if lake_config else []),
                           source_argument, *subject_arguments]
    arguments = (["lean", *collector_arguments] if copied_helper or inventory_script or lake_config else
                 existing_workspace_command(package, "--run-existing", *collector_arguments))
    expected = {
        "path": path,
        "invocation_reason": invocation_reason,
        "empty_reason": None,
        "arguments": arguments,
        "configuration": configuration,
        "imports": imports,
        "commands": [],
        "sites": [],
        "producers": [],
        "cast_sites": [],
    }
    if source_file.read_bytes() != source_bytes:
        raise GateError(f"{path}: source changed while resolving the audit invocation")
    if any((ROOT / name).read_bytes() != contents for name, contents in auditor_bytes.items()):
        raise GateError(f"{path}: auditor sources changed while resolving the collector setup")
    if owner is not None and (ROOT / owner).read_bytes() != owner_bytes:
        raise GateError(f"{path}: documented standalone invocation changed while resolving the setup")
    if copied_helper and staged.read_bytes() != source_bytes:
        raise GateError(f"{path}: staged standalone source differs from the tracked source")
    before = evidence_fingerprint(ROOT, work, expected, AUDIT_INPUTS)
    if environment:
        executable(arguments, cwd=package, environment=environment)
    else:
        executable(arguments, cwd=package)
    report = json.loads(report_file.read_text(encoding="utf-8"))
    if (report["schema_version"] != 1 or report["module"] != setup["name"] or
            report["path"] != source_argument):
        raise GateError(f"{path}: capture returned a different source identity")
    if lake_config and report.get("lake_package") != setup["lake_loaded_package"]:
        raise GateError(f"{path}: replay did not produce the original Lake package identity")
    if not report["reached_end"]:
        raise GateError(f"{path}: frontend stopped before end of input")
    if report["errors"]:
        raise GateError(f"{path}: frontend errors\n" + "\n".join(report["errors"][:5]))
    if owner is not None and (ROOT / owner).read_bytes() != owner_bytes:
        raise GateError(f"{path}: documented standalone invocation changed during elaboration")
    if before != evidence_fingerprint(ROOT, work, expected, AUDIT_INPUTS):
        raise GateError(f"{path}: the audit inputs changed during elaboration")

    producer_rows = {}
    for field in ("producers", "producer_verdicts"):
        if field not in report:
            raise GateError(f"{path}: capture is missing the {field} array")
        producer_rows[field] = list(index_producers(report[field], f"{path}: {field}").values())
    if "postponed_evidence" not in report:
        raise GateError(f"{path}: capture is missing the postponed_evidence array")
    sites = keyed(report["sites"], SITE_FIELDS, ("command", "key"), f"{path}: site inventory")
    normalized_source = source_bytes.replace(b"\r\n", b"\n")
    check_cast_handoff(report, sites, normalized_source)
    check_postponed_handoff(path, normalized_source, sites, report["postponed_evidence"])
    if "application_evidence" not in report:
        raise GateError(f"{path}: capture is missing the application_evidence array")
    check_native_applications(path, normalized_source, sites, report["application_evidence"])

    expected["commands"] = report["commands"]
    expected["sites"] = report["sites"]
    expected["producers"] = producer_rows["producers"]
    expected["cast_sites"] = report["cast_sites"]
    expected["handoff_sha256"] = handoff_digest(report)
    if not expected["commands"]:
        expected["empty_reason"] = "The native parser reached EOF with no source commands."

    # Require independently issued producer receipts in addition to command and site verdicts.
    verdict = {
        "path": path,
        "fingerprint": evidence_fingerprint(ROOT, work, expected, AUDIT_INPUTS),
        "commands": report["command_verdicts"],
        "sites": report["site_verdicts"],
        "producers": producer_rows["producer_verdicts"],
        "cast_captures": report["cast_captures"],
        "cast_verdicts": report["cast_verdicts"],
        "postponed_evidence": report["postponed_evidence"],
        "application_evidence": report["application_evidence"],
    }
    unknown = sum(command["coverage"] == "unknown" for command in verdict["commands"])
    native_queries = sum(site["count"] for site in report["native_queries"])
    return expected, verdict, unknown, native_queries


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    scope = parser.add_mutually_exclusive_group(required=True)
    scope.add_argument("--first-wave", action="store_true", help="select the 14 modules of #271")
    scope.add_argument("--path", action="append", help="select a tracked Lean path (repeatable)")
    scope.add_argument("--all", action="store_true", help="select the entire tracked worklist")
    scope.add_argument("--inventory-only", action="store_true", help="print the tracked Lake worklist")
    scope.add_argument("--verify-shard", type=Path, action="append", metavar="RUN_DIRECTORY",
                       help="strictly verify all shards of a complete worklist (repeatable)")
    parser.add_argument("--shard-count", type=int, help="partition --all into this many nonempty shards")
    parser.add_argument("--shard-index", type=int, help="zero-based shard index for --all")
    parser.add_argument("--report-only", action="store_true",
                        help="collect and report unknown commands without approving them")
    parser.add_argument("--output", default=".lake/priority-independence",
                        help="workspace directory for distinct audit run directories")
    args = parser.parse_args(argv)
    sharded = args.shard_count is not None or args.shard_index is not None
    if sharded and (not args.all or args.shard_count is None or args.shard_index is None):
        parser.error("--shard-count and --shard-index must be supplied together with --all")
    if args.verify_shard and args.report_only:
        parser.error("--verify-shard requires strict verification")

    try:
        inventory_text = executable(existing_workspace_command(ROOT), cwd=ROOT)
        if args.inventory_only:
            print(inventory_text, end="")
            return 0
        inventory = json.loads(inventory_text, object_pairs_hook=unique_json_keys)
        indices = index_worklist(file_rows(inventory, WORKLIST_SCHEMA_VERSION, "live Lake worklist"))
        tracked = set(executable(["git", "ls-files", "-z", "--deduplicate", "--", "*.lean"]).split("\0")) - {""}
        if indices.keys() != tracked:
            missing = sorted(tracked - indices.keys())[:5]
            extra = sorted(indices.keys() - tracked)[:5]
            raise GateError(f"Lake worklist differs from current Git sources (missing {missing}, extra {extra})")
        lean_version = executable(["lean", "--version"], cwd=ROOT).strip()
        if args.verify_shard:
            verified = verify_shards(args.verify_shard, indices, lean_version)
            print(f"Verified all {verified} tracked Lean sources across {len(args.verify_shard)} audit shards")
            return 0
        if sharded:
            selected = shard_paths(indices, args.shard_index, args.shard_count)
        else:
            selected = list(indices) if args.all else list(FIRST_WAVE if args.first_wave else args.path)
        if len(selected) != len(set(selected)) or not set(selected).issubset(indices):
            raise GateError("scope contains duplicate paths or paths outside the live worklist")

        output_root = ROOT / relative(args.output)
        output_root.mkdir(parents=True, exist_ok=True)
        directory = Path(tempfile.mkdtemp(prefix="audit-", dir=output_root))
        inventory_path, expected_path, verdict_path = (directory / name for name in SHARD_FILES)
        save_json(inventory_path, inventory)
        expected_files, verdicts = [], []
        errors = 0
        for i, path in enumerate(selected):
            try:
                expected, verdict, unknown, queries = capture(
                    indices[path], directory / str(i), lean_version,
                )
            except (GateError, OSError, ValueError, KeyError, TypeError) as error:
                print(error, file=sys.stderr, flush=True)
                errors += 1
                continue
            expected_files.append(expected)
            verdicts.append(verdict)
            print(f"{path}: {len(expected['commands'])} commands, {unknown} unknown, "
                  f"{len(expected['producers'])} producer outputs, {len(verdict['sites'])} site verdicts, "
                  f"{len(verdict['producers'])} producer receipts, "
                  f"{queries} raw native query traces", flush=True)

        save_json(expected_path, {"schema_version": EVIDENCE_SCHEMA_VERSION, "files": expected_files})
        save_json(verdict_path, {"schema_version": EVIDENCE_SCHEMA_VERSION, "files": verdicts})
        print(f"Audit records: {relative(directory)}", flush=True)
        if errors or args.report_only:
            return int(bool(errors))

        verified = check_gate(
            ROOT, inventory_path, expected_path, [verdict_path], AUDIT_INPUTS, selected,
        )
        if sharded:
            complete_shard(directory, args.shard_index, args.shard_count, lean_version)
        print(f"Verified {verified} source file{'s' if verified != 1 else ''} against current audit inputs")
        return 0
    except (GateError, OSError, ValueError, KeyError, TypeError) as error:
        print(f"priority independence: {error}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
