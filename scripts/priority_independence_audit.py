#!/usr/bin/env python3
"""Collect priority-independence evidence by replaying selected Lake sources."""

from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True

from priority_independence_gate import (
    ANCHOR,
    COMMAND_FIELDS,
    GateError,
    array,
    check_gate,
    evidence_fingerprint,
    index_producers,
    keyed,
    nonempty_string,
    record,
    repo_path,
    require_matching_keys,
)


ROOT = Path(__file__).resolve().parents[1]
COLLECTOR = "scripts/priority_independence_capture.lean"
INVENTORY = "scripts/priority_independence_inventory.lean"
AUDIT_INPUTS = (
    "scripts/priority_independence_audit.py",
    COLLECTOR,
    INVENTORY,
    "Mathlib/Lean/Elab/PriorityIndependent.lean",
    "Mathlib/Lean/Elab/PriorityIndependent/CastEvidence.lean",
    "Mathlib/Lean/Elab/PriorityIndependent/Parser.lean",
    "Mathlib/Lean/Elab/PriorityIndependent/Producers.lean",
    "Mathlib/Lean/Elab/PriorityIndependent/NativeInstances.lean",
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


def executable(arguments: list[str], *, cwd: Path | None = None) -> str:
    env = None
    if cwd is not None:
        # Let the owning Lake workspace construct its own Lean import paths.
        env = {key: value for key, value in os.environ.items()
               if key.upper() not in {"LEAN_PATH", "LEAN_SRC_PATH"}}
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


def existing_workspace_command(cwd: Path, *args: str) -> list[str]:
    prefix = Path(executable(["lean", "--print-prefix"], cwd=cwd).strip())
    if os.name == "nt":
        library = prefix / "bin/libLake_shared.dll"
    else:
        suffix = "dylib" if sys.platform == "darwin" else "so"
        library = prefix / f"lib/lean/libLake_shared.{suffix}"
    if not library.is_file():
        raise GateError(f"cannot locate the pinned Lake native library: {library}")
    bootstrap = ["--bootstrap", str(ROOT)] if cwd != ROOT else []
    return ["lean", f"--load-dynlib={library}", f"--root={ROOT}", "--run", str(ROOT / INVENTORY), *bootstrap, *args]


def warm_setup(cwd: Path, source: str, lean_version: str) -> tuple[dict, list[str]]:
    command = existing_workspace_command(cwd, "--setup-existing", source)
    native = json.loads(executable(command, cwd=cwd))
    if native["lean_version"] != lean_version:
        raise GateError(f"{source}: owning Lake environment runs a different Lean compiler")
    return native["setup"], [relative(file) for file in native["configuration"]]


def standalone_run_setup(cwd: Path, source: str, lean_version: str) -> tuple[dict, list[str], dict]:
    command = existing_workspace_command(cwd, "--setup-standalone-run", source)
    native = json.loads(executable(command, cwd=cwd))
    if native["lean_version"] != lean_version:
        raise GateError(f"{source}: standalone Lake environment runs a different Lean compiler")
    return native["setup"], [relative(file) for file in native["configuration"]], native["standalone_evidence"]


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


def check_cast_handoff(report: dict) -> None:
    """Join the independent cast site inventory, typed captures and Lean verdicts."""
    path = report["path"]
    for field in ("cast_sites", "cast_captures", "cast_verdicts"):
        if field not in report:
            raise GateError(f"{path}: capture is missing the {field} array")
    sites = keyed(report["cast_sites"], {"key", "command", "start", "end"}, ("key",), f"{path}: cast sites")
    fields = {"key", "command", "evidence"}
    captures = keyed(report["cast_captures"], fields, ("key",), f"{path}: cast captures")
    verdicts = keyed(report["cast_verdicts"], fields, ("key",), f"{path}: cast verdicts")
    require_matching_keys(sites, captures, f"{path}: cast captures")
    require_matching_keys(sites, verdicts, f"{path}: cast verdicts")
    commands = keyed(report["commands"], COMMAND_FIELDS, ("key",), f"{path}: command inventory")
    for (key,), site in sites.items():
        label = f"{path}: cast site {key}"
        command = nonempty_string(site["command"], f"{label}: command")
        if (command,) not in commands:
            raise GateError(f"{label}: unknown parent command {command!r}")
        start, end = site["start"], site["end"]
        match = ANCHOR.fullmatch(key)
        parent = ANCHOR.fullmatch(command)
        if (type(start) is not int or type(end) is not int or not 0 <= start < end or
                not match or not parent or (start, end) != tuple(map(int, match.groups()[:2])) or
                start < int(parent[1]) or end > int(parent[2])):
            raise GateError(f"{label}: invalid byte anchor within command {command!r}")
        capture = captures[key,]
        verdict = verdicts[key,]
        if capture["command"] != command or verdict["command"] != command:
            raise GateError(f"{label}: capture or verdict has a different command key")

        evidence = record(capture["evidence"], {"occurrence", "source", "target", "locals", "native", "outcomes"},
                          f"{label}: typed capture")
        for field in ("occurrence", "source", "target", "native"):
            nonempty_string(evidence[field], f"{label}: {field}")
        for item in array(evidence["locals"], f"{label}: local context"):
            local = record(item, {"name", "type"}, f"{label}: local declaration")
            nonempty_string(local["name"], f"{label}: local name")
            nonempty_string(local["type"], f"{label}: local type")
        outcomes = array(evidence["outcomes"], f"{label}: typed outcomes")
        for item in outcomes:
            outcome = record(item, {"route", "value", "type"}, f"{label}: typed outcome")
            route = array(outcome["route"], f"{label}: outcome route")
            if not route:
                raise GateError(f"{label}: empty outcome route")
            for step in route:
                nonempty_string(step, f"{label}: route name")
            nonempty_string(outcome["value"], f"{label}: outcome value")
            nonempty_string(outcome["type"], f"{label}: outcome type")

        decision = record(verdict["evidence"], {"occurrence", "outcome", "diagnostic"}, f"{label}: verdict")
        if decision["occurrence"] != evidence["occurrence"]:
            raise GateError(f"{label}: verdict has a different Lean occurrence key")
        if decision["outcome"] == "coherent":
            if not outcomes or decision["diagnostic"] is not None:
                raise GateError(f"{label}: coherent verdict requires a completed outcome and no diagnostic")
        elif decision["outcome"] == "ambiguous":
            if len(outcomes) < 2:
                raise GateError(f"{label}: ambiguous verdict requires two completed outcomes")
            nonempty_string(decision["diagnostic"], f"{label}: observed ambiguity diagnostic")
        else:
            raise GateError(f"{label}: unsupported cast verdict {decision['outcome']!r}")


def capture(work: dict, directory: Path, lean_version: str) -> tuple[dict, dict, int, int]:
    path = repo_path(work["path"], "worklist path")
    if note := work.get("note"):
        raise GateError(f"{path}: unresolved worklist invocation: {note}")
    invocation = work["invocation"]
    standalone = invocation == "standalone"
    route = STANDALONE_RUNS.get(path) if standalone else None
    if invocation not in {"lake-module", "nested-lake"} and route is None:
        raise GateError(f"{path}: no verified {invocation} invocation for source replay")

    source_file = ROOT / path
    if relative(source_file) != path:
        raise GateError(f"{path}: source path resolves to a different file")
    source_bytes = source_file.read_bytes()
    auditor_bytes = {name: (ROOT / name).read_bytes() for name in AUDIT_INPUTS}
    nested = invocation == "nested-lake"
    invocation_reason = None
    if nested:
        package, setup, configuration = nested_module_setup(work, path, lean_version)
    elif route is not None:
        if work["package"] != "." or work["module"] is not None or work["targets"]:
            raise GateError(f"{path}: documented standalone invocation differs from the Lake worklist")
        owner, command_marker = route
        owner_bytes = (ROOT / owner).read_bytes()
        if command_marker not in [line.strip() for line in owner_bytes.decode("utf-8").splitlines()]:
            raise GateError(f"{path}: owning source {owner} no longer documents the verified invocation")
        package = ROOT
        setup, configuration, standalone_evidence = standalone_run_setup(package, path, lean_version)
        configuration.append(owner)
        invocation_reason = f"Root lake env lean --run {path}, documented in {owner}. Only the frontend is replayed."
    else:
        if work["package"] != ".":
            raise GateError(f"{path}: root Lake invocation has a nested owning package")
        package = ROOT
        setup, configuration = warm_setup(package, path, lean_version)
        if setup["name"] != work["module"]:
            raise GateError(f"{path}: Lake module name differs from the inventory")
    collector_setup, collector_configuration = warm_setup(ROOT, COLLECTOR, lean_version)
    directory.mkdir()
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
    if route is not None:
        standalone_file = directory / "standalone-invocation.json"
        save_json(standalone_file, {
            "cwd": ".", "original_arguments": ["lake", "env", "lean", "--run", path],
            "documentation": owner, "evidence": standalone_evidence,
        })
        configuration.append(relative(standalone_file))
    source_argument = str(source_file) if nested else path
    subject_arguments = [str(file) if nested else relative(file) for file in (setup_file, report_file)]
    arguments = existing_workspace_command(
        package, "--run-existing", f"--root={ROOT}", f"--setup={collector_setup_file}",
        "--run", str(ROOT / COLLECTOR) if nested else COLLECTOR, source_argument, *subject_arguments,
    )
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
    }
    if source_file.read_bytes() != source_bytes:
        raise GateError(f"{path}: source changed while resolving the audit invocation")
    if any((ROOT / name).read_bytes() != contents for name, contents in auditor_bytes.items()):
        raise GateError(f"{path}: auditor sources changed while resolving the collector setup")
    if route is not None and (ROOT / owner).read_bytes() != owner_bytes:
        raise GateError(f"{path}: documented standalone invocation changed while resolving the setup")
    before = evidence_fingerprint(ROOT, work, expected, AUDIT_INPUTS)
    executable(arguments, cwd=package)
    report = json.loads(report_file.read_text(encoding="utf-8"))
    if (report["schema_version"] != 1 or report["module"] != setup["name"] or
            report["path"] != source_argument):
        raise GateError(f"{path}: capture returned a different source identity")
    if not report["reached_end"]:
        raise GateError(f"{path}: frontend stopped before end of input")
    if report["errors"]:
        raise GateError(f"{path}: frontend errors\n" + "\n".join(report["errors"][:5]))
    if route is not None and (ROOT / owner).read_bytes() != owner_bytes:
        raise GateError(f"{path}: documented standalone invocation changed during elaboration")
    if before != evidence_fingerprint(ROOT, work, expected, AUDIT_INPUTS):
        raise GateError(f"{path}: the audit inputs changed during elaboration")

    producer_rows = {}
    for field in ("producers", "producer_verdicts"):
        if field not in report:
            raise GateError(f"{path}: capture is missing the {field} array")
        producer_rows[field] = list(index_producers(report[field], f"{path}: {field}").values())
    check_cast_handoff(report)

    expected["commands"] = report["commands"]
    expected["sites"] = report["sites"]
    expected["producers"] = producer_rows["producers"]
    if not expected["commands"]:
        expected["empty_reason"] = "The native parser reached EOF with no source commands."

    # Require independently issued producer receipts in addition to command and site verdicts.
    verdict = {
        "path": path,
        "fingerprint": evidence_fingerprint(ROOT, work, expected, AUDIT_INPUTS),
        "commands": report["command_verdicts"],
        "sites": report["site_verdicts"],
        "producers": producer_rows["producer_verdicts"],
    }
    unknown = sum(command["coverage"] == "unknown" for command in verdict["commands"])
    native_queries = sum(site["count"] for site in report["native_queries"])
    return expected, verdict, unknown, native_queries


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    scope = parser.add_mutually_exclusive_group(required=True)
    scope.add_argument("--first-wave", action="store_true", help="select the 14 modules of #271")
    scope.add_argument("--path", action="append", help="select a tracked Lean path (repeatable)")
    scope.add_argument("--all", action="store_true", help="select the entire tracked worklist")
    scope.add_argument("--inventory-only", action="store_true", help="print the tracked Lake worklist")
    parser.add_argument("--report-only", action="store_true",
                        help="collect and report unknown commands without approving them")
    parser.add_argument("--output", default=".lake/priority-independence",
                        help="workspace directory for distinct audit run directories")
    args = parser.parse_args()

    try:
        inventory_text = executable(existing_workspace_command(ROOT), cwd=ROOT)
        if args.inventory_only:
            print(inventory_text, end="")
            return 0
        output_root = ROOT / relative(args.output)
        output_root.mkdir(parents=True, exist_ok=True)
        directory = Path(tempfile.mkdtemp(prefix="audit-", dir=output_root))
        inventory = json.loads(inventory_text)
        indices = {row["path"]: row for row in inventory["files"]}
        if inventory["schema_version"] != 1 or len(indices) != len(inventory["files"]):
            raise GateError("invalid or duplicate entries in the Lake source worklist")
        tracked = set(executable(["git", "ls-files", "-z", "--", "*.lean"]).split("\0")) - {""}
        if indices.keys() != tracked:
            missing = sorted(tracked - indices.keys())[:5]
            extra = sorted(indices.keys() - tracked)[:5]
            raise GateError(f"Lake worklist differs from current Git sources (missing {missing}, extra {extra})")
        selected = list(indices) if args.all else list(FIRST_WAVE if args.first_wave else args.path)
        if len(selected) != len(set(selected)) or not set(selected).issubset(indices):
            raise GateError("scope contains duplicate paths or paths outside the live worklist")

        inventory_path = directory / "inventory.json"
        expected_path = directory / "expected.json"
        verdict_path = directory / "verdict.json"
        save_json(inventory_path, inventory)
        lean_version = executable(["lean", "--version"], cwd=ROOT).strip()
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

        save_json(expected_path, {"schema_version": 1, "files": expected_files})
        save_json(verdict_path, {"schema_version": 1, "files": verdicts})
        print(f"Audit records: {relative(directory)}", flush=True)
        if errors or args.report_only:
            return int(bool(errors))

        verified = check_gate(
            ROOT, inventory_path, expected_path, [verdict_path], AUDIT_INPUTS, selected,
        )
        print(f"Verified {verified} source file{'s' if verified != 1 else ''} against current audit inputs")
        return 0
    except (GateError, OSError, ValueError, KeyError, TypeError) as error:
        print(f"priority independence: {error}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
