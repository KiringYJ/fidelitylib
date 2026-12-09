#!/usr/bin/env python3
"""Collect priority-independence evidence by replaying selected Lake sources."""

from __future__ import annotations

import argparse
import json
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


def executable(arguments: list[str]) -> str:
    result = subprocess.run(arguments, cwd=ROOT, encoding="utf-8", capture_output=True)
    if result.returncode:
        details = (result.stderr + "\n" + result.stdout).strip()
        raise GateError(f"{' '.join(arguments)} failed ({result.returncode})\n{details[-2500:]}")
    return result.stdout


def relative(path: str | Path) -> str:
    try:
        return (ROOT / path).resolve().relative_to(ROOT).as_posix()
    except ValueError:
        raise GateError(f"an audit input is outside the workspace: {path}") from None


def save_json(path: Path, value: object) -> None:
    path.write_text(json.dumps(value, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")


def setup_inputs(setup: dict) -> list[str]:
    inputs = set()
    for components in setup.get("importArts", {}).values():
        for component in components:
            inputs.update(relative(path) for path in component if path)
    inputs.update(relative(path) for path in setup.get("dynlibs", []))
    for plugin in setup.get("plugins", []):
        inputs.add(relative(plugin if isinstance(plugin, str) else plugin["path"]))
    return sorted(inputs)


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
    if work["invocation"] != "lake-module" or work.get("note") is not None:
        raise GateError(f"{path}: no resolved root Lake invocation for source replay")

    # Ask Lake for the very inputs used by a native module build.
    setup = json.loads(executable(["lake", "setup-file", path]))
    if setup["name"] != work["module"]:
        raise GateError(f"{path}: Lake module name differs from the inventory")
    directory.mkdir()
    setup_file = directory / "setup.json"
    report_file = directory / "capture.json"
    compiler_file = directory / "compiler.txt"
    save_json(setup_file, setup)
    compiler_file.write_text(lean_version + "\n", encoding="utf-8")

    arguments = [
        "lake", "env", "lean", "--run", COLLECTOR, path, relative(setup_file),
        relative(report_file),
    ]
    expected = {
        "path": path,
        "invocation_reason": None,
        "empty_reason": None,
        "arguments": arguments,
        "configuration": [
            "lakefile.lean", "lake-manifest.json", relative(setup_file), relative(compiler_file),
        ],
        "imports": setup_inputs(setup),
        "commands": [],
        "sites": [],
        "producers": [],
    }
    before = evidence_fingerprint(ROOT, work, expected, AUDIT_INPUTS)
    executable(arguments)
    report = json.loads(report_file.read_text(encoding="utf-8"))
    if (report["schema_version"] != 1 or report["module"] != work["module"] or
            report["path"] != path):
        raise GateError(f"{path}: capture returned a different source identity")
    if not report["reached_end"]:
        raise GateError(f"{path}: frontend stopped before end of input")
    if report["errors"]:
        raise GateError(f"{path}: frontend errors\n" + "\n".join(report["errors"][:5]))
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
    parser.add_argument("--report-only", action="store_true",
                        help="collect and report unknown commands without approving them")
    parser.add_argument("--output", default=".lake/priority-independence",
                        help="workspace directory for distinct audit run directories")
    args = parser.parse_args()

    try:
        output_root = ROOT / relative(args.output)
        output_root.mkdir(parents=True, exist_ok=True)
        directory = Path(tempfile.mkdtemp(prefix="audit-", dir=output_root))
        inventory = json.loads(executable(["lake", "env", "lean", "--run", INVENTORY]))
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
        lean_version = executable(["lake", "env", "lean", "--version"]).strip()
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
