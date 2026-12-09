#!/usr/bin/env python3
"""Join a Lake worklist and an independent elaboration inventory to audit verdicts.

Inputs are schema-versioned JSON objects with a `files` array. The worklist
describes runnable sources. The expected inventory supplies effective invocation
arguments, configuration and import paths, and the commands, sites and producers
observed independently of the verdicts. Each verdict shard supplies the same
command and site records, observed producer declarations, and a file fingerprint.
Commands and sites use `start:end:ordinal` keys with half-open UTF-8 byte spans.
The caller must generate the worklist and expected inventory for the current run.
An ordinary Lake build trace is not audit evidence.
"""

from __future__ import annotations

import argparse
from collections.abc import Iterable, Sequence
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import sys


SCHEMA_VERSION = 1
SHA256 = re.compile(r"[0-9a-f]{64}")
ANCHOR = re.compile(r"(0|[1-9][0-9]*):(0|[1-9][0-9]*):(0|[1-9][0-9]*)")
INVOCATIONS = {"lake-module", "nested-lake", "standalone", "lake-config"}
WORKLIST_FIELDS = {"path", "package", "module", "targets", "invocation"}
EXPECTED_FIELDS = {
    "path", "invocation_reason", "empty_reason", "arguments", "configuration", "imports",
    "commands", "sites", "producers",
}
VERDICT_FIELDS = {"path", "fingerprint", "commands", "sites", "producers"}
COMMAND_FIELDS = {"key", "coverage", "reason"}
SITE_FIELDS = {"command", "key", "kind", "outcome", "diagnostic", "producer"}
PRODUCER_FIELDS = {"command", "key", "declaration"}


class GateError(ValueError):
    """The selected inputs do not have complete, current audit evidence."""


def record(value: object, fields: set[str], label: str, optional: Iterable[str] = ()) -> dict:
    if not isinstance(value, dict):
        raise GateError(f"{label}: expected an object")
    missing = fields - value.keys()
    unknown = value.keys() - fields - set(optional)
    if missing or unknown:
        raise GateError(f"{label}: missing fields {sorted(missing)}, unknown fields {sorted(unknown)}")
    return value


def array(value: object, label: str) -> list:
    if not isinstance(value, list):
        raise GateError(f"{label}: expected an array")
    return value


def nonempty_string(value: object, label: str) -> str:
    if not isinstance(value, str) or not value.strip():
        raise GateError(f"{label}: expected a nonempty string")
    return value


def sha256(value: object, label: str) -> str:
    if not isinstance(value, str) or not SHA256.fullmatch(value):
        raise GateError(f"{label}: expected a lowercase SHA-256 digest")
    return value


def distinct_strings(value: object, label: str) -> list[str]:
    strings = [nonempty_string(item, label) for item in array(value, label)]
    if len(set(strings)) != len(strings):
        raise GateError(f"{label}: duplicate string")
    return strings


def repo_path(value: object, label: str) -> str:
    path = nonempty_string(value, label)
    parts = PurePosixPath(path)
    if (parts.is_absolute() or not parts.parts or ".." in parts.parts or
            parts.as_posix() != path or any(c in path for c in ("\\", ":", "\0"))):
        raise GateError(f"{label}: expected a canonical repository-relative path, got {path!r}")
    return path


def unique_json_keys(pairs: list[tuple[str, object]]) -> dict:
    obj = {}
    for key, value in pairs:
        if key in obj:
            raise GateError(f"duplicate JSON field {key!r}")
        obj[key] = value
    return obj


def load_files(path: Path) -> list:
    try:
        data = json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=unique_json_keys)
        envelope = record(data, {"schema_version", "files"}, str(path))
        if type(envelope["schema_version"]) is not int or envelope["schema_version"] != SCHEMA_VERSION:
            raise GateError("unsupported schema version")
        return array(envelope["files"], str(path))
    except (OSError, ValueError) as error:
        raise GateError(f"{path}: {error}") from error


class InputDigests:
    """Hash each distinct current input once during a gate invocation."""

    def __init__(self, root: Path) -> None:
        self.root = root.resolve()
        self.digests: dict[Path, str] = {}
        self.gate_digest = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()

    def resolve(self, name: str) -> Path:
        path = self.root / repo_path(name, "evidence path")
        resolved = path.resolve()
        if not resolved.is_relative_to(self.root) or not resolved.is_file():
            raise GateError(f"{name}: missing evidence file or path outside the repository")
        return resolved

    def digest(self, name: str) -> str:
        path = self.resolve(name)
        if path not in self.digests:
            with path.open("rb") as stream:
                self.digests[path] = hashlib.file_digest(stream, "sha256").hexdigest()
        return self.digests[path]


def evidence_fingerprint(
    root: Path,
    lake_entry: dict,
    expected_entry: dict,
    audit_inputs: Iterable[str],
    *,
    digests: InputDigests | None = None,
) -> str:
    """Compute a fingerprint from the current bytes of all declared audit inputs."""
    digests = digests if digests is not None else InputDigests(root)
    auditors = sorted(audit_inputs)
    inputs = sorted({
        lake_entry["path"], "lean-toolchain", *auditors,
        *expected_entry["configuration"], *expected_entry["imports"],
    })
    identity = {
        "schema_version": SCHEMA_VERSION,
        "gate": digests.gate_digest,
        "worklist": lake_entry,
        "expected": expected_entry,
        "auditors": auditors,
        "input_digests": {name: digests.digest(name) for name in inputs},
    }
    payload = json.dumps(identity, ensure_ascii=True, separators=(",", ":"), sort_keys=True)
    return hashlib.sha256(payload.encode("ascii")).hexdigest()


def by_path(rows: Iterable[object], fields: set[str], label: str,
            optional: Iterable[str] = ()) -> dict[str, dict]:
    indexed = {}
    for item in rows:
        row = record(item, fields, label, optional)
        path = repo_path(row["path"], label)
        if path in indexed:
            raise GateError(f"{path}: duplicate {label} record")
        indexed[path] = row
    return indexed


def check_worklist_entry(entry: dict) -> None:
    path = entry["path"]
    if not path.endswith(".lean"):
        raise GateError(f"{path}: worklist source must be a Lean file")
    package = entry["package"]
    if package != ".":
        package = repo_path(package, f"{path}: package")
        if package not in (parent.as_posix() for parent in PurePosixPath(path).parents):
            raise GateError(f"{path}: source lies outside package {package}")
    invocation = nonempty_string(entry["invocation"], f"{path}: invocation")
    if invocation not in INVOCATIONS:
        raise GateError(f"{path}: unknown invocation {invocation!r}")
    module = entry["module"]
    if module is not None:
        parts = nonempty_string(module, f"{path}: module").split(".")
        if any(not part or any(c.isspace() or c in "/\\" for c in part) for part in parts):
            raise GateError(f"{path}: invalid module name")
    targets = distinct_strings(entry["targets"], f"{path}: targets")
    note = entry.get("note")
    if note is not None:
        nonempty_string(note, f"{path}: worklist note")
    elif invocation in {"lake-module", "nested-lake"} and (module is None or not targets):
        raise GateError(f"{path}: Lake module invocation needs a module and targets")


def anchored_span(key: object, source: bytes, label: str) -> tuple[int, int]:
    match = ANCHOR.fullmatch(nonempty_string(key, label))
    if not match:
        raise GateError(f"{label}: invalid source key {key!r}")
    start, end = map(int, match.groups()[:2])
    if not (start < end <= len(source)) or not source[start:end].strip():
        raise GateError(f"{label}: source key {key!r} does not anchor a nonempty source span")
    try:
        source[start:end].decode("utf-8")
    except UnicodeDecodeError as error:
        raise GateError(f"{label}: source key {key!r} splits UTF-8 data") from error
    return start, end


def keyed(rows: object, fields: set[str], key_fields: Sequence[str], label: str) -> dict:
    indexed = {}
    for item in array(rows, label):
        row = record(item, fields, label)
        key = tuple(nonempty_string(row[field], label) for field in key_fields)
        if key in indexed:
            raise GateError(f"{label}: duplicate key {key}")
        indexed[key] = row
    return indexed


def index_producers(rows: object, label: str) -> dict:
    """Validate and index producer records from the inventory or receipt stream."""
    producers = keyed(rows, PRODUCER_FIELDS, ("key",), label)
    for (key,), producer in producers.items():
        nonempty_string(producer["command"], f"{label}: {key}: command")
        nonempty_string(producer["declaration"], f"{label}: {key}: declaration")
    return producers


def require_matching_keys(expected: dict, actual: dict, label: str) -> None:
    missing = sorted(expected.keys() - actual.keys())
    unknown = sorted(actual.keys() - expected.keys())
    if missing or unknown:
        raise GateError(f"{label}: missing keys {missing}, unknown keys {unknown}")


def check_file(work: dict, expected: dict, verdict: dict, digests: InputDigests,
               audit_inputs: Sequence[str]) -> None:
    path = work["path"]
    # Parser.mkInputContext normalizes CRLF before producing byte positions.
    # The evidence fingerprint still binds the exact source bytes.
    source = digests.resolve(path).read_bytes().replace(b"\r\n", b"\n")
    invocation_reason = expected["invocation_reason"]
    if work["invocation"] == "standalone":
        nonempty_string(invocation_reason, f"{path}: standalone invocation reason")
    elif invocation_reason is not None:
        nonempty_string(invocation_reason, f"{path}: invocation reason")
    arguments = array(expected["arguments"], f"{path}: effective arguments")
    if not arguments or not all(isinstance(value, str) and "\0" not in value for value in arguments):
        raise GateError(f"{path}: missing or invalid effective arguments")
    nonempty_string(arguments[0], f"{path}: effective executable")
    configuration = distinct_strings(expected["configuration"], f"{path}: configuration")
    if work["invocation"] != "standalone" and not configuration:
        raise GateError(f"{path}: missing effective Lake configuration")
    distinct_strings(expected["imports"], f"{path}: imports")

    commands = keyed(expected["commands"], COMMAND_FIELDS, ("key",), f"{path}: command inventory")
    sites = keyed(expected["sites"], SITE_FIELDS, ("command", "key"), f"{path}: site inventory")
    producers = index_producers(expected["producers"], f"{path}: producer inventory")
    if not commands:
        nonempty_string(expected["empty_reason"], f"{path}: reason for empty command inventory")
    elif expected["empty_reason"] is not None:
        raise GateError(f"{path}: empty inventory reason supplied for a nonempty inventory")

    spans = {key[0]: anchored_span(key[0], source, f"{path}: command") for key in commands}
    for (key,), producer in producers.items():
        command = producer["command"]
        if command not in spans:
            raise GateError(f"{path}: producer {key}: unknown parent command {command!r}")

    commands_with_sites = set()
    for (command, key), site in sites.items():
        label = f"{path}: site {key} in command {command}"
        if command not in spans:
            raise GateError(f"{label}: unknown parent command")
        start, end = anchored_span(key, source, label)
        command_start, command_end = spans[command]
        if start < command_start or end > command_end:
            raise GateError(f"{label}: site lies outside its command")
        commands_with_sites.add(command)
        nonempty_string(site["kind"], f"{label}: kind")
        if site["outcome"] == "unknown":
            raise GateError(f"{label}: site inventory outcome is unknown")
        if site["outcome"] == "rejected":
            nonempty_string(site["diagnostic"], f"{label}: expected rejection diagnostic")
        elif site["outcome"] != "accepted" or site["diagnostic"] is not None:
            raise GateError(f"{label}: invalid expected outcome or diagnostic")
        if site["producer"] is not None:
            producer = nonempty_string(site["producer"], f"{label}: producer")
            if (producer,) not in producers:
                raise GateError(f"{label}: missing producer {producer!r}")
            if producers[producer,]["command"] != command:
                raise GateError(f"{label}: producer {producer!r} belongs to a different command")

    verified_producers = index_producers(verdict["producers"], f"{path}: producer verdict")
    require_matching_keys(producers, verified_producers, f"{path}: producers")
    for key, producer in producers.items():
        if producer != verified_producers[key]:
            raise GateError(f"{path}: producer {key[0]}: verdict does not match expected declaration")

    for (key,), command in commands.items():
        if command["coverage"] == "unknown":
            raise GateError(f"{path}: command {key}: inventory coverage is unknown")
        if command["coverage"] == "no-choice" and key not in commands_with_sites:
            nonempty_string(command["reason"], f"{path}: no-choice command {key}: reason")
        elif (command["coverage"] != "sites" or key not in commands_with_sites or
              command["reason"] is not None):
            raise GateError(f"{path}: command {key}: inconsistent coverage and site inventory")

    verified_commands = keyed(verdict["commands"], COMMAND_FIELDS, ("key",), f"{path}: command verdict")
    verified_sites = keyed(verdict["sites"], SITE_FIELDS, ("command", "key"), f"{path}: site verdict")
    require_matching_keys(commands, verified_commands, f"{path}: commands")
    require_matching_keys(sites, verified_sites, f"{path}: sites")
    for key, command in commands.items():
        if verified_commands[key]["coverage"] == "unknown":
            raise GateError(f"{path}: command {key[0]}: verdict coverage is unknown")
        if command != verified_commands[key]:
            raise GateError(f"{path}: command {key[0]}: verdict does not match expected coverage")
    for key, site in sites.items():
        if verified_sites[key]["outcome"] == "unknown":
            raise GateError(f"{path}: site {key[1]}: verdict outcome is unknown")
        if site != verified_sites[key]:
            raise GateError(f"{path}: site {key[1]}: verdict does not match expected outcome or diagnostic")
    fingerprint = sha256(verdict["fingerprint"], f"{path}: evidence fingerprint")
    if fingerprint != evidence_fingerprint(digests.root, work, expected, audit_inputs, digests=digests):
        raise GateError(f"{path}: stale evidence fingerprint")


def check_gate(root: Path, inventory: Path, expected_inventory: Path, shards: Iterable[Path],
               audit_inputs: Sequence[str], selected_paths: Sequence[str] = ()) -> int:
    """Validate every selected file and return the number of verified sources."""
    worklist = by_path(load_files(inventory), WORKLIST_FIELDS, "worklist", optional=("note",))
    expected = by_path(load_files(expected_inventory), EXPECTED_FIELDS, "expected inventory")
    verdicts = by_path((item for shard in shards for item in load_files(shard)), VERDICT_FIELDS, "verdict")
    if not worklist:
        raise GateError("Lake worklist contains no sources")
    inputs = distinct_strings(list(audit_inputs), "auditor inputs")
    if not inputs:
        raise GateError("no auditor inputs supplied")
    for work in worklist.values():
        check_worklist_entry(work)
    selected = set(distinct_strings(list(selected_paths), "selected paths")) if selected_paths else set(worklist)
    if unknown := (set(expected) | selected) - set(worklist):
        raise GateError(f"unknown worklist paths: {sorted(unknown)}")
    for path in sorted(selected):
        if note := worklist[path].get("note"):
            raise GateError(f"{path}: unresolved worklist invocation: {note}")
    if missing := selected - set(expected):
        raise GateError(f"missing expected inventory for selected paths: {sorted(missing)}")
    require_matching_keys(dict.fromkeys(selected), verdicts, "selected verdicts")
    digests = InputDigests(root)
    for path in sorted(selected):
        check_file(worklist[path], expected[path], verdicts[path], digests, inputs)
    return len(selected)


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path.cwd(), help="repository root")
    parser.add_argument("--inventory", type=Path, required=True, help="Lake worklist JSON")
    parser.add_argument("--expected", type=Path, required=True, help="independent expected inventory JSON")
    parser.add_argument("--verdict", type=Path, required=True, action="append", help="audit verdict shard JSON")
    parser.add_argument("--audit-input", required=True, action="append", help="repository-relative auditor input")
    parser.add_argument("--path", action="append", default=[], help="exact worklist source to select")
    args = parser.parse_args(argv)
    try:
        verified = check_gate(args.root, args.inventory, args.expected, args.verdict, args.audit_input, args.path)
    except (OSError, ValueError) as error:
        print(f"priority independence gate: {error}", file=sys.stderr)
        return 1
    print(f"priority independence gate: verified {verified} sources")
    return 0


if __name__ == "__main__":
    sys.exit(main())
