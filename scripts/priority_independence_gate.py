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
import subprocess
import sys


WORKLIST_SCHEMA_VERSION = 1
EVIDENCE_SCHEMA_VERSION = 2
DEPRECATION_TOOL = "scripts/create_deprecated_modules.lean"
SHA256 = re.compile(r"[0-9a-f]{64}")
ANCHOR = re.compile(r"(0|[1-9][0-9]*):(0|[1-9][0-9]*):(0|[1-9][0-9]*)")
INVOCATIONS = {"lake-module", "nested-lake", "standalone", "lake-config"}
WORKLIST_FIELDS = {"path", "package", "module", "targets", "invocation"}
EXPECTED_FIELDS = {
    "path", "invocation_reason", "empty_reason", "arguments", "configuration", "imports",
    "commands", "sites", "producers", "cast_sites", "handoff_sha256",
}
VERDICT_FIELDS = {
    "path", "fingerprint", "commands", "sites", "producers",
    "cast_captures", "cast_verdicts", "postponed_evidence", "application_evidence",
}
HANDOFF_FIELDS = ("cast_captures", "cast_verdicts", "postponed_evidence", "application_evidence")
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


def file_sha256(path: Path) -> str:
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def load_json(path: Path, digest: str | None = None) -> object:
    try:
        contents = path.read_bytes()
        if digest is not None and hashlib.sha256(contents).hexdigest() != digest:
            raise GateError("changed since shard verification")
        return json.loads(contents.decode("utf-8"), object_pairs_hook=unique_json_keys)
    except (OSError, ValueError) as error:
        raise GateError(f"{path}: {error}") from error


def file_rows(data: object, version: int, label: str) -> list:
    envelope = record(data, {"schema_version", "files"}, label)
    if type(envelope["schema_version"]) is not int or envelope["schema_version"] != version:
        raise GateError(f"{label}: unsupported schema version")
    return array(envelope["files"], label)


def load_files(path: Path, version: int, digest: str | None = None) -> list:
    return file_rows(load_json(path, digest), version, str(path))


class InputDigests:
    """Hash each distinct current input once during a gate invocation."""

    def __init__(self, root: Path) -> None:
        self.root = root.resolve()
        self.digests: dict[Path, str] = {}
        self.gate_digest = file_sha256(Path(__file__))

    def resolve(self, name: str) -> Path:
        path = self.root / repo_path(name, "evidence path")
        resolved = path.resolve()
        if not resolved.is_relative_to(self.root) or not resolved.is_file():
            raise GateError(f"{name}: missing evidence file or path outside the repository")
        return resolved

    def digest(self, name: str) -> str:
        path = self.resolve(name)
        if path not in self.digests:
            self.digests[path] = file_sha256(path)
        return self.digests[path]


def deprecation_history_fingerprint(root: Path) -> str:
    """Bind the live Git inputs read by the deprecation script's active command."""
    digests = hashlib.sha256()

    def obtain(*args: str) -> bytes:
        result = subprocess.run(["git", *args], cwd=root, capture_output=True)
        if result.returncode:
            diagnostic = result.stderr.decode("utf-8", errors="replace").strip()
            raise GateError(f"{DEPRECATION_TOOL}: documented frontend requires git {' '.join(args)}: {diagnostic}")
        digests.update(hashlib.sha256(result.stdout).digest())
        return result.stdout

    history = obtain("log", "--pretty=oneline", "-500").splitlines()
    if not history:
        raise GateError(f"{DEPRECATION_TOOL}: documented frontend requires repository history")
    current, past = (line.split(maxsplit=1)[0].decode("ascii") for line in (history[0], history[-1]))
    current_files = set(obtain("ls-tree", "-r", "--name-only", current, "Mathlib/").splitlines())
    past_files = set(obtain("ls-tree", "-r", "--name-only", past, "Mathlib/").splitlines())
    if any(file.endswith(b".lean") for file in past_files - current_files):
        obtain("diff", "--name-status", "refs/remotes/origin/HEAD...HEAD")
    return digests.hexdigest()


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
        "schema_version": EVIDENCE_SCHEMA_VERSION,
        "gate": digests.gate_digest,
        "worklist": lake_entry,
        "expected": expected_entry,
        "auditors": auditors,
        "input_digests": {name: digests.digest(name) for name in inputs},
    }
    if lake_entry["path"] == DEPRECATION_TOOL:
        identity["history"] = deprecation_history_fingerprint(digests.root)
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


def index_worklist(rows: Iterable[object]) -> dict[str, dict]:
    worklist = by_path(rows, WORKLIST_FIELDS, "worklist", optional=("note",))
    if not worklist:
        raise GateError("Lake worklist contains no sources")
    for work in worklist.values():
        check_worklist_entry(work)
    return worklist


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


def handoff_digest(row: dict) -> str:
    """Bind the typed payloads checked during live replay to the independent inventory."""
    streams = {name: sorted(row[name], key=lambda entry: (entry["command"], entry["key"]))
               for name in HANDOFF_FIELDS}
    data = json.dumps(streams, ensure_ascii=True, separators=(",", ":"), sort_keys=True)
    return hashlib.sha256(data.encode("ascii")).hexdigest()


def prerequisite_path(value: object, label: str) -> tuple[tuple[str, bool, int], ...]:
    steps = []
    for item in array(value, label):
        step = record(item, {"candidate", "isLocal", "argument"}, label)
        candidate = nonempty_string(step["candidate"], f"{label}: candidate")
        local, argument = step["isLocal"], step["argument"]
        if type(local) is not bool or type(argument) is not int or argument < 0:
            raise GateError(f"{label}: expected a locality flag and a natural argument index")
        steps.append((candidate, local, argument))
    if not steps:
        raise GateError(f"{label}: empty prerequisite path")
    return tuple(steps)


def check_cast_assertion(assertion: object, decision: dict, command_start: int, cast_start: int,
                         source: bytes | None, label: str) -> None:
    assertion = record(assertion, {"occurrence", "start", "end", "expected", "substring"}, label)
    start, end, substring = assertion["start"], assertion["end"], assertion["substring"]
    if (assertion["occurrence"] != decision["occurrence"] or type(substring) is not bool or
            type(start) is not int or type(end) is not int or not command_start <= start < end < cast_start):
        raise GateError(f"{label}: assertion has a different occurrence or source range")
    expected = nonempty_string(assertion["expected"], label)
    actual = "error: " + decision["diagnostic"]
    normalized = expected.replace("\n", " ")
    if substring:
        matched = normalized.startswith(actual.split("\n", 1)[0]) and actual.replace("\n", " ").startswith(normalized)
    else:
        matched = normalized == actual.replace("\n", " ")
    if not matched:
        raise GateError(f"{label}: the guard does not assert this cast diagnostic")
    if source is not None:
        comment = source[start:end]
        written = expected.encode("utf-8")
        if not comment.startswith(b"/--") or not comment.endswith(b"-/") or comment[3:-2].strip() != written:
            raise GateError(f"{label}: expected diagnostic does not match its source docstring")
        setting = rb"\s*\(\s*substring\s*:=\s*true\s*\)" if substring else b""
        if not re.match(rb"\s*#guard_msgs" + setting + rb"\s+in\b", source[end:cast_start]):
            raise GateError(f"{label}: docstring is not followed by the asserted #guard_msgs command")


def check_cast_handoff(report: dict, source_sites: dict | None = None, source: bytes | None = None) -> None:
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

        evidence = record(capture["evidence"], {
            "occurrence", "source", "target", "exporting", "namespace", "open_decls",
            "locals", "local_instances", "native", "outcomes",
        }, f"{label}: typed capture")
        for field in ("occurrence", "source", "target", "namespace", "native"):
            nonempty_string(evidence[field], f"{label}: {field}")
        if type(evidence["exporting"]) is not bool:
            raise GateError(f"{label}: invalid original visibility")
        for decl in array(evidence["open_decls"], f"{label}: open declarations"):
            nonempty_string(decl, f"{label}: open declaration")
        locals_by_id = keyed(evidence["locals"], {"id", "name", "type"}, ("id",), f"{label}: local context")
        for local in locals_by_id.values():
            nonempty_string(local["name"], f"{label}: local name")
            nonempty_string(local["type"], f"{label}: local type")
        local_instances = keyed(evidence["local_instances"], {"id", "class"}, ("id",), f"{label}: local instances")
        for ident, inst in local_instances.items():
            nonempty_string(inst["class"], f"{label}: local instance class")
            if ident not in locals_by_id:
                raise GateError(f"{label}: local instance is missing from the original context")
        outcomes = array(evidence["outcomes"], f"{label}: typed outcomes")
        branch_paths = []
        for item in outcomes:
            outcome = record(item, {"route", "value", "type"}, f"{label}: typed outcome",
                             optional=("prerequisites",))
            route = array(outcome["route"], f"{label}: outcome route")
            if not route:
                raise GateError(f"{label}: empty outcome route")
            for step in route:
                nonempty_string(step, f"{label}: route name")
            nonempty_string(outcome["value"], f"{label}: outcome value")
            nonempty_string(outcome["type"], f"{label}: outcome type")
            paths = set()
            for item in array(outcome.get("prerequisites", []), f"{label}: prerequisites"):
                prerequisite = record(item, {"path", "value", "type"}, f"{label}: typed prerequisite")
                steps = prerequisite_path(prerequisite["path"], f"{label}: prerequisite path")
                if steps in paths:
                    raise GateError(f"{label}: duplicate prerequisite path in a completed branch")
                paths.add(steps)
                nonempty_string(prerequisite["value"], f"{label}: prerequisite value")
                nonempty_string(prerequisite["type"], f"{label}: prerequisite type")
            branch_paths.append(paths)

        decision = record(verdict["evidence"], {"occurrence", "outcome", "diagnostic", "ambient",
                                               "ambient_diagnostic"}, f"{label}: verdict",
                          optional=("prerequisite", "assertion"))
        if decision["occurrence"] != evidence["occurrence"]:
            raise GateError(f"{label}: verdict has a different Lean occurrence key")
        if decision["outcome"] != "ambiguous-prerequisite" and "prerequisite" in decision:
            raise GateError(f"{label}: unexpected prerequisite witness for {decision['outcome']!r} verdict")
        if decision["outcome"] == "coherent":
            if not outcomes or decision["diagnostic"] is not None:
                raise GateError(f"{label}: coherent verdict requires a completed outcome and no diagnostic")
        elif decision["outcome"] == "ambiguous":
            if len(outcomes) < 2:
                raise GateError(f"{label}: ambiguous verdict requires two completed outcomes")
            nonempty_string(decision["diagnostic"], f"{label}: observed ambiguity diagnostic")
        elif decision["outcome"] == "ambiguous-prerequisite":
            nonempty_string(decision["diagnostic"], f"{label}: observed prerequisite ambiguity diagnostic")
            witness = record(decision.get("prerequisite"), {"path", "left", "right"},
                             f"{label}: prerequisite witness")
            left, right = witness["left"], witness["right"]
            if (type(left) is not int or type(right) is not int or left == right or
                    not 0 <= left < len(outcomes) or not 0 <= right < len(outcomes)):
                raise GateError(f"{label}: prerequisite witness requires two distinct completed branch indices")
            steps = prerequisite_path(witness["path"], f"{label}: witness prerequisite path")
            if steps not in branch_paths[left] or steps not in branch_paths[right]:
                raise GateError(f"{label}: witness prerequisite path is absent from a referenced branch")
        else:
            raise GateError(f"{label}: unsupported cast verdict {decision['outcome']!r}")
        ambient = decision["ambient"]
        if ambient == "unknown":
            nonempty_string(decision["ambient_diagnostic"], f"{label}: missing ambient coverage")
        elif ambient not in {"coherent", "ambiguous"} or decision["ambient_diagnostic"] is not None:
            raise GateError(f"{label}: invalid ambient cast verdict")
        if (ambient == "ambiguous") != (decision["outcome"] in {"ambiguous", "ambiguous-prerequisite"}):
            raise GateError(f"{label}: ambient ambiguity requires the completed conflicting branches")
        if "assertion" in decision:
            if ambient != "ambiguous":
                raise GateError(f"{label}: unexpected rejection assertion without ambiguity")
            check_cast_assertion(decision["assertion"], decision, int(parent[1]), start, source,
                                 f"{label}: rejection assertion")

    if source_sites is not None:
        required = {k: row for k, row in source_sites.items() if row["kind"] == "rational-cast"}
        completed = {(row["command"], row["key"]): row["evidence"] for row in verdicts.values()}
        require_matching_keys(required, completed, f"{path}: rational casts in the source site inventory")
        for site_key, decision in completed.items():
            expected = required[site_key]
            outcome = {"coherent": "accepted", "ambiguous": "ambiguous", "unknown": "unknown"}[decision["ambient"]]
            if "assertion" in decision:
                outcome = "rejected"
            diagnostic = decision["ambient_diagnostic"] if outcome == "unknown" else decision["diagnostic"]
            if expected["outcome"] != outcome or expected["diagnostic"] != diagnostic:
                raise GateError(f"{path}: cast verdict differs from its source site {site_key[1]}")


def check_postponed_handoff(path: str, source: bytes, sites: dict, rows: list) -> None:
    """Match the instance hole and later written arguments to their original application."""
    selected = {key: row for key, row in sites.items() if row["kind"] == "postponed-instance"}
    observed = keyed(rows, {"command", "key", "evidence"}, ("command", "key"), f"{path}: postponements")
    require_matching_keys(selected, observed, f"{path}: postponements")
    texts = ("occurrence", "instance_hole", "original_goal", "fixed_goal", "checked_dictionary",
             "native_dictionary", "definition_dictionary")
    for (_, key), row in observed.items():
        label = f"{path}: postponed instance {key}"
        evidence = record(row["evidence"], {*texts, "exporting", "locals", "local_instances",
                                           "dictionary_index", "later_arguments"}, label)
        for name in texts:
            nonempty_string(evidence[name], f"{label}: {name}")
        if type(evidence["exporting"]) is not bool:
            raise GateError(f"{label}: invalid original visibility")
        for field, names in (("locals", ("name", "type")), ("local_instances", ("class", "value"))):
            for item in array(evidence[field], f"{label}: {field}"):
                local = record(item, set(names), f"{label}: {field}")
                for name in names:
                    nonempty_string(local[name], f"{label}: {field} {name}")
        inputs = array(evidence["later_arguments"], f"{label}: later arguments")
        if not inputs or type(evidence["dictionary_index"]) is not int or evidence["dictionary_index"] != len(inputs):
            raise GateError(f"{label}: later arguments do not fix the declared parameter slots")
        previous_end, site_end = anchored_span(key, source, label)
        holes = {evidence["instance_hole"]}
        parameters = set()
        for item in inputs:
            arg = record(item, {"start", "end", "hole", "type", "written", "parameter"}, label)
            start, end = arg["start"], arg["end"]
            spelling = nonempty_string(arg["written"], f"{label}: written identifier")
            if (type(start) is not int or type(end) is not int or not previous_end <= start < end <= site_end or
                    source[start:end] != spelling.encode("utf-8")):
                raise GateError(f"{label}: later argument does not match its source range")
            previous_end = end
            hole = nonempty_string(arg["hole"], f"{label}: input hole")
            nonempty_string(arg["type"], f"{label}: later argument type")
            parameter = arg["parameter"]
            if (hole in holes or type(parameter) is not int or not 0 <= parameter < len(inputs) or
                    parameter in parameters):
                raise GateError(f"{label}: repeated or invalid input hole or parameter slot")
            holes.add(hole)
            parameters.add(parameter)


def check_native_applications(path: str, source: bytes, sites: dict, rows: list) -> None:
    """Match original instance holes to retained native argument slots at the same application."""
    expected = {k: row for k, row in sites.items() if row["kind"] == "native-application-instance"}
    origins = keyed(rows, {"command", "key", "evidence"}, ("command", "key"), f"{path}: native applications")
    required = {k for k, row in expected.items() if row["outcome"] != "unknown"}
    if not required <= origins.keys() <= expected.keys():
        raise GateError(f"{path}: missing or unexpected native application evidence")
    seen = set()
    for (command, key), row in origins.items():
        label = f"{path}: native application {key}"
        start, end = anchored_span(key, source, label)
        evidence = record(row["evidence"], {
            "instance_hole", "slot", "exporting", "original_goal", "fixed_goal", "native_dictionary",
            "local_instances", "later_arguments", "status", "diagnostic", "witnesses", "prerequisite_conflict",
        }, label)
        hole = nonempty_string(evidence["instance_hole"], f"{label}: instance hole")
        if (type(evidence["slot"]) is not int or evidence["slot"] != int(key.rsplit(":", 1)[1]) or
                (command, start, end, hole) in seen or type(evidence["exporting"]) is not bool):
            raise GateError(f"{label}: mismatched native slot, hole or visibility")
        seen.add((command, start, end, hole))
        for name in ("original_goal", "fixed_goal", "native_dictionary"):
            nonempty_string(evidence[name], f"{label}: {name}")
        for local in keyed(evidence["local_instances"], {"id", "class"}, ("id",), label).values():
            nonempty_string(local["class"], f"{label}: local instance class")
        argument_ranges = set()
        argument_holes = set()
        for item in array(evidence["later_arguments"], label):
            arg = record(item, {"start", "end", "written", "hole", "type"}, label)
            left, right = arg["start"], arg["end"]
            text = nonempty_string(arg["written"], f"{label}: later argument")
            input_hole = nonempty_string(arg["hole"], f"{label}: input hole")
            if (type(left) is not int or type(right) is not int or not start <= left < right <= end or
                    source[left:right] != text.encode("utf-8") or
                    input_hole == hole):
                raise GateError(f"{label}: independent argument has a different source range or hole")
            nonempty_string(arg["type"], f"{label}: independent argument type")
            constraint = (left, right, input_hole)
            if constraint in argument_holes:
                raise GateError(f"{label}: repeated constraint from the same written argument")
            argument_holes.add(constraint)
            argument_ranges.add((left, right))
        spans = sorted(argument_ranges)
        if any(right > left for (_, right), (left, _) in zip(spans, spans[1:])):
            raise GateError(f"{label}: overlapping written argument ranges")
        status = evidence["status"]
        if status not in {"coherent", "ambiguous", "no-interpretation", "unknown"}:
            raise GateError(f"{label}: unexpected native instance decision")
        outcome = "accepted" if status == "coherent" else status
        if outcome != expected[command, key]["outcome"]:
            raise GateError(f"{label}: native decision differs from the site inventory")
        witnesses = array(evidence["witnesses"], label)
        if len(witnesses) != (2 if status == "ambiguous" else 0):
            raise GateError(f"{label}: native ambiguity requires two completed witnesses")
        if status == "coherent":
            if evidence["diagnostic"] is not None:
                raise GateError(f"{label}: coherent native slot has a diagnostic")
        else:
            nonempty_string(evidence["diagnostic"], f"{label}: decision diagnostic")
        for branch in witnesses:
            witness = record(branch, {"route", "value", "type", "prerequisites"}, label)
            for name in ("value", "type"):
                nonempty_string(witness[name], f"{label}: witness {name}")
            array(witness["route"], label)
            array(witness["prerequisites"], label)
        conflict = evidence["prerequisite_conflict"]
        if conflict is not None and (status != "ambiguous" or len(array(conflict, label)) != 2):
            raise GateError(f"{label}: prerequisite conflict requires two completed witnesses")


def check_size_numerals(path: str, source: bytes, producers: dict, sites: dict) -> None:
    """Match the generation family to both numeral occurrences, even at one source range."""
    families: dict[tuple[str, str], dict[str, int]] = {}
    for (key,), output in producers.items():
        name = output["declaration"]
        for index, suffix in enumerate(("._sizeOf_1", ".mk.sizeOf_spec")):
            if name.endswith(suffix):
                family = output["command"], name.removesuffix(suffix)
                families.setdefault(family, {})[key] = index
    required = {key: (command, owner, ordinal)
                for (command, owner), entries in families.items()
                if set(entries.values()) == {0, 1}
                for key, ordinal in entries.items()}
    seen, spans = set(), {}
    for (command, key), site in sites.items():
        if site["kind"] != "generated-sizeof-numeral":
            continue
        producer = site["producer"]
        label = f"{path}: generated SizeOf numeral {key}"
        if producer not in required or producer in seen:
            raise GateError(f"{label}: unexpected or repeated producer")
        owning_command, owner, ordinal = required[producer]
        start, end = anchored_span(key, source, label)
        if (command != owning_command or not key.endswith(f":{ordinal}") or
                source[start:end] != owner.rsplit(".", 1)[-1].encode("utf-8") or
                spans.setdefault((command, owner), (start, end)) != (start, end)):
            raise GateError(f"{label}: wrong source or producer occurrence")
        seen.add(producer)
    if seen != required.keys():
        missing = sorted(required.keys() - seen)
        raise GateError(f"{path}: missing generated SizeOf numeral evidence for {missing}")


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
    check_postponed_handoff(path, source, sites, verdict["postponed_evidence"])
    check_native_applications(path, source, sites, verdict["application_evidence"])
    check_cast_handoff({"path": path, "commands": expected["commands"], "cast_sites": expected["cast_sites"],
                        "cast_captures": verdict["cast_captures"], "cast_verdicts": verdict["cast_verdicts"]},
                       sites, source)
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
        if site["outcome"] in {"ambiguous", "no-interpretation"}:
            raise GateError(f"{label}: {site['outcome']}: {site['diagnostic']}")
        if site["outcome"] == "rejected":
            nonempty_string(site["diagnostic"], f"{label}: expected rejection diagnostic")
            if site["kind"] != "rational-cast":
                raise GateError(f"{label}: rejection is missing a verified original diagnostic assertion")
        elif site["outcome"] != "accepted" or site["diagnostic"] is not None:
            raise GateError(f"{label}: invalid expected outcome or diagnostic")
        if site["producer"] is not None:
            producer = nonempty_string(site["producer"], f"{label}: producer")
            if (producer,) not in producers:
                raise GateError(f"{label}: missing producer {producer!r}")
            if producers[producer,]["command"] != command:
                raise GateError(f"{label}: producer {producer!r} belongs to a different command")

    check_size_numerals(path, source, producers, sites)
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
    if handoff_digest(verdict) != sha256(expected["handoff_sha256"], f"{path}: source handoff digest"):
        raise GateError(f"{path}: saved handoff differs from the evidence collected at the source")
    fingerprint = sha256(verdict["fingerprint"], f"{path}: evidence fingerprint")
    if fingerprint != evidence_fingerprint(digests.root, work, expected, audit_inputs, digests=digests):
        raise GateError(f"{path}: stale evidence fingerprint")


def check_evidence(worklist: dict[str, dict], expected_rows: Iterable[object], verdict_rows: Iterable[object],
                   digests: InputDigests, audit_inputs: Sequence[str], selected_paths: Sequence[str] = (),
                   *, exact_expected: bool = False) -> int:
    """Validate every selected file against a validated worklist and current input bytes."""
    expected = by_path(expected_rows, EXPECTED_FIELDS, "expected inventory")
    verdicts = by_path(verdict_rows, VERDICT_FIELDS, "verdict")
    inputs = distinct_strings(list(audit_inputs), "auditor inputs")
    if not inputs:
        raise GateError("no auditor inputs supplied")
    selected = set(distinct_strings(list(selected_paths), "selected paths")) if selected_paths else set(worklist)
    if unknown := (set(expected) | selected) - set(worklist):
        raise GateError(f"unknown worklist paths: {sorted(unknown)}")
    for path in sorted(selected):
        if note := worklist[path].get("note"):
            raise GateError(f"{path}: unresolved worklist invocation: {note}")
    if missing := selected - set(expected):
        raise GateError(f"missing expected inventory for selected paths: {sorted(missing)}")
    if exact_expected and (extra := set(expected) - selected):
        raise GateError(f"unexpected expected inventory outside the selected paths: {sorted(extra)}")
    require_matching_keys(dict.fromkeys(selected), verdicts, "selected verdicts")
    for path in sorted(selected):
        check_file(worklist[path], expected[path], verdicts[path], digests, inputs)
    return len(selected)


def check_gate(root: Path, inventory: Path, expected_inventory: Path, shards: Iterable[Path],
               audit_inputs: Sequence[str], selected_paths: Sequence[str] = ()) -> int:
    """Validate every selected file and return the number of verified sources."""
    worklist = index_worklist(load_files(inventory, WORKLIST_SCHEMA_VERSION))
    return check_evidence(
        worklist, load_files(expected_inventory, EVIDENCE_SCHEMA_VERSION),
        (item for shard in shards for item in load_files(shard, EVIDENCE_SCHEMA_VERSION)),
        InputDigests(root), audit_inputs, selected_paths,
    )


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
