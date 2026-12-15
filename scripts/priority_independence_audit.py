#!/usr/bin/env python3
"""Plan priority-independence migration or collect evidence by replaying Lake sources."""

from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from collections.abc import Iterable, Sequence
from graphlib import CycleError, TopologicalSorter
import hashlib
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
    anchored_span,
    array,
    check_cast_handoff,
    check_evidence,
    check_gate,
    check_native_applications,
    check_postponed_handoff,
    deprecation_history_fingerprint,
    distinct_strings,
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
    nonempty_string,
    record,
    repo_path,
    SHA256,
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
    "Mathlib/Lean/Elab/PriorityIndependent/Inductives.lean",
    "Mathlib/Lean/Elab/PriorityIndependent/NativeApplications.lean",
    "Mathlib/Lean/Elab/PriorityIndependent/Nonzero.lean",
    "Mathlib/Lean/Elab/PriorityIndependent/Opens.lean",
    "Mathlib/Lean/Elab/PriorityIndependent/Options.lean",
    "Mathlib/Lean/Elab/PriorityIndependent/Parser.lean",
    "Mathlib/Lean/Elab/PriorityIndependent/Postponed.lean",
    "Mathlib/Lean/Elab/PriorityIndependent/Producers.lean",
    "Mathlib/Lean/Elab/PriorityIndependent/NativeInstances.lean",
    "Mathlib/Tactic/Translate/PriorityIndependent.lean",
    "Mathlib/Tactic/Simps/PriorityIndependent.lean",
)
# Admission is a reviewed source change. A failed replay never changes this list.
CERTIFIED = (
    "FidelityTest/Elab/PriorityIndependentAuditPilot.lean",
    "Mathlib/Data/Set/Accumulate.lean",
    "Mathlib/Data/Set/Dissipate.lean",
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
        "LinearAlgebra.TensorProduct.Construction",
        "LinearAlgebra.TensorProduct.Action",
        "LinearAlgebra.TensorProduct.ModuleStructure",
        "LinearAlgebra.TensorProduct.Defs",
        "Order.Basic",
        "Order.Filter.Basic",
        "Data.Fintype.Basic",
        "Topology.UniformSpace.UniformConvergenceTopology.Functions",
        "Topology.UniformSpace.UniformConvergenceTopology.UniformFun",
        "Topology.UniformSpace.UniformConvergenceTopology.Composition",
        "Topology.UniformSpace.UniformConvergenceTopology.Cover",
        "Topology.UniformSpace.UniformConvergenceTopology.OnFamily",
        "Topology.UniformSpace.UniformConvergenceTopology.OnBasis",
        "Topology.UniformSpace.UniformConvergenceTopology.OnNeighborhoods",
        "Topology.UniformSpace.UniformConvergenceTopology.Comparison",
        "Topology.UniformSpace.UniformConvergenceTopology.OnComposition",
        "Topology.UniformSpace.UniformConvergenceTopology.Completeness",
        "Topology.UniformSpace.UniformConvergenceTopology.OnProducts",
        "Topology.UniformSpace.UniformConvergenceTopology.OnCover",
        "Topology.UniformSpace.UniformConvergenceTopology.OnIndexedCover",
        "Topology.UniformSpace.UniformConvergenceTopology",
        # Keep both parts split from Measure.Basic in the same acceptance scope.
        "MeasureTheory.Measure.Union",
        "MeasureTheory.Measure.Difference",
        "MeasureTheory.Measure.Basic",
        "Analysis.Normed.Field.DivisionRing",
        "Analysis.Normed.Field.Basic",
        "CategoryTheory.Functor.Basic",
    )
)
# Directory ownership in #16. Known root files are listed explicitly.
MATHLIB_PARTITIONS = {
    "foundations-and-data": {"Basic", "Logic", "SetTheory", "Data", "Order", "Init.lean"},
    "algebra-and-arithmetic": {
        "Algebra", "GroupTheory", "RingTheory", "FieldTheory", "LinearAlgebra", "RepresentationTheory", "NumberTheory",
    },
    "topology-analysis-and-geometry": {
        "Topology", "Analysis", "MeasureTheory", "Probability", "Dynamics", "Geometry",
        "AlgebraicGeometry", "AlgebraicTopology",
    },
    "categories-and-other-domains": {
        "CategoryTheory", "Condensed", "Combinatorics", "Computability", "InformationTheory", "ModelTheory",
    },
    "tooling-and-support": {"Control", "Lean", "Tactic", "Tactic.lean", "Testing", "Util", "Deprecated"},
}
OTHER_PARTITIONS = {
    "Archive", "Counterexamples", "Wanted", "MathlibTest", "FidelityTest", "FidelityAudit",
    "DownstreamTest", "Cache", "docs", "scripts",
}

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


def plan_partitions(path: str, first_wave: set[str]) -> list[str]:
    if path in first_wave:
        return ["first-wave"]
    if path.startswith("Mathlib/"):
        first, separator, _ = path.removeprefix("Mathlib/").partition("/")
        if separator and first.endswith(".lean"):
            return []
        return [name for name, parts in MATHLIB_PARTITIONS.items() if first in parts]
    if path in {"Mathlib.lean", "lakefile.lean"}:
        return ["repository-entry-points"]
    first, separator, _ = path.partition("/")
    if not separator:
        first = first.removesuffix(".lean")
    return [first] if first in OTHER_PARTITIONS else []


def migration_claims(paths: set[str], explicit: Sequence[str]) -> dict[str, int]:
    claims = dict.fromkeys(paths.intersection(FIRST_WAVE), 271)
    for value in explicit:
        number, separator, path = value.partition("=")
        if not separator or not number.isascii() or not number.isdecimal() or not int(number):
            raise GateError(f"invalid migration claim {value!r}; expected ISSUE_NUMBER=PATH")
        if repo_path(path, "migration claim") not in paths:
            raise GateError(f"migration claim names a path outside the worklist: {path}")
        if path in claims:
            raise GateError(f"{path}: multiple migration claims")
        claims[path] = int(number)
    return claims


def dependency_layers(dependencies: dict[str, Sequence[str]], blocked: set[str]) -> tuple[list[list[str]], list[str]]:
    """Schedule ready dependency layers, leaving cyclic or blocked entries unscheduled."""
    sorter = TopologicalSorter({key: list(dependencies[key]) for key in sorted(dependencies)})
    cycle = []
    try:
        sorter.prepare()
    except CycleError as error:
        cycle = error.args[1]
    layers = []
    while ready := sorter.get_ready():
        layer = sorted(set(ready) - blocked)
        if layer:
            layers.append(layer)
            sorter.done(*layer)
    return layers, cycle


def plan_packages(raw_packages: object, owners: set[str]) -> tuple[dict[str, set[str]], dict[str, list[str]]]:
    packages, problems = {}, defaultdict(list)
    for value in array(raw_packages, "planning packages"):
        pkg = record(value, {"package", "loaded", "workspace_dependencies", "unresolved_path_dependencies"},
                     "planning package")
        name = "." if pkg["package"] == "." else repo_path(pkg["package"], "planning package")
        if name in packages or type(pkg["loaded"]) is not bool:
            raise GateError(f"{name}: duplicate or invalid planning package")
        packages[name] = sorted(distinct_strings(pkg["workspace_dependencies"], f"{name}: workspace dependencies"))
        if not pkg["loaded"]:
            problems[name].append("The native Lake configuration could not be loaded.")
        unresolved = distinct_strings(pkg["unresolved_path_dependencies"], f"{name}: unresolved path dependencies")
        for dep in sorted(unresolved):
            problems[name].append(f"Path dependency {dep} is outside the loaded workspace inventory.")
    if missing := owners - packages.keys():
        raise GateError(f"no planning package for worklist owners: {sorted(missing)}")
    for name, dependencies in packages.items():
        if missing := set(dependencies) - packages.keys():
            raise GateError(f"{name}: dependencies outside the package inventory: {sorted(missing)}")
    layers, cycle = dependency_layers(packages, set(problems))
    for name in set(cycle):
        problems[name].append(f"Lake package dependency cycle: {' -> '.join(cycle)}")
    scheduled = {name for layer in layers for name in layer}
    for name in sorted(packages.keys() - scheduled - problems.keys()):
        problems[name].append("Lake package depends on blocked or cyclic packages.")

    visible = {}
    for name in sorted(packages):
        visited = set()
        pending = [name]
        while pending:
            package = pending.pop()
            if package not in visited:
                visited.add(package)
                pending.extend(packages[package])
        visible[name] = visited
    return visible, problems


def migration_plan(worklist: dict[str, dict], raw_headers: object, raw_packages: object,
                   explicit_claims: Sequence[str] = ()) -> dict:
    """Build a planning schedule from source headers and native Lake ownership."""
    headers = {}
    for value in array(raw_headers, "planning headers"):
        header = record(value, {"path", "imports", "errors"}, "planning header")
        path = repo_path(header["path"], "planning header")
        if path in headers:
            raise GateError(f"{path}: duplicate planning header")
        headers[path] = header
    if headers.keys() != worklist.keys():
        missing, extra = sorted(worklist.keys() - headers.keys()), sorted(headers.keys() - worklist.keys())
        raise GateError(f"planning headers differ from the worklist (missing {missing}, extra {extra})")
    visible, package_problems = plan_packages(raw_packages, {entry["package"] for entry in worklist.values()})
    claims = migration_claims(set(worklist), explicit_claims)
    first_wave = set(FIRST_WAVE)
    modules = defaultdict(list)
    for path, entry in sorted(worklist.items()):
        if entry["module"] is not None:
            modules[entry["module"]].append(path)
    first_party_roots = {module.split(".")[0] for module in modules}
    collisions = {module: matches for module, matches in modules.items() if len(matches) > 1}

    sources = {}
    dependencies = {}
    blocked = set()
    for path, entry in sorted(worklist.items()):
        partitions = plan_partitions(path, first_wave)
        owner = entry["package"]
        errors = list(package_problems.get(owner, ()))
        for dependency in sorted(visible[owner] - {owner}):
            if dependency in package_problems:
                errors.append(f"Dependency package {dependency} has unresolved planning problems.")
        if entry.get("note"):
            errors.append(entry["note"])
        if len(partitions) != 1:
            errors.append(f"Expected one #16 ownership partition, found {partitions}.")
        if entry["module"] in collisions:
            same_owner = [p for p in collisions[entry["module"]] if worklist[p]["package"] == owner]
            if len(same_owner) > 1:
                errors.append(f"Multiple sources in this package declare module {entry['module']}: {same_owner}")
        header = headers[path]
        errors.extend(nonempty_string(error, f"{path}: parser diagnostic")
                      for error in array(header["errors"], f"{path}: parser diagnostics"))
        imports = sorted({nonempty_string(module, f"{path}: import")
                          for module in array(header["imports"], f"{path}: imports")})
        local, unresolved, outside = [], [], []
        for module in imports:
            candidates = modules.get(module, [])
            matches = [p for p in candidates if worklist[p]["package"] in visible[owner]]
            if len(matches) == 1:
                local.append(matches[0])
            elif len(matches) > 1:
                unresolved.append({"module": module, "reason": "multiple visible worklist modules", "paths": matches})
            elif candidates:
                unresolved.append({"module": module, "reason": "worklist module outside owning Lake context",
                                   "paths": candidates})
            elif module.split(".")[0] in first_party_roots:
                unresolved.append({"module": module, "reason": "first-party module missing from the worklist",
                                   "paths": []})
            else:
                outside.append(module)
        dependencies[path] = sorted(set(local))
        if errors or unresolved:
            blocked.add(path)
        sources[path] = {
            **entry, "partition": partitions[0] if len(partitions) == 1 else None,
            "issue": claims.get(path), "imports": imports, "dependencies": dependencies[path],
            "out_of_worklist_imports": outside, "unresolved_imports": unresolved,
            "planning_errors": errors, "layer": None,
        }
    layers, cycle = dependency_layers(dependencies, blocked)
    for index, layer in enumerate(layers):
        for path in layer:
            sources[path]["layer"] = index
    unscheduled = sorted(path for path, entry in sources.items() if entry["layer"] is None)
    unscheduled_paths = set(unscheduled)
    for path in unscheduled:
        sources[path]["blocking_dependencies"] = sorted(set(dependencies[path]) & unscheduled_paths)
    missing_first_wave = sorted(first_wave - worklist.keys())
    partition_counts = Counter(entry["partition"] or "unassigned" for entry in sources.values())
    return {
        "schema_version": 1, "kind": "priority-independence-migration-plan",
        "files": list(sources.values()), "layers": layers,
        "missing_first_wave": missing_first_wave, "module_collisions": dict(sorted(collisions.items())),
        "package_problems": dict(sorted(package_problems.items())), "dependency_cycle": cycle,
        "unscheduled": unscheduled,
        "summary": {
            "files": len(sources), "partition_counts": dict(sorted(partition_counts.items())),
            "claimed": len(claims), "unclaimed": len(sources) - len(claims),
            "scheduled": len(sources) - len(unscheduled), "unscheduled": len(unscheduled),
        },
    }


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


Capture = tuple[dict, dict, int, int]


def read_capture(file: Path, source: str, module: str, digest: str | None = None) -> tuple[dict, str]:
    raw = file.read_bytes()
    checksum = hashlib.sha256(raw).hexdigest()
    if digest is not None and checksum != digest:
        raise GateError(f"{source}: saved native capture changed")
    report = json.loads(raw.decode("utf-8"), object_pairs_hook=unique_json_keys)
    if report["schema_version"] != 1 or report["module"] != module or report["path"] != source:
        raise GateError(f"{source}: capture returned a different source identity")
    if not report["reached_end"]:
        raise GateError(f"{source}: frontend stopped before end of input")
    if report["errors"]:
        raise GateError(f"{source}: frontend errors\n" + "\n".join(report["errors"][:5]))
    return report, checksum


def capture(work: dict, directory: Path, lean_version: str, *, receipt: dict | None = None) -> Capture:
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
    report, checksum = read_capture(report_file, source_argument, setup["name"])
    if lake_config and report.get("lake_package") != setup["lake_loaded_package"]:
        raise GateError(f"{path}: replay did not produce the original Lake package identity")
    if owner is not None and (ROOT / owner).read_bytes() != owner_bytes:
        raise GateError(f"{path}: documented standalone invocation changed during elaboration")
    if before != evidence_fingerprint(ROOT, work, expected, AUDIT_INPUTS):
        raise GateError(f"{path}: the audit inputs changed during elaboration")

    if receipt is not None:
        receipt.update(invocation=expected.copy(), capture_sha256=checksum)
    return capture_evidence(work, expected, source_bytes, report)


def capture_evidence(work: dict, expected: dict, source_bytes: bytes, report: dict,
                     digests: InputDigests | None = None) -> Capture:
    """Reconstruct both inventories from the original native report and check the handoffs."""
    path = work["path"]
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
        "fingerprint": evidence_fingerprint(ROOT, work, expected, AUDIT_INPUTS, digests=digests),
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


class ReplayCache:
    """Reuse native captures only within the local verifier's stable-input protocol."""

    def __init__(self, context: str, mode: str, lean_version: str) -> None:
        self.context = context
        self.mode = mode
        self.lean_version = lean_version
        self.digests = InputDigests(ROOT)
        self.pending: list[tuple[str, str, dict]] = []

    def restore(self, work: dict, receipt: dict) -> Capture:
        # Keep the original arguments and setup files. Rewriting their paths would
        # create a fingerprint for an invocation that never actually ran.
        path = work["path"]
        expected = dict(receipt["invocation"])
        report_path = repo_path(expected["arguments"][-1], "native capture")
        report, _ = read_capture(self.digests.resolve(report_path), path, work["module"],
                                 sha256(receipt["capture_sha256"], path))
        result = capture_evidence(work, expected, (ROOT / path).read_bytes(), report, self.digests)
        if result[1]["fingerprint"] != receipt["fingerprint"]:
            raise GateError(f"{path}: stale replay inputs")
        print(f"{path}: reused {report_path}", flush=True)
        return result

    def collect(self, work: dict, directory: Path) -> Capture:
        from fidelity_reuse import digest, load_cache, module_key

        path = work["path"]
        if (work["invocation"] != "lake-module" or work["package"] != "." or work.get("note")
                or relative(path) != path or not (module := module_key(work["module"]))):
            return capture(work, directory, self.lean_version)
        name = f"priority/{self.mode}-{digest(path)}.json"
        key = digest([self.context, self.mode, self.lean_version, module, work])
        try:
            saved = load_cache(name, key)
            if saved is not None:
                result = self.restore(work, saved)
                self.pending.append((name, key, saved))
                return result
        except (OSError, ValueError, KeyError, TypeError, IndexError, RecursionError) as error:
            print(f"{path}: ignoring cached replay ({error})", file=sys.stderr)
        receipt = {}
        result = capture(work, directory, self.lean_version, receipt=receipt)
        receipt["fingerprint"] = result[1]["fingerprint"]
        self.pending.append((name, key, receipt))
        return result

    def save(self) -> None:
        from fidelity_reuse import save_cache

        for name, key, receipt in self.pending:
            save_cache(name, key, receipt)


def report_coverage_gaps(expected: dict, verdict: dict) -> None:
    """Locate the first example of each gap in each replay before the strict gate runs."""
    gaps = defaultdict(list)
    for command in verdict["commands"]:
        if command["coverage"] == "unknown":
            gaps["unknown command"].append((command["key"], command["reason"]))
    # A missing creation is an unresolved occurrence even when it has no verdict.
    for site in expected["sites"]:
        if site["outcome"] in {"unknown", "ambiguous", "no-interpretation"}:
            gaps[f"{site['outcome']} site"].append((site["key"], site["diagnostic"]))
    receipts = {row["key"] for row in verdict["producers"]}
    for producer in expected["producers"]:
        if producer["key"] not in receipts:
            gaps["missing producer receipt"].append((producer["command"], producer["declaration"]))
    if not gaps:
        return
    path = expected["path"]
    source = (ROOT / path).read_bytes().replace(b"\r\n", b"\n")
    for category, rows in gaps.items():
        key, detail = rows[0]
        start, _ = anchored_span(key, source, path)
        line = source.count(b"\n", 0, start) + 1
        column = len(source[source.rfind(b"\n", 0, start) + 1:start].decode("utf-8")) + 1
        suffix = f": {detail}" if detail else ""
        print(f"{path}:{line}:{column}: {len(rows)} {category}{'s' if len(rows) != 1 else ''}"
              f" (first key {key}){suffix}", file=sys.stderr, flush=True)


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    scope = parser.add_mutually_exclusive_group(required=True)
    scope.add_argument("--certified", action="store_true", help="strictly verify all admitted sources")
    scope.add_argument("--in-progress", action="store_true", help="select first-wave sources awaiting admission")
    scope.add_argument("--first-wave", action="store_true", help="select #271 and its split modules")
    scope.add_argument("--path", action="append", help="select a tracked Lean path (repeatable)")
    scope.add_argument("--all", action="store_true", help="select the entire tracked worklist")
    scope.add_argument("--inventory-only", action="store_true", help="print the tracked Lake worklist")
    scope.add_argument("--plan", action="store_true", help="print the #16 migration plan in import dependency order")
    scope.add_argument("--verify-shard", type=Path, action="append", metavar="RUN_DIRECTORY",
                       help="strictly verify all shards of a complete worklist (repeatable)")
    parser.add_argument("--shard-count", type=int, help="partition --all into this many nonempty shards")
    parser.add_argument("--shard-index", type=int, help="zero-based shard index for --all")
    parser.add_argument("--report-only", action="store_true",
                        help="collect and report unknown commands without approving them")
    parser.add_argument("--reuse", action="store_true",
                        help="reuse validated local verify captures in the two regular replay scopes")
    parser.add_argument("--claim", action="append", default=[], metavar="ISSUE_NUMBER=PATH",
                        help="record a migration work claim in --plan (repeatable)")
    parser.add_argument("--output", default=".lake/priority-independence",
                        help="workspace directory for distinct audit run directories")
    args = parser.parse_args(argv)
    sharded = args.shard_count is not None or args.shard_index is not None
    if sharded and (not args.all or args.shard_count is None or args.shard_index is None):
        parser.error("--shard-count and --shard-index must be supplied together with --all")
    if args.report_only and (args.certified or args.verify_shard):
        parser.error("certified sources and shard verification require strict verification")
    if args.reuse and not (args.certified or args.in_progress and args.report_only):
        parser.error("--reuse requires --certified or --in-progress --report-only")
    if args.claim and not args.plan:
        parser.error("--claim requires --plan")
    if args.plan and args.report_only:
        parser.error("--plan does not replay source commands")

    try:
        mode = ["--planning-inventory"] if args.plan else []
        inventory_text = executable(existing_workspace_command(ROOT, *mode), cwd=ROOT)
        if args.inventory_only:
            print(inventory_text, end="")
            return 0
        inventory = json.loads(inventory_text, object_pairs_hook=unique_json_keys)
        if args.plan:
            planning = record(inventory, {"schema_version", "files", "headers", "packages"}, "native planning inventory")
            inventory = {key: planning[key] for key in ("schema_version", "files")}
        indices = index_worklist(file_rows(inventory, WORKLIST_SCHEMA_VERSION, "live Lake worklist"))
        tracked = set(executable(["git", "ls-files", "-z", "--deduplicate", "--", "*.lean"]).split("\0")) - {""}
        if indices.keys() != tracked:
            missing = sorted(tracked - indices.keys())[:5]
            extra = sorted(indices.keys() - tracked)[:5]
            raise GateError(f"Lake worklist differs from current Git sources (missing {missing}, extra {extra})")
        if args.plan:
            plan = migration_plan(indices, planning["headers"], planning["packages"], args.claim)
            json.dump(plan, sys.stdout, indent=2)
            print()
            return int(bool(plan["unscheduled"] or plan["missing_first_wave"] or plan["package_problems"]))
        lean_version = executable(["lean", "--version"], cwd=ROOT).strip()
        if args.verify_shard:
            verified = verify_shards(args.verify_shard, indices, lean_version)
            print(f"Verified all {verified} tracked Lean sources across {len(args.verify_shard)} audit shards")
            return 0
        if sharded:
            selected = shard_paths(indices, args.shard_index, args.shard_count)
        elif args.certified:
            if not CERTIFIED:
                raise GateError("the certified scope is empty")
            selected = list(CERTIFIED)
        elif args.in_progress:
            selected = [path for path in FIRST_WAVE if path not in CERTIFIED]
            if not selected:
                print("All first-wave sources are in the certified scope.")
                return 0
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
        cache = None
        context = os.environ.get("FIDELITY_CACHE_CONTEXT", "")
        if (args.reuse and SHA256.fullmatch(context) and os.environ.get("FIDELITY_CACHE_READ")
                and os.environ.get("FIDELITY_CACHE_WRITE")
                and not (os.environ.get("CI") or os.environ.get("GITHUB_ACTIONS"))):
            cache = ReplayCache(context, "certified" if args.certified else "in-progress", lean_version)
        errors = 0
        for i, path in enumerate(selected):
            try:
                work, output = indices[path], directory / str(i)
                expected, verdict, unknown, queries = (
                    cache.collect(work, output) if cache else capture(work, output, lean_version)
                )
                report_coverage_gaps(expected, verdict)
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
        if errors:
            return 1
        if args.report_only:
            if cache:
                cache.save()
            print(f"Diagnostic replay only: {len(selected)} sources, no certifications issued.")
            return 0

        verified = check_gate(
            ROOT, inventory_path, expected_path, [verdict_path], AUDIT_INPUTS, selected,
        )
        if cache:
            cache.save()
        if sharded:
            complete_shard(directory, args.shard_index, args.shard_count, lean_version)
        print(f"Verified {verified} source file{'s' if verified != 1 else ''} against current audit inputs")
        return 0
    except (GateError, OSError, ValueError, KeyError, TypeError) as error:
        print(f"priority independence: {error}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
