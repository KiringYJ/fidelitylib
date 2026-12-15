#!/usr/bin/env python3
"""Run ownership-scoped operator audits on built Lean packages."""

from __future__ import annotations

import argparse
import base64
from collections.abc import Callable
from dataclasses import dataclass, field
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parents[1]
TEST_PACKAGES = ("MathlibTest", "FidelityTest")
PACKAGES = ("Archive", "Counterexamples", "Wanted", *TEST_PACKAGES)
AUDITOR = "Mathlib.Tactic.Linter.OperatorFidelity"
PARTITION_SCHEMA = "operator-fidelity-batches-v1"
TEST_EXCLUSIONS = {
    # Deliberate retired operations checked by the linter's negative regression fixture.
    "FidelityTest.Linter.OperatorFidelity",
    # The command-only Mathlib audit is already run by the test target.
    "FidelityTest.Linter.OperatorFidelityFull",
}


Modules = tuple[str, ...]


def saved_batches(package: str, payload: dict | None) -> dict[Modules, dict]:
    """Read a successful partition, treating malformed or overlapping groups as a miss."""
    batches = payload.get("batches") if payload else None
    if not isinstance(batches, list):
        return {}
    seen: set[str] = set()
    result: dict[Modules, dict] = {}
    for batch in batches:
        modules = batch.get("modules") if isinstance(batch, dict) else None
        if not isinstance(modules, list) or not modules:
            return {}
        for module in modules:
            if not isinstance(module, str) or module in seen:
                return {}
            if package in TEST_PACKAGES and not module.startswith(f"{package}."):
                return {}
            if package not in TEST_PACKAGES and module != package:
                return {}
            seen.add(module)
        result[tuple(modules)] = batch
    return result


def plan_batches(modules: Modules, previous: dict[Modules, dict]) -> list[Modules]:
    """Retain old groups where possible and put newly discovered modules in their own group."""
    remaining = set(modules)
    groups = []
    for old_group in previous:
        current = tuple(module for module in old_group if module in remaining)
        if current:
            groups.append(current)
            remaining.difference_update(current)
    if remaining:
        groups.append(tuple(module for module in modules if module in remaining))
    return groups


def atomic_write(path: Path, payload: bytes) -> None:
    temp = None
    try:
        with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as stream:
            temp = Path(stream.name)
            stream.write(payload)
        temp.replace(path)
    finally:
        if temp is not None:
            temp.unlink(missing_ok=True)


def is_import_collision(source: Path, output: bytes) -> bool:
    # A collision aborts import processing at the header. Keep every other failure fatal,
    # including an unsuccessful command that also printed a collision diagnostic.
    path = "|".join(map(re.escape, {str(source), source.as_posix()}))
    pattern = re.compile(
        rf"(?:{path}):1:0: error: import \S+ failed, environment already contains '.+' from \S+"
    )
    lines = output.decode("utf-8", errors="replace").strip().splitlines()
    return bool(lines) and all(pattern.fullmatch(line) for line in lines)


def batch_basis(plugin: str) -> str | None:
    context = os.environ.get("FIDELITY_CACHE_CONTEXT", "")
    if not re.fullmatch(r"[a-f0-9]{64}", context):
        return None
    try:
        plugin_path = (ROOT / plugin).resolve()
        with plugin_path.open("rb") as stream:
            digest = hashlib.file_digest(stream, "sha256").hexdigest()
    except OSError:
        return None
    return json.dumps([context, str(plugin_path), digest])


@dataclass
class AuditReuse:
    previous: dict[Modules, dict]
    basis: str | None
    module_key: Callable[[str], str | None]
    completed: list[dict] = field(default_factory=list)
    hits: int = 0
    misses: int = 0

    def key(self, modules: Modules, source: str) -> str | None:
        if self.basis is None:
            return None
        keys = [self.module_key(module) for module in (*modules, AUDITOR)]
        if any(key is None for key in keys):
            return None
        return hashlib.sha256(json.dumps([self.basis, source, keys]).encode()).hexdigest()

    def report(self, modules: Modules, key: str | None) -> bytes | None:
        batch = self.previous.get(modules, {})
        if key is None or batch.get("input") != key:
            return None
        try:
            return base64.b64decode(batch["report"], validate=True) or None
        except (KeyError, ValueError, TypeError):
            return None

    def remember(self, modules: Modules, key: str | None, report: bytes) -> None:
        batch: dict = {"modules": list(modules)}
        if key is not None and report:
            batch.update(input=key, report=base64.b64encode(report).decode("ascii"))
        self.completed.append(batch)


def run_audit(package: str, modules: Modules, output_dir: Path, label: str, plugin: str,
              reuse: AuditReuse | None = None) -> bool:
    # Legacy imports load private definitions throughout the imported module graph.
    command = f"#operator_fidelity with_proofs in {package}"
    if package != "Mathlib":
        command += " with_mathlib_support"
    contents = "\n".join([
        *(f"import {module}" for module in modules),
        f"import {AUDITOR}",
        "",
        "set_option maxHeartbeats 0",
        command,
        "",
    ])
    if reuse is not None and package in TEST_PACKAGES:
        # A group keeps its report path even when another group is added or deleted.
        digest = hashlib.sha256(contents.encode()).hexdigest()[:16]
        label = f"{package}-batch-{digest}"
    source = output_dir / f"{label}.lean"
    log = output_dir / f"{label}.log"
    atomic_write(source, contents.encode())
    key = reuse.key(modules, contents) if reuse is not None else None
    if reuse is not None:
        report = reuse.report(modules, key)
        if report is not None:
            atomic_write(log, report)
            reuse.remember(modules, key, report)
            reuse.hits += 1
            print(f"{label}: {len(modules)} imports, cached success. {log}", flush=True)
            return True
        reuse.misses += 1

    result = subprocess.run(
        ["lake", "env", "lean", f"--plugin={plugin}", str(source)], cwd=ROOT,
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, check=False,
    )
    atomic_write(log, result.stdout)
    print(f"{label}: {len(modules)} imports, exit {result.returncode}. {log}", flush=True)
    if result.returncode == 0:
        if reuse is not None:
            reuse.remember(modules, key, result.stdout)
        return True

    # Independent test fixtures can define the same global name. Only split on import collisions.
    if (package in TEST_PACKAGES and len(modules) > 1 and result.returncode == 1
            and is_import_collision(source, result.stdout)):
        middle = len(modules) // 2
        left = run_audit(package, modules[:middle], output_dir, f"{label}-1", plugin, reuse)
        right = run_audit(package, modules[middle:], output_dir, f"{label}-2", plugin, reuse)
        return left and right
    return False


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("packages", nargs="*", metavar="PACKAGE",
                        help=f"Audit Mathlib or {', '.join(PACKAGES)}. Default is the companions.")
    parser.add_argument("--reuse", action="store_true", help="Reuse local verification evidence.")
    args = parser.parse_args()
    for package in args.packages:
        if package != "Mathlib" and package not in PACKAGES:
            parser.error(f"unknown package: {package}")
    output_dir = ROOT / ".lake" / "operator-fidelity-packages"
    output_dir.mkdir(parents=True, exist_ok=True)

    query = subprocess.run(
        ["lake", "--json", "query", "operatorFidelityPlugin"], cwd=ROOT,
        stdout=subprocess.PIPE, text=True, encoding="utf-8", check=False,
    )
    if query.returncode:
        return query.returncode
    plugin = json.loads(query.stdout)

    local = not (os.environ.get("CI") or os.environ.get("GITHUB_ACTIONS"))
    use_cache = args.reuse and local and all(os.environ.get(name) for name in (
        "FIDELITY_CACHE_READ", "FIDELITY_CACHE_WRITE",
    ))
    if use_cache:
        from fidelity_reuse import load_cache, module_key, save_cache

        basis = batch_basis(plugin)
    elif args.reuse:
        print("No local verification cache is available. Running fresh audits.", flush=True)

    success = True
    for package in args.packages or PACKAGES:
        modules = (package,)
        if package in TEST_PACKAGES:
            candidates = (
                ".".join(path.relative_to(ROOT).with_suffix("").parts)
                for path in sorted((ROOT / package).rglob("*.lean"))
            )
            modules = tuple(module for module in candidates if module not in TEST_EXCLUSIONS)
            if not modules:
                raise SystemExit(f"No {package} source modules found.")
        if not use_cache:
            success = run_audit(package, modules, output_dir, package, plugin) and success
            continue
        cache_name = f"operator-fidelity-batches/{package}.json"
        previous = saved_batches(package, load_cache(cache_name, PARTITION_SCHEMA))
        reuse = AuditReuse(previous, basis, module_key)
        groups = plan_batches(modules, previous)
        if package in TEST_PACKAGES:
            outcome = "hit" if previous else "miss"
            print(f"{package}: partition {outcome}, {len(modules)} modules in {len(groups)} batches.",
                  flush=True)
        passed = True
        for group in groups:
            passed = run_audit(package, group, output_dir, package, plugin, reuse) and passed
        print(f"{package}: {reuse.hits} batch cache hits, {reuse.misses} misses.", flush=True)
        if passed:
            save_cache(cache_name, PARTITION_SCHEMA, {"batches": reuse.completed})
        success = passed and success
    return int(not success)


if __name__ == "__main__":
    raise SystemExit(main())
