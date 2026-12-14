"""Local, advisory downstream planning for Lean migrations."""

from __future__ import annotations

import os
from pathlib import Path, PurePosixPath
import subprocess

from dag_traversal import DAG, ModuleInfo, _parse_all_imports


SOURCE_ROOTS = frozenset({
    "Mathlib", "MathlibTest", "FidelityTest", "FidelityAudit", "Archive",
    "Counterexamples", "Wanted", "Cache", "docs",
})
UMBRELLAS = frozenset({"Mathlib", "Archive", "Counterexamples", "Wanted", "docs"})
BROAD_FILES = frozenset({
    "lakefile.lean", "lakefile.toml", "lake-manifest.json", "lean-toolchain",
})


def _git(root: Path, *args: str) -> bytes:
    proc = subprocess.run(["git", *args], cwd=root, capture_output=True)
    if proc.returncode:
        raise RuntimeError(proc.stderr.decode(errors="replace").strip())
    return proc.stdout


def _paths(output: bytes) -> set[str]:
    return {os.fsdecode(part) for part in output.split(b"\0") if part}


def _module(path: str) -> str | None:
    source = PurePosixPath(path)
    if source.suffix != ".lean":
        return None
    parts = source.with_suffix("").parts
    if parts[0] in SOURCE_ROOTS:
        return ".".join(parts)
    return None


def _changed_paths(root: Path, base: str, untracked: set[str]) -> set[str]:
    revision = _git(root, "rev-parse", "--verify", "--end-of-options", f"{base}^{{commit}}")
    # Disabling rename detection keeps both endpoint paths and requires no blob comparison.
    diff_args = ("diff", "--name-only", "--no-renames", "-z")
    staged = _paths(_git(root, *diff_args, "--cached", revision.decode().strip(), "--"))
    unstaged = _paths(_git(root, *diff_args, "--"))
    return staged | unstaged | untracked


def _import_dag(root: Path, sources: dict[str, Path], seeds: set[str]) -> DAG:
    imports = _parse_all_imports(list(sources.values()), root, strict=True) if sources else {}

    modules = {name: ModuleInfo(name, path, imports[path]) for name, path in sources.items()}
    # Keep removed modules as vertices so imports of a deleted or renamed file still count.
    for name in seeds - modules.keys():
        modules[name] = ModuleInfo(name, Path(*name.split(".")).with_suffix(".lean"))
    for name, info in modules.items():
        for imported in set(info.imports) - {name}:
            if imported in modules:
                modules[imported].importers.append(name)
    return DAG(modules, root)


def _select_consumers(
    dag: DAG, seeds: set[str], affected: set[str], direct: set[str], limit: int,
) -> list[str]:
    # A test importing the umbrella can otherwise trigger a full Mathlib build.
    candidates = affected - UMBRELLAS - dag.forward_cone({"Mathlib"})
    uncovered = set(seeds)
    selected: list[str] = []
    while candidates and len(selected) < limit:
        def rank(name: str) -> tuple[bool, int, int, int, str]:
            info = dag.modules[name]
            imported = set(info.imports)
            return (
                name not in direct,
                -len(imported & uncovered),
                -len(imported & seeds),
                -len(info.importers),
                name,
            )

        name = min(candidates, key=rank)
        selected.append(name)
        candidates.remove(name)
        uncovered.difference_update(dag.modules[name].imports)
    return selected


def _plan(root: Path, base: str, modules: list[str], limit: int) -> dict:
    if limit < 0:
        raise ValueError("consumer limit must be nonnegative")
    untracked = _paths(_git(root, "ls-files", "--others", "--exclude-standard", "-z"))
    paths = set() if modules else _changed_paths(root, base, untracked)
    seeds = set(modules) if modules else {
        name for path in paths if (name := _module(path)) is not None
    }
    broad_paths = sorted(
        path for path in paths
        if path in BROAD_FILES or path.startswith(".github/workflows/")
        or ("/" not in path and _module(path) is not None)
    )

    sources = {}
    if seeds:
        tracked = _paths(_git(root, "ls-files", "--cached", "-z"))
        for path in sorted(tracked | untracked):
            if (name := _module(path)) is not None and (root / path).is_file():
                sources[name] = Path(path)

    dag = _import_dag(root, sources, seeds)
    affected = dag.forward_cone(seeds) - seeds
    direct = {user for seed in seeds for user in dag.modules[seed].importers} - seeds
    return {
        "base": base if not modules else None,
        "paths": sorted(paths),
        "broad": bool(broad_paths or seeds & UMBRELLAS),
        "broad_paths": broad_paths,
        "changed": sorted(seeds),
        "missing": sorted(seeds - sources.keys()),
        "direct": sorted(direct),
        "direct_count": len(direct),
        "affected": sorted(affected),
        "affected_count": len(affected),
        "consumers": _select_consumers(dag, seeds, affected, direct, limit),
    }


def plan(base: str, modules: list[str], limit: int) -> dict:
    """Plan from explicit module names or from Git changes in this checkout."""
    return _plan(Path(__file__).resolve().parent.parent, base, modules, limit)
