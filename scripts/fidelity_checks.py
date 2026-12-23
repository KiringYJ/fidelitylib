#!/usr/bin/env python3
"""Select local Fidelity migration checks and run their scoped Lean commands."""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from operator_fidelity_packages import TEST_EXCLUSIONS
from priority_independence_audit import CERTIFIED, FIRST_WAVE


ROOT = Path(__file__).resolve().parents[1]
LAKE = ["lake", "--no-cache"]
PYTHON = [sys.executable, "-B"]
SCOPED = [*PYTHON, "scripts/fidelity_checks.py"]
PRIORITY = [*PYTHON, "scripts/priority_independence_audit.py"]
MODULE_NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*")
Step = tuple[str, list[str]]


def module_name(source: str) -> str:
    """Normalize a Lean source path or accept a dotted module name."""
    module = source.replace("\\", "/")
    if module.endswith(".lean"):
        module = module.removesuffix(".lean").replace("/", ".")
    if not MODULE_NAME.fullmatch(module):
        raise ValueError(f"Invalid Lean module or source path: {source}")
    return module


def check_steps(changed: list[str], consumers: list[str]) -> list[Step]:
    """Plan early semantic checks and then elaborate the selected consumers."""
    modules = list(dict.fromkeys(map(module_name, changed)))
    consumers = list(dict.fromkeys(map(module_name, consumers)))
    steps: list[Step] = []
    if modules:
        steps.append(("build-changed", [*LAKE, "build", "--iofail", *modules]))
        audited = [module for module in modules if module not in TEST_EXCLUSIONS]
        if audited:
            steps.append(("operator-fidelity", [*SCOPED, "operator-fidelity", *audited]))
        paths = [module.replace(".", "/") + ".lean" for module in modules]
        for label, selected, flags in (
            ("priority-certified", [path for path in paths if path in CERTIFIED], []),
            ("priority-in-progress", [
                path for path in paths if path in FIRST_WAVE and path not in CERTIFIED
            ], ["--report-only"]),
        ):
            if selected:
                scope = [argument for path in selected for argument in ("--path", path)]
                steps.append((label, [*PRIORITY, *flags, *scope]))

    remaining_consumers = [module for module in consumers if module not in modules]
    if remaining_consumers:
        steps.append(("build-consumers", [*LAKE, "build", "--iofail", *remaining_consumers]))
    if modules:
        steps.extend([
            ("environment-lint", [*SCOPED, "environment-lint", *modules]),
            ("text-lint", [*LAKE, "--iofail", "exe", "lint-style", *modules]),
        ])
    return steps


def suite(pattern: str) -> list[str]:
    return [*PYTHON, "-m", "unittest", "discover", "-s", "scripts", "-p", pattern]


def verify_steps() -> list[Step]:
    """Plan Fidelity CI's regular checks against the current local source."""
    return [
        ("diff-check", ["git", "diff", "--check"]),
        ("staged-diff-check", ["git", "diff", "--cached", "--check"]),
        ("workflow-policy", [*PYTHON, "scripts/check_fidelity_workflows.py"]),
        ("fidelity-tool-tests", suite("test_fidelity_*.py")),
        ("priority-gate-tests", suite("test_priority_independence_gate.py")),
        ("archive-import-tests", [*LAKE, "env", *PYTHON, "scripts/test_archive_imports.py"]),
        ("archive-imports", [*LAKE, "env", "lean", "--run", "scripts/check_archive_imports.lean"]),
        ("generated-imports", [*LAKE, "--iofail", "exe", "mk_all", "--check"]),
        ("build-mathlib", [*LAKE, "build", "--iofail"]),
        ("build-libraries", [
            *LAKE, "build", "--iofail", "MathlibTest", "FidelityTest", "Archive", "Counterexamples",
            "Wanted", "Cache", "docs", "FidelityAudit",
        ]),
        ("proof-admission", [
            *LAKE, "env", "lean", "-DwarningAsError=true", "scripts/check_proof_status.lean",
        ]),
        ("build-tools", [
            *LAKE, "build", "--iofail", "autolabel", "cache-test", "check-yaml",
            "check_title_labels", "nightly-testing-checklist",
        ]),
        ("companion-operator-fidelity", [*PYTHON, "scripts/operator_fidelity_packages.py"]),
        ("uniform-convergence", [
            *LAKE, "lean", "FidelityTest/Topology/UniformConvergenceFamilies.lean",
            "--", "-DwarningAsError=true",
        ]),
        ("priority-capture-tests", suite("test_priority_independence_capture.py")),
        ("priority-invocation-tests", suite("test_priority_independence_invocations.py")),
        ("priority-certified", [*PRIORITY, "--certified"]),
        ("priority-in-progress", [*PRIORITY, "--in-progress", "--report-only"]),
        ("test", [*LAKE, "test"]),
        ("environment-lint", [*LAKE, "lint"]),
        ("text-lint", [*LAKE, "--iofail", "exe", "lint-style"]),
    ]


def scoped_source(check: str, module: str) -> str:
    # Legacy imports load both public and private declarations.
    if check == "operator-fidelity":
        dependency = "Mathlib.Tactic.Linter.OperatorFidelity"
        command = f"#operator_fidelity with_proofs in {module}"
    else:
        dependency = "Batteries.Tactic.Lint"
        command = f"#lint in {module}"
    return (
        f"import {module}\nimport {dependency}\n\n"
        f"set_option maxHeartbeats 0\n{command}\n"
    )


def run_scoped(check: str, modules: list[str]) -> int:
    plugin_arg: list[str] = []
    if check == "operator-fidelity":
        query = subprocess.run(
            [*LAKE, "--json", "query", "operatorFidelityPlugin"],
            cwd=ROOT, stdout=subprocess.PIPE, text=True, encoding="utf-8",
        )
        if query.returncode:
            return query.returncode
        plugin_arg = [f"--plugin={json.loads(query.stdout)}"]

    output_dir = ROOT / ".lake" / "fidelity-dev"
    output_dir.mkdir(parents=True, exist_ok=True)
    # Separate legacy import environments avoid declaration collisions between test modules.
    with tempfile.TemporaryDirectory(prefix=f"{check}-", dir=output_dir) as directory:
        for index, module in enumerate(modules):
            print(f"{check}: {module}", flush=True)
            source = Path(directory) / f"Check{index}.lean"
            source.write_text(scoped_source(check, module), encoding="utf-8")
            result = subprocess.run(
                [*LAKE, "env", "lean", "-DwarningAsError=true", *plugin_arg, str(source)],
                cwd=ROOT,
            )
            if result.returncode:
                return result.returncode
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("check", choices=("operator-fidelity", "environment-lint"))
    parser.add_argument("modules", type=module_name, nargs="+")
    args = parser.parse_args()
    return run_scoped(args.check, args.modules)


if __name__ == "__main__":
    raise SystemExit(main())
