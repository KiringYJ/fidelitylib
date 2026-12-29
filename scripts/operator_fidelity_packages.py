#!/usr/bin/env python3
"""Audit built companion modules in separate Lean environments."""

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True

from fidelity_reuse import digest, file_digest, load_cache, module_key, save_cache


ROOT = Path(__file__).resolve().parents[1]
TEST_PACKAGES = ("MathlibTest", "FidelityTest")
PACKAGES = ("Archive", "Counterexamples", *TEST_PACKAGES)
AUDITOR = "Mathlib.Tactic.Linter.OperatorFidelity"
TEST_EXCLUSIONS = {
    # Deliberate retired operations checked by the linter's negative regression fixture.
    "FidelityTest.Linter.OperatorFidelity",
    # The command-only Mathlib audit is already run by the test target.
    "FidelityTest.Linter.OperatorFidelityFull",
}


def discover(package: str) -> list[str]:
    """Test libraries use submodule globs. The other companions also have import roots."""
    sources = sorted((ROOT / package).rglob("*.lean"))
    if package not in TEST_PACKAGES:
        sources.insert(0, ROOT / f"{package}.lean")
    modules = []
    for source in sources:
        parts = source.relative_to(ROOT).with_suffix("").parts
        if not source.is_file() or any("." in part for part in parts):
            raise ValueError(f"Missing or ambiguous module source: {source}")
        name = ".".join(parts)
        if name not in TEST_EXCLUSIONS:
            modules.append(name)
    if not modules:
        raise ValueError(f"No {package} source modules found.")
    return modules


def atomic_write(path: Path, payload: bytes) -> None:
    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as stream:
        stream.write(payload)
    Path(stream.name).replace(path)


def worker_environment() -> tuple[Path, dict[str, str]]:
    """Build one native checker and obtain the Lake search paths once for all workers."""
    subprocess.run(["lake", "build", "--iofail", "operator-fidelity-module"],
                   cwd=ROOT, check=True, stdout=sys.stderr)
    binary = ROOT / ".lake/build/bin/operator-fidelity-module"
    if os.name == "nt":
        binary = binary.with_suffix(".exe")
    search = subprocess.check_output([
        "lake", "env", sys.executable, "-B", "-c",
        "import json,os; print(json.dumps({k:v for k,v in os.environ.items() "
        "if k in ('PATH','LEAN_PATH','LEAN_SYSROOT','LD_LIBRARY_PATH','DYLD_LIBRARY_PATH')}))",
    ], cwd=ROOT)
    return binary, {**os.environ, **json.loads(search), "LEAN_NUM_THREADS": "1"}


def receipt(module: str, report: str) -> tuple[int, int] | None:
    """A clean exit alone is insufficient. Require a final receipt for this exact module."""
    match = re.search(rf"(?:^|\n)Verified {re.escape(module)}: ([0-9]+) declarations, "
                      r"([0-9]+) including Mathlib support\s*\Z", report)
    if not match:
        return None
    owners, total = map(int, match.groups())
    return (owners, total) if owners <= total else None


def run_modules(modules: list[str], jobs: int, reuse: bool) -> bool:
    if not modules or len(set(modules)) != len(modules):
        raise ValueError("Empty or duplicate operator audit targets")
    output = ROOT / ".lake/operator-fidelity-packages"
    output.mkdir(parents=True, exist_ok=True)
    manifest = output / "coverage.json"
    binary, env = worker_environment()
    basis = None
    if reuse:
        auditor = module_key(AUDITOR)
        if auditor:
            basis = digest([os.environ["FIDELITY_CACHE_CONTEXT"], file_digest(binary), auditor])

    def inputs():
        # Hash shared dependencies in the producer thread, once per audit invocation.
        for name in modules:
            key = module_key(name) if basis else None
            yield name, digest([basis, name, key]) if key else None

    def audit(item):
        module, key = item
        cache_name = f"modules/{module}.json"
        log = output / f"{module}.log"
        previous = load_cache(cache_name, key) if key else None
        report = previous.get("report") if previous else None
        counts = receipt(module, report) if isinstance(report, str) else None
        hit = counts is not None
        if not hit:
            result = subprocess.run([str(binary), module], cwd=ROOT, env=env, stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT, check=False)
            report = result.stdout.decode("utf-8", errors="replace")
            counts = receipt(module, report) if result.returncode == 0 else None
        atomic_write(log, report.encode())
        if counts is None:
            print(f"{module}: audit failed or missing receipt. {log}\n{report[-2000:]}", flush=True)
            return None
        if key:
            save_cache(cache_name, key, {"report": report})
        owners, total = counts
        print(f"{module}: {'reused' if hit else 'verified'} {owners} declarations, "
              f"{total - owners} support. {log}", flush=True)
        return {"module": module, "owners": owners, "support": total - owners,
                "reused": hit, "report": log.name, "sha256": file_digest(log)}

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        results = [result for result in pool.map(audit, inputs()) if result is not None]
    if [row["module"] for row in results] != modules:
        print(f"Incomplete operator audit: {len(results)}/{len(modules)} modules.", file=sys.stderr)
        return False
    atomic_write(manifest, json.dumps(results, indent=2).encode())
    print(f"Covered {len(results)} modules, {sum(row['reused'] for row in results)} reused. {manifest}")
    return True


def audit_mathlib() -> bool:
    """Keep the explicit full-library proof report on the same scope as FidelityAudit."""
    output = ROOT / ".lake/operator-fidelity-packages"
    output.mkdir(parents=True, exist_ok=True)
    source = output / "Mathlib.lean"
    atomic_write(source, (f"import Mathlib\nimport {AUDITOR}\n\nset_option maxHeartbeats 0\n"
                          "#operator_fidelity with_proofs in Mathlib\n").encode())
    plugin = json.loads(subprocess.check_output(
        ["lake", "--json", "query", "operatorFidelityPlugin"], cwd=ROOT))
    log = output / "Mathlib.log"
    with log.open("wb") as stream:
        result = subprocess.run(["lake", "env", "lean", f"--plugin={plugin}", str(source)],
                                cwd=ROOT, stdout=stream, stderr=subprocess.STDOUT, check=False)
    print(f"Mathlib: exit {result.returncode}. {log}", flush=True)
    return result.returncode == 0


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("packages", nargs="*", metavar="PACKAGE",
                        help=f"Audit Mathlib or {', '.join(PACKAGES)}. Default is the companions.")
    parser.add_argument("--reuse", action="store_true", help="Reuse local verification evidence.")
    parser.add_argument("--jobs", type=int, help="Maximum number of concurrent module workers.")
    args = parser.parse_args()
    packages = args.packages or PACKAGES
    if not set(packages) <= {*PACKAGES, "Mathlib"} or len(set(packages)) != len(packages):
        parser.error("unknown or repeated package")
    if args.jobs is not None and args.jobs < 1:
        parser.error("--jobs must be positive")
    ci = os.environ.get("CI") or os.environ.get("GITHUB_ACTIONS")
    jobs = args.jobs or min(2 if ci else 6, max(1, (os.cpu_count() or 2) // 2))
    reuse = bool(args.reuse and not ci
                 and re.fullmatch("[0-9a-f]{64}", os.environ.get("FIDELITY_CACHE_CONTEXT", ""))
                 and os.environ.get("FIDELITY_CACHE_READ") and os.environ.get("FIDELITY_CACHE_WRITE"))
    if any(p != "Mathlib" for p in packages):
        (ROOT / ".lake/operator-fidelity-packages/coverage.json").unlink(missing_ok=True)
    if "Mathlib" in packages and not audit_mathlib():
        return 1
    modules = [m for p in packages if p != "Mathlib" for m in discover(p)]
    return int(bool(modules) and not run_modules(modules, jobs, reuse))


if __name__ == "__main__":
    sys.stdout.reconfigure(errors="backslashreplace")
    try:
        sys.exit(main())
    except (ValueError, OSError, subprocess.CalledProcessError) as exc:
        sys.exit(str(exc))
