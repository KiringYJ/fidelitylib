"""Content-bound reuse for local verification after Lake checks its build graph."""

from __future__ import annotations

from functools import cache
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

from priority_independence_audit import AUDIT_INPUTS

ROOT = Path(__file__).resolve().parents[1]
CACHE = ROOT / ".lake/fidelity-dev/reuse"
LIB = ROOT / ".lake/build/lib/lean"


def digest(data) -> str:
    return hashlib.sha256(json.dumps(data, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def cache_path(name: str, *, write: bool = False) -> Path:
    base = os.environ["FIDELITY_CACHE_WRITE" if write else "FIDELITY_CACHE_READ"]
    return Path(base) / name


def load_cache(name: str, key: str) -> dict | None:
    return _read(cache_path(name), key)


def _read(path: Path, key: str) -> dict | None:
    try:
        entry = json.loads(path.read_bytes())
        payload = entry["payload"]
        if isinstance(payload, dict) and entry["checksum"] == digest([key, payload]):
            return payload
    except (OSError, ValueError, TypeError, KeyError, RecursionError):
        pass
    return None


def save_cache(name: str, key: str, payload: dict) -> None:
    _write(cache_path(name, write=True), key, payload)


def _write(path: Path, key: str, payload: dict) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile("w", dir=path.parent, delete=False, encoding="utf-8") as out:
        json.dump({"checksum": digest([key, payload]), "payload": payload}, out)
    Path(out.name).replace(path)


def file_digest(path: Path) -> str:
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def command_inputs() -> dict:
    """Terminal launchers can add a different empty PATH directory for every process."""
    tools = {}
    for name in ("lean", "lake", "leanc", "git", "gh", "python", "python3"):
        path = shutil.which(name)
        tools[name] = (path, file_digest(Path(path))) if path else None
    return tools


def context(excluded: set[str]) -> str:
    """Bind tools and non-module inputs. Never persist environment values."""
    def output(*args):
        return subprocess.check_output(args, cwd=ROOT).strip()

    if os.environ.get("LEAN_PATH") or os.environ.get("LEAN_SRC_PATH"):
        raise ValueError("external Lean search paths are not covered")
    env = {k: v for k, v in os.environ.items() if k.startswith(("LEAN", "LAKE", "ELAN", "PYTHON"))
           or k in ("LANG", "LC_ALL", "GIT_CONFIG_GLOBAL", "GIT_CONFIG_SYSTEM")}
    prefix = Path(os.fsdecode(output("lean", "--print-prefix")))
    binaries = [prefix / "bin" / (name + (".exe" if os.name == "nt" else ""))
                for name in ("lean", "lake")]
    libdir = prefix / ("bin" if os.name == "nt" else "lib/lean")
    binaries.extend(libdir.glob("*shared*.*"))
    binaries.extend(p for p in (prefix / "lib/lean").rglob("*")
                    if p.name.endswith((".olean", ".olean.private", ".olean.server", ".ir", ".ir.sig")))
    tools = [str(ROOT), sys.version, sys.executable, env, command_inputs(), os.fsdecode(output("lean", "--version")),
             os.fsdecode(output("lake", "--version")), os.fsdecode(output("git", "--version"))]
    paths = set(binaries)
    # Include ignored checkouts, including local changes, independently of the root Git index.
    manifest = json.loads((ROOT / "lake-manifest.json").read_bytes())
    for package in manifest["packages"]:
        if package["type"] != "git":
            raise ValueError("unsupported Lake dependency layout")
        directory = ROOT / manifest["packagesDir"] / package["name"]
        if not (directory / ".git").exists():
            raise ValueError("missing Lake dependency checkout")
        tools.append(os.fsdecode(output("git", "-C", directory, "rev-parse", "HEAD")))
        names = output("git", "-C", directory, "ls-files", "--cached", "--others",
                       "--exclude-standard", "-z")
        paths.update(directory / os.fsdecode(name) for name in names.split(b"\0") if name)
    names = output("git", "ls-files", "--cached", "--others", "--exclude-standard", "-z")
    for raw in names.split(b"\0"):
        if not raw:
            continue
        path = Path(os.fsdecode(raw))
        if path.as_posix() in excluded:
            continue
        if path.suffix != ".lean" or path.parts[0] in ("scripts", ".github") or path.name == "lakefile.lean":
            paths.add(ROOT / path)
    return digest([tools, input_files(paths)])


def input_files(paths: set[Path]) -> list[tuple[str, str | None]]:
    """Git still lists tracked deletions before staging. Distinguish them from empty files."""
    files = []
    for path in sorted(paths, key=str):
        try:
            checksum = file_digest(path)
        except FileNotFoundError:
            checksum = None
        files.append((str(path), checksum))
    return files


@cache
def _artifact(olean: str) -> str:
    """Legacy imports can see private declarations even for public-only source imports."""
    base = Path(olean)
    if base.suffix != ".olean" or not base.is_absolute() or not base.is_relative_to(ROOT):
        raise ValueError("unexpected Lean artifact")
    paths = [base]
    if base.is_relative_to(LIB):
        paths.append(ROOT / base.relative_to(LIB).with_suffix(".lean"))
    for suffix in (".olean.server", ".olean.private", ".ir", ".ir.sig"):
        part = base.with_suffix(suffix)
        if part.is_file():
            paths.append(part)
    return digest([(str(p), file_digest(p)) for p in paths])


@cache
def module_key(module: str) -> str | None:
    """Hash the actual Lake setup, source and full import closure once per process."""
    try:
        stem = module.replace(".", "/")
        raw = (ROOT / ".lake/build/ir" / (stem + ".setup.json")).read_bytes()
        setup = json.loads(raw)
        if setup["name"] != module or setup["plugins"] or setup["dynlibs"]:
            return None
        parts = [_artifact(str(LIB / (stem + ".olean")))]
        for components in setup["importArts"].values():
            parts.append(_artifact(components[0][0]))
        return digest([hashlib.sha256(raw).hexdigest(), parts])
    except (OSError, ValueError, IndexError, KeyError, TypeError, AttributeError):
        return None


# Additional local Lake modules opened by the regression suites. The shared context
# already covers their scripts, compiler, collector source and dependency checkouts.
COLLECTOR = tuple(p[:-5].replace("/", ".") for p in AUDIT_INPUTS if p.startswith("Mathlib/"))
STEP_MODULES = {
    "fidelity-tool-tests": (),
    "priority-gate-tests": (),
    "priority-capture-tests": (*COLLECTOR, "Mathlib.Algebra.Algebra.Defs",
        "Mathlib.Data.Fintype.Basic", "Mathlib.Algebra.GroupWithZero.Defs",
        "Mathlib.Algebra.Group.Pi.Basic", "FidelityTest.Elab.PriorityIndependentPostponed",
        "FidelityTest.Elab.HistoricalRationalCast", "FidelityTest.Elab.PriorityIndependent"),
    "priority-invocation-tests": COLLECTOR,
    "uniform-convergence": ("FidelityTest.Topology.UniformConvergenceFamilies",),
    "environment-lint": ("Mathlib", "FidelityTest.Linter.OperatorFidelityFull"),
}
AUDITS = {"companion-operator-fidelity", "priority-certified", "priority-in-progress"}


class Verification:
    """A single locked run. Publish completed steps only after checking final inputs."""

    def __init__(self, token: str, basis: str, fresh: bool):
        _artifact.cache_clear()
        module_key.cache_clear()
        self.token = token
        self.basis = basis
        self.fresh = fresh
        self.pending: list[Path] = []

    def run(self, label, command, execute, record, output):
        if label not in STEP_MODULES and label not in AUDITS:
            return execute(command)

        base = CACHE / label
        base.mkdir(parents=True, exist_ok=True)
        pointer = base / "current"
        previous = pointer.read_bytes() if pointer.is_file() else b""
        old = None if self.fresh or not re.fullmatch(rb"[a-f0-9]{32}", previous) else previous.decode()
        basis = digest([self.basis, label, command])
        if label in AUDITS:
            pointer.unlink(missing_ok=True)
            env = {"FIDELITY_CACHE_READ": str(base / (old or "empty")),
                   "FIDELITY_CACHE_WRITE": str(base / self.token),
                   "FIDELITY_CACHE_CONTEXT": basis}
            code = execute([*command, "--reuse"], env)
        else:
            inputs = [module_key(m) for m in STEP_MODULES[label]]
            if label == "environment-lint":
                runner = ROOT / ".lake/packages/batteries/.lake/build/bin/runLinter"
                if os.name == "nt":
                    runner = runner.with_suffix(".exe")
                inputs.append(file_digest(runner) if runner.is_file() else None)
                plugins = sorted((ROOT / ".lake/build/operator-fidelity-native").glob("*.*"))
                inputs.append(digest([file_digest(p) for p in plugins if p.is_file()]) if plugins else None)
            key = digest([basis, inputs])
            name = "pass.json"
            if old and None not in inputs and _read(base / old / name, key) == {"run": old}:
                record["reused"][label] = old
                output.write(f"Reused {label} from {old}\n".encode())
                return 0
            # Do not resurrect a superseded pass after a failed or interrupted refresh.
            pointer.unlink(missing_ok=True)
            code = execute(command)
            if code == 0 and None not in inputs:
                _write(base / self.token / name, key, {"run": self.token})
        if code == 0 and (base / self.token).is_dir():
            self.pending.append(pointer)
        return code

    def publish(self):
        for pointer in self.pending:
            temp = pointer.with_suffix(".tmp")
            temp.write_text(self.token, encoding="ascii")
            temp.replace(pointer)
