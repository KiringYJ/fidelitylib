#!/usr/bin/env python3
"""Plan, run and inspect incremental Fidelity work in one checkout."""

import argparse
from contextlib import contextmanager
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time
import uuid

sys.dont_write_bytecode = True

from fidelity_build_annotations import ANSI, LAKE, LEAN
from fidelity_checks import check_steps, module_name, verify_steps
from fidelity_impact import BROAD_FILES, _changed_paths, _module, plan


ROOT = Path(__file__).resolve().parents[1]
STATE = Path(".lake/fidelity-dev")
OPERATIONS = ("check", "build", "verify")
SCHEMA_VERSION = 3
# Only root documents outside the build and audit inputs. In particular, lint-style
# reads scripts/README.md and checks all top-level entries in scripts/.
POLICY_DOCS = {"AGENTS.md", "AI_AGENT_GUIDE.md", "CHANGELOG.md", "FORK_DESIGN.md", "SOURCES.md"}


def snapshot(record: dict) -> tuple[str, dict[str, str]]:
    """Return the effective inputs and, separately, the revision and index provenance."""
    def git(*args):
        return subprocess.check_output(["git", *args])

    head = git("rev-parse", "HEAD").decode().strip()
    index = git("ls-files", "--stage", "-z")
    provenance = {"head": head, "index": hashlib.sha256(index).hexdigest()}
    digest = hashlib.sha256()
    scope = {key: record[key] for key in ("operation", "modules", "base", "limit")}
    if record["operation"] == "check" and not record["modules"]:
        # The impact planner uses the union of staged and unstaged changes.
        # Untracked inputs are already represented separately below.
        paths = _changed_paths(ROOT, record["base"], set())
        scope["changes"] = sorted(
            path for path in paths
            if _module(path) or path in BROAD_FILES or path.startswith(".github/workflows/")
        )
    digest.update(json.dumps(scope, sort_keys=True).encode())

    def add_file(raw, kind):
        path = os.fsdecode(raw)
        if path in POLICY_DOCS:
            return
        digest.update(kind + b"\0" + raw + b"\0")
        try:
            with open(path, "rb") as stream:
                digest.update(b"file" + hashlib.file_digest(stream, "sha256").digest())
        except FileNotFoundError:
            digest.update(b"deleted")

    # Tracked membership determines the audit inventory. Git blob IDs can change
    # under staging or filters while the bytes read by Lean stay identical.
    for entry in index.split(b"\0"):
        if entry:
            meta, raw = entry.split(b"\t", 1)
            mode, _, stage = meta.split()
            add_file(raw, mode + b" " + stage)
    for raw in git("ls-files", "-z", "--others", "--exclude-standard").split(b"\0"):
        if raw:
            add_file(raw, b"untracked")
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_NUM_THREADS", "ELAN_TOOLCHAIN", "LAKE_HOME"):
        if key in os.environ:
            digest.update(os.fsencode(key + "=" + os.environ[key]) + b"\0")
    if (record["operation"] == "verify" and (ROOT / "lean-toolchain").is_file()
            and not (os.environ.get("CI") or os.environ.get("GITHUB_ACTIONS"))):
        from fidelity_reuse import context
        try:
            provenance["context"] = context(POLICY_DOCS)
            digest.update(provenance["context"].encode())
        except (OSError, ValueError, KeyError, TypeError, subprocess.CalledProcessError) as exc:
            print(f"Local reuse disabled: {exc}", file=sys.stderr)
    return digest.hexdigest(), provenance


def stale_reason(record: dict, inputs: str, *, verify: bool) -> str | None:
    if inputs != record["inputs"]:
        return "Inputs or selected scope changed."
    if verify and record["operation"] == "verify":
        # Even an otherwise irrelevant document can introduce a whitespace error.
        for command in (["git", "diff", "--check"], ["git", "diff", "--cached", "--check"]):
            result = subprocess.run(command, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if result.returncode:
                detail = result.stdout.decode(errors="replace").strip()[:1024]
                return f"{' '.join(command)} failed: {detail}"
    return None


@contextmanager
def build_lock():
    """OS releases this per-worktree lock even after a worker crashes."""
    STATE.mkdir(parents=True, exist_ok=True)
    with (STATE / "lock").open("a+b") as stream:
        try:
            if os.name == "nt":
                import msvcrt
                stream.seek(0)
                msvcrt.locking(stream.fileno(), msvcrt.LK_NBLCK, 1)
            else:
                import fcntl
                fcntl.flock(stream, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except (BlockingIOError, PermissionError):
            yield False
        else:
            yield True


def _status_io(action, *args, **kwargs):
    """Windows may briefly deny a read or atomic replace while the other is in flight."""
    for attempt in range(6):
        try:
            return action(*args, **kwargs)
        except PermissionError as exc:
            # Python's file open can report only EACCES, without a Windows error code.
            if os.name != "nt" or getattr(exc, "winerror", None) not in (None, 5, 32, 33) or attempt == 5:
                raise
            time.sleep(0.02 * (attempt + 1))


def save(record):
    path = STATE / (record["operation"] + ".json")
    temp = path.with_suffix(".tmp")
    temp.write_text(json.dumps(record), encoding="utf-8")
    _status_io(temp.replace, path)


def read(operation):
    paths = [STATE / f"{name}.json" for name in OPERATIONS if not operation or name == operation]
    records = []
    for path in paths:
        try:
            records.append(json.loads(_status_io(path.read_text, encoding="utf-8")))
        except FileNotFoundError:
            continue
    return max(records, key=lambda r: r["started"], default=None)


def progress(log):
    """Only report targets Lake actually logged. A cache hit can be silent."""
    built, failed, diagnostics = set(), set(), []
    jobs = None
    with log.open(encoding="utf-8", errors="replace") as lines:
        for line in lines:
            line = ANSI.sub("", line.rstrip())
            if match := re.match(r"([✔✖⚠ℹ]) \[(\d+/\d+)\] (\w+) (\S+)", line):
                symbol, jobs, verb, target = match.groups()
                # Lake uses the diagnostic severity for the icon, even under --iofail.
                if symbol == "✖" or verb.endswith("ing"):
                    failed.add(target)
                elif verb == "Built":
                    built.add(target)
            if LAKE.fullmatch(line) or LEAN.fullmatch(line) or line.startswith("error:"):
                diagnostics.append(line[:1024])
    return {"jobs": jobs, "built": sorted(built), "failed": sorted(failed),
            "diagnostics": diagnostics[-10:]}


def status(args):
    with build_lock() as free:
        record = read(args.operation)
        if record is None:
            print('{}' if args.json else "No recorded run.")
            return 0
        if record["state"] == "running" and (free or read(None)["id"] != record["id"]):
            record["state"] = "interrupted"
    record.update(progress(Path(record["log"])))
    targets = record.get("targets", {})
    confirmed = {name for step in record["completed"] for name in targets.get(step, [])}
    selected = {name for names in targets.values() for name in names}
    record["confirmed"] = sorted(confirmed)
    record["pending"] = sorted(selected.difference(confirmed, record["built"], record["failed"]))
    if record.get("schema_version") != SCHEMA_VERSION:
        record["stale_reason"] = "Incompatible input snapshot. Repeat the run."
    elif record["state"] != "stale":
        try:
            inputs, record["git_current"] = snapshot(record)
            record["stale_reason"] = stale_reason(record, inputs, verify=record["state"] == "passed")
        except (OSError, RuntimeError, subprocess.CalledProcessError) as error:
            record["stale_reason"] = f"Cannot confirm current inputs: {error}"
    record["stale"] = record["state"] == "stale" or bool(record.get("stale_reason"))
    if record["stale"] and record["state"] == "passed":
        record["state"] = "stale"
    if args.json:
        print(json.dumps(record))
    else:
        print(record["operation"], record["state"], record.get("stale_reason") or "")
        if "git_current" in record and record["git_current"] != record["git_start"]:
            print("Git revision or index changed since launch.")
        print("Completed:", ", ".join(record["completed"]) or "-")
        print("Reused steps:", ", ".join(record.get("reused", {})) or "-")
        print("Remaining:", ", ".join(record["remaining"]) or "-")
        print("Last Lake progress:", record["jobs"] or "-", "  Rebuilt:", len(record["built"]))
        print("Confirmed targets:", ", ".join(record["confirmed"]) or "-")
        print("Unconfirmed targets:", ", ".join(record["pending"]) or "-")
        print("Failed targets:", ", ".join(record["failed"]) or "-")
        print("Log:", record["log"])
        for line in record["diagnostics"]:
            print(line)
    return 0


def steps(args):
    if args.command == "verify":
        return verify_steps()
    if args.command == "build":
        return [("build", ["lake", "build", "--iofail", *args.modules])]
    impact = plan(args.base, args.modules, args.limit)
    changed = [m for m in impact["changed"] if m not in impact["missing"]]
    if args.modules and impact["missing"]:
        raise ValueError("Unknown module(s): " + ", ".join(impact["missing"]))
    if impact["broad"] or impact["missing"]:
        print("Root changes or missing modules. Use verify for complete coverage.", file=sys.stderr)
    if not changed and not impact["consumers"]:
        raise ValueError("No focused targets. Specify modules or use verify.")
    return check_steps(changed, impact["consumers"])


def execute(command, output, background, extra_env=None):
    with subprocess.Popen(command, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                          env={**os.environ, "LAKE_NO_CACHE": "true", "PYTHONUTF8": "1",
                               **(extra_env or {})}) as child:
        try:
            for line in child.stdout:
                output.write(line)
                if not background:
                    sys.stdout.buffer.write(line)
                    sys.stdout.buffer.flush()
            return child.wait()
        except BaseException:
            child.terminate()
            raise


def run(args):
    with build_lock() as free:
        if not free:
            raise ValueError("Another fidelity_dev run owns this checkout. Use status.")
        token = uuid.UUID(args.worker).hex if args.worker else uuid.uuid4().hex
        log = STATE / f"{args.command}-{token}.log"
        record = dict(schema_version=SCHEMA_VERSION, operation=args.command, id=token,
                      started=time.time(), state="running",
                      log=log.as_posix(), completed=[], remaining=["planning"], reused={}, seconds={},
                      base=getattr(args, "base", None), limit=getattr(args, "limit", None),
                      modules=getattr(args, "modules", []))
        record["inputs"], record["git_start"] = snapshot(record)
        reuse = None
        if basis := record["git_start"].get("context"):
            from fidelity_reuse import Verification
            reuse = Verification(token, basis, args.fresh)
        with log.open("wb", buffering=0) as output:
            def invoke(command, env=None):
                return execute(command, output, args.worker, env)

            save(record)
            try:
                commands = steps(args)
                if not commands:
                    raise ValueError("No checks selected.")
                record["targets"] = {
                    label: command[command.index("--iofail") + 1:] or ["Mathlib"]
                    for label, command in commands
                    if label.startswith("build") and "--iofail" in command
                }
                record["remaining"] = [label for label, _ in commands]
                for label, command in commands:
                    save(record)
                    output.write(f"\n--- {label} ---\n".encode())
                    if not args.worker:
                        print(f"--- {label} ---", flush=True)
                    started = time.monotonic()
                    code = (reuse.run(label, command, invoke, record, output)
                            if reuse else invoke(command))
                    record["seconds"][label] = round(time.monotonic() - started, 3)
                    if code:
                        record.update(state="failed", exit_code=code)
                        if reuse and snapshot(record)[0] == record["inputs"]:
                            reuse.publish()
                        return code
                    record["completed"].append(record["remaining"].pop(0))
                inputs, record["git_end"] = snapshot(record)
                if reason := stale_reason(record, inputs, verify=True):
                    record.update(state="stale", stale_reason=reason, exit_code=2)
                    print(reason, "Repeat for final evidence.", file=sys.stderr)
                    return 2
                if reuse:
                    reuse.publish()
                record.update(state="passed", exit_code=0)
                return 0
            except BaseException as error:
                record.update(state="interrupted" if isinstance(error, KeyboardInterrupt) else "failed")
                output.write(f"error: {error}\n".encode())
                raise
            finally:
                record["finished"] = time.time()
                save(record)


def launch(args):
    """Wait for lock acquisition and the first status record, never just report a PID."""
    token = uuid.uuid4().hex
    options = ({"creationflags": subprocess.CREATE_NO_WINDOW | subprocess.CREATE_NEW_PROCESS_GROUP}
               if os.name == "nt" else {"start_new_session": True})
    command = [sys.executable, "-B", __file__, *sys.argv[1:], "--worker", token]
    child = subprocess.Popen(command, stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL,
                             stderr=subprocess.DEVNULL, **options)
    while True:
        code = child.poll()
        record = read(args.command)
        if record and record["id"] == token:
            print(f"Started {args.command} (PID {child.pid}). Log: {record['log']}")
            return code or 0
        if code is not None:
            raise ValueError("Background startup failed. Check status or run in the foreground.")
        time.sleep(0.1)


def main():
    os.chdir(ROOT)
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)
    for name, help_text in [
        ("impact", "list affected sources and suggested consumers"),
        ("check", "check selected sources and representative consumers"),
        ("build", "run a strict Lake build (default: Mathlib)"),
        ("verify", "run the full local migration checks"),
        ("status", "inspect the latest run and its diagnostics"),
    ]:
        cmd = sub.add_parser(name, help=help_text)
        if name in ("impact", "check", "build"):
            cmd.add_argument("modules", nargs="*", type=module_name,
                             help="explicit Lean module names or repository-relative .lean paths")
        if name in ("impact", "check"):
            cmd.add_argument("--base", default="HEAD", help="compare working tree against this revision")
            cmd.add_argument("--limit", type=int, default=3, help="maximum suggested consumers")
        if name in ("impact", "status"):
            cmd.add_argument("--json", action="store_true")
        if name in OPERATIONS:
            cmd.add_argument("--background", action="store_true")
            cmd.add_argument("--worker", help=argparse.SUPPRESS)
        if name == "status":
            cmd.add_argument("--operation", choices=OPERATIONS)
        if name == "verify":
            cmd.add_argument("--fresh", action="store_true",
                             help="ignore local verification evidence and repopulate it")
    args = parser.parse_args()
    if args.command == "status":
        return status(args)
    if getattr(args, "limit", 0) < 0:
        parser.error("--limit must be nonnegative")
    if args.command == "impact":
        result = plan(args.base, args.modules, args.limit)
        if args.json:
            print(json.dumps(result))
        else:
            print("Changed:", ", ".join(result["changed"]) or "-")
            print("Missing:", ", ".join(result["missing"]) or "-")
            print("Direct consumers:", len(result["direct"]))
            print("Potential downstream modules:", len(result["affected"]))
            print("Suggested consumers:", ", ".join(result["consumers"]) or "-")
            if result["broad"]:
                print("Broad changes. Use verify for complete coverage.")
        return 0
    if args.background and not args.worker:
        return launch(args)
    return run(args)


if __name__ == "__main__":
    sys.stdout.reconfigure(errors="backslashreplace")
    try:
        sys.exit(main())
    except (OSError, ValueError, RuntimeError, subprocess.CalledProcessError) as exc:
        sys.exit(str(exc))
