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
from fidelity_impact import plan


ROOT = Path(__file__).resolve().parents[1]
STATE = Path(".lake/fidelity-dev")
OPERATIONS = ("check", "build", "verify")


def fingerprint() -> str:
    """Compare checkout inputs, including untracked sources, without writing the index."""
    def git(*args):
        return subprocess.check_output(["git", *args])

    digest = hashlib.sha256(git("rev-parse", "HEAD"))
    digest.update(git("ls-files", "--stage", "-z"))
    # Git's content filters can hide changes to the bytes that Lean actually reads.
    files = git("ls-files", "-z", "--cached", "--others", "--exclude-standard")
    for raw in files.split(b"\0"):
        if not raw:
            continue
        path = Path(os.fsdecode(raw))
        digest.update(raw + b"\0")
        try:
            with path.open("rb") as stream:
                content = hashlib.sha256()
                for block in iter(lambda: stream.read(1024 * 1024), b""):
                    content.update(block)
                digest.update(b"file" + content.digest())
        except FileNotFoundError:
            digest.update(b"deleted")
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_NUM_THREADS", "ELAN_TOOLCHAIN", "LAKE_HOME"):
        digest.update(os.fsencode(key + "=" + os.environ.get(key, "")) + b"\0")
    return digest.hexdigest()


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


def save(record):
    path = STATE / (record["operation"] + ".json")
    temp = path.with_suffix(".tmp")
    temp.write_text(json.dumps(record), encoding="utf-8")
    temp.replace(path)


def read(operation):
    paths = [STATE / f"{name}.json" for name in OPERATIONS if not operation or name == operation]
    records = [json.loads(p.read_text(encoding="utf-8")) for p in paths if p.exists()]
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
    record["stale"] = record["state"] == "stale" or record["inputs"] != fingerprint()
    if record["stale"] and record["state"] == "passed":
        record["state"] = "stale"
    if args.json:
        print(json.dumps(record))
    else:
        print(record["operation"], record["state"], "(inputs changed)" if record["stale"] else "")
        print("Completed:", ", ".join(record["completed"]) or "-")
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


def execute(command, output, background):
    with subprocess.Popen(command, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                          env={**os.environ, "LAKE_NO_CACHE": "true", "PYTHONUTF8": "1"}) as child:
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
        record = dict(operation=args.command, id=token,
                      started=time.time(), state="running", inputs=fingerprint(),
                      log=log.as_posix(), completed=[], remaining=["planning"],
                      modules=getattr(args, "modules", []))
        with log.open("wb", buffering=0) as output:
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
                    code = execute(command, output, args.worker)
                    if code:
                        record.update(state="failed", exit_code=code)
                        return code
                    record["completed"].append(record["remaining"].pop(0))
                if record["inputs"] != fingerprint():
                    record.update(state="stale", exit_code=2)
                    print("Inputs changed during the run. Repeat for final evidence.", file=sys.stderr)
                    return 2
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
