#!/usr/bin/env python3
"""Stream a strict build and annotate located Lean diagnostics if it fails."""

from collections.abc import Iterable, Iterator
from pathlib import Path
import re
import secrets
import subprocess
import sys


LOCATION = r"(.+?\.lean):([1-9][0-9]{0,8}):([0-9]{1,9}): *"
LEVEL = r"(error|warning|info): *"
LAKE = re.compile(LEVEL + LOCATION + "(.*)")
LEAN = re.compile(LOCATION + LEVEL + "(.*)")
ANSI = re.compile(r"\x1b\[[0-9;]*m")
BOUNDARY = re.compile(
    r"[✔✖⚠ℹ]|(?:trace|info|warning|error):|Some required targets logged failures:|Build completed"
)
MAX_MESSAGE = 4096
MAX_PER_LEVEL = 10


def escape(value: str) -> str:
    return value.replace("%", "%25").replace("\r", "%0D").replace("\n", "%0A")


def annotations(lines: Iterable[str]) -> list[str]:
    """Collect a bounded sample per severity, reporting errors first."""
    groups: dict[str, list[str]] = {"error": [], "warning": [], "notice": []}
    pending: tuple[str, str] | None = None
    message = ""

    def finish() -> None:
        if pending:
            kind, prefix = pending
            if len(groups[kind]) < MAX_PER_LEVEL:
                groups[kind].append(prefix + escape(message.rstrip()))

    for raw in lines:
        line = ANSI.sub("", raw.rstrip("\r\n"))
        # Lake prefixes the location with the severity. Lean puts it after.
        if match := LAKE.fullmatch(line):
            level, path, row, column, first = match.groups()
        elif match := LEAN.fullmatch(line):
            path, row, column, level, first = match.groups()
        else:
            if pending and BOUNDARY.match(line):
                finish()
                pending = None
            elif pending and len(message) < MAX_MESSAGE:
                message = (message + "\n" + line)[:MAX_MESSAGE]
            continue

        finish()
        file = Path(path)
        if file.is_absolute() and file.is_relative_to(Path.cwd()):
            file = file.relative_to(Path.cwd())
        filename = escape(file.as_posix()).replace(":", "%3A").replace(",", "%2C")
        kind = "notice" if level == "info" else level
        # Lean reports zero-based columns, Actions uses one-based columns.
        pending = kind, f"::{kind} file={filename},line={row},col={int(column) + 1}::"
        message = first[:MAX_MESSAGE]
    finish()
    return [command for group in groups.values() for command in group]


def stream_log(output: Iterable[bytes]) -> Iterator[str]:
    """Keep raw build output visible without interpreting it as runner commands."""
    token = secrets.token_hex(24)
    print(f"::stop-commands::{token}", flush=True)
    raw = b"\n"
    try:
        for raw in output:
            sys.stdout.buffer.write(raw)
            sys.stdout.buffer.flush()
            yield raw.decode("utf-8", errors="replace")
    finally:
        if not raw.endswith(b"\n"):
            print()
        print(f"::{token}::", flush=True)


def main(command: list[str]) -> int:
    with subprocess.Popen(command, stdout=subprocess.PIPE, stderr=subprocess.STDOUT) as process:
        assert process.stdout is not None
        commands = annotations(stream_log(process.stdout))
        status = process.wait()
    if status:
        for annotation in commands:
            sys.stdout.buffer.write((annotation + "\n").encode("utf-8"))
    return status if status >= 0 else 128 - status


if __name__ == "__main__":
    if len(sys.argv) < 2:
        sys.exit("Usage: fidelity_build_annotations.py COMMAND [ARG ...]")
    sys.exit(main(sys.argv[1:]))
