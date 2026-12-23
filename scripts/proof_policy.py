#!/usr/bin/env python3
"""Check the production proof policy against the checked-in review snapshot."""

import argparse
import difflib
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
POLICY = ROOT / ".github" / "proof-policy.json"
MODULES = ("Fingerprint", "Automation", "Aesop")


def read_report(directory: Path) -> dict:
    data = json.loads((directory / "report.json").read_bytes())
    names = data["roots"]
    hashes = {name: hashlib.sha256((directory / f"root-{i}").read_bytes()).hexdigest()
              for i, name in enumerate(names)}
    dependencies = {name: sorted(roots) for name, roots in data["dependencies"]}
    if len(hashes) != len(names) or len(dependencies) != len(data["dependencies"]):
        raise ValueError("ambiguous declaration name in the audit")
    return {"roots": hashes, "dependencies": dependencies}


def collect(directory: Path) -> dict:
    # Use isolated processes so test registrations never enter the production environment.
    env = dict(os.environ, PROOF_POLICY_DIR=str(directory))
    env["LEAN_PATH"] = os.pathsep.join([str(directory), os.environ["LEAN_PATH"]])

    def lean(*args):
        subprocess.run(["lean", "-DwarningAsError=true", "-R", "scripts", *args],
                       cwd=ROOT, check=True, env=env)

    for suffix in MODULES:
        name = "ProofPolicy" + suffix
        lean("-o", directory / (name + ".olean"), f"scripts/{name}.lean")
        fixture = "test_proof_policy_" + suffix.lower()
        lean("-o", directory / (fixture + ".olean"), f"scripts/{fixture}.lean")
    lean("scripts/test_proof_policy_imports.lean")
    lean("scripts/check_proof_status.lean")
    return read_report(directory)


def check_manifest(observed: dict, update: bool) -> None:
    text = json.dumps(observed, ensure_ascii=False, indent=2, sort_keys=True) + "\n"
    if update:
        if os.environ.get("GITHUB_ACTIONS"):
            sys.exit("CI cannot update the proof policy.")
        POLICY.write_text(text, encoding="utf-8", newline="\n")
        print(f"Review {POLICY.name} before committing. Updating it does not grant approval.")
        return
    expected = POLICY.read_text(encoding="utf-8")
    if os.environ.get("GITHUB_ACTIONS"):
        sha = os.environ["GITHUB_SHA"]
        committed = subprocess.check_output(
            ["git", "show", f"{sha}:.github/proof-policy.json"], cwd=ROOT).decode()
        if expected != committed:
            sys.exit("Working proof policy differs from the tested commit.")
    if expected != text:
        sys.stderr.writelines(difflib.unified_diff(
            expected.splitlines(True), text.splitlines(True),
            fromfile="reviewed", tofile="observed", n=1))
        sys.exit("Proof policy changed. Inspect the diff and run with --update to propose it.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--update", action="store_true",
                        help="write a proposal for review after a successful audit")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(dir=ROOT / ".lake") as directory:
        observed = collect(Path(directory))
    check_manifest(observed, args.update)
    print(f"Checked {len(observed['roots'])} unproved roots and "
          f"{len(observed['dependencies'])} dependent declarations.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, subprocess.CalledProcessError) as exc:
        sys.exit(f"Proof audit failed: {exc}")
