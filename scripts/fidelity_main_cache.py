#!/usr/bin/env python3
"""Seed the local Mathlib cache from a successful Fidelity main push."""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
from shutil import copyfileobj
import subprocess
import sys
from tempfile import TemporaryDirectory
from zipfile import BadZipFile, ZipFile


REPOSITORY = "KiringYJ/fidelitylib"
REPOSITORY_ID = 1008669652
WORKFLOW = ".github/workflows/fidelity-ci.yml"
PROJECT = Path(__file__).resolve().parents[1]
LTAR_NAME = re.compile(r"[0-9a-f]{16}\.ltar")


def artifact_name(project: Path) -> str:
    """Match the root inputs used by Cache.Hashing, independent of Git's line endings."""
    inputs = ("lakefile.lean", "lean-toolchain", "lake-manifest.json")
    digests = []
    for name in inputs:
        contents = (project / name).read_bytes().replace(b"\r\n", b"\n")
        digests.append(sha256(contents).digest())
    return "fidelity-main-cache-v1-" + sha256(b"".join(digests)).hexdigest()


def github_api(endpoint: str) -> list[str]:
    return ["gh", "api", "--hostname", "github.com", f"repos/{REPOSITORY}/{endpoint}"]


def github_json(endpoint: str) -> dict:
    return json.loads(subprocess.check_output(github_api(endpoint)))


def select_snapshot(name: str, revision: str) -> dict | None:
    artifacts = github_json(f"actions/artifacts?name={name}&per_page=100")["artifacts"]
    candidates = [
        artifact for artifact in artifacts
        if artifact["name"] == name and not artifact["expired"]
        and (artifact.get("workflow_run") or {}).get("head_branch") == "main"
    ]
    candidates.sort(key=lambda artifact: (
        artifact["workflow_run"]["head_sha"] == revision, artifact["created_at"]
    ), reverse=True)
    for artifact in candidates:
        run_id = int(artifact["workflow_run"]["id"])
        run = github_json(f"actions/runs/{run_id}")
        if (
            run["path"] == WORKFLOW and run["event"] == "push"
            and run["head_branch"] == "main" and run["conclusion"] == "success"
            and run["head_sha"] == artifact["workflow_run"]["head_sha"]
            and (run.get("head_repository") or {}).get("id") == REPOSITORY_ID
        ):
            return artifact
    return None


def cache_directory() -> Path:
    """Use the same location as Cache.IO.CACHEDIR."""
    if "MATHLIB_CACHE_DIR" in os.environ:
        return Path(os.environ["MATHLIB_CACHE_DIR"])
    if "XDG_CACHE_HOME" in os.environ:
        return Path(os.environ["XDG_CACHE_HOME"]) / "mathlib"
    home = os.environ.get("HOME")
    if os.name == "nt":
        drive, path = os.environ.get("HOMEDRIVE"), os.environ.get("HOMEPATH")
        home = drive + path if drive is not None and path is not None else None
    return Path(home) / ".cache" / "mathlib" if home is not None else Path(".cache")


def seed_snapshot(cache: Path, name: str, artifact_id: int) -> None:
    cache.mkdir(parents=True, exist_ok=True)
    marker = cache / f"{name}.txt"
    if marker.is_file():
        recorded_id, *files = marker.read_text(encoding="ascii").splitlines() or [""]
        if recorded_id == str(artifact_id) and files and all(
            LTAR_NAME.fullmatch(file) and (cache / file).is_file() for file in files
        ):
            print("Trusted main cache snapshot is already available locally.", flush=True)
            return

    with TemporaryDirectory(prefix="fidelity-main-", dir=cache) as temporary:
        staging = Path(temporary)
        archive = staging / "snapshot.zip"
        with archive.open("wb") as output:
            subprocess.run(
                github_api(f"actions/artifacts/{artifact_id}/zip"), stdout=output, check=True
            )
        with ZipFile(archive) as snapshot:
            files = snapshot.namelist()
            if not files or len(files) != len(set(files)) or not all(
                LTAR_NAME.fullmatch(file) for file in files
            ):
                raise ValueError("unexpected file list in the trusted main snapshot")
            for file in files:
                if not (cache / file).is_file():
                    staged_file = staging / file
                    with snapshot.open(file) as source, staged_file.open("wb") as target:
                        copyfileobj(source, target)
                    staged_file.replace(cache / file)
        staged_marker = staging / "complete"
        staged_marker.write_text("\n".join([str(artifact_id), *files]) + "\n", encoding="ascii")
        staged_marker.replace(marker)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("modules", nargs="*", help="optional modules or paths to pass to cache get")
    parser.add_argument("--artifact-name", action="store_true", help="print the CI artifact name")
    parser.add_argument("--seed-only", action="store_true", help="download a snapshot without running Lake")
    args = parser.parse_args()
    name = artifact_name(PROJECT)
    if args.artifact_name:
        print(name)
        return 0

    try:
        revision = subprocess.check_output(
            ["git", "-C", str(PROJECT), "rev-parse", "HEAD"], text=True
        ).strip()
        artifact = select_snapshot(name, revision)
        if artifact is None:
            print("No compatible trusted main snapshot is available.", file=sys.stderr)
        else:
            sha = artifact["workflow_run"]["head_sha"]
            print(f"Using trusted main cache from {sha}.", flush=True)
            seed_snapshot(cache_directory(), name, int(artifact["id"]))
    except (OSError, ValueError, BadZipFile, subprocess.CalledProcessError) as error:
        print(f"Could not seed the trusted main cache: {error}", file=sys.stderr)
    if args.seed_only:
        return 0
    fetch = ["lake", "--iofail", "exe", "cache", "get", "--cache-from=master,legacy"]
    return subprocess.call([*fetch, *args.modules])


if __name__ == "__main__":
    sys.exit(main())
