#!/usr/bin/env python3
"""Compare two proof manifests from the trusted base checkout, before running PR code."""

import json
import os
from pathlib import Path
import subprocess
import sys

POLICY = ".github/proof-policy.json"
PROTECTED = (
    ".github/workflows/fidelity-ci.yml", ".github/workflows/fidelity-proof-check.yml",
    ".github/CODEOWNERS", "scripts/test_proof_policy_*.lean",
    "scripts/review_proof_policy.py", "scripts/proof_policy.py", "scripts/ProofPolicy*.lean",
    "scripts/check_proof_status.lean", "scripts/check_previous_declarations.lean",
    "Mathlib/Util/OpenTheorem.lean", "Mathlib/Util/ProofStatus.lean",
    "Mathlib/Util/UnresolvedDependencies.lean",
)


def compare(base: dict, candidate: dict) -> tuple[list[str], list[str]]:
    """Return review requirements and newly conditional names needing an existence check."""
    review, unknown = [], []
    for name, digest in candidate["roots"].items():
        if base["roots"].get(name) != digest:
            review.append(f"new or changed unproved statement: {name}")
    for name, roots in candidate["dependencies"].items():
        if name in base["roots"]:
            continue  # filling a gap with a conditional proof
        previous = base["dependencies"].get(name)
        if previous is None:
            unknown.append(name)
        elif added := set(roots).difference(previous):
            review.append(f"{name} now depends on {sorted(added)}")
    return sorted(review), sorted(unknown)


def approved(reviews: list[dict], owner: str, head: str) -> bool:
    decisions = [r for r in reviews if r["user"]["login"] == owner and
                 r["state"] in {"APPROVED", "CHANGES_REQUESTED", "DISMISSED"}]
    return bool(decisions and decisions[-1]["state"] == "APPROVED" and
                decisions[-1]["commit_id"] == head)


def owner_approved() -> bool:
    owner = os.environ["GITHUB_REPOSITORY_OWNER"]
    event = json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_bytes())
    if os.environ["GITHUB_EVENT_NAME"] == "push":
        return os.environ["GITHUB_ACTOR"] == owner and os.environ["GITHUB_REF"] == "refs/heads/main"
    pr = event["pull_request"]
    # An approval predating the current base does not cover a new merged environment.
    subprocess.run(["git", "merge-base", "--is-ancestor", "HEAD", pr["head"]["sha"]], check=True)
    pages = json.loads(subprocess.check_output([
        "gh", "api", "--paginate", "--slurp",
        f"repos/{os.environ['GITHUB_REPOSITORY']}/pulls/{pr['number']}/reviews?per_page=100",
    ]))
    return approved([r for page in pages for r in page], owner, pr["head"]["sha"])


def main():
    head = os.environ["GITHUB_SHA"]
    old = json.loads(Path(POLICY).read_bytes())
    new = json.loads(subprocess.check_output(["git", "show", f"{head}:{POLICY}"]))
    review, unknown = compare(old, new)
    if subprocess.check_output(["git", "diff", "--name-only", "HEAD", head, "--", *PROTECTED]):
        review.append("changes to proof-policy enforcement")
    if review:
        for reason in review:
            print("Review required:", repr(reason))
        if not owner_approved():
            sys.exit("The repository owner must approve this exact PR head. Re-run after review.")
    # The base runner never imports candidate code. Pass names as data, never as Lean source.
    if unknown:
        Path(os.environ["RUNNER_TEMP"], "conditional-names.json").write_text(
            json.dumps(unknown, ensure_ascii=False), encoding="utf-8")
        with open(os.environ["GITHUB_OUTPUT"], "a", encoding="utf-8") as stream:
            print("check_names=true", file=stream)


if __name__ == "__main__":
    main()
