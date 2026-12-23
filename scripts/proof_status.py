#!/usr/bin/env python3
"""Generate a searchable Markdown proof report for the selected Lean modules."""

import argparse
import json
import re
import subprocess
import sys

from fidelity_checks import ROOT, module_name


def query(modules: list[str]) -> list[dict]:
    imports = list(dict.fromkeys(["Mathlib.Util.ProofStatus", *modules]))
    subprocess.run(["lake", "build", "--iofail", *imports], cwd=ROOT, stdout=sys.stderr, check=True)
    source = "".join(f"import {m}\n" for m in imports)
    names = ", ".join(f"`{m}" for m in modules)
    source += f"""
set_option maxHeartbeats 0 in
run_cmd do
  let rows ← Lean.Elab.Command.liftCoreM <| Lean.proofStatusDocs #[{names}]
  IO.println rows.compress
"""
    result = subprocess.run(
        ["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
        cwd=ROOT, input=source, stdout=subprocess.PIPE, encoding="utf-8", check=True,
    )
    return json.loads(result.stdout)


def report(args: argparse.Namespace, rows: list[dict]) -> str:
    scope = ", ".join(f"`{m}`" for m in args.modules)
    lines = ["# Theorem proof status", "", f"Build snapshot for {scope}. "
             "Dependencies describe the stored proofs. Regenerate after changes.", ""]
    if args.unconditional:
        lines.extend(["## Unconditional results", ""])
    if args.depends_on:
        lines.extend([f"## Results depending on `{args.depends_on}`", ""])
    count = 0
    for row in sorted(rows, key=lambda r: (r["module"], r["name"])):
        name, status, roots = row["name"], row["status"], row["roots"]
        if args.unconditional and status != "Unconditional":
            continue
        if args.depends_on and (name == args.depends_on or
                                not any(r["name"] == args.depends_on for r in roots)):
            continue
        path = row["module"].replace(".", "/") + ".lean"
        if row["line"]:
            path += f'#L{row["line"]}'
        lines.append(f"- [`{name}`]({path}) — **{status}**")
        for root in roots:
            source = re.sub(r"([\\`*_<>{}\[\]])", r"\\\1", " ".join(root["source"].split()))
            lines.append(f'  - `{root["name"]}` ({root["kind"]}) — {source}')
        count += 1
    if not count:
        lines.append("No matching theorems in these modules.")
    return "\n".join(lines)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("modules", nargs="+", type=module_name, metavar="MODULE")
    filters = parser.add_mutually_exclusive_group()
    filters.add_argument("--unconditional", action="store_true")
    filters.add_argument("--depends-on", metavar="FULL.NAME", help="select downstream theorems")
    args = parser.parse_args()
    args.modules = list(dict.fromkeys(args.modules))
    try:
        print(report(args, query(args.modules)))
    except subprocess.CalledProcessError as exc:
        sys.exit(exc.stdout or str(exc))
    except (OSError, ValueError, KeyError, TypeError) as exc:
        sys.exit(f"Proof report unavailable: {exc}")


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    main()
