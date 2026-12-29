#!/usr/bin/env python3
"""Trace syntactic paths to retired operators in compiled declarations.

Use GRAPH --generate-main --generate-companions DIR after building the libraries.
Reuse the files with GRAPH --companions DIR. This inventory does not decide whether
a path determines a mathematical statement or value. Use the semantic checker for that.
"""

from __future__ import annotations

import argparse
from array import array
from collections import deque
from concurrent.futures import ThreadPoolExecutor
from contextlib import ExitStack
import csv
import json
from pathlib import Path
import subprocess
import sys

sys.dont_write_bytecode = True

from operator_fidelity_packages import PACKAGES, ROOT, discover, worker_environment


PROJECT = {"Mathlib", *PACKAGES}
OFFICIAL = {"Init", "Std", "Lean"}


def package(module: str) -> str:
    return module.partition(".")[0]


def records(path: Path, expected: str | None):
    """Require the last record to certify exactly the declarations read."""
    with path.open(encoding="utf-8") as stream:
        for line, text in enumerate(stream, 1):
            row = json.loads(text)
            if isinstance(row, list) and len(row) == 3 and row[0] == "complete":
                if (not isinstance(row[1], str) or not row[1] or type(row[2]) is not int
                        or row[2] != line - 1 or (expected and row[1] != expected)
                        or stream.readline()):
                    raise ValueError(f"{path}: invalid coverage receipt {row}")
                return row[1]
            if (not isinstance(row, list) or len(row) != 6
                    or not all(isinstance(x, str) and x for x in row[:2])
                    or row[2] not in ("root", "proof", "host", "data")
                    or type(row[3]) is not bool
                    or not all(isinstance(xs, list) and all(isinstance(x, str) and x for x in xs)
                               for xs in row[4:])):
                raise ValueError(f"{path}:{line}: invalid graph record")
            yield row
    raise ValueError(f"{path}: missing coverage receipt")


class Graph:
    """Use dense IDs and packed edges. Companion imports resolve in their own environments."""

    def __init__(self, include_imported_proofs: bool = False, through_boundaries: bool = False):
        self.include_imported_proofs = include_imported_proofs
        self.through_boundaries = through_boundaries
        self.names: list[str] = []
        self.modules: list[str] = []
        self.kinds: list[str] = []
        self.owners = bytearray()
        self.external = bytearray()
        self.edges: list[array] = []
        # Positionally aligned with edges. Preserve both references when a declaration
        # mentions the same constant in its signature and in its value.
        self.origins: list[bytes] = []
        self.base: dict[str, int] = {}
        self.base_parents: list[array | None] | None = None
        self.targets: set[str] = set()
        self.roots: list[int] = []

    def load(self, path: Path, target: str | None = None):
        main = target == "Mathlib"
        local = self.base if main else {}
        start = len(self.names)

        def intern(name):
            idx = local.get(name)
            if idx is None:
                idx = local[name] = len(self.names)
                self.names.append(name)
                self.modules.append("")
                self.kinds.append("")
                self.owners.append(0)
                self.external.append(0)
                self.edges.append(array("I"))
                self.origins.append(b"")
            return idx

        def resolve(name):
            if main:
                return intern(name)
            if name in local:
                return local[name]
            if name not in self.base:
                raise ValueError(f"{path}: missing dependency {name}")
            return self.base[name]

        def read():
            nonlocal target
            target = yield from records(path, target)

        rows = read()
        if not main:
            # An independent test can redeclare a name present elsewhere. Register
            # all local names before resolving even the first forward reference.
            rows = list(rows)
            for _, name, *_ in rows:
                intern(name)
        for mod, name, kind, boundary, types, values in rows:
            i = intern(name)
            if self.modules[i]:
                raise ValueError(f"{path}: duplicate declaration {name}")
            self.modules[i] = sys.intern(mod)
            self.kinds[i] = sys.intern(kind)
            self.owners[i] = package(mod) == "Mathlib" if main else mod == target
            self.external[i] = package(mod) not in PROJECT
            if kind == "root":
                self.roots.append(i)
            if self.through_boundaries or (not boundary and kind != "root"):
                refs = dict.fromkeys(types, 1)
                if kind != "proof" or package(mod) in PROJECT or self.include_imported_proofs:
                    for ref in values:
                        refs[ref] = refs.get(ref, 0) | 2
                self.edges[i].extend(map(resolve, refs))
                self.origins[i] = bytes(refs.values())
        if target in self.targets or (not main and package(target) not in PACKAGES):
            raise ValueError(f"{path}: duplicate or unexpected scope {target}")
        self.targets.add(target)
        for i in range(start, len(self.names)):
            if not self.modules[i]:
                raise ValueError(f"{path}: missing dependency {self.names[i]}")
        if main and (not self.roots or not any(self.owners)):
            raise ValueError(f"{path}: empty Mathlib scope or no retired roots")
        if not main:
            self.overlay(start, local)

    def overlay(self, start: int, local: dict[str, int]):
        """Rebind shared ancestors when this environment selected a different declaration.

        A shared module may refer to a name with different canonical owners in two
        imports. Only copying the changed node leaves ancestors pointing into the
        original environment. Follow reverse edges to find candidates, then copy
        just the affected subgraph reachable from actual companion declarations.
        """
        replacements = {self.base[name]: i for name, i in local.items() if name in self.base}
        if not replacements:
            return
        if self.base_parents is None:
            self.base_parents = [None] * len(self.base)
            for i in range(len(self.base)):
                for j in self.edges[i]:
                    if self.base_parents[j] is None:
                        self.base_parents[j] = array("I")
                    self.base_parents[j].append(i)
        affected = bytearray(len(self.base))
        queue = deque(replacements)
        for i in queue:
            affected[i] = 1
        while queue:
            for i in self.base_parents[queue.popleft()] or ():
                if not affected[i]:
                    affected[i] = 1
                    queue.append(i)
        queue.extend(i for i in range(start, len(self.names)) if self.owners[i])
        seen = set(queue)
        while queue:
            edges = self.edges[queue.popleft()]
            for k, j in enumerate(edges):
                if j < len(self.base):
                    if not affected[j]:
                        continue
                    if j not in replacements:
                        replacements[j] = len(self.names)
                        if self.kinds[j] == "root":
                            self.roots.append(len(self.names))
                        self.names.append(self.names[j])
                        self.modules.append(self.modules[j])
                        self.kinds.append(self.kinds[j])
                        self.external.append(self.external[j])
                        self.owners.append(0)
                        self.edges.append(self.edges[j][:])
                        self.origins.append(self.origins[j])
                    j = edges[k] = replacements[j]
                if j not in seen:
                    seen.add(j)
                    queue.append(j)

    def reverse(self, args):
        """Restrict to declarations reachable from selected callers, then reverse every edge."""
        self.base_parents = None
        self.selected = bytearray(len(self.names))
        self.parents = [None] * len(self.names)
        queue = deque()
        for i, owner in enumerate(self.owners):
            if (owner and (not args.caller or self.names[i] == args.caller)
                    and (not args.module or self.modules[i] == args.module
                         or self.modules[i].startswith(args.module + "."))):
                self.selected[i] = 1
                queue.append(i)
        if not queue:
            raise ValueError(f"No owned declarations match module={args.module!r}, caller={args.caller!r}")
        seen = self.selected.copy()
        while queue:
            i = queue.popleft()
            for j in self.edges[i]:
                if self.parents[j] is None:
                    self.parents[j] = array("I")
                self.parents[j].append(i)
                if not seen[j]:
                    seen[j] = 1
                    queue.append(j)

    def witnesses(self, source: int, root: int):
        """One shortest continuation per reachable node, even for cyclic components."""
        next_hop = array("i", [-1]) * len(self.names)
        next_hop[source] = source
        queue = deque([source])
        callers = array("I")
        entries = []
        while queue:
            node = queue.popleft()
            if self.selected[node]:
                callers.append(node)
            for caller in self.parents[node] or ():
                # A raw traversal may pass through other retired operators, but
                # reaching this terminal root twice would create a cyclic witness.
                if caller == root:
                    continue
                if self.external[node] and self.selected[caller]:
                    entries.append((caller, node))
                if next_hop[caller] == -1:
                    next_hop[caller] = node
                    queue.append(caller)
        return callers, entries, next_hop

    def paths(self, node, source, hops, exhaustive):
        if not exhaustive:
            path = [node]
            while node != source:
                node = hops[node]
                path.append(node)
            yield path
            return
        # Enumerate finite simple paths on demand. Never expand cycles or recurse
        # on Python's call stack, even for very long chains of generated proofs.
        stack = [iter([node])]
        path = []
        active = set()
        while stack:
            child = next(stack[-1], None)
            if child is None:
                stack.pop()
                if path:
                    active.remove(path.pop())
            elif child == source:
                yield [*path, child]
            elif child not in active and hops[child] != -1:
                active.add(child)
                path.append(child)
                stack.append(iter(self.edges[child]))

    def prepare(self, args):
        requested = set()
        if args.pairs:
            with args.pairs.open(encoding="utf-8-sig", newline="") as stream:
                for row in csv.DictReader(stream):
                    if not row.get("root") or not row.get("source"):
                        raise ValueError(f"{args.pairs}: expected root and source columns")
                    requested.add((row["root"], row["source"]))
            if not requested:
                raise ValueError(f"{args.pairs}: no source pairs")
        roots = {root for root, _ in requested}
        sources = {source for _, source in requested}
        if args.root is not None:
            roots.add(args.root)
        if args.source is not None:
            sources.add(args.source)
        roots.difference_update(self.names[i] for i in self.roots)
        if roots:
            raise ValueError(f"Unknown retired roots: {sorted(roots)}")
        if sources:
            for i, name in enumerate(self.names):
                if name in sources and (not args.official_only or package(self.modules[i]) in OFFICIAL):
                    sources.remove(name)
                    if not sources:
                        break
            if sources:
                raise ValueError(f"Unknown or excluded sources: {sorted(sources)}")
        if requested and not any((not args.root or root == args.root) and
                                 (not args.source or source == args.source) for root, source in requested):
            raise ValueError("The selected root and source do not occur together in --pairs")
        self.reverse(args)
        return requested

    def report(self, args, requested, summary, paths, entries):
        totals = {}
        summary.writerow(["root", "source", "source_module", "package", "callers", "modules",
                          "entry_edges"])
        columns = ["root", "source", "source_module", "caller_module", "caller", "declaration_kind"]
        if paths:
            paths.writerow([*columns, "path", "edge_origins"])
        if entries:
            entries.writerow([*columns, "destination_module", "destination", "path", "edge_origins"])
        for root in self.roots:
            if args.root and self.names[root] != args.root:
                continue
            for source in self.parents[root] or ():
                if source == root:
                    continue
                key = self.names[root], self.names[source]
                if ((requested and key not in requested)
                        or (args.source and self.names[source] != args.source)
                        or (args.official_only and package(self.modules[source]) not in OFFICIAL)):
                    continue
                pair = [self.names[root], self.names[source], self.modules[source]]
                callers, direct, hops = self.witnesses(source, root)
                if self.selected[source] and self.external[root]:
                    direct.append((source, root))
                for caller in callers:
                    module = self.modules[caller]
                    scope = package(module)
                    group = (*pair, scope)
                    if group not in totals:
                        totals[group] = [0, set(), 0]
                    stats = totals[group]
                    stats[0] += 1
                    stats[1].add(module)
                    if paths:
                        prefix = [*pair, module, self.names[caller], self.kinds[caller]]
                        for route in self.paths(caller, source, hops, args.all_paths):
                            paths.writerow([*prefix, *self.encode(route, root)])
                for caller, dest in direct:
                    module = self.modules[caller]
                    totals[(*pair, package(module))][2] += 1
                    if entries:
                        tail = [] if dest == root else next(self.paths(dest, source, hops, False))
                        entries.writerow([*pair, module, self.names[caller], self.kinds[caller],
                                          self.modules[dest], self.names[dest],
                                          *self.encode([caller, *tail], root)])
        found = set()
        for (root, source, module, scope), (n, modules, n_direct) in sorted(totals.items()):
            found.add((root, source, scope))
            summary.writerow([root, source, module, scope, n, len(modules), n_direct])
        # Preserve explicit zeroes when a known pair becomes unreachable.
        for root, source in sorted(requested):
            if (args.root and root != args.root) or (args.source and source != args.source):
                continue
            for scope in sorted({package(t) for t in self.targets}):
                if args.module and package(args.module) != scope:
                    continue
                if (root, source, scope) not in found:
                    module = self.modules[self.base[source]] if source in self.base else ""
                    summary.writerow([root, source, module, scope, 0, 0, 0])

    def encode(self, route, root):
        nodes = [*route, root]
        labels = ("", "signature", "value", "both")
        origins = [labels[self.origins[i][self.edges[i].index(j)]] for i, j in zip(route, nodes[1:])]
        return json.dumps([self.names[i] for i in nodes], ensure_ascii=False), json.dumps(origins)


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("graph", type=Path, help="Mathlib JSONL graph")
    parser.add_argument("--generate-main", action="store_true")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--generate-companions", type=Path, metavar="DIR")
    mode.add_argument("--companions", type=Path, metavar="DIR")
    mode.add_argument("--companion", type=Path, action="append", metavar="GRAPH")
    parser.add_argument("--jobs", type=int, default=6)
    parser.add_argument("--include-imported-proofs", action="store_true")
    parser.add_argument("--through-boundaries", action="store_true",
                        help="also traverse lawful boundaries for a raw dependency inventory")
    parser.add_argument("--official-only", action="store_true", help="sources in Init, Lean or Std")
    parser.add_argument("--pairs", type=Path, help="restrict to root,source CSV and include zero counts")
    for flag in ("root", "source", "caller", "module"):
        parser.add_argument("--" + flag, help="module prefix" if flag == "module" else "exact name")
    parser.add_argument("--summary", type=Path, help="CSV counts by source and package (default stdout)")
    parser.add_argument("--paths", type=Path, help="CSV shortest witness for each caller and pair")
    parser.add_argument("--entries", type=Path, help="CSV direct project-to-external entry edges")
    parser.add_argument("--all-paths", action="store_true", help="enumerate all simple paths for one query")
    args = parser.parse_args(argv)
    if args.jobs <= 0:
        parser.error("--jobs must be positive")
    if "" in (args.caller, args.module, args.root, args.source):
        parser.error("name filters cannot be empty")
    if args.all_paths and not (args.paths and args.caller and args.root and args.source):
        parser.error("--all-paths requires --paths, --caller, --root and --source")
    graph = args.graph.resolve()
    directory = args.generate_companions or args.companions
    companions = ([(directory.resolve() / f"{m}.jsonl", m) for p in PACKAGES for m in discover(p)]
                  if directory else [(p.resolve(), None) for p in args.companion or []])
    files = [graph, Path(str(graph) + ".modules"), Path(str(graph) + ".modules.owners"),
             *(p for p, _ in companions)]
    if args.pairs:
        files.append(args.pairs.resolve())
    files.extend(p.resolve() for p in (args.summary, args.paths, args.entries) if p)
    if len(files) != len(set(files)):
        parser.error("graph and report paths must be distinct")
    if args.generate_main or args.generate_companions:
        binary, env = worker_environment()

        def generate(item):
            path, target = item
            cmd = [str(binary), "--graph", target, str(path)]
            if target != "Mathlib":
                cmd.append(str(graph) + ".modules")
            subprocess.run(cmd, cwd=ROOT, env=env, check=True, stdout=sys.stderr)

        if args.generate_main:
            graph.parent.mkdir(parents=True, exist_ok=True)
            generate((graph, "Mathlib"))
        if args.generate_companions:
            directory.mkdir(parents=True, exist_ok=True)
            with ThreadPoolExecutor(max_workers=args.jobs) as pool:
                list(pool.map(generate, companions))
    data = Graph(args.include_imported_proofs, args.through_boundaries)
    data.load(graph, "Mathlib")
    for path, target in companions:
        data.load(path, target)
    requested = data.prepare(args)
    with ExitStack() as stack:
        def writer(path):
            return csv.writer(stack.enter_context(path.open("w", encoding="utf-8", newline="")))

        data.report(args, requested, writer(args.summary) if args.summary else csv.writer(sys.stdout),
                    writer(args.paths) if args.paths else None, writer(args.entries) if args.entries else None)


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    try:
        main()
    except (ValueError, OSError, subprocess.CalledProcessError) as exc:
        sys.exit(str(exc))
