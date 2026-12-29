"""Regression tests for caller attribution and complete operator dependency paths."""

import csv
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import operator_fidelity_paths as audit


def row(name, refs=(), module="Mathlib.Example", kind="proof", types=(), boundary=False):
    return [module, name, kind, boundary, list(types), list(refs)]


ROOT = row("Nat.sub", module="Init.Prelude", kind="root")
SOURCE = row("instSubNat", ["Nat.sub"], "Init.Prelude", "data")


class OperatorPathTests(unittest.TestCase):
    def setUp(self):
        self.dir = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.graph = self.dir / "Mathlib.jsonl"

    def write(self, rows, module="Mathlib", receipt=True):
        path = self.dir / f"{module}.jsonl"
        if receipt:
            rows = [*rows, ["complete", module, len(rows)]]
        path.write_text("".join(json.dumps(r) + "\n" for r in rows), encoding="utf-8")
        return path

    def report(self, *args):
        files = [self.dir / f"{name}.csv" for name in ("summary", "paths", "entries")]
        audit.main([str(self.graph), "--summary", str(files[0]), "--paths", str(files[1]),
                    "--entries", str(files[2]), *args])
        result = []
        for file in files:
            with file.open(encoding="utf-8", newline="") as stream:
                result.append(list(csv.DictReader(stream)))
        return result

    def test_shared_cycle_and_diamond(self):
        self.write([
            row("A", ["B", "C"]), row("B", ["A", "instSubNat", "instSubNat"]),
            row("C", ["B", "instSubNat"]), row("D", ["C"], "Mathlib.Other"),
            row("E", ["A"], boundary=True), row("F", ["E"]), SOURCE, ROOT,
        ])
        summary, paths, entries = self.report()
        self.assertEqual([(s["callers"], s["modules"], s["entry_edges"]) for s in summary],
                         [("4", "2", "2")])
        self.assertCountEqual([e["caller"] for e in entries], ["B", "C"])
        self.assertEqual({p["caller"] for p in paths}, {"A", "B", "C", "D"})
        for p in paths:
            route = json.loads(p["path"])
            self.assertEqual(route[0], p["caller"])
            self.assertEqual(route[-2:], ["instSubNat", "Nat.sub"])
            self.assertEqual(len(route), len(set(route)))
        _, paths, _ = self.report("--all-paths", "--caller", "A", "--root", "Nat.sub",
                                  "--source", "instSubNat")
        self.assertCountEqual([json.loads(p["path"])[:-2] for p in paths],
                              [["A", "B"], ["A", "C"], ["A", "C", "B"]])
        _, paths, _ = self.report("--through-boundaries")
        self.assertEqual({p["caller"] for p in paths}, set("ABCDEF"))

    def test_source_pairs_imported_bodies_and_alternative_entries(self):
        self.write([
            ROOT, SOURCE, row("x", ["Nat.sub"], "Lean.X", "data"),
            row("helper", ["x"], "Std.Helper", types=["instSubNat"]),
            row("tac", ["helper", "instSubNat"], kind="host"),
            row("local", ["Nat.sub"]), row("p", ["local", "tac"]),
        ])
        summary, _, entries = self.report("--official-only")
        self.assertEqual([s["source"] for s in summary], ["instSubNat"])
        self.assertCountEqual([e["destination"] for e in entries], ["instSubNat", "helper"])
        summary, paths, _ = self.report("--include-imported-proofs", "--caller", "p")
        self.assertCountEqual([s["source"] for s in summary], ["instSubNat", "x", "local"])
        self.assertIn(["p", "tac", "helper", "x", "Nat.sub"],
                      [json.loads(p["path"]) for p in paths])
        _, _, entries = self.report("--source", "local")
        self.assertEqual([json.loads(e["path"]) for e in entries], [["local", "Nat.sub"]])

    def test_raw_paths_cross_other_roots_but_do_not_revisit_the_target(self):
        self.write([
            row("Int.ediv", ["Nat.instDiv"], "Init.Int", "root"),
            row("Nat.instDiv", ["Nat.div"], "Init.Prelude", "data"),
            row("Nat.div", ["Nat.div", "Nat.instDiv"], "Init.Prelude", "root"),
            row("viaOtherRoot", ["Int.ediv"]), row("onlyTerminal", ["Nat.div"]),
        ])
        query = ("--root", "Nat.div", "--source", "Nat.instDiv")
        self.assertEqual(self.report(*query)[1], [])
        _, paths, _ = self.report(*query, "--through-boundaries")
        self.assertEqual([json.loads(p["path"]) for p in paths],
                         [["viaOtherRoot", "Int.ediv", "Nat.instDiv", "Nat.div"]])

    def test_edge_origins_distinguish_signatures_and_values(self):
        self.write([ROOT, SOURCE, row("thm", types=["instSubNat"]),
                    row("def", ["thm"], kind="data", types=["thm"])])
        _, paths, entries = self.report()
        self.assertEqual({r["caller"]: json.loads(r["edge_origins"]) for r in paths}, {
            "thm": ["signature", "value"], "def": ["both", "signature", "value"]})
        self.assertEqual(entries[0]["declaration_kind"], "proof")
        self.assertEqual(json.loads(entries[0]["edge_origins"]), ["signature", "value"])

    def test_imported_proof_origins_follow_the_selected_scope(self):
        self.write([ROOT, row("lemma", ["Nat.sub"], "Init.Basic", types=["Nat.sub"]),
                    row("user", ["lemma"])])
        for args, origin in (([], "signature"), (["--include-imported-proofs"], "both")):
            _, paths, _ = self.report(*args)
            self.assertEqual(len(paths), 1)
            self.assertEqual(json.loads(paths[0]["edge_origins"]), ["value", origin])

    def test_companion_scopes_are_isolated(self):
        self.write([ROOT, SOURCE, row("shared", ["instSubNat"]), row("alias", ["shared"])])
        a = self.write([row("check", ["alias"], "MathlibTest.A")], "MathlibTest.A")
        b = self.write([row("check", ["alias"], "MathlibTest.B"),
                        row("alias", [], "MathlibTest.Support")], "MathlibTest.B")
        c = self.write([], "Archive")
        _, paths, _ = self.report("--companion", str(a), "--companion", str(b),
                                  "--companion", str(c), "--module", "MathlibTest")
        self.assertEqual([p["caller_module"] for p in paths], ["MathlibTest.A"])
        self.assertEqual(json.loads(paths[0]["path"]),
                         ["check", "alias", "shared", "instSubNat", "Nat.sub"])
        self.assertEqual(json.loads(paths[0]["edge_origins"]), ["value"] * 4)

    def test_invalid_or_truncated_graph_is_rejected(self):
        for rows in ([["complete", "Mathlib", 0]], [ROOT], [ROOT, ["complete", "Mathlib", 2]],
                     [ROOT, ["complete", "Other", 1]], [["complete", "Mathlib", 0], ROOT],
                     [ROOT, ROOT, ["complete", "Mathlib", 2]],
                     [SOURCE, ["complete", "Mathlib", 1]]):
            with self.subTest(rows=rows), self.assertRaises(ValueError):
                self.write(rows, receipt=False)
                self.report()

    def test_companion_rebinds_shared_ancestors_through_cycles(self):
        self.write([ROOT, SOURCE, row("shared", ["middle"]), row("middle", ["shared", "choice"]),
                    row("choice", ["instSubNat"]), row("unrelated", ["choice"])])
        a = self.write([row("check", ["shared"], "MathlibTest.A"),
                        row("choice", [], "Mathlib.Alternative")], "MathlibTest.A")
        b = self.write([row("check", ["shared"], "MathlibTest.B")], "MathlibTest.B")
        c = self.write([row("check", ["shared"], "MathlibTest.C"),
                        row("choice", ["new"], "MathlibTest.C"),
                        row("new", ["Nat.sub"], "Std.Alternative", "data")], "MathlibTest.C")
        summary, paths, _ = self.report("--companion", str(a), "--companion", str(b),
                                        "--companion", str(c))
        self.assertEqual({(p["caller_module"], p["source"]) for p in paths
                          if p["caller"] == "check"},
                         {("MathlibTest.B", "instSubNat"), ("MathlibTest.C", "new")})
        self.assertEqual({(s["source"], s["package"]): s["callers"] for s in summary},
                         {("instSubNat", "Mathlib"): "4", ("instSubNat", "MathlibTest"): "1",
                          ("new", "MathlibTest"): "2"})
        graph = audit.Graph()
        graph.load(self.graph, "Mathlib")
        graph.load(a)
        self.assertEqual(graph.names.count("unrelated"), 1)
        self.assertEqual(graph.names.count("shared"), 2)

    def test_identical_source_in_two_companions_is_counted_once_per_caller(self):
        self.write([ROOT, SOURCE, row("shared", ["instSubNat"])])
        files = []
        for mod in ("MathlibTest.A", "MathlibTest.B"):
            files.extend(["--companion", str(self.write(
                [SOURCE, row("check", ["shared"], mod)], mod))])
        summary, paths, _ = self.report(*files, "--module", "MathlibTest")
        self.assertEqual([s["callers"] for s in summary], ["2"])
        self.assertEqual({p["caller_module"] for p in paths}, {"MathlibTest.A", "MathlibTest.B"})

    def test_raw_companion_rebinds_dependencies_inside_a_root(self):
        self.write([row("Nat.sub", ["variant"], "Init.Prelude", "root"), SOURCE,
                    row("variant"), row("main", ["instSubNat"])])
        local = self.write([row("variant", [], "Mathlib.Other"),
                            row("test", ["instSubNat"], "MathlibTest.A")], "MathlibTest.A")
        _, paths, _ = self.report("--companion", str(local), "--through-boundaries")
        self.assertCountEqual([p["caller"] for p in paths], ["main", "test"])

    def test_selected_pairs_include_table_zeroes(self):
        self.write([ROOT, SOURCE, row("user", ["instSubNat"]), row("excluded", ["Nat.sub"]),
                    row("Nat.pred", module="Init.Basic", kind="root"),
                    row("gone", ["Nat.pred"], module="Init.Basic", kind="data")])
        pairs = self.dir / "pairs.csv"
        pairs.write_text("root,source\nNat.sub,instSubNat\nNat.pred,gone\n", encoding="utf-8-sig")
        archive = self.write([], "Archive")
        summary, paths, _ = self.report("--pairs", str(pairs), "--companion", str(archive))
        self.assertEqual([(p["source"], p["caller"]) for p in paths], [("instSubNat", "user")])
        self.assertEqual({(s["source"], s["package"]): s["callers"] for s in summary},
                         {("instSubNat", "Mathlib"): "1", ("instSubNat", "Archive"): "0",
                          ("gone", "Mathlib"): "0", ("gone", "Archive"): "0"})

    def test_invalid_query_does_not_report_zeroes_or_replace_reports(self):
        self.write([ROOT, SOURCE, row("user", ["instSubNat"])])
        pairs = self.dir / "pairs.csv"
        pairs.write_text("root,source\nNat.sub,instSubNat\n", encoding="utf-8")
        report = self.dir / "summary.csv"
        report.write_text("earlier data", encoding="utf-8")
        for flag in ("--caller", "--module", "--root", "--source"):
            with self.subTest(flag=flag), self.assertRaises(ValueError):
                self.report("--pairs", str(pairs), flag, "misspelled")
        for pair in ("Nat.typo,instSubNat", "Nat.sub,typo"):
            pairs.write_text(f"root,source\n{pair}\n", encoding="utf-8")
            with self.subTest(pair=pair), self.assertRaises(ValueError):
                self.report("--pairs", str(pairs))
        self.assertEqual(report.read_text(encoding="utf-8"), "earlier data")

    def test_generate_main_and_companions(self):
        def worker(args, **kwargs):
            _, flag, target, output, *base = args
            self.assertEqual(flag, "--graph")
            self.assertEqual(list(map(Path, base)), [] if target == "Mathlib" else
                             [Path(str(self.graph) + ".modules")])
            rows = [ROOT, SOURCE, row("unused")] if target == "Mathlib" else [
                row("test", ["instSubNat"], target)]
            self.assertEqual(Path(output), self.write(rows, target))

        with (patch.object(audit, "discover", side_effect=lambda p: [p + ".Test"]),
              patch.object(audit, "worker_environment", return_value=("worker", {})),
              patch.object(audit.subprocess, "run", side_effect=worker)):
            summary, _, _ = self.report("--generate-main", "--generate-companions", str(self.dir))
            self.assertCountEqual([r["package"] for r in summary], audit.PACKAGES)
            self.assertEqual(self.report("--companions", str(self.dir))[0], summary)


if __name__ == "__main__":
    unittest.main()
