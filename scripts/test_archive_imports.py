"""Exercise the Archive import guard on small projects with real Lean headers."""

import os
from pathlib import Path
import subprocess
import tempfile
import unittest


CHECKER = Path(__file__).resolve().with_name("check_archive_imports.lean")


class ArchiveImportTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        prefix = subprocess.check_output(["lean", "--print-prefix"], text=True).strip()
        cls.lean = Path(prefix) / "bin" / ("lean.exe" if os.name == "nt" else "lean")

    def run_checker(self, sources, package_sources=None):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            package = root / "package"
            (root / "Mathlib").mkdir()
            package.mkdir()
            for base, modules in ((root, {"Mathlib": "", **sources}),
                                  (package, package_sources or {})):
                for module, header in modules.items():
                    path = base.joinpath(*module.split(".")).with_suffix(".lean")
                    path.parent.mkdir(parents=True, exist_ok=True)
                    path.write_text(f"module\nprelude\n{header}\n", encoding="utf-8")

            result = subprocess.run(
                [self.lean, "--run", CHECKER], cwd=root,
                env={**os.environ, "LEAN_SRC_PATH": os.pathsep.join(map(str, (root, package)))},
                stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                encoding="utf-8", timeout=60,
            )
        return result.returncode, result.stdout

    def assert_rejected(self, sources, diagnostic, package_sources=None):
        status, output = self.run_checker(sources, package_sources)
        self.assertNotEqual(status, 0, output)
        self.assertIn(diagnostic, output)

    def test_unlisted_mathlib_module_reaches_archive_through_another_package(self):
        self.assert_rejected(
            {"Mathlib.A": "import Bridge", "Archive.X": ""},
            "Mathlib.A -> Bridge -> Archive.X",
            {"Bridge": "public meta import Archive.X"},
        )

    def test_private_chain_reports_the_first_path_in_header_order(self):
        self.assert_rejected({
            "Mathlib": "public import Mathlib.A",
            "Mathlib.A": "import Bridge\nimport Archive.Y",
            "Bridge": "import Archive.X",
            "Archive.X": "import Mathlib.A",
            "Archive.Y": "",
        }, "Mathlib -> Mathlib.A -> Bridge -> Archive.X")

    def test_direct_archive_imports(self):
        for source, header, target in (
            ("Mathlib", "public import Archive", "Archive"),
            ("Mathlib.A", "import Archive.X", "Archive.X"),
            ("Mathlib.A", "import all Archive.X", "Archive.X"),
            ("Mathlib.A", "meta import Archive.X", "Archive.X"),
        ):
            with self.subTest(header=header):
                self.assert_rejected({source: header, target: ""}, f"{source} -> {target}")

    def test_accepts_reverse_imports_comments_and_similar_module_names(self):
        status, output = self.run_checker({
            "Mathlib": "public import Mathlib.A",
            "Mathlib.A": "-- import Archive\n/- import Archive.X -/\n"
                         "import Archives.X\nimport Example.Archive",
            "Archive": "import Archive.X",
            "Archive.X": "import Mathlib.A",
            "Archives.X": "",
            "Example.Archive": "",
        })
        self.assertEqual(status, 0, output)

    def test_unresolved_reachable_import(self):
        self.assert_rejected(
            {"Mathlib.A": "import Bridge"}, "Missing.Source", {"Bridge": "import Missing.Source"},
        )

    def test_malformed_reachable_header(self):
        self.assert_rejected({"Mathlib.A": "import Broken.Header", "Broken.Header": "import"},
                             "Broken.Header")


if __name__ == "__main__":
    unittest.main()
