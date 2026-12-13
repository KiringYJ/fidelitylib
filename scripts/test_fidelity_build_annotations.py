"""Exercise Lean diagnostic parsing and the Actions command boundary."""

from pathlib import Path
import subprocess
import sys
import unittest

from fidelity_build_annotations import MAX_MESSAGE, MAX_PER_LEVEL, annotations


class BuildAnnotationTests(unittest.TestCase):
    def test_lake_diagnostics_and_multiline_boundaries(self):
        log = [
            "✖ [2/3] Building Pilot",
            "info: Pilot.lean:1:0: Nat : Type",
            "warning: Pilot.lean:2:0: unused variable",
            "error: Pilot.lean:4:2: Type mismatch",
            "  True.intro",
            "has type",
            "  True",
            "Some required targets logged failures:",
            "- Pilot",
            "error: build failed",
        ]
        self.assertEqual(
            annotations(log),
            [
                "::error file=Pilot.lean,line=4,col=3::Type mismatch%0A  True.intro%0Ahas type%0A  True",
                "::warning file=Pilot.lean,line=2,col=1::unused variable",
                "::notice file=Pilot.lean,line=1,col=1::Nat : Type",
            ],
        )

    def test_lean_format_escaping_and_eof(self):
        log = [
            "\x1b[31m./A,B%2C.lean:8:10: error:\x1b[0m unexpected %0A",
            "⊢ α\r::warning::text",
        ]
        self.assertEqual(
            annotations(log),
            [
                "::error file=A%2CB%252C.lean,line=8,col=11::unexpected %250A%0A⊢ α%0D::warning::text"
            ],
        )

    def test_progress_and_unlocated_messages_end_a_diagnostic(self):
        for boundary in (
            "✔ [3/3] Built Pilot",
            "trace: .> LEAN_PATH=...",
            "error: Lean exited with code 1",
            "Build completed successfully (3 jobs).",
        ):
            with self.subTest(boundary=boundary):
                log = ["error: A.lean:1:0: bad", boundary, "other output"]
                self.assertEqual(annotations(log), ["::error file=A.lean,line=1,col=1::bad"])

    def test_later_errors_survive_noisy_output(self):
        log = ["warning: A.lean:2:0: repeated"] * (MAX_PER_LEVEL + 1)
        log += [f"error: {Path.cwd() / 'B.lean'}:1:0: failed", "x" * MAX_MESSAGE]
        commands = annotations(log)
        self.assertEqual(len(commands), MAX_PER_LEVEL + 1)
        self.assertEqual(
            commands[0], "::error file=B.lean,line=1,col=1::failed%0A" + "x" * (MAX_MESSAGE - 7)
        )

    def test_wrapper_preserves_output_and_status_and_isolates_commands(self):
        wrapper = Path(__file__).with_name("fidelity_build_annotations.py")
        for status in (0, 17):
            with self.subTest(status=status):
                command = (
                    "import sys; print('::warning::raw', flush=True); "
                    "sys.stderr.buffer.write(b'error: A.lean:1:0: bad\\n  detail'); "
                    f"sys.exit({status})"
                )
                result = subprocess.run(
                    [sys.executable, wrapper, sys.executable, "-c", command],
                    capture_output=True,
                    text=True,
                )
                self.assertEqual(result.returncode, status, result.stderr)
                start, raw, header, detail, end, *commands = result.stdout.splitlines()
                self.assertTrue(start.startswith("::stop-commands::"))
                self.assertEqual(end, f"::{start.removeprefix('::stop-commands::')}::")
                self.assertEqual(
                    (raw, header, detail), ("::warning::raw", "error: A.lean:1:0: bad", "  detail")
                )
                self.assertEqual(
                    commands, ["::error file=A.lean,line=1,col=1::bad%0A  detail"] if status else []
                )
