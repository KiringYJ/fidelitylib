"""Regression tests for selecting and installing trusted cache artifacts."""

from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch
from zipfile import ZipFile

import fidelity_main_cache as cache


class MainCacheTests(unittest.TestCase):
    def test_fingerprint_normalizes_line_endings_and_tracks_lake_inputs(self):
        with TemporaryDirectory() as directory:
            project = Path(directory)
            inputs = ["lakefile.lean", "lean-toolchain", "lake-manifest.json"]
            for name in inputs:
                (project / name).write_bytes(b"first line\nsecond line\n")
            original = cache.artifact_name(project)
            for name in inputs:
                path = project / name
                path.write_bytes(b"first line\r\nsecond line\r\n")
                self.assertEqual(cache.artifact_name(project), original)
                path.write_bytes(b"changed\n")
                self.assertNotEqual(cache.artifact_name(project), original)
                path.write_bytes(b"first line\nsecond line\n")

    def test_only_successful_pushes_by_the_fidelity_workflow_are_eligible(self):
        artifacts = [
            {
                "id": run_id,
                "name": "snapshot",
                "expired": run_id == 7,
                "created_at": f"2026-12-0{run_id}T00:00:00Z",
                "workflow_run": {
                    "id": run_id,
                    "head_branch": "main" if run_id != 8 else "topic",
                    "head_sha": f"sha-{run_id}",
                },
            }
            for run_id in range(1, 9)
        ]
        runs = {
            run_id: {
                "path": cache.WORKFLOW if run_id != 3 else ".github/workflows/other.yml",
                "event": "push" if run_id != 4 else "workflow_dispatch",
                "head_branch": "main",
                "conclusion": "success" if run_id != 5 else "failure",
                "head_sha": f"sha-{run_id}",
                "head_repository": {
                    "id": cache.REPOSITORY_ID if run_id != 6 else 123456789,
                    "full_name": "KiringYJ/previous-name" if run_id == 1 else cache.REPOSITORY,
                },
            }
            for run_id in range(1, 7)
        }

        def api(endpoint):
            if endpoint.startswith("actions/artifacts?"):
                return {"artifacts": artifacts}
            return runs[int(endpoint.rsplit("/", 1)[1])]

        with patch.object(cache, "github_json", side_effect=api):
            self.assertEqual(cache.select_snapshot("snapshot", "sha-1")["id"], 1)
            self.assertEqual(cache.select_snapshot("snapshot", "new-commit")["id"], 2)
            self.assertIsNone(cache.select_snapshot("unavailable", "sha-1"))

    def test_install_reuses_a_snapshot_and_recovers_after_cache_cleaning(self):
        filename = "0123456789abcdef.ltar"

        def download(command, *, stdout, check):
            self.assertEqual(command[-1], f"repos/{cache.REPOSITORY}/actions/artifacts/17/zip")
            self.assertTrue(check)
            with ZipFile(stdout, "w") as snapshot:
                snapshot.writestr(filename, b"artifact data")

        with TemporaryDirectory() as directory, patch.object(
            cache.subprocess, "run", side_effect=download
        ) as request:
            local_cache = Path(directory)
            cache.seed_snapshot(local_cache, "snapshot", 17)
            self.assertEqual((local_cache / filename).read_bytes(), b"artifact data")
            cache.seed_snapshot(local_cache, "snapshot", 17)
            self.assertEqual(request.call_count, 1)
            (local_cache / filename).unlink()
            cache.seed_snapshot(local_cache, "snapshot", 17)
            self.assertEqual(request.call_count, 2)
            self.assertEqual((local_cache / filename).read_bytes(), b"artifact data")

    def test_archive_can_only_install_flat_ltar_entries(self):
        def download(command, *, stdout, check):
            with ZipFile(stdout, "w") as snapshot:
                snapshot.writestr("0123456789abcdef.ltar", b"artifact data")
                snapshot.writestr("../0123456789abcdef.ltar", b"outside cache")

        with TemporaryDirectory() as directory, patch.object(
            cache.subprocess, "run", side_effect=download
        ):
            local_cache = Path(directory)
            with self.assertRaisesRegex(ValueError, "unexpected file list"):
                cache.seed_snapshot(local_cache, "snapshot", 17)
            self.assertEqual(list(local_cache.iterdir()), [])

    def test_seed_only_downloads_the_snapshot_without_invoking_lake(self):
        artifact = {"id": 17, "workflow_run": {"head_sha": "snapshot-sha"}}
        with patch("sys.argv", ["fidelity_main_cache.py", "--seed-only"]), patch.object(
            cache, "artifact_name", return_value="snapshot"
        ), patch.object(
            cache.subprocess, "check_output", return_value="checkout-sha\n"
        ), patch.object(
            cache, "select_snapshot", return_value=artifact
        ) as select, patch.object(
            cache, "seed_snapshot"
        ) as seed, patch.object(
            cache.subprocess, "call"
        ) as fetch:
            self.assertEqual(cache.main(), 0)
            select.assert_called_once_with("snapshot", "checkout-sha")
            seed.assert_called_once_with(cache.cache_directory(), "snapshot", 17)
            fetch.assert_not_called()

            seed.side_effect = subprocess.CalledProcessError(1, "gh")
            self.assertEqual(cache.main(), 0)
            fetch.assert_not_called()


if __name__ == "__main__":
    unittest.main()
