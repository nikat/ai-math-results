"""A failed release request may leave a tag without a release page."""
import subprocess
import unittest
from unittest.mock import call, patch

from release import release_options


class ReleaseRecoveryTests(unittest.TestCase):
    tag = "topic/paper-v2"
    folder = "results/topic/papers/paper/v2"

    def options(self):
        return release_options("current", self.tag, self.folder, {self.tag}, [])

    def test_new_and_archived(self):
        with patch("release.subprocess.check_output") as read:
            self.assertEqual(release_options("current", self.tag, self.folder, set(), []),
                             ["--target", "current"])
            self.assertIsNone(release_options("current", self.tag, self.folder, {self.tag},
                                              [{"name": "Zenodo"}]))
            read.assert_not_called()

    def test_page_already_exists(self):
        with patch("release.subprocess.check_output", return_value=self.tag + "\n"):
            self.assertIsNone(self.options())

    def test_existing_tag_keeps_original_target(self):
        with patch("release.subprocess.check_output", side_effect=["topic/paper-v20\n", "old\n"]), \
                patch("release.subprocess.run") as run:
            self.assertEqual(self.options(), ["--verify-tag", "--target", "old"])
            self.assertEqual(run.call_args_list, [
                call(["git", "merge-base", "--is-ancestor", "old", "current"], check=True),
                call(["git", "diff", "--exit-code", "--quiet", "old", "current", "--", self.folder],
                     check=True)])

    def test_failed_lookup_is_not_an_empty_list(self):
        with patch("release.subprocess.check_output", side_effect=subprocess.CalledProcessError(1, "gh")):
            with self.assertRaises(subprocess.CalledProcessError):
                self.options()

    def test_unrelated_target_or_changed_edition_stops_recovery(self):
        error = subprocess.CalledProcessError(1, "git")
        for outcomes in ([error], [None, error]):
            with patch("release.subprocess.check_output", side_effect=["", "old\n"]), \
                    patch("release.subprocess.run", side_effect=outcomes):
                with self.assertRaises(subprocess.CalledProcessError):
                    self.options()
