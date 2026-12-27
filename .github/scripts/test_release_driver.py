"""Check which changes can accompany a metadata update for a tagged paper."""
import subprocess
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

import check_collection as collection


class ReplayDriverTests(unittest.TestCase):
    def test_only_post_release_driver_changes_are_allowed(self):
        with TemporaryDirectory() as tmp, patch.object(collection, "ROOT", Path(tmp)), \
                patch.object(collection, "errors", []):
            topic = Path(tmp) / "results/vector-subtraction"
            topic.mkdir(parents=True)

            def git(*args):
                return subprocess.check_output(
                    ["git", "-c", "user.name=Test", "-c", "user.email=test@example.invalid",
                     "-c", "commit.gpgSign=false", *args], cwd=tmp, text=True).strip()

            def commit(name, text):
                (topic / name).write_text(text)
                git("add", ".")
                git("commit", "-qm", "Test fixture")

            def allowed(paper):
                collection.errors.clear()
                folder = topic / "papers" / paper / "v1"
                collection.check_proof_commit("edition.json", folder, proof)
                return not collection.errors

            git("init", "-q")
            commit("Proof.lean", "proof")
            commit("Replay.lean", "original")
            proof = git("rev-parse", "HEAD")
            git("tag", "vector-subtraction/early-v1")
            commit("Replay.lean", "revised")
            git("tag", "vector-subtraction/late-v1")
            self.assertTrue(allowed("early"))
            self.assertFalse(allowed("untagged"))
            self.assertFalse(allowed("late"))
            commit("Proof.lean", "changed")
            self.assertFalse(allowed("early"))
