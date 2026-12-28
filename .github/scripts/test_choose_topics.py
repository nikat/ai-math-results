"""Check which pull requests rebuild Lean."""
import json
import subprocess
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

import choose_topics

EDITION = {"title": "Paper", "lean": {"main_theorem": "A.main", "declarations": ["A.main"]},
           "proof_commit": {"sha": "0" * 40}, "formalization": "full", "archives": []}
V1 = "results/a/papers/p/v1/edition.json"


class ChooseTopicsTests(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        root = patch.object(choose_topics, "ROOT", self.root)
        root.start()
        self.addCleanup(root.stop)
        self.git("init", "-q")
        for topic in "ab":
            self.write(f"results/{topic}/lakefile.toml", "")
            self.write(f"results/{topic}/lean/Main.lean", "")
        self.write(V1, json.dumps(EDITION))
        self.commit()
        self.git("branch", "base")

    def git(self, *args):
        subprocess.run(["git", "-c", "user.name=Test", "-c", "user.email=test@example.invalid",
                        "-c", "commit.gpgSign=false", *args], cwd=self.root, check=True)

    def write(self, path, text):
        (self.root / path).parent.mkdir(parents=True, exist_ok=True)
        (self.root / path).write_text(text)

    def commit(self):
        self.git("add", "-A")
        self.git("commit", "-qm", "Test fixture")

    def chosen(self, path, text):
        self.write(path, text)
        self.commit()
        return choose_topics.choose("base")

    def edited(self, **fields):
        return self.chosen(V1, json.dumps({**EDITION, **fields}))

    def test_archive_identifiers_do_not_build(self):
        self.assertEqual(self.edited(archives=[{"name": "Zenodo", "id": "1"}]), [])

    def test_manuscripts_and_readmes_do_not_build(self):
        self.write("README.md", "text")
        self.write("results/a/papers/p/v1/README.md", "text")
        self.assertEqual(self.chosen("results/a/papers/p/v1/main.tex", "text"), [])

    def test_new_edition_builds_its_topic(self):
        self.assertEqual(self.chosen("results/a/papers/p/v2/edition.json", json.dumps(EDITION)), ["results/a"])

    def test_new_declaration_list_builds(self):
        self.assertEqual(self.edited(lean={"main_theorem": "A.main", "declarations": ["A.other"]}), ["results/a"])

    def test_new_proof_commit_builds(self):
        self.assertEqual(self.edited(proof_commit={"sha": "1" * 40}), ["results/a"])

    def test_new_formalization_status_builds(self):
        self.assertEqual(self.edited(formalization="partial", unformalized="Claim 1"), ["results/a"])

    def test_unreadable_edition_builds(self):
        self.assertEqual(self.chosen(V1, "{"), ["results/a"])

    def test_code_builds_only_its_topic(self):
        self.assertEqual(self.chosen("results/b/lean/Main.lean", "changed"), ["results/b"])

    def test_checks_build_every_topic(self):
        self.assertEqual(self.chosen(".github/scripts/check.py", ""), ["results/a", "results/b"])

    def test_approval_workflow_does_not_build(self):
        self.assertEqual(self.chosen(".github/workflows/approval.yml", ""), [])

    def test_main_builds_every_topic(self):
        self.assertEqual(choose_topics.choose(), ["results/a", "results/b"])


if __name__ == "__main__":
    unittest.main()
