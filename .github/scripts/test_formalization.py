"""Check that an edition cannot hide a partial formalization."""
import unittest
from pathlib import Path

from check_collection import ROOT, formalization_problem
from indexes import editions, formalization
from release import notes


class FormalizationTests(unittest.TestCase):
    def test_status_is_explicit(self):
        for good in ({"formalization": "full"}, {"formalization": "partial", "unformalized": "Claim 1"}):
            self.assertIsNone(formalization_problem(good))
        for bad in ({}, {"formalization": "yes"}, {"formalization": "partial"},
                    {"formalization": "partial", "unformalized": " "},
                    {"formalization": "full", "unformalized": "Claim 1"}):
            self.assertIsNotNone(formalization_problem(bad))

    def test_partial_status_is_shown(self):
        edition = dict(editions()[0], formalization="partial", unformalized="Claim 1")
        folder = Path(edition["dir"]).relative_to(ROOT)
        self.assertIn("Partial", formalization(edition))
        self.assertIn("Not proved in Lean: Claim 1", notes(edition, folder, "tag"))
        edition["formalization"] = "full"
        self.assertNotIn("Not proved", notes(edition, folder, "tag"))


if __name__ == "__main__":
    unittest.main()
