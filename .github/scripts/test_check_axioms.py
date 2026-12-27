"""Regression tests for the Lake source inventory and build log check."""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from check_axioms import library_sources, main


class AxiomCoverage(unittest.TestCase):
    def setUp(self):
        directory = TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.topic = Path(directory.name)
        self.config = self.topic / "lakefile.toml"

    def test_explicit_roots_require_every_report(self):
        self.config.write_text('[[lean_lib]]\nname = "Main"\nroots = ["Main", "Other.Part"]\n')
        (self.topic / "Other").mkdir()
        names = [f"claim{i}" for i in range(18)]
        for path, group in [("Main.lean", names[:6]), ("Other/Part.lean", names[6:])]:
            (self.topic / path).write_text("".join(f"#print axioms {n}\n" for n in group))
        log = self.topic / "build.log"
        for count in (6, 18):
            log.write_text("".join(f"'{n}' depends on axioms: [propext]\n" for n in names[:count]))
            with redirect_stdout(StringIO()) as output:
                status = main(str(self.topic), str(log))
            self.assertEqual(status, int(count != 18))
            if count == 6:
                self.assertIn("expected 18 axiom reports in the log, found 6", output.getvalue())

    def test_default_root_and_overlaps_exclude_standalone_files(self):
        self.config.write_text('[[lean_lib]]\nname = "A"\nsrcDir = "lean"\n'
                               '[[lean_lib]]\nname = "B"\nsrcDir = "lean"\nroots = ["A.Nested"]\n')
        src = self.topic / "lean"
        (src / "A" / "Nested").mkdir(parents=True)
        files = [src / name for name in ("A.lean", "A/Nested.lean", "A/Nested/C.lean")]
        for path in [*files, src / "Audit.lean", src / "B.lean"]:
            path.touch()
        self.assertCountEqual(library_sources(self.topic), files)


if __name__ == "__main__":
    unittest.main()
