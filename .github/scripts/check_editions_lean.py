#!/usr/bin/env python3
"""Check each edition's Lean claims against the built topic.

For every edition.json in the topic, elaborate a file that imports the listed
modules, checks every listed declaration and prints the axioms of the main
theorem. Fails if a declaration is missing or the main theorem uses sorry or
an axiom beyond propext, Classical.choice and Quot.sound. Run after lake build.
"""
import json
import re
import subprocess
import sys
from pathlib import Path

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def main(topic: str) -> int:
    topic_dir, failed = Path(topic), False
    for path in sorted(topic_dir.glob("papers/*/v*/edition.json")):
        lean = json.loads(path.read_text())["lean"]
        main_theorem = lean["main_theorem"]
        names = [main_theorem, *lean.get("declarations", [])]
        source = "\n".join([*(f"import {m}" for m in lean["imports"]),
                            *(f"#check @{n}" for n in names),
                            f"#print axioms {main_theorem}", ""])
        probe = topic_dir / ".edition_check.lean"
        probe.write_text(source)
        try:
            run = subprocess.run(["lake", "env", "lean", probe.name], cwd=topic_dir,
                                 capture_output=True, text=True)
        finally:
            probe.unlink()
        out = run.stdout + run.stderr
        problems = [l for l in out.splitlines() if "error" in l]
        m = re.search(rf"'{re.escape(main_theorem)}' depends on axioms: \[([^\]]*)\]", out, re.S)
        axioms = {a.strip() for a in m.group(1).split(",")} if m else set()
        if run.returncode or problems:
            problems = problems or [out.strip()[-500:]]
        if not m and f"'{main_theorem}' does not depend on any axioms" not in out:
            problems.append(f"no axiom report for {main_theorem}")
        if axioms - ALLOWED:
            problems.append(f"{main_theorem} depends on {', '.join(sorted(axioms - ALLOWED))}")
        for p in problems:
            print(f"::error file={path}::{p}")
        if problems:
            failed = True
        else:
            print(f"{path}: {len(names)} declarations found; {main_theorem} uses only standard axioms")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1]))
