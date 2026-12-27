#!/usr/bin/env python3
"""Check a Lake build log for sorry and for axioms beyond Lean's standard three.

Every `#print axioms` command in the modules of the topic's Lean libraries
must appear in the log, so a missing or skipped report fails the check as
well. Files outside the libraries, such as an audit script run separately
with `lake env lean`, are not part of the build and are not counted.
"""
import re
import sys
import tomllib
from pathlib import Path

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def library_sources(topic: Path):
    """Count each module once, including descendants of dotted or overlapping roots."""
    config = tomllib.loads((topic / "lakefile.toml").read_text())
    sources = set()
    for lib in config.get("lean_lib", []):
        root = topic / lib.get("srcDir", ".")
        for name in lib.get("roots", [lib["name"]]):
            module = root.joinpath(*name.split("."))
            source = module.with_suffix(".lean")
            if source.is_file():
                sources.add(source)
            sources.update(module.rglob("*.lean"))
    return sorted(sources)


def main(topic: str, log_path: str) -> int:
    log = Path(log_path).read_text(errors="replace")
    errors = []
    if "declaration uses 'sorry'" in log:
        errors.append("the build reports a declaration that uses sorry")
    reports = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", log, re.S)
    clean = re.findall(r"'([^']+)' does not depend on any axioms", log)
    for name, axioms in reports:
        extra = {a.strip() for a in axioms.split(",") if a.strip()} - ALLOWED
        if extra:
            errors.append(f"{name} depends on {', '.join(sorted(extra))}")
    sources = library_sources(Path(topic))
    expected = sum(len(re.findall(r"^#print axioms ", p.read_text(), re.M)) for p in sources)
    found = len(reports) + len(clean)
    if found < expected:
        errors.append(f"expected {expected} axiom reports in the log, found {found}")
    for e in errors:
        print(f"::error::{topic}: {e}")
    if not errors:
        print(f"{topic}: {found} axiom reports, only {', '.join(sorted(ALLOWED))}")
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main(*sys.argv[1:]))
