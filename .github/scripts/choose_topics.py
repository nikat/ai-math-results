#!/usr/bin/env python3
"""Print the topics whose Lean proofs a change has to rebuild.

  python3 .github/scripts/choose_topics.py             every topic
  python3 .github/scripts/choose_topics.py origin/main topics affected by the pull request

A pull request rebuilds a topic when it changes
  - its code, meaning anything in results/<topic>/ outside papers/;
  - what an edition claims about Lean: a new edition.json, or a change to one of
    the CLAIMS fields. The build then checks the declarations it names.
Manuscripts, READMEs, DOIs and preprint identifiers do not count. Changes to the
checks themselves (anything outside results/ that is not in NO_BUILD) rebuild
every topic.
"""
import json
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
CLAIMS = ("lean", "proof_commit", "formalization", "unformalized")
NO_BUILD = re.compile(r"\.md$|^CITATION\.cff$|^\.zenodo\.json$|^LICENSE"
                      r"|^\.github/workflows/(approval|release)\.yml$|^\.github/dependabot\.yml$")
EDITION = re.compile(r"results/[^/]+/papers/[^/]+/v[^/]*/edition\.json")


def git(*args):
    return subprocess.run(["git", *args], cwd=ROOT, capture_output=True, text=True, check=True).stdout


def claims(revision, path):
    """The Lean claims of an edition, or None when it is missing or unreadable."""
    try:
        data = json.loads(git("show", f"{revision}:{path}"))
        return {key: data.get(key) for key in CLAIMS}
    except (subprocess.CalledProcessError, ValueError, AttributeError):
        return None


def all_topics():
    return sorted(f"results/{p.parent.name}" for p in ROOT.glob("results/*/lakefile.toml"))


def choose(base=None):
    topics = all_topics()
    if base is None:
        return topics
    start = git("merge-base", base, "HEAD").strip()
    chosen = set()
    for path in git("diff", "--no-renames", "--name-only", "-z", start, "HEAD").split("\0"):
        if not path:
            continue
        parts = path.split("/")
        if parts[0] != "results":
            if not NO_BUILD.search(path):
                return topics
        elif len(parts) > 2 and parts[2] != "papers":
            chosen.add("/".join(parts[:2]))
        elif EDITION.fullmatch(path):
            new = claims("HEAD", path)
            if new is None or new != claims(start, path):
                chosen.add("/".join(parts[:2]))
    return [t for t in topics if t in chosen]


if __name__ == "__main__":
    print(" ".join(choose(*sys.argv[1:2])))
