#!/usr/bin/env python3
"""Check that each manuscript cites a proof commit whose Lean code is unchanged.

For every TeX file the pull request touches, find links of the form
github.com/nikat/ai-math-results/tree/<SHA>/results/<topic>. The commit must
be an ancestor of HEAD. Between that commit and HEAD the topic may change only
in papers/ and in Markdown files.
"""
import re
import subprocess
import sys

LINK = re.compile(r"github\.com/nikat/ai-math-results/tree/([0-9a-f]{40})/results/([\w.-]+)")


def git(*args: str) -> subprocess.CompletedProcess:
    return subprocess.run(["git", *args], capture_output=True, text=True)


def main(base: str) -> int:
    changed = git("diff", "--name-only", f"{base}...HEAD").stdout.split()
    errors, checked = [], 0
    for path in (p for p in changed if p.endswith(".tex")):
        try:
            text = open(path, encoding="utf-8").read()
        except FileNotFoundError:
            continue
        for sha, topic in set(LINK.findall(text)):
            checked += 1
            if git("merge-base", "--is-ancestor", sha, "HEAD").returncode:
                errors.append(f"{path} cites {sha[:12]}, which is not in this branch")
                continue
            diff = git("diff", "--name-only", sha, "HEAD", "--", f"results/{topic}",
                       f":(exclude)results/{topic}/papers",
                       f":(exclude,glob)results/{topic}/**/*.md").stdout.split()
            if diff:
                errors.append(f"{path} cites {sha[:12]}, but {len(diff)} proof files changed since: {', '.join(diff[:5])}")
    for e in errors:
        print(f"::error::{e}")
    print(f"{checked} cited proof commits checked")
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1]))
