#!/usr/bin/env python3
"""Publish a GitHub release for each edition that has no tag yet.

The tag is <topic>/<paper>-vN on the given commit. The release notes come
from edition.json; Zenodo uses them as the description of the archive.
Writes .release-created when at least one release was published.
"""
import json
import subprocess
import sys
from pathlib import Path

REPO = "https://github.com/nikat/ai-math-results"


def notes(e, folder, tag):
    blob = f"{REPO}/blob/{tag}/{folder}"
    lines = [e["summary"], ""]
    lines.append(f"- Paper: [{e['manuscript']['pdf']}]({blob}/{e['manuscript']['pdf']}) "
                 f"([TeX]({blob}/{e['manuscript']['tex']}))")
    for s in e.get("supplements", []):
        lines.append(f"- Supplement: [{s['title']}]({blob}/{s['pdf']})")
    lines.append(f"- Main theorem in Lean: `{e['lean']['main_theorem']}`, checked to use only "
                 "`propext`, `Classical.choice` and `Quot.sound`")
    lines.append(f"- Proof revision cited by the paper: {e['proof_commit']['repository']}"
                 f"/tree/{e['proof_commit']['sha']}")
    archives = [f"[{a['name']} {a['id']}]({a['url']})" for a in e.get("archives", [])]
    if archives:
        lines.append(f"- Archives: {' · '.join(archives)}")
    authors = ", ".join(a["name"] for a in e["authors"])
    lines += ["", f"Authors: {authors}. {e['ai_contribution']}",
              f"License: {e['license']}. [Edition page]({blob}/README.md)"]
    return "\n".join(lines)


def main(sha):
    tags = set(subprocess.run(["git", "tag", "--list"], capture_output=True, text=True).stdout.split())
    created = 0
    for path in sorted(Path("results").glob("*/papers/*/v*/edition.json")):
        topic, paper, version = path.parts[1], path.parts[3], path.parts[4]
        tag = f"{topic}/{paper}-{version}"
        if tag in tags:
            continue
        e = json.loads(path.read_text())
        title = f"{e['title']} ({e.get('label', version)}, collection {version})"
        body = Path("release-notes.md")
        body.write_text(notes(e, path.parent.as_posix(), tag))
        subprocess.run(["gh", "release", "create", tag, "--target", sha, "--title", title,
                        "--notes-file", str(body)], check=True)
        print(f"released {tag}")
        created += 1
    if created:
        Path(".release-created").write_text(str(created))
    else:
        print("no new editions")


if __name__ == "__main__":
    main(sys.argv[1])
