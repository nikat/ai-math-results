#!/usr/bin/env python3
"""Publish new editions and recover interrupted releases with an existing tag.

The tag is <topic>/<paper>-vN on the given commit. The release notes come
from edition.json; Zenodo uses them as the description of the archive.
Writes .release-created when at least one release was published.
"""
import subprocess
import sys
from pathlib import Path

from check_axioms import ALLOWED
from indexes import ROOT, editions

REPO = "https://github.com/nikat/ai-math-results"


def notes(e, folder, tag):
    blob = f"{REPO}/blob/{tag}/{folder}"
    lines = [e["summary"], ""]
    lines.append(f"- Paper: [{e['manuscript']['pdf']}]({blob}/{e['manuscript']['pdf']}) "
                 f"([TeX]({blob}/{e['manuscript']['tex']}))")
    for s in e.get("supplements", []):
        lines.append(f"- Supplement: [{s['title']}]({blob}/{s['pdf']})")
    if e["formalization"] == "partial":
        lines.append(f"- **Partial formalization.** Not proved in Lean: {e['unformalized']}")
    kind = "Main theorem" if e["formalization"] == "full" else "Principal theorem"
    lines.append(f"- {kind} in Lean: `{e['lean']['main_theorem']}`, checked to use only "
                 + ", ".join(f"`{a}`" for a in sorted(ALLOWED)))
    lines.append(f"- Proof revision cited by the paper: {e['proof_commit']['repository']}"
                 f"/tree/{e['proof_commit']['sha']}")
    archives = [f"[{a['name']} {a['id']}]({a['url']})" for a in e.get("archives", [])]
    if archives:
        lines.append(f"- Archives: {' · '.join(archives)}")
    authors = ", ".join(a["name"] for a in e["authors"])
    lines += ["", f"Authors: {authors}. {e['ai_contribution']}",
              f"License: {e['license']}. [Edition page]({blob}/README.md)"]
    return "\n".join(lines)


def release_options(sha, tag, folder, tags, archives):
    if tag not in tags:
        return ["--target", sha]
    # GitHub can create the tag before returning a server error. Never
    # republish archived editions or compete with a release (even a draft).
    if archives:
        return None
    releases = subprocess.check_output(
        ["gh", "api", "--paginate", "repos/{owner}/{repo}/releases?per_page=100",
         "--jq", ".[].tag_name"], text=True)
    if tag in releases.splitlines():
        return None
    # Keep the original target and require the tagged edition to match.
    ref = f"refs/tags/{tag}"
    target = subprocess.check_output(["git", "rev-parse", f"{ref}^{{commit}}"], text=True).strip()
    subprocess.run(["git", "merge-base", "--is-ancestor", target, sha], check=True)
    subprocess.run(["git", "diff", "--exit-code", "--quiet", target, sha, "--", folder], check=True)
    return ["--verify-tag", "--target", target]


def main(sha):
    tags = set(subprocess.check_output(["git", "tag", "--list"], text=True).split())
    created = 0
    for e in editions():
        tag = f"{e['topic']}/{e['paper']}-{e['version']}"
        folder = e["dir"].relative_to(ROOT).as_posix()
        options = release_options(sha, tag, folder, tags, e.get("archives"))
        if options is None:
            continue
        title = f"{e['title']} ({e.get('label', e['version'])}, collection {e['version']})"
        body = Path("release-notes.md")
        body.write_text(notes(e, folder, tag))
        subprocess.run(["gh", "release", "create", tag, *options, "--title", title,
                        "--notes-file", str(body)], check=True)
        print(f"released {tag}")
        created += 1
    if created:
        Path(".release-created").write_text(str(created))
    else:
        print("no new editions")


if __name__ == "__main__":
    main(sys.argv[1])
