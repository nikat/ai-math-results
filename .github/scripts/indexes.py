#!/usr/bin/env python3
"""Generate the edition tables in the README files from edition.json.

Each table sits between `<!-- editions:start -->` and `<!-- editions:end -->`.
Run without arguments to rewrite the tables, or with --check to fail when a
committed table differs from the generated one.

Tables:
  README.md                               every edition in the collection
  VERIFICATION.md                         every topic and its verification notes
  results/<topic>/papers/README.md        every paper of the topic
  results/<topic>/papers/<paper>/README.md every edition of the paper
"""
import datetime
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
START, END = "<!-- editions:start -->", "<!-- editions:end -->"


def editions():
    found = []
    for path in sorted(ROOT.glob("results/*/papers/*/v*/edition.json")):
        topic, paper, version = path.parts[-5], path.parts[-3], path.parts[-2]
        data = json.loads(path.read_text())
        found.append({"topic": topic, "paper": paper, "version": version,
                      "number": int(version[1:]), "dir": path.parent, **data})
    return sorted(found, key=lambda e: (e["topic"], e["paper"], e["number"]))


def topic_title(topic):
    first = (ROOT / "results" / topic / "README.md").read_text().splitlines()[0]
    return first.lstrip("# ").strip()


def date(text):
    d = datetime.date.fromisoformat(text)
    return f"{d.day} {d.strftime('%B %Y')}"


def preprints(e):
    return " · ".join(f"[{a['name']} {a['id']}]({a['url']})" if a["name"] != "Zenodo"
                      else f"[Zenodo]({a['url']})" for a in e.get("archives", [])) or "—"


def label(e):
    return f"{e['version']} · {e['label']}" if e.get("label") else e["version"]


def formalization(e):
    return {"full": "Proved", "partial": "**Partial**"}.get(e.get("formalization"), "—")


def root_table(all_editions):
    rows = ["| Topic | Paper | Edition in this collection | Main theorem in Lean | Archives |",
            "| --- | --- | --- | --- | --- |"]
    for e in all_editions:
        base = f"results/{e['topic']}"
        rows.append(f"| [{topic_title(e['topic'])}]({base}/README.md) "
                    f"| [{e['title']}]({base}/papers/{e['paper']}/README.md) "
                    f"| [{label(e)}]({base}/papers/{e['paper']}/{e['version']}/README.md) "
                    f"| {formalization(e)} | {preprints(e)} |")
    return rows


def verification_table(all_editions):
    rows = ["| Topic | Scope and provenance |", "| --- | --- |"]
    for topic in sorted({e["topic"] for e in all_editions}):
        rows.append(f"| [{topic_title(topic)}](results/{topic}/README.md) "
                    f"| [results/{topic}/VERIFICATION.md](results/{topic}/VERIFICATION.md) |")
    return rows


def topic_table(items):
    rows = ["| Publication | Latest edition | Main theorem in Lean | Archives |", "| --- | --- | --- | --- |"]
    latest = {}
    for e in items:
        latest[e["paper"]] = e
    for paper, e in latest.items():
        rows.append(f"| [{e['title']}]({paper}/README.md) "
                    f"| [{label(e)}]({paper}/{e['version']}/README.md) "
                    f"| {formalization(e)} | {preprints(e)} |")
    return rows


def paper_table(items):
    rows = ["| Collection | Date | Manuscript | Main theorem in Lean | Archives |", "| --- | --- | --- | --- | --- |"]
    for e in items:
        v = e["version"]
        files = [f"[PDF]({v}/{e['manuscript']['pdf']})", f"[LaTeX]({v}/{e['manuscript']['tex']})"]
        files += [f"[Supplement]({v}/{s['pdf']})" for s in e.get("supplements", [])]
        rows.append(f"| [{label(e)}]({v}/README.md) | {date(e['date'])} "
                    f"| {' · '.join(files)} | {formalization(e)} | {preprints(e)} |")
    return rows


def targets():
    all_editions = editions()
    out = {ROOT / "README.md": root_table(all_editions),
           ROOT / "VERIFICATION.md": verification_table(all_editions)}
    for topic in sorted({e["topic"] for e in all_editions}):
        items = [e for e in all_editions if e["topic"] == topic]
        out[ROOT / "results" / topic / "papers" / "README.md"] = topic_table(items)
        for paper in sorted({e["paper"] for e in items}):
            out[ROOT / "results" / topic / "papers" / paper / "README.md"] = \
                paper_table([e for e in items if e["paper"] == paper])
    return out


def render(text, rows, path):
    pattern = re.compile(re.escape(START) + r".*?" + re.escape(END), re.S)
    if not pattern.search(text):
        raise SystemExit(f"{path.relative_to(ROOT)}: missing {START} ... {END}")
    return pattern.sub(lambda _: "\n".join([START, *rows, END]), text)


def main(check):
    stale = []
    for path, rows in targets().items():
        old = path.read_text()
        new = render(old, rows, path)
        if new != old:
            if check:
                stale.append(str(path.relative_to(ROOT)))
            else:
                path.write_text(new)
                print(f"updated {path.relative_to(ROOT)}")
    for s in stale:
        print(f"::error file={s}::edition table is out of date; run `make indexes`")
    return 1 if stale else 0


if __name__ == "__main__":
    sys.exit(main("--check" in sys.argv))
