#!/usr/bin/env python3
"""Static checks for the collection. No Lean build is needed.

  python3 .github/scripts/check_collection.py            whole repository
  python3 .github/scripts/check_collection.py origin/main also checks the pull request diff

Whole repository: English-only text, no private links or credentials, valid
edition.json files, relative Markdown links and anchors, edition tables in
sync with edition.json, and PDFs that cite the recorded proof commit.

Pull request diff: at most one new edition, confined to its topic, released manuscripts unchanged,
and a cited proof commit that is in this branch with its proofs unchanged
since, or else publicly visible in its own GitHub repository.
"""
import json
import os
import re
import subprocess
import sys
from pathlib import Path
from urllib.error import HTTPError, URLError
from urllib.parse import unquote
from urllib.request import Request, urlopen

ROOT = Path(__file__).resolve().parents[2]
SELF = Path(__file__).resolve()
REPO = "github.com/nikat/ai-math-results"
TEXT = {".md", ".tex", ".lean", ".py", ".json", ".toml", ".yml", ".yaml", ".cff", ".txt", ""}
LEAKS = [
    (r"github\.com/nikat/ai-math-" + r"drafts", "link to the private drafts repository"),
    (r"chat(gpt)?\.(openai\.)?com/(c|share|g)/", "link to a ChatGPT conversation"),
    (r"claude\.ai/(chat|code|share)/", "link to a Claude conversation"),
    (r"(?<![\w.])/(Users|home)/[\w.-]+/", "local file path"),
    (r"file://", "local file URL"),
    (r"-----BEGIN [A-Z ]*PRIVATE KEY-----", "private key"),
    (r"\b(ghp|gho|ghs|github_pat)_[A-Za-z0-9_]{20,}", "GitHub token"),
    (r"\bsk-[A-Za-z0-9_-]{20,}", "API key"),
]
REQUIRED = ["title", "date", "authors", "summary", "manuscript", "lean", "formalization",
            "proof_commit", "ai_contribution", "license"]
errors = []


def error(path, message, line=None):
    where = f"file={path}" + (f",line={line}" if line else "")
    errors.append(f"::error {where}::{message}")


def git(*args):
    return subprocess.run(["git", *args], cwd=ROOT, capture_output=True, text=True)


def tracked():
    return [ROOT / p for p in git("ls-files").stdout.splitlines() if (ROOT / p).is_file()]


def check_text(files):
    for path in files:
        if path.suffix not in TEXT or path == SELF:
            continue
        rel = path.relative_to(ROOT)
        if rel.parts[0] == "reviews":
            error(rel, "release reviews stay in the private workspace")
        for n, line in enumerate(path.read_text(errors="replace").splitlines(), 1):
            if re.search(r"[\u0400-\u04FF]", line):
                error(rel, "non-English (Cyrillic) text; the collection is English only", n)
            for pattern, what in LEAKS:
                if re.search(pattern, line):
                    error(rel, what, n)


def github_slug(heading):
    heading = re.sub(r"[`*_]|\[([^\]]*)\]\([^)]*\)", r"\1", heading.strip().lower())
    return re.sub(r"[^\w\- ]", "", heading).replace(" ", "-")


def check_topics():
    for lakefile in sorted(ROOT.glob("results/*/lakefile.*")):
        topic = lakefile.parent
        for name in ("README.md", "VERIFICATION.md", "Makefile", "lean-toolchain"):
            if not (topic / name).is_file():
                error(topic.relative_to(ROOT), f"every topic needs {name}")


def slugs(markdown):
    seen, out = {}, set()
    for heading in re.findall(r"^#+ (.*)$", markdown, re.M):
        slug = github_slug(heading)
        n = seen.get(slug, 0)
        seen[slug] = n + 1
        out.add(f"{slug}-{n}" if n else slug)
    return out


def check_links(files):
    link = re.compile(r"(?<!!)\[[^\]]*\]\(([^)\s]+)\)|!\[[^\]]*\]\(([^)\s]+)\)")
    for path in (p for p in files if p.suffix == ".md"):
        rel = path.relative_to(ROOT)
        text = re.sub(r"```.*?```", lambda m: "\n" * m.group().count("\n"), path.read_text(), flags=re.S)
        for n, line in enumerate(text.splitlines(), 1):
            for m in link.finditer(line):
                target = m.group(1) or m.group(2)
                if re.match(r"^[a-z][a-z+.-]*:", target):
                    continue
                file_part, _, anchor = target.partition("#")
                dest = (path.parent / unquote(file_part)).resolve() if file_part else path
                if not dest.exists():
                    error(rel, f"broken link {target}", n)
                    continue
                if not anchor or dest.is_dir():
                    continue
                line_anchor = re.fullmatch(r"L(\d+)(-L(\d+))?", anchor)
                if line_anchor:
                    last = int(line_anchor.group(3) or line_anchor.group(1))
                    if last > len(dest.read_text(errors="replace").splitlines()):
                        error(rel, f"{target} points past the end of the file", n)
                elif dest.suffix == ".md":
                    if anchor.lower() not in slugs(dest.read_text()):
                        error(rel, f"{target} has no matching heading", n)


def pdf_links(pdf):
    from pypdf import PdfReader
    reader, found = PdfReader(pdf), []
    for page in reader.pages:
        found.append(page.extract_text() or "")
        for annot in page.get("/Annots") or []:
            action = annot.get_object().get("/A")
            if action and "/URI" in action.get_object():
                found.append(str(action.get_object()["/URI"]))
    return "\n".join(found)


def formalization_problem(data):
    """Say whether Lean proves the main theorem of the paper, and if not, what is missing."""
    status, missing = data.get("formalization"), data.get("unformalized")
    if status not in ("full", "partial"):
        return 'formalization must be "full" or "partial"'
    if status == "partial" and not (isinstance(missing, str) and missing.strip()):
        return "a partial formalization must describe in unformalized what Lean does not prove"
    if status == "full" and missing is not None:
        return "unformalized is only for a partial formalization"
    return None


def check_editions(changed):
    for path in sorted(ROOT.glob("results/*/papers/*/v*/edition.json")):
        rel, folder = path.relative_to(ROOT), path.parent
        try:
            data = json.loads(path.read_text())
        except json.JSONDecodeError as e:
            error(rel, f"invalid JSON: {e}")
            continue
        for key in REQUIRED:
            if key not in data:
                error(rel, f"missing {key}")
        if not re.fullmatch(r"\d{4}-\d{2}-\d{2}", str(data.get("date", ""))):
            error(rel, "date must be YYYY-MM-DD")
        for a in data.get("authors", []):
            if "orcid" in a and not re.fullmatch(r"\d{4}-\d{4}-\d{4}-\d{3}[\dX]", a["orcid"]):
                error(rel, f"malformed ORCID {a['orcid']}")
        docs = [data.get("manuscript", {})] + data.get("supplements", [])
        for doc in docs:
            for kind in ("pdf", "tex"):
                if doc.get(kind) and not (folder / doc[kind]).exists():
                    error(rel, f"{kind} file {doc[kind]} does not exist")
        lean = data.get("lean", {})
        if not lean.get("main_theorem") or not lean.get("imports"):
            error(rel, "lean.main_theorem and lean.imports are required")
        if "formalization" in data and formalization_problem(data):
            error(rel, formalization_problem(data))
        for a in data.get("archives", []):
            if not str(a.get("url", "")).startswith("https://"):
                error(rel, f"archive {a.get('name')} needs an https URL")
        proof = data.get("proof_commit", {})
        sha = proof.get("sha", "")
        if not re.fullmatch(r"[0-9a-f]{40}", sha):
            error(rel, "proof_commit.sha must be a full 40-character SHA")
            continue
        if changed is not None and not any(str(c).startswith(str(folder.relative_to(ROOT))) for c in changed):
            continue
        manuscript = data.get("manuscript", {})
        tex, pdf = folder / manuscript.get("tex", ""), folder / manuscript.get("pdf", "")
        if tex.is_file() and sha not in tex.read_text(errors="replace"):
            error(rel, f"{manuscript.get('tex')} does not cite proof commit {sha[:12]}")
        if pdf.is_file() and sha not in pdf_links(pdf):
            error(rel, f"{manuscript.get('pdf')} does not cite proof commit {sha[:12]}; rebuild the PDF from the TeX")
        if changed is not None:
            if REPO in proof.get("repository", ""):
                check_proof_commit(rel, folder, sha)
            else:
                check_public_commit(rel, proof.get("repository", ""), sha)


def check_proof_commit(rel, folder, sha):
    topic = folder.relative_to(ROOT).parts[1]
    if git("merge-base", "--is-ancestor", sha, "HEAD").returncode:
        error(rel, f"proof commit {sha[:12]} is not in this branch")
        return
    moved = git("diff", "--name-only", sha, "HEAD", "--", f"results/{topic}",
                f":(exclude)results/{topic}/papers", f":(exclude,glob)results/{topic}/**/*.md").stdout.split()
    # The standalone replay driver is outside the Lake proof modules. For a
    # tagged edition, its original version must still match the cited commit.
    # Keep checking every proof file against HEAD, including on metadata PRs.
    driver = "results/vector-subtraction/Replay.lean"
    if moved == [driver]:
        tag = f"refs/tags/{topic}/{folder.parent.name}-{folder.name}"
        if (git("merge-base", "--is-ancestor", tag, "HEAD").returncode == 0
                and git("diff", "--quiet", sha, tag, "--", driver).returncode == 0):
            return
    if moved:
        error(rel, f"proofs changed after the cited commit {sha[:12]}: {', '.join(moved[:5])}")


def check_public_commit(rel, repository, sha):
    """A proof commit outside this repository must be readable by anyone."""
    m = re.fullmatch(r"https://github\.com/([\w.-]+/[\w.-]+?)(\.git)?/?", repository)
    if not m:
        error(rel, f"proof_commit.repository must be a public GitHub repository URL, not {repository!r}")
        return
    headers = {"Accept": "application/vnd.github+json"}
    if os.environ.get("GITHUB_TOKEN"):  # the workflow token reads only this repository
        headers["Authorization"] = f"Bearer {os.environ['GITHUB_TOKEN']}"
    try:
        urlopen(Request(f"https://api.github.com/repos/{m.group(1)}/commits/{sha}", headers=headers),
                timeout=30).close()
    except HTTPError as e:
        error(rel, f"proof commit {sha[:12]} is not publicly visible in {repository} (HTTP {e.code})")
    except URLError as e:
        error(rel, f"could not reach GitHub to check proof commit {sha[:12]}: {e.reason}")


def check_diff(base):
    changed = [Path(p) for p in git("diff", "--name-only", f"{base}...HEAD").stdout.split()]
    touched = {p.parts[:5] for p in changed if len(p.parts) > 5 and p.parts[0] == "results"
               and p.parts[2] == "papers" and re.fullmatch(r"v\d+", p.parts[4])}
    editions = {e for e in touched if git("cat-file", "-e", f"{base}:{'/'.join(e)}").returncode}
    if len(editions) > 1:
        error("README.md", "a release pull request adds one edition; found "
              + ", ".join("/".join(e[1:5]) for e in sorted(editions)))
    if editions:
        _, topic, _, paper, version = next(iter(editions))
        allowed = (f"results/{topic}/", "README.md", "VERIFICATION.md", "Makefile")
        for p in changed:
            s = str(p)
            if not s.startswith(allowed):
                error(s, f"outside the release of {topic}/{paper}/{version}")
            elif s.startswith(f"results/{topic}/papers/") and not (
                    s.startswith(f"results/{topic}/papers/{paper}/{version}/")
                    or s in (f"results/{topic}/papers/README.md", f"results/{topic}/papers/{paper}/README.md")):
                error(s, f"outside the release of {topic}/{paper}/{version}")
    for tag in git("tag", "--list").stdout.split():
        m = re.fullmatch(r"([\w.-]+)/([\w.-]+)-v(\d+)", tag)
        if not m:
            continue
        folder = f"results/{m.group(1)}/papers/{m.group(2)}/v{m.group(3)}"
        frozen = git("diff", "--name-only", tag, "HEAD", "--", f"{folder}/*.tex", f"{folder}/*.pdf").stdout.split()
        for f in frozen:
            error(f, f"released with {tag}; start a new edition instead of editing it")
    return changed


def check_indexes():
    result = subprocess.run([sys.executable, str(ROOT / ".github/scripts/indexes.py"), "--check"],
                            capture_output=True, text=True)
    errors.extend(line for line in result.stdout.splitlines() if line.startswith("::error"))


def main(base=None):
    files = tracked()
    changed = check_diff(base) if base else None
    check_text(files)
    check_topics()
    check_links(files)
    check_editions(changed)
    check_indexes()
    for e in errors:
        print(e)
    print(f"{len(files)} files checked, {len(errors)} problems")
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main(*sys.argv[1:2]))
