"""Compare the v1 manuscript against the literal programs and Lean declarations."""
import argparse
import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
V1 = ROOT / "papers/guard/v1"


def program(path, entry, rows):
    header, *lines = path.read_text().splitlines()
    assert header == f"entry={entry}" and len(lines) == rows
    arms = {}
    for i, line in enumerate(lines):
        q, zero, one = line.split()
        assert q == str(i)
        for bit, arm in enumerate((zero, one)):
            assert re.fullmatch(r"[01][LR]\d+", arm) and int(arm[2:]) < rows
            arms[i, bit] = arm
    return arms


def check_tables(tex):
    # The three columns of Table 1 contain the literal Guard25 entries.
    arm = r"\\text(?:tt|bf)\{([01][LR]\d+)\}"
    rows = re.findall(r"(\d+) & " + arm + " & " + arm, tex)
    printed = {(int(q), x): a for q, *actions in rows for x, a in enumerate(actions)}
    assert len(rows) == 25 and printed == program(ROOT / "lean/Guard25.tm", 22, 25)
    assert tex.count(r"\textbf{1R23}") == 1 and printed[22, 0] == "1R23"
    # The caption explicitly describes the delta for Guard26.
    assert ("For Guard26 replace $1R23$ in row 22 by $1R25$ "
            "and append row $25=(0R24,1L6)$.") in " ".join(tex.split())
    companion = printed | {(22, 0): "1R25", (25, 0): "0R24", (25, 1): "1L6"}
    assert companion == program(ROOT / "lean/Guard26.tm", 22, 26)
    print("Table 1 and its caption match all 102 arms in the two files.")
    return printed


def compare_stair(path, table):
    # Undo the public relabeling in both source and target states.
    def swap(q):
        return {0: 19, 19: 0}.get(q, q)

    src = program(path, 0, 26)
    restored = {(swap(q), x): a[:2] + str(swap(int(a[2:]))) for (q, x), a in src.items()}
    changed = sorted(k for k, v in table.items() if restored[k] != v)
    assert changed == [(2, 0), (6, 0), (6, 1), (7, 0), (7, 1), (9, 0), (11, 0),
                       (19, 0), (21, 0), (22, 0), (23, 0), (23, 1), (24, 0), (24, 1)]
    print("Stair26 comparison passed. Of the 50 retained arms, 36 agree and 14 differ.")


def check_proof_link(meta, tex):
    """A draft has no revision. The release process assigns the public proof commit."""
    proof = meta["proof_commit"]
    repo = "https://github.com/nikat/ai-math-results"
    assert proof["repository"] == repo, "Use the public proof repository."
    sha = proof["sha"]
    prefix = f"{repo}/tree/"
    active = "\n".join(line.split("%", 1)[0] for line in tex.splitlines())
    assert "Draft for review" not in active
    assert active.index("Code and formal verification") < active.index(r"\begin{thebibliography}")
    if sha == "":
        assert not meta["archives"], "An archived edition needs a public proof commit."
        assert f"{prefix}FULL_SHA/results/pa-beepers" in tex
        assert prefix not in active and "FULL_SHA" not in active, "Keep the placeholder inactive."
        print("Draft only. The public proof commit is pending.")
        return
    assert re.fullmatch(r"[0-9a-f]{40}", sha), "Use the full public proof SHA."
    url = f"{prefix}{sha}/results/pa-beepers"
    assert any(cmd + "{" + url + "}" in active for cmd in (r"\href", r"\url")), url
    assert "FULL_SHA" not in active
    print("The manuscript cites the public topic URL recorded by the edition.")


def check_declarations(meta):
    lean = meta["lean"]
    names = [lean["main_theorem"], *lean["declarations"]]
    assert lean["imports"] == ["Guard"] and names[0] == "Guard.certificate"
    assert len(set(names)) == len(names)
    assert all(re.fullmatch(r"[A-Za-z0-9_.]+", n) for n in names)
    source = "import Guard\n" + "".join(f"#check {n}\n" for n in names)
    result = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=ROOT, input=source,
                            text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if result.returncode:
        raise SystemExit(result.stdout)
    for name in names:
        assert re.search("^" + re.escape(name) + r"\s", result.stdout, re.MULTILINE), name
    print(f"Lean resolved all {len(names)} declarations under their canonical names.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run this script without -O.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stair", type=Path, help="Optional upstream machines/M26/machine.tm")
    args = parser.parse_args()
    meta = json.loads((V1 / "edition.json").read_text())
    tex = (V1 / meta["manuscript"]["tex"]).read_text()
    assert (V1 / meta["manuscript"]["pdf"]).is_file()
    assert (V1 / meta["contributions"]).is_file()
    check_proof_link(meta, tex)
    table = check_tables(tex)
    if args.stair:
        compare_stair(args.stair, table)
    check_declarations(meta)
