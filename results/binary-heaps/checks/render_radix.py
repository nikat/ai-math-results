#!/usr/bin/env python3
"""Emit integer prefix trees and Lean proofs for the 45 routing layers.

Usage from the Lake root: python3 checks/render_radix.py HeapBounds
The generated tactics ask the Lean kernel to reduce the transition
on each piece. Python supplies candidate values only.
"""
from collections import defaultdict
from pathlib import Path
import sys

GRID = 1 << 112
LIMIT = GRID // 10**16


def transition(h, w, amount):
    states = {2: amount // 2, 3: amount // 2}
    m = 2**h - 1
    den = 2*m + 1
    work = 0
    for event in "0" + w:
        step = defaultdict(int)
        work += len(states)
        for s, x in states.items():
            v, a = divmod(s, 2)
            high = 4*v+3 if a else s
            if event == "1":
                step[high] += x
            else:
                p, q = x // den, (x*m) // den
                if p:
                    step[high] += p
                if q:
                    low = 4*v if a else s
                    step[low] += q
                    step[low+1] += q
        states = step
    out = defaultdict(int)
    for s, x in states.items():
        if s < 2048 and x >= LIMIT:
            out[bin(s // 2)[3:]] += x
    return out, work + len(states)


def tree(t, indent=2):
    if not t:
        return "nil"
    def child(c):
        return tree({w[1:]: x for w, x in t.items() if w.startswith(c)}, indent+2)
    left, right = child("0"), child("1")
    if left == right == "nil":
        return f"(node {t.get('', 0)} 0 nil nil)"
    pad = "\n" + " " * indent
    return f"(node {t.get('', 0)} 0{pad}{left}{pad}{right})"


def word(s):
    return "[" + ",".join("true" if a == "1" else "false" for a in s) + "]"


def render(h, current, lines):
    pieces = {w: transition(h, w, x) for w, x in current.items()}
    def section(prefix):
        seq = {w[len(prefix):]: current[w] for w in current if w.startswith(prefix)}
        work = 0
        dest = defaultdict(int)
        for w in seq:
            part, n = pieces[prefix+w]
            work += n
            for v, value in part.items():
                dest[v] += value
        tag = f"{h}_{prefix}"
        src = "part" + tag if prefix else f"level{h}"
        dst = "value" + tag if prefix else f"level{h-1}"
        claim = "piece" + tag if prefix else f"stage{h}"
        split = work > 22000
        if split:
            sl, dl, hl, _ = section(prefix+"0")
            sr, dr, hr, _ = section(prefix+"1")
        if prefix:
            source = f"node {seq.get('', 0)} 0 {sl} {sr}" if split else tree(seq)
            lines.append(f"private def {src} : Tree := {source}")
        vis = "private " if prefix else ""
        lines.append(f"{vis}def {dst} : Tree := {tree(dest)}")
        w = word(prefix)
        start = f"{vis}theorem {claim} : layer (2^{h}-1) 9 {w} {src} = {dst} :="
        if split:
            proof = (f"  branches (2^{h}-1) {w} {seq.get('', 0)} {sl} {sr} {dl} {dr} {dst}\n"
                     f"    {hl} {hr} (by decide +kernel)")
        else:
            proof = "  eqTree_sound _ _ (by decide +kernel)"
        lines.append(start + "\n" + proof)
        return src, dst, claim, dict(dest)
    return section("")[-1]


def main(directory):
    current = {"": GRID}
    prior = "Radix"
    for first, last in [(50, 32), (31, 23), (22, 18), (17, 14), (13, 12),
                        (11, 10), (9, 9), (8, 8), (7, 7), (6, 6)]:
        name = "Grid" + str(first)
        lines = ["import HeapBounds." + prior,
                 "/-! Generated with checks/render_radix.py. Each transition is checked by kernel reduction. -/",
                 "namespace HeapBounds.Truncation.Routing.Fast\nopen Tree",
                 "set_option Elab.async false\nset_option maxHeartbeats 180000000\nset_option maxRecDepth 10000"]
        if first == 50:
            lines.append("def level50 : Tree := node (2^112) 0 nil nil")
        for h in range(first, last-1, -1):
            current = render(h, current, lines)
        lines.append("end HeapBounds.Truncation.Routing.Fast")
        text = "\n\n".join(lines) + "\n"
        (directory / (name + ".lean")).write_text(text)
        prior = name


if __name__ == "__main__":
    main(Path(sys.argv[1]))
