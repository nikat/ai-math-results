#!/usr/bin/env python3
"""Check for quotients preserving a fixed state map and the tape/head trace.
Run python3 quotient.py Guard25.tm Guard26.tm
The 25-state case even ignores the mark. For 26 states the distinguished
arrival state must remain distinguished. No redesigned machine is excluded.
"""
from pathlib import Path
import sys


def check(file):
    header, *lines = Path(file).read_text().splitlines()
    n = len(lines)
    assert header == "entry=22" and n in (25, 26)
    table = []
    for i, line in enumerate(lines):
        row, *arms = line.split()
        assert int(row) == i and len(arms) == 2
        table.append([(int(a[0]), 1 if a[1] == "R" else -1, int(a[2:])) for a in arms])
    seen, tape = set(), set()
    q, h = 22, 0
    for t in range(13592):
        b = int(h in tape)
        seen.add((q, b))
        w, d, q = table[q][b]
        (tape.add if w else tape.discard)(h)
        h += d
    assert seen == {(q, b) for q in range(n) for b in (0, 1)} - {(25, 1)}
    # States sharing a label must have equal written bits, directions and
    # successor labels on both inputs. The singleton beep state needs no
    # comparison with another state, so its unseen arm is immaterial.
    colors = [int(q == 25) for q in range(n)]
    counts = [len(set(colors))]
    for _ in range(2):
        keys = [(colors[q], tuple((w, d, colors[r]) for w, d, r in row))
                for q, row in enumerate(table)]
        colors = [keys.index(k) for k in keys]
        counts.append(len(set(colors)))
    assert counts == ([1, 12, 25] if n == 25 else [2, 14, 26])
    print(f"{file} — {len(seen)} arms seen on blank tape, class counts {counts}")


if __name__ == "__main__":
    if not __debug__ or len(sys.argv) != 3:
        raise SystemExit("Run python3 quotient.py Guard25.tm Guard26.tm without -O")
    for path in sys.argv[1:]:
        check(path)
