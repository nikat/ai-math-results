#!/usr/bin/env python3
"""Count supports of the planned inventories and check two finite witnesses.

The comparison kernels and product components are those of the edition.
Run with Python 3.11 or later and assertions enabled. The two support counts
use different representations and no saved tables.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import cache
from math import comb
from pathlib import Path

from check_inventory import lower, node, visit
from check_prices import sources


@cache
def image(group, high):
    """Union of the positive images of individual 31-key states."""
    out = set()
    for w in group:
        _, law = visit(w, high)
        assert min(law.values()) > 0 and sum(law.values()) == 1
        out.update(law)
    return frozenset(out)


def push(pieces, how):
    """Apply H, L, or L conditional on emitting low ('-') at height five."""
    assert how in ("L", "H", "-")
    result = set()
    for mark, first, second in pieces:
        assert mark in ("U", "D")
        choices = [(first, second)]
        if mark == "U":
            choices.append((second, first))
        for a, b in choices:
            if how != "-":
                result.add(("D", image(a, True), b))
            if how != "H":
                names = image(a, False)
                # A G return keeps its label in the distinguished slot of Q.
                # Changing G to D there is a bijection onto directed skeletons.
                free = frozenset(w for w in names if w.startswith("G"))
                if free:
                    result.add(("Q", free, b))
                if names-free:
                    result.add(("U", names-free, b))
    return result


def profiles(blocks, weights=None):
    """Partition parent words by the set of named unions containing them.

    A piece is (root mark, first factor set, second factor set). For each
    child build the two bit masks of pieces allowing it in the two slots.
    In higher layers the child can itself represent a part of known size.
    """
    answer = Counter()
    for mark in "UDQ":
        names, first, second = defaultdict(int), defaultdict(int), defaultdict(int)
        flag = 1
        for role, pieces in blocks.items():
            for t, a, b in pieces:
                if t != mark:
                    continue
                names[role] |= flag
                for w in a:
                    first[w] |= flag
                for w in b:
                    second[w] |= flag
                flag <<= 1
        counts = Counter()
        for w in first.keys() | second.keys():
            counts[first[w], second[w]] += weights[w] if weights is not None else 1
        for (a, b), x in counts.items():
            for (c, d), y in counts.items():
                if mark == "U" and (c, d) < (a, b):
                    continue
                hits = a & d
                if mark == "U":
                    hits |= c & b
                if hits:
                    p = frozenset(z for z, mask in names.items() if mask & hits)
                    same = mark == "U" and (a, b) == (c, d)
                    answer[p] += comb(x+1, 2) if same else x*y
    return answer


def by_rows(blocks):
    """Second count at height five. Explicitly index the 31-key words.

    In each row, the set of possible second words is an integer bit set.
    Normalize U by requiring the second index to be at most the first.
    """
    answer = Counter()
    for mark in "UDQ":
        rows = defaultdict(list)
        words = sorted({x for parts in blocks.values() for t, a, b in parts
                        if t == mark for side in (a, b) for x in side})
        ranks = {w: i for i, w in enumerate(words)}

        @cache
        def bits(group):
            return sum(1 << ranks[w] for w in group)

        for role, pieces in blocks.items():
            for t, a, b in pieces:
                if t != mark:
                    continue
                group = (role, bits(b))
                for w in a:
                    rows[w].append(group)
                if mark == "U":
                    group = (role, bits(a))
                    for w in b:
                        rows[w].append(group)
        for i, w in enumerate(words):
            available = defaultdict(int)
            for role, subset in rows[w]:
                available[role] |= subset
            masks = {}
            for role, cols in available.items():
                if mark == "U":
                    cols &= (1 << (i+1))-1
                if not cols:
                    continue
                partition = {}
                unseen = cols
                for pattern, prev in masks.items():
                    inside = prev & cols
                    if inside:
                        partition[pattern | {role}] = inside
                        unseen ^= inside
                    if inside != prev:
                        partition[pattern] = prev ^ inside
                if unseen:
                    partition[frozenset([role])] = unseen
                masks = partition
            for key, cols in masks.items():
                answer[key] += cols.bit_count()
    return answer


def above(children, rules):
    """Check each upper partition again by counting ordered pairs."""
    use = {name: frozenset(p for p in children if name in p)
           for p in children for name in p}
    blocks = {name: [(t, use[a], use[b]) for t, a, b in rows]
              for name, rows in rules.items()}
    result = profiles(blocks, children)
    twice = Counter()
    for tag in "UD":
        for a, x in children.items():
            for b, y in children.items():
                key = frozenset(name for name, rows in rules.items() if
                    any(t == tag and ((i in a and j in b) or
                        (t == "U" and i in b and j in a)) for t, i, j in rows))
                if key:
                    twice[key] += x*y+(x if a == b else 0) if tag == "U" else 2*x*y
    assert twice == Counter({p: 2*n for p, n in result.items()})
    return result


def sizes(parts):
    return {s: sum(n for p, n in parts.items() if s in p) for p in parts for s in p}


def supports():
    _, law = lower()
    assert min(law.values()) > 0 and sum(law.values()) == 1 and len(law) == 586
    groups = sources()

    def start(*labels):
        terms = set()
        for key in labels:
            for weight, tag, a, b in groups[key]:
                assert weight > 0 and tag == "U"
                assert min(p for _, p in a+b) > 0
                terms.add((tag, frozenset(dict(a)), frozenset(dict(b))))
        return terms

    w = start("W")
    x = start("X", "Z")
    m, low = push(w, "-"), push(x, "L")
    blocks = {"W": w, "M": m, "LW": push(w, "L"), "HW": push(w, "H"),
              "LM": push(m, "L"), "HM": push(m, "H"),
              "X": x, "LX": low, "HX": push(x, "H"),
              "LLX": push(low, "L"), "HLX": push(low, "H")}
    fifth = profiles(blocks)
    assert len(fifth) == 19 and fifth == by_rows(blocks)
    assert all(not {"W", "X"} <= p for p in fifth)
    assert sizes(fifth)["W"]+sizes(fifth)["X"] == sum(profiles({"T": start("T")}).values())
    # Direct evaluation of all selected X and Z words serves as a check
    # on the visit of one side of a rectangle in push().
    initial = {node(tag, i, j) for tag, a, b in x for i in a for j in b}
    after = image(frozenset(initial), False)
    for label, actual in (("X", initial), ("LX", after),
                          ("HX", image(frozenset(initial), True)),
                          ("LLX", image(after, False)), ("HLX", image(after, True))):
        assert sizes(fifth)[label] == len(actual)

    sixth = above(fifth, {
        "W": [("U", "M", "W")],
        "Y": [("D", "HW", "W")],
        "X": [("U", "LX", "X")],
        "M": [("U", "LM", "W"), ("U", "LW", "M")],
        "H": [("D", "HM", "W"), ("D", "HW", "M")],
        "L": [("U", "LLX", "X"), ("U", "LX", "LX"),
              ("D", "HLX", "X"), ("D", "HX", "LX")]})
    seventh = above(sixth, {
        "W": [("U", "M", "W")],
        "Y": [("D", "H", "W")],
        "X": [("U", "L", "X")]})
    assert len(sixth) == 12 and len(seventh) == 4
    rows = [tuple(sizes(p)[s] for s in names) for p, names in
            ((fifth, "XW"), (sixth, "XYW"), (seventh, "XYW"))]
    assert rows == [(213, 951681), (1537434, 2201610260271, 4104574760064),
                    (98354130756525, 74685008328941467800254208, 160628484563669762416644672)]
    assert 5*105057**2 < 2**36 and sum(rows[1]) < 2**43 and sum(rows[2]) < 2**88
    note = Path(__file__).with_name("support.md")
    if note.is_file():
        text = note.read_text(encoding="utf-8")
        a, b = rows[0]
        assert f"| 5 | {a} | unused | {b} |" in text
        for h, (l, r, w) in enumerate(rows[1:], 6):
            assert f"| {h} | {l} | {r} | {w} |" in text
    source = Path(__file__).resolve().parents[3] / "HeapBounds" / "SparseBudget.lean"
    if source.is_file():
        text = source.read_text(encoding="utf-8")
        for name, value in zip(("left", "right", "rest"), rows[-1], strict=True):
            assert f"def {name} : ℝ := {value}" in text
    print("Two counts agree on the 19, 12 and 4 nonempty classes at heights 5, 6 and 7.")
    for i, row in enumerate(rows, 5):
        print("Height", i, "X and W" if i == 5 else "X, Y and W", *row)
    return rows[-1]


def check():
    left, right, pool = supports()
    n = 2**206
    assert 2*(4+F(5, 2)*6) == 38 and 1+F(5, 2)+3 <= 7
    rows = [(0, 0, 5, 101), (5, 10, 51, 98), (705, 98, 586, 88),
            (76, 14*586**2, 2**36, 81), (38, 7*2**72, 2**43, 75),
            (38, 7*2**86, 2**88, 58)]
    # Rounding losses, sampling and the final prices. Check both budgets
    # directly before applying the same dyadic scaling in the note.
    for k, c, upper in [(215, "1.518976305915", "1.5189763059149868007"),
                        (189, "1.518977", "1.518976305944523")]:
        factor = 1 << (215-k)
        count = n//factor
        assert count == 1 << (k-9)
        eps = F()
        for h, (scale, loss, coords, exp) in enumerate(rows, 2):
            bound = F(factor, 1 << exp)
            gap = bound-scale*eps-F(loss, count)
            assert gap > 0 and gap**2 > F(coords, count), (h, gap)
            eps = bound
        assert F(35, 2) <= 18 and F(18, 511) < F(18, 510)
        error = 38*eps + F(4*2**88 + left*right, count) + F(comb(pool+1, 2), 510*count)
        cap = F(9*factor, 8*2**42)
        assert error < cap
        assert 6*8*eps+F(18, 512)*cap < F(factor, 10**14)
        assert F(factor, 10**14)+F(2*(k+2), 2**k) < F(c)-F(upper)
        assert (2-F(c))*2**(k+1) < 2**k
        for name in ("support.md", "SparseBudget.lean", "supplement.tex"):
            source = (Path(__file__).resolve().parents[3] / "HeapBounds" / name
                      if name.endswith(".lean") else Path(__file__).with_name(name))
            if source.is_file():
                text = source.read_text(encoding="utf-8")
                assert str(k) in text and c in text
        print("Sampling, rounding, comparisons and joins passed at", k, "levels for", c)


if __name__ == "__main__":
    check()
