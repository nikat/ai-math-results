#!/usr/bin/env python3
"""Compare the second edition's calculations with the published Lean inputs.

Use --quick to read the local prices from Lean. The full run also derives
the prices from the second edition's kernels and checks the two summation
methods against each other. No experiment code or saved logs are loaded.
"""

from argparse import ArgumentParser
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import cache
from pathlib import Path
import json
import re

from check_prices import quote
from check_v2 import (ACCEPT, B63, P5, Q, T, TRIANGLE, W, X, Y, Z, contributions,
                      count_letters, explicit_words, extended, inputs, navigation, size)

EDITION = Path(__file__).resolve().parent
LEAN = EDITION.parents[2] / "HeapBounds"
GRID = 1 << 112
K = 50


def compare_editions():
    """Check the theorem texts, public revision and existing declaration names."""
    previous = EDITION.with_name("v1")
    if not previous.is_dir():
        print("The v1 directory is absent. Skipping the edition comparison.")
        return

    def read(folder):
        meta = json.loads((folder / "edition.json").read_text(encoding="utf-8"))
        tex = (folder / meta["manuscript"]["tex"]).read_text(encoding="utf-8")
        assert meta["proof_commit"]["sha"] in tex
        statements = re.findall(r"\\begin\{theorem\}.*?\\end\{theorem\}", tex, re.S)
        assert len(statements) == 2
        return statements, meta["proof_commit"], meta["lean"]

    old, revision, proof = read(previous)
    new, cited, current = read(EDITION)
    assert old != new and cited["sha"] != revision["sha"]
    assert cited["repository"] == revision["repository"]
    assert current["imports"] == proof["imports"]
    assert proof["main_theorem"] in current["declarations"]
    assert set(proof["declarations"]) <= set(current["declarations"])
    assert current["main_theorem"] == "HeapBounds.adaptive_v2"
    assert "HeapBounds.finite_certificate_v2" in current["declarations"]
    assert "2(k+2)" in old[0] and "r_k=k+D(k)+2" in new[0]
    assert "4+h(d+e+4)" in new[0] and "m+r_k" in new[0]
    assert "1.518976305912613" in old[1] and "1.518976305944523" in old[1]
    for v in ("1.5189763059147676622", "1.5189763059149868007", "1.518976305915"):
        assert v in new[1]
    print("The revised statements and earlier inventory of declarations agree with the comparison.")


def grids():
    """Integer recursion with one pair of direction counters per prefix."""
    result = {}
    current = {"": GRID}
    for h in range(K, 5, -1):
        n, m = size(h), size(h-1)
        new = Counter()
        for word, mass in current.items():
            # off means the other child is selected, on means our child.
            off = on = {"": mass // 2}
            for letter in "L" + word:
                if letter == "H":
                    on = {p + "H": a for p, a in on.items()}
                    continue
                a, b = Counter(), Counter()
                for p, amount in off.items():
                    low = amount*m//n
                    a[p] += amount//n + low
                    b[p] += low
                for p, amount in on.items():
                    low = amount*m//n
                    b[p + "H"] += amount//n
                    a[p + "L"] += low
                    b[p + "L"] += low
                off, on = a, b
            for branch in (off, on):
                for p, amount in branch.items():
                    if len(p) <= 9 and amount >= GRID//10**16:
                        new[p] += amount
        current = new
        if h <= 9:
            for digits in ((13, 14) if h == 6 else (13,)):
                result[h-1, digits] = {word: mass for word, mass in new.items()
                                        if len(word) <= 8 and mass > GRID//10**digits}
    expected = {(5, 14): (270, 7665583772318691064917),
                (5, 13): (211, 19332856664213846490325),
                (6, 13): (172, 15870668322334096112750),
                (7, 13): (142, 9598981455230931084015),
                (8, 13): (124, 8993434995845859352777)}
    assert {key: (len(g), GRID - sum(g.values())) for key, g in result.items()} == expected
    print("All five routing grids have the stated counts and exact deficits.")
    return result


def add_to(dst, src, scale=1, prefix=""):
    for word, weight in src.items():
        dst[prefix + word] += scale * weight


def transitions(k, mark, letter):
    """Return weight, receiving side, child letter, next mark and top fee."""
    n, m = size(k), size(k-1)
    if mark in ("D0", "D1", "U"):
        p = F(1) if letter == "H" else F(1, n)
        sides = (0, 1) if mark == "U" else (int(mark[-1]),)
        for side in sides:
            yield p/len(sides), side, "H", f"D{side}", 1 + (mark == "U")
            if p < 1:
                yield (1-p)/len(sides), side, "L", "U", int(mark == "U")
        return
    i = int(mark[-1])
    if letter == "H":
        yield F(1), i, "H", mark, 1+i
        return
    q = F(n-2, n)
    # In E1, the middle branch cancels the high part of the open low fill.
    if i:
        yield q, 1, "L", "D0", 0
    else:
        yield q*m/(m-1), 0, "L", "D0", 0
        yield -q/(m-1), 0, "H", "D0", 0
    yield 1-q, i, "H", mark, F(1, 2)+i


@cache
def project_word(k, mark, word):
    if not word:
        return F(0), {"": F(1)}, {"": F(1)}
    fee = F(0)
    children = (defaultdict(F), defaultdict(F))
    for p, i, letter, new, cost in transitions(k, mark, word[0]):
        c, x, y = project_word(k, new, word[1:])
        fee += p * (c + cost)
        add_to(children[0], x, p, letter if i == 0 else "")
        add_to(children[1], y, p, letter if i == 1 else "")
    assert all(sum(g.values()) == 1 for g in children)
    return fee, *children


def project(k, marks, weights):
    fee = F(0)
    left, right = defaultdict(F), defaultdict(F)
    for word, mass in weights.items():
        if not mass:
            continue
        for mark, value in marks.items():
            cost, a, b = project_word(k, mark, word)
            fee += mass * value * cost
            add_to(left, a, mass * value)
            add_to(right, b, mass * value)
    assert sum(left.values()) == sum(right.values()) == 0
    return fee, left, right


def descend(k, weights, role):
    """Project an exposed input through the ordinary rows to height five."""
    fee, win, other = project(k-1, {"D0": 1}, weights)
    for j in range(k-2, 4, -1):
        d = defaultdict(F)
        add_to(d, win, prefix="H" if j == k-2 and role in ("right", "visited") else "")
        add_to(d, other)
        if j == k-2 and role == "right":
            # A right candidate has children H(nu) and nu.
            weights = d
        else:
            weights = defaultdict(F)
            add_to(weights, d, F(1, 2))
            if role == "left":
                add_to(weights, d, F(1, 2), "L")
            else:
                m = size(j)
                add_to(weights, d, F(m, 2*(m-1)), "L")
                add_to(weights, d, F(-1, 2*(m-1)), "H")
        if j > 5:
            c, win, other = project(j, {"U": 1}, weights)
            fee += c
    return fee, weights


def schedule(k, first, grid, cutoff=F(1, 10**11)):
    """Return weighted root terms, prefix coefficients and omitted variation."""
    m = size(k-1)
    marks = {"D0": -1, "E0": F(m-1, 2*m-1), "E1": F(m, 2*m-1)}
    words = {(w if first else "L" + w): F(p, GRID) for w, p in grid.items()
             if not first or w}
    top, a, b = project(k, marks, words)
    top += sum(words.values())
    factor = (W[k-1]/size(k) if first else Q[k]) / 2**(k+1)
    components = []
    roots = []
    if k == 6:
        choices = TRIANGLE.items() if first else [((0, 0), F(1))]
        for (i, j), probability in choices:
            x, y = ("L"+str(i), "R"+str(j)) if first else ("Exposed", "Y")
            roots.append((factor*probability, top))
            components.extend([(x, factor*probability, a), (y, factor*probability, b)])
    else:
        u, a = descend(k, a, "untouched" if first else "left")
        v, b = descend(k, b, "visited" if first else "right")
        roots.append((factor, top+u+v))
        if first:
            together = defaultdict(F)
            add_to(together, a)
            add_to(together, b)
            components.append(("W", factor, together))
        else:
            for label, p in (("X", X-Y), ("Z", Z)):
                components.append((label, factor*p/(X-Y+Z), a))
            for label, p in (("T", T), ("X", -X), ("Z", -Z)):
                components.append((label, factor*p/W[5], b))
    edges = []
    omitted = F(0)
    for source, scale, weights in components:
        assert sum(weights.values()) == 0
        prefixes = defaultdict(F)
        for w, value in weights.items():
            for i in range(1, len(w)+1):
                prefixes[w[:i]] += value
        for w, p in prefixes.items():
            if not p:
                continue
            if abs(p) < cutoff:
                omitted += abs(p * scale)
            else:
                edges.append((source, w, p * scale))
    return roots, edges, omitted



def lean(module):
    return (LEAN / (module + ".lean")).read_text(encoding="utf-8")


def fractions(line):
    return [F(int(a), int(b)) for a, b in re.findall(r"⟨(-?\d+), (\d+)⟩", line)]


def read_word(line):
    content = re.search(r"\[([a-z, ]*)\]", line)[1]
    return "".join({"true": "H", "false": "L"}[c] for c in content.split(", ") if c)


def at_five(tag, grid, prices):
    calls = []
    fixed = [B63/64, navigation(K-5)[0] / 2**(K+1)] if tag == "Base" else []
    saved = []
    for line in lean("Charge" + tag).splitlines():
        if line.startswith("  ⟨["):
            count = int(re.search(r"\], (\d+), ", line)[1])
            calls.append((read_word(line), count, *fractions(line)))
        if line.startswith(("def form :", "def nav :")):
            saved.extend(fractions(line))
    assert saved == fixed
    assert len(calls) == len(grid) and {w: n for w, n, _, _ in calls} == grid
    if prices:
        direct = []
        for w, n in grid.items():
            if tag == "Base":
                direct.append((w, n, prices("Base", w), F()))
            elif w:
                direct.append((w, n, prices("After", w), prices("Before", w)))
            else:
                direct.append((w, n, F(), F()))
        assert Counter(calls) == Counter(direct), tag
        calls = direct
    terms = []
    for word, count, changed, control in calls:
        factor = F(count, GRID*64)
        if tag == "Base":
            terms.append(factor * changed)
        elif word:
            a = factor * P5
            terms.extend((a*changed, a, -a*control))
    return terms + fixed


def above(tag, runs, prices):
    roots = [(p, q) for group, _, _ in runs for p, q in group]
    edges = []
    saved = []
    for line in lean("Charge" + tag).splitlines():
        if line.startswith("  .edge "):
            edges.append((read_word(line), *fractions(line)))
        elif line.startswith("  .root "):
            saved.append(tuple(fractions(line)))
    assert Counter(roots) == Counter(saved)
    required = Counter((w, p) for _, group, _ in runs for _, w, p in group)
    assert required == Counter((w, p) for w, p, _, _ in edges)
    if prices:
        direct = [(w, p, prices(source, w), prices(source, w[:-1]))
                  for _, group, _ in runs for source, w, p in group]
        assert Counter(direct) == Counter(edges), tag
        edges = direct
    print(f"{tag} has {len(roots)} top prices and {len(edges)} weighted prefixes.")
    terms = [p*q for p, q in roots]
    for _, p, hi, lo in edges:
        terms.extend((p*hi, -p*lo))
    return terms


def ceiling(x):
    return -(-x // 1)


def check_row(tag, terms, down, up):
    """Compare the direct floor with the enclosure from 32-digit cells."""
    cells = [t*10**32 // 1 for t in terms]
    body = lean("Cells" + tag).split("List ℤ := [", 1)[1].split("]", 1)[0]
    assert Counter(cells) == Counter(map(int, re.findall(r"-?\d+", body))), tag
    a = sum(terms)*10**19 // 1
    assert a*10**13 <= sum(cells) and sum(cells)+len(cells) < (a+1)*10**13
    return len(cells), a, ceiling(down*10**19), ceiling(up*10**19)


def verify_projection(data, prices, height, words, ordinary=None):
    """Use the first edition's signed projection with no prefix omission."""
    ordinary = ordinary or words[5]
    base = (B63+sum(p*prices("Base", w) for w, p in ordinary.items()))/64
    base += navigation(height-5)[0]/2**(height+1)
    first = P5/64*sum(p*(1+prices("After", w)-prices("Before", w))
                     for w, p in words[5].items() if w)
    rows = [base, first]
    for k in (6, 7, 8):
        units = {w: p*GRID for w, p in words[k].items()}
        for s in (0, 1):
            roots, edges, error = schedule(k, s, units, cutoff=0)
            assert not error
            price = sum(p*c for p, c in roots)
            price += sum(p*(prices(t, w)-prices(t, w[:-1])) for t, w, p in edges)
            rows.append(price)
    routes = {j: count_letters(words[j]) for j in (5, 6, 7, 8)}
    expected = contributions(height, data, routes, count_letters(ordinary))
    assert rows == expected, height


def ordinary_envelope(grid, length):
    """Check the 24 short prices and three moments bounding the ordinary loss."""
    record = {read_word(line): fractions(line)[0] for line in lean("ChargeBase").splitlines()
              if line.startswith("  ⟨[")}
    observed = set()

    def increment(word, letter, cap):
        observed.update((word, word+letter))
        assert 6 <= record[word+letter] - record[word] <= cap

    for i in range(8):
        word = "L"*i
        increment(word, "L", F(121, 20))
        increment(word, "H", 10)
        if i < 7:
            increment(word+"H", "H", F(121, 20))
    assert len(observed) == 24 and record[""] == F(6066896, 3075975)

    # The integer recurrence stores 189*T to keep one denominator throughout.
    den, p, t, e = 1, 1, 0, 0
    for h in range(K, 5, -1):
        n = size(h)
        p, t, e = 2*(n+189)*p, (n+189)*(t+p)-n*den, den+(n-1)*e
        den *= 2*n
    values = F(p, den), F(t, den*189), F(e, den)

    def evaluate(columns):
        prob, terminal, highs = columns
        return (sum(x*4**i for i, x in enumerate(prob)),
                sum(x*4**i for i, x in enumerate(highs)), sum(terminal))

    assert values == evaluate(extended(5, K))
    retained = evaluate(count_letters(grid))
    a, b, c = [GRID*x-y for x, y in zip(values, retained, strict=True)]
    d = GRID - sum(grid.values())
    assert 0 <= 20*c <= 3*d
    assert 0 <= 8*(a+12*b) <= 3*4**8*d
    excess = (a-d+12*b)/(3*4**8)
    assert 0 <= excess <= F(d, 8)
    assert 25*d <= record[""]*d + 6*length - 6*excess
    assert record[""]*d + F(121, 20)*length + 4*c + 6*excess <= 28*d
    print("The 24 short prices and P(4), T(4), E(1) certify the ordinary loss.")
    return F(d, 64*GRID)


def weighted_certificate(g, rows, all_runs):
    """Reprice the five deficits by mass and first moment, in ShortGrid.lean."""
    src = lean("ShortGrid")
    declared = {(int(k), int(d)): int(a)
                for k, d, a in re.findall(r": lengthLoss (\d+) (\d+) (\d+) :=", src)}
    length = {(k, d): GRID - (GRID >> (K-k)) - sum(len(w)*p for w, p in s.items())
              for (k, d), s in g.items()}
    assert length == declared

    def allowance(k, digits, c, v):
        lost = GRID - sum(g[k, digits].values())
        return F(c*lost + v*length[k, digits], GRID)

    unit = ordinary_envelope(g[5, 14], length[5, 14])
    error = P5/64 * allowance(5, 13, 1, 11)
    for s, runs in enumerate(all_runs):
        for k, (_, _, loss) in enumerate(runs, 6):
            rate = W[k-1]/size(k) if s else Q[k]
            scale = rate * (ACCEPT if s and k == 6 else 1)/2**(k+1)
            v = 2*k+1
            c = 1 + (1-s)*v
            error += scale*allowance(k, 13, c, v) + F(11*ceiling(loss*10**28), 10**28)

    center = sum(r[1] for r in rows)
    assert center == 15189763059142423984
    low = center + ((25*unit-error)*10**19 // 1)
    high = center + len(rows) + ceiling((28*unit+error)*10**19)
    assert (low, high) == (15189763059147472341, 15189763059149601553)
    left = (K-4)*10**19 // 2**(K+1)
    right = ceiling(F((K+10)*10**19, 2**(K+1)))
    assert (low+left, high+right) == (15189763059147676622, 15189763059149868007)
    assert all(str(n) in src for n in (low, high, low+left, high+right))
    paper = (EDITION / "main.tex").read_text(encoding="utf-8")
    supplement = (EDITION / "supplement.tex").read_text(encoding="utf-8")
    table = re.findall(r"^\s*(\d+)&(\d+)&(\d+)\\\\\s*$", supplement, re.M)
    deficits = [(k, GRID - sum(g[k, d].values()), length[k, d])
                for k, d in ((5, 14), (5, 13), (6, 13), (7, 13), (8, 13))]
    assert [tuple(map(int, row)) for row in table] == deficits
    assert str(center) in supplement
    assert rf"{low}\le10^{{19}} S_{{50}}\le{high}" in supplement
    for n in (low+left, high+right):
        whole, frac = divmod(n, 10**19)
        stamp = f"{whole}.{frac:019d}"
        assert stamp in paper
        assert stamp in supplement
    slope = "1.518976305915"
    assert slope in paper and f"theorem improved : Achievable {slope} :=" in src
    assert F(slope) - F(high+right, 10**19) == F(131993, 10**19)
    assert r"\frac{131993}{10^{19}}" in supplement
    print("All five pairs of deficits and the intermediate endpoints in Appendix B agree.")
    print(f"Length and tail corrections give {low+left} <= 10^19 rho <= {high+right}.")


def certificate(quick):
    g = grids()
    lost = {key: 1 - F(sum(grid.values()), GRID) for key, grid in g.items()}
    tail = F(K+128, 2**K)
    all_runs = [[schedule(k, s, g[k, 13]) for k in (6, 7, 8)] for s in (0, 1)]
    if quick:
        prices = None
    else:
        data = inputs(11)

        @cache
        def prices(name, w):
            return quote(data[0][name], data[1][name], w)

        for height in range(8, 14):
            verify_projection(data, prices, height, explicit_words(height))
        words = {k: {w: F(p, GRID) for w, p in g[k, 13].items()} for k in range(5, 9)}
        ordinary = {w: F(p, GRID) for w, p in g[5, 14].items()}
        verify_projection(data, prices, K, words, ordinary)
        print("All eight terms match the uncut prefix sums on the short full laws and the five grids.")
    rows = [check_row("Base", at_five("Base", g[5, 14], prices), tail,
                      tail + lost[5, 14]*(252+(K-5)*22)/64)]

    def allowance(k, s):
        v, f = 22+2*(k-5), 4*size(k)
        missing = lost[k, 13] * (1+f+(K-k+1-s)*v)
        return missing + F(v+f+s, 2**(K-k-1))

    error = P5/64 * allowance(5, 1)
    rows.append(check_row("Adaptive", at_five("Adaptive", g[5, 13], prices), error, error))
    uniform = P5 * (22+252+1)
    for s, tag in enumerate(("Merges", "First")):
        runs = all_runs[s]
        caps = [ceiling(d*10**28) for _, _, d in runs]
        assert caps == ([1410958453623, 415861237657, 406419264455] if s else
                        [5891436697810, 598146373070, 1712647772979])
        error = F(0)
        for k, cap in enumerate(caps, 6):
            rate = W[k-1]/size(k) if s else Q[k]
            uniform += rate * (22+2*(k-5)+4*size(k)+s)
            factor = rate * (ACCEPT if s and k == 6 else 1) / 2**(k+1)
            error += factor * allowance(k, s) + F(274*cap, 10**28)
        rows.append(check_row(tag, above(tag, runs, prices), error, error))
    assert uniform < 40
    weighted_certificate(g, rows, all_runs)

    published = re.findall(r": Row \w \(?(-?\d+)\)? (\d+) (\d+)", lean("Certificate"))
    assert [r[1:] for r in rows] == [tuple(map(int, r)) for r in published]
    for row in rows:
        print("Terms, centre, minus, plus", *row)
    low = sum(a-b for _, a, b, _ in rows)
    high = sum(a+1+c for _, a, _, c in rows)
    assert (low, high) == (15189763059126148053, 15189763059445201710)
    l = sum((a-b)//10000 for _, a, b, _ in rows)
    u = sum(-(-(a+1+c)//10000) for _, a, _, c in rows)
    assert l*10000 <= low <= high <= u*10000
    lo, hi = F(l, 10**15), F(u, 10**15)
    assert (lo, hi) == (F("1.518976305912613"), F("1.518976305944523"))
    assert F("1.518977") - hi == F("0.000000694055477")
    assert (F("1.519609879019649")-hi)*10**6 == F("633.573075126")
    assert (F("1.519609879019654")-lo)*10**6 == F("633.573107041")
    print(f"{low} <= 10^19 rho <= {high}")
    print(f"{l} <= 10^15 rho <= {u}. The gap to 1.518977 is at least 694055477/10^15.")


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--quick", action="store_true", help="take local prices from the Lean inputs")
    args = cli.parse_args()
    if not LEAN.is_dir():
        cli.error("this comparison requires the HeapBounds directory at the cited revision")
    compare_editions()
    certificate(args.quick)
