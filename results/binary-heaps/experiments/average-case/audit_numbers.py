"""Compute the integer certificates for the numerical section with exact fractions.

Run python3 audit_numbers.py DIR MODE, with builder recurrences in DIR.
Use separate processes for MODE = base, adaptive, merges, first, then sum.
No precomputed coarse logs or external packages are used.
"""
import sys
from pathlib import Path
from fractions import Fraction as F
from collections import defaultdict
from functools import cache

if not __debug__:
    raise SystemExit("Assertions must be enabled")
if len(sys.argv) != 3:
    raise SystemExit("Usage: python3 audit_numbers.py DIR MODE")
sys.path.insert(0, str(Path(sys.argv[1]).resolve()))
import bound as b
import upper as u
import first as f
import adaptive_exact as a

K = 50
SCALE = 10**19
GRID = 1 << 112
LIMIT = F(1, 10**11)
GRID_CHECKS = {
    (5, 14): (270, 7665583772318691064917),
    (5, 13): (211, 19332856664213846490325),
    (6, 13): (172, 15870668322334096112750),
    (7, 13): (142, 9598981455230931084015),
    (8, 13): (124, 8993434995845859352777)
}


@cache
def words(k, digits):
    """Keep a separate accumulator for each input word until its last move."""
    current = {"": GRID}
    for h in range(K, k, -1):
        out = defaultdict(int)
        for w, weight in current.items():
            states = {("", side): weight // 2 for side in (False, True)}
            for event in "L" + w:
                step = defaultdict(int)
                for (v, active), amount in states.items():
                    high = (v + ("H" if active else ""), active)
                    if event == "H":
                        step[high] += amount
                    else:
                        step[high] += amount // b.M(h)
                        low = v + ("L" if active else "")
                        for side in (False, True):
                            step[low, side] += (amount * b.M(h - 1)) // b.M(h)
                states = step
            for (v, side), amount in states.items():
                if len(v) <= 8 + int(h > k + 1) and amount >= GRID // 10**16:
                    out[v] += amount
        current = out
    current = {w: m for w, m in current.items() if m > GRID // 10**digits}
    assert (len(current), GRID - sum(current.values())) == GRID_CHECKS[k, digits]
    assert all(w[:-1] in current for w in current)
    return {w: F(m, GRID) for w, m in current.items()}


def base():
    probs = words(5, 14)
    build, state = b.initial(5)
    y = b.fixed(5, K) + (build + sum(p * cost(state, w)
                                     for w, p in probs.items())) / 64
    tail = F(2 * (K + 2) + 252, 2**(K + 1))
    missing = (1 - sum(probs.values())) * (252 + 45 * 22) / 64
    return y, tail, tail + missing


def cost(state, w):
    charged, final = u.after(state, w)
    return charged + b.finish(final)


def radius(k, probs, at_first):
    visit = 22 + 2 * (k - 5)
    finish = 4 * b.M(k)
    extra = int(at_first)
    loss = 1 - sum(probs.values())
    clip = loss * (1 + finish + (K - k + 1 - extra) * visit)
    tail = F(2 * (visit + finish + extra), 2**(K - k))
    return clip + tail


def adaptive():
    probs = words(5, 13)
    _, state = b.initial(5)
    pairs = a.candidates(state)
    mass = sum(p for p, x, y in pairs)
    print("Selected at 63", mass, flush=True)
    ref = b.mixture(5, [(p, b.node(5, b.D, x, y)) for p, x, y in pairs])
    alt = b.mixture(5,
        [(p * F(30, 61), b.node(5, b.A, x, y)) for p, x, y in pairs]
        + [(p * F(31, 61), b.node(5, b.B, y, x)) for p, x, y in pairs])
    assert b.finish(ref) == b.finish(alt)
    y = mass * sum(p * (1 + cost(alt, w) - cost(ref, w))
                   for w, p in probs.items() if w) / 64
    e = mass * radius(5, probs, True) / 64
    return y, e, e


def difference(k, at_first):
    m = b.M(k - 1)
    probs = words(k, 13)
    wt = {(w if at_first else "L" + w): p for w, p in probs.items()
          if w or not at_first}
    e = radius(k, probs, at_first)
    result = sum(wt.values())
    left, right = defaultdict(F), defaultdict(F)
    for tag, weight in ((b.D, -1), (b.A, F(m - 1, 2*m - 1)),
                        (b.B, F(m, 2*m - 1))):
        c, x, y = u.scatter(k, tag, wt)
        result += weight * c
        u.add(left, x, weight)
        u.add(right, y, weight)
    return result, u.clean(left), u.clean(right), e


def price(d, state):
    assert sum(d.values()) == 0
    coeff = defaultdict(F)
    for word, value in d.items():
        while word:
            coeff[word] += value
            word = word[:-1]
    error = sum(abs(p) for p in coeff.values() if abs(p) < LIMIT) * 274
    y = sum(p * (cost(state, w) - cost(state, w[:-1]))
            for w, p in coeff.items() if abs(p) >= LIMIT)
    return y, error


def merges():
    _, state = b.initial(5)
    (x, low), (y, directed), _ = b.top5(state)
    (z, nine), (t, safe) = u.group5(state)
    left_mass, right_mass = x - y + z, t - x - z
    quotas = {6: y, 7: right_mass / 127, 8: right_mass * F(124, 127*255)}
    total = error = 0
    for k, q in quotas.items():
        c, left, right, e = difference(k, False)
        if k == 6:
            parts = [(left, b.oriented(low), 1), (right, directed, 1)]
        else:
            v, left = u.descend(k - 1, left, True)
            w, right = u.descend(k - 1, right, False, True)
            c += v + w
            parts = [(left, low, (x-y)/left_mass), (left, nine, z/left_mass),
                     (right, safe, t/right_mass), (right, low, -x/right_mass),
                     (right, nine, -z/right_mass)]
        for d, g, weight in parts:
            v, r = price(d, g)
            c += weight * v
            e += abs(weight) * r
        scale = q / 2**(k+1)
        total += c * scale
        error += e * scale
        print("Formation", k, integers(c * scale, e * scale, e * scale), flush=True)
    return total, error, error


def first():
    _, state = b.initial(5)
    v, pool = f.vgroup(state)
    total = error = 0
    for k in (6, 7, 8):
        c, left, right, e = difference(k, True)
        if k == 6:
            lhs = [(p, *price(left, g)) for p, g in f.classes(pool, f.left)]
            rhs = [(p, *price(right, g)) for p, g in f.classes(pool, f.right)]
            v0 = r0 = 0
            for i, j in ((0, 0), (0, 1), (1, 1)):
                p, a0, ea = lhs[i]
                q, b0, eb = rhs[j]
                v0 += p * q * (c + a0 + b0)
                r0 += p * q * (e + ea + eb)
            c, e = v0, r0
        else:
            d = defaultdict(F)
            for law, prefix in ((left, ""), (right, "H")):
                a0, win, lose = u.scatter(k-1, b.D, law)
                c += a0
                u.add(d, win, 1, prefix)
                u.add(d, lose)
            for h in range(k - 2, 4, -1):
                m = b.M(h)
                tmp = defaultdict(F)
                u.add(tmp, d, F(1, 2))
                u.add(tmp, d, F(m, 2*(m-1)), "L")
                u.add(tmp, d, -F(1, 2*(m-1)), "H")
                d = u.clean(tmp)
                if h > 5:
                    a0, x, y = u.scatter(h, b.U, d)
                    c += a0
                    d = defaultdict(F)
                    u.add(d, x)
                    u.add(d, y)
            val, err = price(d, pool)
            c += val
            e += err
        scale = v / (b.M(k) * 2**(k+1))
        total += c * scale
        error += e * scale
        print("First", k, integers(c * scale, e * scale, e * scale), flush=True)
        v *= F(b.M(k)-1, b.M(k)) * F(b.M(k-1)-1, b.M(k-1))
    return total, error, error


def integers(c, low, high):
    return c * SCALE // 1, -(-low * SCALE // 1), -(-high * SCALE // 1)


def limits(row):
    a0, em, ep = row
    return (a0 - em) // 10000, -(-(a0 + 1 + ep) // 10000)


def main():
    name = sys.argv[2]
    if name == "sum":
        rows = [limits(row) for row in CHECKS.values()]
        total = tuple(map(sum, zip(*rows)))
        print(*total)
        assert total == (1518976305912613, 1518976305944523)
        return
    c, lo, hi = {"base": base, "adaptive": adaptive,
                  "merges": merges, "first": first}[name]()
    row = integers(c, lo, hi)
    print(name, row, limits(row), flush=True)
    assert row == CHECKS[name]


CHECKS = {
    "base": (15190252181447340969, 1580958, 288082749),
    "adaptive": (-77245532640542, 2582336, 2582336),
    "merges": (-278747881121914, 8905734, 8905734),
    "first": (-133128891154529, 3206903, 3206903),
}
if __name__ == "__main__":
    main()
