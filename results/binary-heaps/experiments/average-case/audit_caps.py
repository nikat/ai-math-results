"""Verify the scaled coefficient variation caps used in Truncation.lean.

Run python3 audit_caps.py DIR, where DIR contains bound.py, upper.py and first.py.
The six quantities are absolute sums after scaling, before charging 274 per unit.
"""
import sys
from collections import defaultdict
from fractions import Fraction as F
from pathlib import Path

if not __debug__ or len(sys.argv) != 2:
    raise SystemExit("Run with assertions enabled and the recurrence directory")
sys.path.insert(0, str(Path(sys.argv[1]).resolve()))
import bound as b
import upper as u
import first as f


def variation(d):
    assert sum(d.values()) == 0
    coeff = defaultdict(F)
    for w, p in d.items():
        for end in range(1, len(w) + 1):
            coeff[w[:end]] += p
    return sum(abs(v) for v in coeff.values() if abs(v) < F(1, 10**11))


def cap(x):
    return -(-x * 10**28 // 1)


def main():
    _, state = b.initial(5)
    v, law = f.vgroup(state)
    (x, _), (y, _), _ = b.top5(state)
    (z, _), (t, _) = u.group5(state)
    assert v == t - x - z
    lp = [p for p, _ in f.classes(law, f.left)]
    rp = [p for p, _ in f.classes(law, f.right)]
    assert lp == [F(n, 6534914496743424) for n in (4948879257710299, 1338738927314375)]
    assert rp == [F(n, 313675895843684352) for n in (135655896545568499, 100268871614816837)]
    accept = sum(lp[i] * rp[j] for i, j in [(0, 0), (0, 1), (1, 1)])
    print("Conditional acceptance at height six", accept)
    settings = dict(steps=8, K=50, digits=13)
    guards = []
    firsts = []
    w = v
    for k, quota in [(6, y), (7, v/127), (8, v * F(124, 127*255))]:
        _, left, right, _ = u.change(k, **settings)
        if k == 6:
            mass = variation(left) + variation(right)
        else:
            _, left = u.descend(k-1, left, True)
            _, right = u.descend(k-1, right, False, True)
            # The left mixture has positive coefficients adding to one.
            # The right mixture is a signed subtraction from the T law.
            mass = variation(left) + (t+x+z)/v * variation(right)
        guards.append(cap(mass * quota / 2**(k+1)))

        _, left, right, _ = f.first_change(k, **settings)
        if k == 6:
            mass = accept * (variation(left) + variation(right))
        else:
            d = defaultdict(F)
            for distribution, preceding in [(left, ""), (right, "H")]:
                _, a, c = u.scatter(k-1, b.D, distribution)
                u.add(d, a, 1, preceding)
                u.add(d, c)
            for j in range(k - 2, 4, -1):
                m = b.M(j)
                nxt = defaultdict(F)
                u.add(nxt, d, F(1, 2))
                u.add(nxt, d, F(m, 2*(m-1)), "L")
                u.add(nxt, d, F(-1, 2*(m-1)), "H")
                d = u.clean(nxt)
                if j > 5:
                    _, a, c = u.scatter(j, b.U, d)
                    d = defaultdict(F)
                    u.add(d, a)
                    u.add(d, c)
            mass = variation(d)
        firsts.append(cap(mass * w / (b.M(k) * 2**(k+1))))
        w *= F(b.M(k)-1, b.M(k)) * F(b.M(k-1)-1, b.M(k-1))
    print("Guarded formations", *guards)
    print("First visits", *firsts)
    assert guards == [5891436697810, 598146373070, 1712647772979]
    assert firsts == [1410958453623, 415861237657, 406419264455]


if __name__ == "__main__":
    main()
