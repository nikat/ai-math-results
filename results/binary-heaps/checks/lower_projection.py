#!/usr/bin/env python3
"""Check the lower inventory and score projections against the exact block laws.

Run with python3 checks/lower_projection.py from the repository root.
Only laws on at most 31 keys are expanded. At 63, each mixture component
has two independent children, so the score law is a convolution.
"""
from fractions import Fraction as F
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit("Run without -O so that bound.py also checks its invariants.")
sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "experiments" / "average-case"))
import bound as b


LEFT = "DUUuuUuu"
RIGHT = ("DDDd", "ADDd", "BDDd")


def check(name, actual, expected):
    if actual != expected:
        raise AssertionError(f"{name}: got {actual}, expected {expected}")


def prefix_mass(law, prefix):
    return sum((p for t, p in b.flat(law).items() if b.fmt(t).startswith(prefix)), F(0))


def marks(law):
    counts = [F(0)] * 5
    for tag, _, _, p in b.S[law]:
        counts[tag] += p
    return counts


def scores(law, weight=F(1)):
    # Four sevens, each with score at most four. Infinite scores are omitted.
    counts = [F(0)] * 17
    for t, p in b.flat(law).items():
        k = b.rating(b.fmt(t))
        if 0 <= k <= 16:
            counts[k] += weight * p
    return counts


def convolution(left, right):
    result = [F(0)] * (len(left) + len(right) - 1)
    for i, p in enumerate(left):
        for j, q in enumerate(right):
            result[i + j] += p * q
    return result


def category(word):
    if word.startswith(LEFT):
        return "left"
    return "right" if word.startswith(RIGHT) else "other"


def main():
    cost, law = b.initial4()
    check("B31", cost, F(8679843293, 212388750))
    check("marks31", marks(law), [F(614, 651), F(77, 1395), 0, F(32, 40455), F(16, 18879)])
    classes = b.split(law, category)
    left, candidate = classes["left"]
    right = classes["right"][0]
    check("classes31", (left, right, classes["other"][0]), (F(64, 9765), F(2, 315), F(153, 155)))
    directed, guard_a, guard_b = (prefix_mass(law, p) for p in RIGHT)
    check("right subclasses", (directed, guard_a, guard_b), (F(16, 3255), F(32, 40455), F(26, 40455)))

    high = b.high(law, True)[1]
    broad, strict = prefix_mass(high, "DDD"), prefix_mass(high, "DDDd")
    check("high probes", (broad, strict), (F(8021, 9765), F(1109, 3255)))
    reserve = (strict + 2 * (guard_a + guard_b)) / 31
    _, regular, low, pending = b.low(law, True)
    check("full low visit", (regular, pending), (1, 0))
    check("low right probe", prefix_mass(low, RIGHT), reserve)
    y = (broad - right) / 63
    t = F(62, 63) * (1 - right - reserve)
    check("Y, T", (y, t), (F(379, 29295), F(198292, 205065)))

    # Remove equal masses from the left and right classes. Each vector is
    # weighted by the residual mass, before conditioning on a finite score.
    mass = 1 - 2 * right
    rest = b.mixture(4, [(left - right, candidate), classes["other"]])
    _, regular, post, pending = b.low(rest, True)
    check("residual low visit", (regular, pending), (1, 0))
    c, d = scores(rest, mass), scores(post, mass)
    check("residual scores", c, [F(n, 18309375) for n in (
        0, 96096, 37380, 539904, 842354, 1422114, 685776, 3454296, 340044,
        612036, 16000, 72000, 0, 0, 0, 0, 0)])
    check("low scores", d, [F(n, 567590625) for n in (
        202888, 3241296, 6427860, 15408288, 16978880, 50527431, 24432462,
        40868451, 38046568, 10074612, 4100252, 1032000, 288000, 0, 0, 0, 0)])
    projected = [F(62, 63) * p / mass for p in convolution(c, d)]
    x, z = sum(projected[:9]), projected[9]
    check("X, Z", (x, z), (F(2176245913784, 141846978515625), F(15877277258732, 1390100389453125)))

    cost63, law63 = b.initial(5)
    check("B63", cost63, F(10169638651601, 116601423750))
    check("marks63", marks(law63), [F(19406, 19845), F(29, 1323), 0, F(8, 80703), F(124, 1210545)])
    actual = [F(0)] * 33
    y63 = t63 = F(0)
    for tag, a, h, p in b.S[law63]:
        if tag == b.D:
            y63 += p * prefix_mass(a, "DDD")
        elif tag == b.U:
            t63 += p * (1 - prefix_mass(a, RIGHT)) * (1 - prefix_mass(h, RIGHT))
            for i, q in enumerate(convolution(scores(a), scores(h))):
                actual[i] += p * q
    check("all finite scores at 63", actual, projected)
    check("classes63", (sum(actual[:9]), y63, actual[9], t63), (x, y, z, t))
    print(f"Lower projection OK. B31={cost} B63={cost63}")
    print(f"X={x} Y={y} Z={z} T={t}")


if __name__ == "__main__":
    main()
