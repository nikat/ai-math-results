"""Recompute the four integer targets in HeapBounds.FrequencyFold.

Only size-31 states are enumerated. Each of the eleven residual score
tails carries its mass and the four unnormalized class weights. The
remaining draw uses a fresh low transition. This provides an independent
fraction audit, not a kernel proof of the four Lean tests.
"""
from fractions import Fraction as F
from functools import cache
from bound import initial4, split, mixture, high, flat, fmt, rating, low
from first import left, right


def category(word):
    if word.startswith("DUUuuUuu"):
        return 0
    if word.startswith(("DDDd", "ADDd", "BDDd")):
        return 1
    return 2


def score(word):
    rank = rating(word)
    return rank if 0 <= rank <= 9 else 10


@cache
def observations(state):
    exposed = left(fmt(state))
    visited = flat(high(state, True)[1])
    return (1, int(exposed == 0), int(exposed == 1),
            *(sum((p for u, p in visited.items() if right(fmt(u)) == i), F())
              for i in (0, 1)))


def tails(residual):
    rows = [[F() for _ in range(5)] for _ in range(11)]
    for state, p in flat(residual).items():
        word = fmt(state)
        assert category(word) != 1
        for i in range(10 - score(word), 11):
            for j, v in enumerate(observations(state)):
                rows[i][j] += p * v
    return rows


def descend(state, rows):
    result = [F() for _ in range(5)]
    for current, p in flat(state).items():
        _, regular, out, _ = low(current, True)
        if not regular:
            continue
        for z, q in flat(out).items():
            word = fmt(z)
            if category(word) == 1:
                continue
            row = rows[score(word)]
            for i, v in enumerate(observations(z)):
                result[i] += regular * p * q * (row[0] * v + row[i]) / 2
    return result


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    _, state = initial4()
    groups = split(state, category)
    (x, a), (y, b), (z, c) = (groups[i] for i in range(3))
    assert (x, y, z) == (F(64, 9765), F(2, 315), F(9639, 9765))
    residual = mixture(4, [(x - y, a), (z, c)])
    assert all(score(fmt(t)) == 10 and observations(t) == (1, 0, 0, 1, 0)
               for t in flat(a))
    selected = descend(b, [(1, 0, 0, 1, 0)] * 11)
    ordinary = descend(residual, tails(residual))
    totals = [F(62, 63) * (y * r + (1 - 2*y) * u)
              for r, u in zip(selected, ordinary)]
    assert totals == [
        F(2178304832247808, 2316833982421875),
        F(4948879257710299, 6950501947265625),
        F(2141982283703, 11120803115625),
        F(135655896545568499, 333624093468750000),
        F(100268871614816837, 333624093468750000),
    ]
    classes = [p / totals[0] for p in totals[1:]]
    assert classes == [
        F(4948879257710299, 6534914496743424),
        F(1338738927314375, 6534914496743424),
        F(135655896545568499, 313675895843684352),
        F(100268871614816837, 313675895843684352),
    ]
    print("Unconditional", *totals)
    print("Conditional", *classes)


if __name__ == "__main__":
    main()
