#!/usr/bin/env python3
"""Regenerate the two-slot projection certificate using plain truth tables.

Run with Python 3.10 or later. Lean never invokes this script. In particular
it verifies the certificate even if the generator were to be incorrect.
"""

from itertools import product
from pathlib import Path
import re

# The first three algebras are Boolean, identity-negation and top-negation.
# The last is the hexagon in the order 0, p, q, nq, np, 1.
ORDERS = (2, 2, 2, 6)
NEG = ((1, 0), (0, 1), (1, 1), (5, 4, 3, 2, 1, 0))
HEX_MEET = (
    (0, 0, 0, 0, 0, 0),
    (0, 1, 1, 0, 0, 1),
    (0, 1, 2, 0, 0, 2),
    (0, 0, 0, 3, 3, 3),
    (0, 0, 0, 3, 4, 4),
    (0, 1, 2, 3, 4, 5),
)


def var(index):
    return tuple(tuple(pair[index] for pair in product(range(m), repeat=2))
                 for m in ORDERS)


def neg(x):
    return tuple(tuple(op[v] for v in row) for op, row in zip(NEG, x))


def meet(x, y):
    return tuple(tuple(HEX_MEET[u][v] if m == 6 else min(u, v)
                       for u, v in zip(a, b))
                 for m, a, b in zip(ORDERS, x, y))


def generate(bound):
    one = tuple((m - 1,) * (m * m) for m in ORDERS)
    fresh, seen = [{one}], {one}
    for n in range(1, bound + 1):
        values = {neg(x) for x in fresh[n - 1]}
        if n == 1:
            values.update([var(0), var(1)])
        for i in range(1, n // 2 + 1):
            values.update(meet(x, y) for x in fresh[i] for y in fresh[n - i])
        fresh.append(values - seen)
        seen.update(values)
    return fresh


def mask(row):
    return sum(value << i for i, value in enumerate(row))


def pack(t):
    b, i, c, h = t
    filters = (mask(HEX_MEET[k][v] == k for v in h) for k in range(1, 5))
    return (mask(b), mask(i), mask(c), *filters)


def check(cond, msg):
    if not cond:
        raise ValueError(msg)


def compare_certificate(fresh):
    path = Path(__file__).resolve().parents[1] / "lean/HartBasis/SingleLowerCert.lean"
    text = path.read_text(encoding="utf-8").split("def bucket", 1)[1].split("| _ => []", 1)[0]
    groups = re.split(r"\| [0-8] =>", text)[1:]
    check(len(groups) == len(fresh), "Unexpected certificate format")
    for n, (block, layer) in enumerate(zip(groups, fresh)):
        rows = [tuple(int(s, 0) for s in row.split(","))
                for row in re.findall("⟨([^⟩]+)⟩", block)]
        check(len(rows) == len(layer) and set(rows) == {pack(t) for t in layer},
              f"Certificate mismatch at cost {n}")


def main():
    fresh = generate(8)
    compare_certificate(fresh)
    print("Cumulative table counts", [sum(map(len, fresh[:i+1])) for i in range(9)])
    for i, xs in enumerate(fresh):
        for j, ys in enumerate(fresh):
            if i + j > 8:
                continue
            for x, y in product(xs, ys):
                if x[0] != y[0] or x[3] == y[3]:
                    continue
                check(i+j >= 7, "A projection below seven fails in the hexagon")
                check(x[1] == y[1] or x[2] == y[2], "All three tests fail through eight")
    x, y = var(0), var(1)
    rhs = meet(neg(neg(x)), neg(meet(y, neg(meet(x, y)))))
    check(x[0] == rhs[0] and all(x[k] != rhs[k] for k in range(1, 4)),
          "The size-nine projection fails its specification")
    print("Verified 76 entries, both separations and the size-nine witness.")


if __name__ == "__main__":
    main()
