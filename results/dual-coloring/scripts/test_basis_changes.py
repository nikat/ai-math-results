"""Exercise both directions of the linear basis change and field tabulation."""
from itertools import product
from random import Random

import local_bases as alg


def binary():
    # Encode independent test coefficients by linearly independent powers
    # of z in a binary extension of degree >= 16.
    F = alg.Field(518)
    assert F.q >= 1 << 16
    probe = [1 << S for S in range(16)]
    checked = 0
    for columns in product(range(1, 16), repeat=4):
        # Expand the column substitution directly. A set of bits stores
        # the square-free monomials with odd coefficient.
        images = [{0}]
        for column in columns:
            for i in range(len(images)):
                out = set()
                for S in images[i]:
                    for b in (1, 2, 4, 8):
                        if column & b and not S & b:
                            out ^= {S | b}
                images.append(out)
        if not images[-1]:
            continue
        assert images[-1] == {15}
        expected = [0]*16
        for S, terms in enumerate(images):
            for T in terms:
                expected[T] ^= probe[S]
        cols = [[v >> i & 1 for i in range(4)] for v in columns]
        ops = alg.elimination(cols, F)
        assert alg.transform(probe, ops, F, inverse=True) == expected
        assert alg.transform(expected, ops, F) == probe
        checked += 1
    assert checked == 20160
    print("Invertible binary 4 by 4 matrices:", checked)


def rectangular():
    rng = Random(281226)
    F = alg.Field(10)
    checked = 0
    for t in range(2, 9):
        for m in range(1, t):
            for _ in range(20):
                points = rng.sample(range(F.q), m)
                cols = []
                for a in points:
                    col = [1]
                    for _ in range(1, t):
                        col.append(F.mul(col[-1], a))
                    cols.append(col)
                ops = alg.elimination(cols, F)
                for i, col in enumerate(cols):
                    h = [0]*(1 << t)
                    for j, c in enumerate(col):
                        h[1 << j] = c
                    unit = [0]*(1 << t)
                    unit[1 << i] = 1
                    assert alg.transform(h, ops, F) == unit
                    assert alg.transform(unit, ops, F, inverse=True) == h
                f = [rng.randrange(F.q) for _ in range(1 << t)]
                g = alg.transform(f, ops, F)
                assert alg.transform(g, ops, F, inverse=True) == f
                checked += 1
    assert checked == 560
    print("Rectangular Vandermonde matrices:", checked)


def tabulation():
    count = 0
    for arg in (2, 6):
        F = alg.Field(arg)
        for a in range(F.q):
            row = [0]*F.q
            for b in range(1, F.q):
                h = row[b >> 1] << 1
                if h & F.q:
                    h ^= F.p
                row[b] = h ^ (a if b & 1 else 0)
            for b, c in enumerate(row):
                assert c == alg.rem(polynomial_product(a, b), F.p)
                count += 1
            if a:
                assert row.index(1) == F.inv(a)
    print("Field products at orders 512 and 1024:", count)


def polynomial_product(a, b):
    """Unreduced product of two binary polynomials."""
    c = 0
    for i in range(b.bit_length()):
        if b >> i & 1:
            c ^= a << i
    return c


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    binary()
    rectangular()
    tabulation()
