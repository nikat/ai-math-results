"""Finite checks for the partition construction and its numerical targets."""
from itertools import product
from math import ceil, comb, prod
from random import Random

import check_constants as small
import check_mixed as large
import tensor5
from power_decomposition import (build_group, congruence, evaluate, integer_span,
                                 mixed_entry, partitions, plan, tensor_power)


def require(ok):
    if not ok:
        raise ArithmeticError("partition check failed")


def check_solver():
    require(integer_span([(2,), (3,)], [1]) is not None)
    require(integer_span([(2,), (4,)], [1]) is None)
    require(integer_span([(1, 1)], [1, 2]) is None)
    require(integer_span([(0, 0)], [0, 0]) == [0])
    rng = Random(385)
    cases = 0
    for h in range(2, 13):
        for _ in range(20):
            cols = [tuple(rng.randrange(h) for _ in range(3)) for _ in range(3)]
            target = tuple(rng.randrange(h) for _ in range(3))

            def ok(x):
                return all((sum(p*q for p, q in zip(row, x))-v) % h == 0
                           for row, v in zip(zip(*cols), target))

            answer = congruence(cols, target, h)
            require((answer is not None) == any(ok(x) for x in product(range(h), repeat=3)))
            require(answer is None or ok(answer))
            cases += 1
    print("Prime and composite modulus comparisons:", cases)


def check_terms(shape, data, m, terms):
    dims = tuple(d**m for d in shape)
    require(all(set(x+y) <= {0, 1} for x, y, _ in terms))
    require(all(tuple(map(len, term)) == dims for term in terms))
    truth = []
    a, b, c = shape
    for i, j, z in product(*map(range, dims)):
        w = 1
        for _ in range(m):
            i, x = divmod(i, a)
            j, y = divmod(j, b)
            z, q = divmod(z, c)
            w *= data[(x*b+y)*c+q]
        truth.append(w)
    require(tuple(truth) == tensor_power(shape, data, m))
    require(tuple(truth) == evaluate(dims, terms))


def check_examples():
    require([sum(len(list(partitions(t, r))) for r in range(1, t+1))
             for t in range(1, 8)] == [1, 2, 5, 15, 52, 203, 877])
    shape = (2, 2, 2)
    w = (0, 1, 1, 0, 1, 0, 0, 0)
    xor = (1, 0, 0, 1, 0, 1, 1, 0)
    require(build_group(shape, w, 1, 2, 1) is None)
    for name, data, t, count in [('W', w, 2, 9), ('W', w, 3, 33), ('XOR', xor, 3, 58)]:
        g = build_group(shape, data, 1, t, 2)
        require(g is not None and len(g.terms) == count)
        check_terms(shape, data, t, g.terms)
        print(name, "power", t, "class cap 2, products", count)
    # The four-split operator uses actual mixed subset indices.
    f = tensor5
    dims = (len(f.XL), len(f.YL), len(f.outputs(f.CUTS)))
    def bits(label):
        return sum(1 << int(c) for c in label)

    dense = []
    for i, j in product(f.XL, f.YL):
        out = f.reference({p: int(i == p) for p in f.XL},
                          {p: int(j == p) for p in f.YL}, f.CUTS)
        for cut, b, shifted in f.outputs(f.CUTS):
            suffix = bits(cut)
            prefix = 31 ^ suffix
            value = mixed_entry(prefix, suffix, prefix if i[0] else 0, (1, 1, 1, 1),
                                (0, bits(i[1])), bits(j), (0, bits(shifted), bits(b)))
            require(value == out[cut, b, shifted])
            dense.append(value)
    g = build_group(dims, dense, 1, 1, 1)
    check_terms(dims, dense, 1, g.terms)
    require(len(g.terms) == 60 and sum(dense) == 96)
    # Given B and the output, at most one unshifted first input works.
    active = set()
    for j, z in product(range(dims[1]), range(dims[2])):
        rows = [i for i in range(10) if dense[(i*dims[1]+j)*dims[2]+z]]
        require(len(rows) <= 1)
        active.update(rows)
    require(len(active) == 10)
    print("Five-position operator, shape", dims, "coordinate-pair products", len(g.terms))
    # A signed example including k>1, multiple groups and a tail.
    dims, data = (2, 1, 2), (-3, 1, 2, -2)
    g = build_group(dims, data, 2, 2, 2)
    check_terms(dims, data, 4, g.terms)
    for dims, data, m in [(dims, data, m) for m in (1, 3, 7)] + [(shape, xor, 4)]:
        p = plan(dims, data, m)
        if data == xor:
            require(p.length == 58*4)
        terms = tuple(tuple(tuple(p.coefficient(j, axis, i) for i in range(d**m))
                            for axis, d in enumerate(dims)) for j in range(p.length))
        check_terms(dims, data, m, terms)
    require(plan((1, 1, 1), (0,), 4).length == 0)
    print("All signed, factored and random-access identities passed.")


def check_targets():
    f = small
    dims = ((1 << (f.i + f.r))*comb(f.F0, f.a+f.u), comb(f.F0, f.b+f.v),
            (1 << (f.i+f.a+f.c))*comb(f.P, f.b)*f.LAMBDA)
    require(tuple(x.bit_length() for x in dims) == (2167, 1558, 2545))
    require(prod(dims).bit_length() == 6268)
    distinct_first = ceil(f.GOOD/comb(f.F0-f.a-f.u, f.b+f.v))
    independent_rows = (1 << f.i)*distinct_first
    active_pairs = (1 << (f.i+f.r))*ceil(f.GOOD)
    require(2**1757 < independent_rows < 2**1758)
    require(2**3298 < active_pairs < 2**3299)
    print("Lower bounds: >2^1757 independent rows, >2^3298 active input pairs.")
    rate = f.N*f.DISK
    require(rate == f.R('2555.973'))
    extra = (2556-rate)/f.N
    require(extra == f.R('0.000009'))
    # check_constants proves the original profile bounds and lambda <= 1.
    for cap, base in [('1.48536', '2.79989'), ('1.369', '2.583')]:
        require(f.R(cap)+extra+f.R('1e-11') < f.L(f.R(base)))
    require(10**15*large.vec(large.DATA[0][2])[2] == 853480540000000)
    print("Per-block log budgets:", float(rate), "or 2556, large I:", 853480540000000)
    print("Numerical targets only. No large-format finite witness tested.")


if __name__ == "__main__":
    check_solver()
    check_examples()
    check_targets()
