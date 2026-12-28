"""Exact symbolic checks of the partition identity and its projection.

This independent check uses only the Python standard library.
No sampling, no kernel and no basis transformations. Run with assertions on.
"""
from functools import cache
from itertools import combinations


# Each encoded monomial has a 7-bit square-free mask in the low bits.
# The high bits encode its y variables. Encode the graph by the same edge IDs.
N = 7
LOW = (1 << N) - 1
BIT = [1 << i for i in range(N)]
VERTICES = [[i for i in range(N) if s & BIT[i]] for s in range(1 << N)]
EDGE = {(u, v): 1 << (N + v*(v-1)//2 + u) for v in range(N) for u in range(v)}
PREFIX = [(1 << (N + v*(v+1)//2)) - 1 for v in range(N)]
CLIQUE = [sum(EDGE[p] for p in combinations(a, 2)) for a in VERTICES]
STAR = [sum(EDGE[u, a[-1]] for u in a[:-1]) for a in VERTICES]
LEAVES = [sum(BIT[u] for u in a[:-1]) for a in VERTICES]


def partitions(a):
    """Enumerate by inserting the smallest element into a block or on its own."""
    if not a:
        yield ()
        return
    b = BIT[a[0]]
    for p in partitions(a[1:]):
        yield p + (b,)
        for k in range(len(p)):
            yield p[:k] + (p[k] | b,) + p[k+1:]


def oracle(a):
    out = []
    for p in partitions(a):
        need = sum(CLIQUE[c] for c in p)
        term = sum(STAR[c] | LEAVES[c] for c in p)
        out.append((need, term))
    assert len({term & ~LOW for _, term in out}) == len(out)
    return out


ORACLE = [oracle(a) for a in VERTICES]


def xy_product(f, g):
    """Each surviving y_vu carries x_u, so repeated y variables are impossible."""
    z = set()
    for a in f:
        for b in g:
            if a & b & LOW:
                continue
            assert not a & b
            term = a | b
            if term in z:
                z.remove(term)
            else:
                z.add(term)
    return z


@cache
def xy_root(v, h):
    z = set()
    for q in range(BIT[v]):
        if CLIQUE[q | BIT[v]] & ~h:
            continue
        tmp = {q | STAR[q | BIT[v]]}
        for u in VERTICES[q]:
            tmp = xy_product(tmp, xy_root(u, h & PREFIX[u]))
        z ^= tmp
    assert 0 in z
    return z


def check_identity():
    count = 0
    for n in range(7):
        for graph in range(1 << (n*(n-1)//2)):
            h = graph << N
            roots = [xy_root(v, h & PREFIX[v]) for v in range(n)]
            prod = [{0}]
            for s in range(1, 1 << n):
                v = s.bit_length() - 1
                prod.append(xy_product(prod[s ^ BIT[v]], roots[v]))
            # Apply the restriction only after computing the unrestricted tables.
            for s, actual in enumerate(prod):
                got = {term for term in actual if not term & (LOW ^ s)}
                want = {term for need, term in ORACLE[s] if not need & ~h}
                assert got == want, (n, h, s, got, want)
                count += 1
    assert count == 2131019
    print("Exact unprojected graph/subset pairs", count)
    xy_root.cache_clear()


def gf(a, b):
    """GF(8) with modulus z^3 + z + 1, independent of the solver's field."""
    c = 0
    while b:
        if b & 1:
            c ^= a
        a = (a * 2) ^ ((a >> 2) * 11)
        b >>= 1
    return c


M = [[gf(a, b) for b in range(8)] for a in range(8)]


def power(a, b):
    return 1 if b == 0 else M[a][power(a, b-1)]


def add(p, x, c):
    a = p.get(x, 0) ^ c
    if a:
        p[x] = a
    else:
        p.pop(x, None)


def projected_product(f, g):
    p = {}
    for x, a in f.items():
        for z, b in g.items():
            if not x & z & LOW:
                add(p, x + z, M[a][b])
    return p


@cache
def y(mask):
    # In the projected algebra repeated y variables must be allowed before
    # cancellation. Three bits per exponent suffice since total y degree
    # equals exterior degree and is at most five in this test.
    return sum(1 << (N + 3*i) for i in range(len(EDGE)) if mask >> (N+i) & 1)


@cache
def det(mask):
    c = 1
    for i, j in combinations(VERTICES[mask], 2):
        c = M[c][i ^ j]
    assert c != 0
    return c


@cache
def projected_root(t, v, h):
    p = {0: 1}
    for q in range(1, BIT[v]):
        if CLIQUE[q | BIT[v]] & ~h:
            continue
        tmp = {y(STAR[q | BIT[v]]): 1}
        for u in VERTICES[q]:
            tmp = projected_product(tmp, {BIT[i]: power(u, i) for i in range(t)})
            tmp = projected_product(tmp, projected_root(t, u, h & PREFIX[u]))
        for x, c in tmp.items():
            add(p, x, c)
    return p


def check_projection(n, h, t):
    p = {0: 1}
    for v in range(n):
        p = projected_product(p, projected_root(t, v, h & PREFIX[v]))
    full = (1 << t) - 1
    got = {x & ~LOW: c for x, c in p.items() if x & LOW == full}
    want = {}
    for need, r in ORACLE[(1 << n) - 1]:
        if need & ~h or (r & LOW).bit_count() != t:
            continue
        mon = y(r & ~LOW)
        assert mon not in want
        want[mon] = det(r & LOW)
    assert got == want, (n, h, t, got, want)
    return got


def check_projections():
    count = 0
    for n in range(1, 6):
        for graph in range(1 << (n*(n-1)//2)):
            for t in range(1, n+1):
                check_projection(n, graph << N, t)
                count += 1
    assert count == 5405
    print("Exact projected graph/target pairs", count)
    triangle = [(4, 5), (4, 6), (5, 6)]
    for pairs, coefficients in [
        ([(0, 2), (1, 2), (0, 3), (1, 3)], [4, 4]),
        ([(0, 1), (2, 3)], [6]),
    ]:
        h = sum(EDGE[i] for i in pairs + triangle)
        got = check_projection(7, h, 4)
        assert sorted(got.values()) == coefficients
    print("Additional seven-vertex tests passed", 2)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check_projections()
    check_identity()
