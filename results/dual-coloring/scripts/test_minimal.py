"""Adversarial checks of the minimal theorem. Python 3.10+, assertions on."""
from functools import lru_cache
from itertools import combinations, permutations
from random import Random
from unittest.mock import patch

import local_bases as alg
import minimal


def matrix(n, pairs):
    H = [bytearray(n) for _ in range(n)]
    for i, j in pairs:
        H[i][j] = H[j][i] = 1
    return H


def rows(H):
    return [sum(b << j for j, b in enumerate(row)) for row in H]


def mutant(stale=False):
    """Either skip all pending updates or replay in increasing order."""
    def bad(f, multipliers, F):
        b = list(multipliers)
        saved = []
        for i in range(len(b)):
            c = [b[i][alg.pos(i, s)] for s in range(len(f)//2)]
            saved.append(c)
            if not stale:
                for j in range(i+1, len(b)):
                    b[j] = alg.apply(b[j], i, c, F)
        order = range(len(b))
        for i in (reversed(order) if stale else order):
            f = alg.apply(f, i, saved[i], F)
        return f
    return bad


def controls():
    one = lambda v, u: 1

    # P3 plus an edge cannot save three colors. Dropping h_u lets an
    # intermediate vertex serve simultaneously as a root and a leaf.
    pairs = [(0, 1), (1, 2), (3, 4)]
    H, F = matrix(5, pairs), alg.Field(5)
    y = {(v, u): 1 for u, v in pairs}
    assert minimal.evaluate(H, 3, F, one) == 0
    assert alg.root_product(rows(H), 3, y, F, lambda f, b, F: f)[-1] != 0

    pairs = [(0, 1), (1, 2), (1, 3), (2, 3), (4, 5)]
    H, F = matrix(6, pairs), alg.Field(6)
    y = {(v, u): 1 for u, v in pairs}
    assert minimal.evaluate(H, 4, F, one) == 0
    assert alg.root_product(rows(H), 4, y, F)[-1] == 0
    for stale in (True, False):
        assert alg.root_product(rows(H), 4, y, F, mutant(stale))[-1] == 272

    # The two perfect matchings have the same nonroots.
    pairs = [(0, 2), (1, 2), (0, 3), (1, 3), (4, 5), (4, 6), (5, 6)]
    H, F = matrix(7, pairs), alg.Field(7)
    assert minimal.evaluate(H, 4, F, one) == 0
    assert minimal.evaluate(H, 4, F, lambda v, u: int((v, u) != (2, 0))) != 0

    # The degree rule leaves all 518 vertices in place. Field(2) only
    # works with a separate bound on the number of remaining vertices.
    pairs = [(0, 516), (515, 517)]
    H, F = matrix(518, pairs), alg.Field(2)
    y = {(v, u): 1 for u, v in pairs}
    original = ((u, v) for u, v in combinations(range(518), 2) if not H[u][v])
    assert minimal.peel(518, original, 2) == (H, 2)
    assert (F.q, F.p) == (512, 515)
    labels = alg.vandermonde(518, 2, F)
    assert labels[0] == labels[515]
    assert alg.root_product(rows(H), 2, y, F)[-1] == 0
    try:
        minimal.evaluate(H, 2, F, one)
    except ValueError as exc:
        assert "distinct" in str(exc)
    else:
        raise AssertionError("undersized field")
    assert minimal.evaluate(H, 2, alg.Field(518), one) == 515
    print("Controls passed for dropped factors, two replay errors, tied tags and field size.")


@lru_cache(maxsize=40000)
def chi(neighbors):
    """Color the original graph by backtracking, using colors in order of birth."""
    n = len(neighbors)
    best = n
    colors = [0]*n

    def visit(v, used):
        nonlocal best
        if used >= best:
            return
        if v == n:
            best = used
            return
        forbidden = 0
        for u in range(v):
            if neighbors[v] & (1 << u):
                forbidden |= 1 << colors[u]
        for c in range(used+1):
            if not forbidden & (1 << c):
                colors[v] = c
                visit(v+1, max(used, c+1))
    visit(0, 0)
    return best


def representatives(pairs):
    """Erase the whole orbit of each new six-vertex graph."""
    seen = set()
    pos = {e: 1 << j for j, e in enumerate(pairs)}
    for code in range(1 << len(pairs)):
        if code in seen:
            continue
        yield code
        edges = [e for e in pairs if code & pos[e]]
        for p in permutations(range(6)):
            seen.add(sum(pos[tuple(sorted((p[u], p[v])))] for u, v in edges))


def graphs():
    rng = Random(281226)
    count = checked = calls = vanished = 0
    for n in range(7):
        pairs = list(combinations(range(n), 2))
        reps = set(representatives(pairs)) if n == 6 else None
        if reps is not None:
            assert len(reps) == 156
        for code in range(1 << len(pairs)):
            edges = [e for i, e in enumerate(pairs) if code >> i & 1]
            optimum = chi(tuple(rows(matrix(n, edges))))
            for k in range(n+1):
                want = optimum <= n-k
                z = minimal.peel(n, edges, k)
                count += 1
                if isinstance(z, bool):
                    assert z == want, (n, code, k)
                else:
                    H, t = z
                    N = len(H)
                    assert 0 < t <= k and N-t == n-k and max(map(sum, H)) < t
                    G = tuple(((1 << N)-1) ^ (1 << v) ^ h for v, h in enumerate(rows(H)))
                    assert (chi(G) <= N-t) == want, (n, code, k)
                if reps is not None and code not in reps:
                    continue
                checked += 1
                calls += int(not isinstance(z, bool))
                for _ in range(5):
                    got = minimal.solve(n, edges, k, rng)
                    if got or not want:
                        break
                    vanished += 1
                assert got == want, (n, code, k)
    print("Peeling checks, solver decisions, reaching algebra, retries:",
          count, checked, calls, vanished)


def counts():
    totals = [0, 0, 0]
    for t in range(1, 9):
        pairs = [(u, v) for u, v in combinations(range(2*t), 2) if u//t == v//t]
        H = matrix(2*t, pairs)
        with patch.object(alg, 'product', wraps=alg.product) as small, \
             patch.object(minimal, 'product', wraps=minimal.product) as big, \
             patch.object(minimal, 'transform', wraps=alg.transform) as change:
            minimal.evaluate(H, t, alg.Field(2*t), lambda v, u: u+v)
        ms = [sum(row[:v]) for v, row in enumerate(H)]
        assert small.call_count == sum(m*(m+1)//2 for m in ms)
        assert big.call_count == sum(m > 0 for m in ms)
        assert change.call_count == sum(m+1 for m in ms if m)
        for fn, size in ((small, 1 << (t-1)), (big, 1 << t)):
            assert all(len(c.args[0]) == len(c.args[1]) == size for c in fn.call_args_list)
        for c in change.call_args_list:
            assert len(c.args[0]) == 1 << t and len(c.args[1]) <= (t+1)*(t-1)
        for j, fn in enumerate((small, big, change)):
            totals[j] += fn.call_count
    print("Half products, full products, changes of basis:", *totals)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    controls()
    counts()
    graphs()
