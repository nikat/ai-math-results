"""Check D1 §4 on all same-stripe tables through a given production cap."""
from collections import Counter
from functools import cache
from itertools import combinations, product
import argparse

from irr_classify import even_relations


def tables(cap):
    def rows(a, b, pair=''):
        for n in range(a+b, cap+1):
            for aa in combinations(range(n), a):
                for bb in combinations([j for j in range(n) if j not in aa], b):
                    w = ''.join('A' if i in aa else 'B' if i in bb else 'C' for i in range(n))
                    if not pair or w[::2].count(pair) != 1:
                        yield w

    for i, left, right in ((1, rows(1, 1), rows(2, 0, 'A')),
                           (2, rows(1, 2, 'B'), rows(1, 0))):
        for a, b in product(left, right):
            yield i, dict(A=a, B=b, C='C')


def depth(i, P):
    u, v = len(P['A']) - 1, len(P['B']) - 1
    if u % 2 == v % 2 == 0:
        return 1
    if i == 1:
        if v % 2 == 0:
            return 2
        if u % 2:
            return 3 if (u+v) % 4 else 4
    else:
        if u % 2 == v % 2:
            return 2
        if u % 2 == 0:
            return 3 if u % 4 else 4
    return 5


def odd_product(i, P, d):
    """Construct the positive word. Use individual letter transitions, low bit first."""
    @cache
    def physical(c, j):
        if not j:
            return (0,)
        g = block(P[c], j-1)
        return tuple(x-1 if x % 2 else 2*g[x//2]+1 for x in range(1 << j))

    def block(w, j):
        g = tuple(range(1 << j))
        for c in w:
            h = physical(c, j)
            g = tuple(h[x] for x in g)
        return g

    generators = {c: block(P[c], d) for c in P}

    def evaluate(w):
        g = tuple(range(1 << d))
        for c in w:
            h = generators[c]
            g = tuple(h[x] for x in g)
        return g

    def flips(w, j):
        f = evaluate(w)
        return {x for x in range(1 << j) if (f[x] ^ x) & (1 << j)}

    def clear(w, j, k, edge):
        width = 1 << j
        assert len(edge) % 2 == 0 and all(not flips(edge, m) for m in range(j))
        sites = flips(edge, j)
        start = next(x for x in sites if sites == {x, (x+k) % width})
        # Prepend edges, which fix j levels, so even a nontrivial action
        # of w on the j-bit prefixes leaves the correction coordinates intact.
        for x in range(width-k):
            if x in flips(w, j):
                r = (x-start) % width
                w = ('C'*r + edge + 'C'*(16-r) if r else edge) + w
        assert not flips(w, j)
        return w

    if d == 1:
        w = 'A'
    elif d == 2:
        w = next(c for c in 'AB' if len(P[c]) % 2 == 0)
    elif d <= 4:
        c = 'A' if i == 1 else 'B'
        w = c + 'C'*(evaluate(c)[0] % (1 << (d-1)))
    else:
        H, w = 'AB' if i == 1 else 'BA'
        Q = clear(H+'C', 2, 1, H*2)
        if len(flips(w, 1)) == 1:
            w += H+'C'
        if flips(w, 1):
            w += 'CC'
        w = clear(w, 2, 1, H*2)
        w = clear(w, 3, 2, Q*2)

    f = evaluate(w)
    assert len(w) % 2 == 1 and all((x-y) % (1 << (d-1)) == 0 for x, y in enumerate(f))
    assert any(x != y for x, y in enumerate(f))
    return w


def check(cap):
    totals = Counter()
    for i, P in tables(cap):
        d = depth(i, P)
        odd_product(i, P, d)
        # Independent check of the upper bound with direct sweeps and signed permutations.
        assert even_relations(P, d), (i, P, d)
        totals[i, d] += 1
    print('D1 individual depths through cap', cap, 'on', sum(totals.values()), 'tables')
    for i in (1, 2):
        print('Matrix', i, 'depths 1 through 5', [totals[i, j] for j in range(1, 6)])
    if cap == 9:
        assert sum(totals.values()) == 24150


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--cap', type=int, default=9)
    check(parser.parse_args().cap)
