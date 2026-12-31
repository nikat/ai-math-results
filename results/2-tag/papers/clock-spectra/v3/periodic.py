"""Decide bounded masks for a group of periodic displacements containing +1."""
from collections import deque
from fractions import Fraction
from math import gcd, lcm


def insert(basis, v):
    """Incremental integer row echelon reduction, including the length column."""
    v = list(v)
    for i in range(len(v)):
        if not v[i]:
            continue
        if i not in basis:
            basis[i] = v if v[i] > 0 else [-x for x in v]
            return
        w = basis[i]
        while v[i]:
            k = w[i] // v[i]
            w, v = v, [x-k*y for x, y in zip(w, v)]
        basis[i] = w if w[i] > 0 else [-x for x in w]


def contains(basis, v):
    """Check integer span after ignoring the final column."""
    for i in range(len(v)):
        if not v[i]:
            continue
        if i not in basis:
            return False
        q, r = divmod(v[i], basis[i][i])
        if r:
            return False
        v = [x-q*y for x, y in zip(v, basis[i])]
    return True


def periodic(actors):
    """Input h_i offsets in complement coordinates, indexed by low residue."""
    periods = list(actors.values())
    assert any(all(x == 1 for x in a) for a in periods)
    assert any(sum(a) < 0 for a in periods)
    size = max(4, max(map(len, periods)))
    den = lcm(*(Fraction(x).denominator for a in periods for x in a))
    inv = pow(den, -1, size)
    offsets = [tuple(int(a[i % len(a)] * den) for i in range(size)) for a in periods]
    unit = tuple(range(size))
    paths = {unit: (0,)*(size+1)}
    q = deque([unit])
    basis = {}
    while q:
        p = q.popleft()
        old = paths[p]
        for a in offsets:
            v = tuple(old[i]+a[p[i]] for i in unit) + (old[-1]+1,)
            new = tuple((i+v[i]*inv) % size for i in unit)
            if new not in paths:
                paths[new] = v
                q.append(new)
            else:
                insert(basis, [x-y for x, y in zip(v, paths[new])])
    if size not in basis or basis[size][-1] != 1:
        return 'I'

    def has(mask):
        p = tuple(i ^ mask for i in unit)
        if p not in paths:
            return False
        return contains(basis, [(p[i]-i)*den-paths[p][i] for i in unit])

    if not has(1):
        return 'II'
    return 'V' if has(2) else 'III'
