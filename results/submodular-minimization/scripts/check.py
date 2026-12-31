"""Exact finite checks of the prefix solver, matching tables and chain reduction."""

from argparse import ArgumentParser

from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, permutations
from math import comb, factorial
from random import Random

stats = Counter()
rng = Random(20261230)


def indices(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length()-1
        mask ^= b


def mask(items):
    return sum(1 << i for i in items)


def subsets(value):
    x = value
    while x:
        yield x
        x = (x-1) & value
    yield 0


def ideals(X, a):
    return all(X[i] & ~a == 0 for i in indices(a))


def all_rows(n):
    if not n:
        yield ()
    else:
        for rows in all_rows(n-1):
            for a in range(1 << len(rows)):
                if ideals(rows, a):
                    yield rows+(a,)


@lru_cache(maxsize=4000)
def partition(k, delta, weights):
    """Compute u scaled by 1/delta with first-violation tie breaking."""
    steps = int(1/delta)
    assert Q(1, steps) == delta
    k2 = 1 << k
    scaled = [[0]*k2 for _ in range(k)]
    error = [[steps*((s >> i) & 1) for s in range(k2)] for i in range(k)]
    energy = sum(w*sum(e[s]**2 for e in error) for s, w in enumerate(weights))
    count = 0
    while True:
        for group in range(1, k2):
            cols = tuple(indices(group))
            diff = [sum(error[i][s] for i in cols) for s in range(k2)]
            if sum(w*abs(x) for x, w in zip(diff, weights)) <= k*sum(weights):
                continue
            for i in cols:
                for s, x in enumerate(diff):
                    step = 1 if x >= 0 else -1
                    scaled[i][s] = max(0, scaled[i][s]+step)
                    error[i][s] = steps*((s >> i) & 1)-scaled[i][s]
            new = sum(w*sum(e[s]**2 for e in error) for s, w in enumerate(weights))
            assert new + k*sum(weights) < energy
            energy = new
            count += 1
            break
        else:
            break
    classes = {}
    for i, f in enumerate(scaled):
        classes.setdefault(tuple(f), []).append(i)
    assert len(classes) <= 2**count and count <= steps**2
    stats['potential_updates'] += count
    return list(classes.values())


def run(X, L=2, kmax=4, delta=Q(1, 3), check_rectangles=True):
    """Use small parameters for exercise of the finite inequalities."""
    n = len(X)
    D = []
    P = []
    Y = []
    chunks = [(offset, min(n-offset, kmax)) for offset in range(0, n, kmax)]
    weights = [[1]*(1 << k) for offset, k in chunks]
    probe_count = group_count = 0

    for i in range(n):
        def probe(s):
            nonlocal probe_count
            probe_count += 1
            s &= (1 << i)-1
            query = (1 << i) | mask(x for x in range(i)
                                      if not (((1 << x) | D[x]) & s))
            # Exact directed cut value. Only equality with zero enters the tree.
            value = sum((X[x] & ~query).bit_count() for x in indices(query))
            answer = value != 0
            assert answer == bool(s & X[i])
            return answer

        candidates = 0
        for (offset, k), w in zip(chunks, weights):
            for group in partition(k, delta, tuple(w)):
                for r in range(0, len(group), L):
                    pool = mask(offset+x for x in group[r:r+L])
                    stats['group_probes'] += 1
                    group_count += 1
                    if probe(pool):
                        candidates |= pool
        found, charged = 0, 0
        for j in reversed(list(indices(candidates & ((1 << i)-1)))):
            if any(D[x] >> j & 1 for x in indices(found)):
                found |= 1 << j
                stats['inferences'] += 1
            else:
                charged |= 1 << j
                if probe(1 << j):
                    found |= 1 << j
        assert found == X[i]
        assert charged & ~candidates == 0
        assert all(not (charged & X[j]) for j in indices(X[i]))
        stats['single_probes'] += charged.bit_count()
        Y.append(candidates)
        D.append(found)
        P.append(charged)
        for (offset, k), w in zip(chunks, weights):
            old = sum(w)
            for s in range(1 << k):
                z = s << offset
                cost = max(0, (z & candidates).bit_count()-L*(z & found).bit_count())
                w[s] *= k+cost  # common scale k
            assert sum(w) <= old*k*(1+(L+1)*delta)

    assert probe_count == sum(p.bit_count() for p in P) + group_count

    # The graph estimates do not require the coarse worst-case regret bound.
    e = 0
    for offset, k in chunks:
        discrepancy = max(sum(max(0, (s & (Y[i] >> offset)).bit_count() -
                                      L*(s & (D[i] >> offset)).bit_count()) for i in range(n))
                          for s in range(1 << k))
        assert discrepancy <= 2*k*k+2*k*n*(L+1)*delta
        e += discrepancy
    if check_rectangles:
        for s in range(1 << n):
            assert sum(max(0, (s & p).bit_count()-L*(s & x).bit_count())
                       for x, p in zip(X, P)) <= e
            stats['rectangle_columns'] += 1
    triangles = sum((p & P[j]).bit_count() for p in P for j in indices(p))
    edges = sum(p.bit_count() for p in P)
    assert triangles <= (L+1)*n*e
    assert 4*edges**2 <= n*n*edges+3*n*triangles
    assert 4*edges <= n*n+12*(1+L)*e
    assert D == list(X)
    stats['triangles'] += triangles
    stats['orders'] += 1


def matchings(n):
    b = n//2
    for t in range(0, b+1):
        for ii in combinations(range(b, n), t):
            for jj in permutations(range(b), t):
                yield tuple(zip(ii, jj))


def check_lower(n):
    bottom = (1 << (n//2))-1
    full = (1 << n)-1
    center = [min((s & ~bottom).bit_count(), (bottom & ~s).bit_count(), 2)
              for s in range(full+1)]
    counts = Counter()
    for pairs in matchings(n):
        counts[len(pairs)] += 1
        h = center.copy()
        for i, j in pairs:
            h[bottom ^ (1 << i) ^ (1 << j)] = 0
        assert all(h[(1 << i)-1] == 0 for i in range(n+1))
        assert len(pairs) == sum(v != w for v, w in zip(h, center))
        for i, j in combinations(range(n), 2):
            a, b = 1 << i, 1 << j
            for s in subsets(full ^ a ^ b):
                assert h[s | a]+h[s | b] >= h[s]+h[s | a | b]
            stats['elementary_squares'] += 1 << (n-2)
        stats['matching_tables'] += 1
    for t in range(n//2 + 1):
        assert counts[t] == comb(n//2, t)*comb(n-n//2, t)*factorial(t)


def chains(n):
    """Enumerate strict chains up to relabeling, including both fixed ends."""
    for a in range(n + 1):
        yield (a,)
        for b in range(a + 1, n + 1):
            for s in range(1 << (b - a - 1)):
                yield (a, *(a + 1 + i for i in indices(s)), b)


def check_blocks(n):
    for chain in chains(n):
        k = len(chain) - 1
        core = (1 << chain[0]) - 1
        parts = [(1 << b) - (1 << a) for a, b in zip(chain, chain[1:])]
        reps = [part & -part for part in parts]
        expanded = [core | sum(parts[i] for i in indices(t)) for t in range(1 << k)]
        select = [mask(i for i, r in enumerate(reps) if r & x) for x in range(1 << n)]
        canonical = [expanded[t] for t in select]
        assert all(select[x] == t for t, x in enumerate(expanded))
        bottom = (1 << (k//2)) - 1
        base = [min(2, (t & ~bottom).bit_count(), (bottom & ~t).bit_count())
                for t in range(1 << k)]
        for pairs in matchings(k):
            table = base.copy()
            for i, j in pairs:
                table[bottom ^ (1 << i) ^ (1 << j)] = 0
            lifted = [table[t] + (x ^ canonical[x]).bit_count() for x, t in enumerate(select)]
            assert [lifted[x] for x in expanded] == table
            assert {x for x, v in enumerate(lifted) if v == 0} == {
                expanded[t] for t, v in enumerate(table) if v == 0}
            supplied = {(1 << a) - 1 for a in chain}
            for x, vx in enumerate(lifted):
                if all((x & z) in (x, z) for z in supplied):
                    assert (vx == 0) == (x in supplied)
                for y, vy in enumerate(lifted):
                    assert lifted[x | y] + lifted[x & y] <= vx + vy
            stats['embedded_tables'] += 1
            stats['embedded_pairs'] += 1 << (2*n)
        stats['chain_shapes'] += 1


def main(full):
    for n in range(7 if full else 5):
        for X in all_rows(n):
            run(X)
    for n in ((8, 11, 14, 25, 45) if full else (8, 10, 12)):
        for _ in range(24 if full else 3):
            X = []
            prob = rng.random()**2
            for i in range(n):
                v = 0
                for j in range(i):
                    if rng.random() < prob:
                        v |= (1 << j) | X[j]
                X.append(v)
            run(X, L=rng.randint(2, 5), kmax=5, delta=Q(1, rng.randint(2, 6)),
                check_rectangles=n < 15)
    for n in range(11 if full else 7):
        check_lower(n)
    for n in range(7 if full else 5):
        check_blocks(n)
    for name in sorted(stats):
        print(name, stats[name])


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Assertions must be enabled.')
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--full', action='store_true', help='run the larger deterministic sample')
    main(parser.parse_args().full)
