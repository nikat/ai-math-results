"""Check both growth arguments and compare two signed prefix tests."""
from collections import Counter
from functools import partial
from itertools import permutations

import clock_decide
from check_eraser import physical, profiles
from eraser import coupled, token_action
from growth import copies, physical_copies, token_growth, token_seeds
from irr_classify import (action, canonical, even_relations, pump, representatives,
                          signed_certificate, signed_orbit)


def replay_copies(F, seed):
    w, p, m, n = seed
    assert copies(F, *seed)
    for s in range(1, 101):
        k, j = divmod(s, 2)
        count = n*k + m*j
        v, q = F(w*s, p)
        assert count > s and v == w*count
        if not j:
            assert q == p


def replay_trail(F, w, p, orbit):
    """Follow the output given to each next factor, without shortening either."""
    path, repeat = orbit
    u, q = F(w, p)
    assert w and path and (w+path[0][0], path[0][1]) == (u, q)
    assert len(set(path)) == len(path) and 0 <= repeat < len(path)
    for i, (v, bits) in enumerate(path):
        assert v and len(bits) == len(p)
        nxt = path[i+1] if i+1 < len(path) else path[repeat]
        assert F(v, bits) == nxt
    # Verify the stronger concatenation formula directly through the first repeat.
    z = w
    for i, (v, bits) in enumerate(path + (path[repeat],), 1):
        z += v
        assert F(w, p*i)[0] == z
        assert F(z[:-len(v)], p) == (z, bits)


def check_tokens():
    expected = {'doubling': 38, 'alternating powers': 2, 'three-bit growth': 4}
    count, used, periods = Counter(), Counter(), []
    distinct = set()
    for _, rows in profiles():
        assert rows not in distinct
        distinct.add(rows)
        label, reason = coupled(rows)
        if reason not in expected:
            continue
        assert label == 'II'
        assert 'B' in ''.join(rows[0][1:]) and 'A' in ''.join(rows[1][1:])
        P = dict(A=physical(rows[0]), B=physical(rows[1]), E='')

        def F(w, p):
            v, out = token_action(rows, w, p)
            expand = lambda u: ''.join(P[i] for i in u)
            assert action(P, expand(w), p) == (expand(v), out)
            return v, out

        method, proof = token_growth(F)
        assert reason == method
        count[method] += 1
        if method == 'three-bit growth':
            p, orbit = proof
            assert orbit[0][0][0] == 'B'
            replay_trail(F, 'A', p, orbit)
            periods.append((p, len(orbit[0]), orbit[1]))
        else:
            used[proof] += 1
            replay_copies(F, proof)
            if method == 'doubling':
                w, p, _, _ = proof
                assert F(w, p) == (w+w, p)
    assert len(distinct) == 388 and count == expected
    assert set(used) == set(token_seeds()) and len(used) == 14
    assert sorted(periods) == [('001', 12, 5), ('010', 8, 1), ('101', 8, 1), ('110', 12, 5)]
    print('Token growth', dict(sorted(count.items())))
    print('Token input, orbit length and repeat index', sorted(periods))


def closure(P):
    """Close the physical one-letter words under both inputs. A cutoff fails."""
    words = list('ABC')
    for w in words:
        assert len(words) <= 40
        for bit in '01':
            v = action(P, w, bit)[0]
            if v not in words:
                words.append(v)
    return len(words)


def connected(P):
    for a in 'ABC':
        reached = {a} | set(P[a]) | {c for b in P[a] for c in P[b]}
        assert reached == set('ABC')


SHORT_CASES = (
    ('A', 'AB', 'CBC'), ('A', 'ABC', 'CB'), ('A', 'AC', 'CAC'),
    ('A', 'ACB', 'BC'), ('A', 'BAB', 'BB'), ('AB', 'A', 'CBC'), ('ABA', 'CC', 'B'),
)


def check_signed(P):
    """Check every edge against five-bit inputs, then compare the pivot test."""
    S, colors = signed_certificate(P)
    assert colors[S] == 0
    full = {w: {format(i, '05b'): action(P, w, format(i, '05b'))[1]
                for i in range(32)} for w in P.values()}
    assert all(set(h.values()) == set(h) for h in full.values())
    for U, c in colors.items():
        for h in full.values():
            images = [h[p.ljust(5, '0')] for p in U]
            V = tuple(sorted(q[:len(p)] for p, q in zip(U, images)))
            charge = sum(int(q[len(p)]) for p, q in zip(U, images)) % 2
            assert colors[V] ^ c ^ charge == 1
    assert even_relations(P)
    depth = next(i for i in range(1, 6) if even_relations(P, i))
    assert depth == 1 + max(map(len, S))
    assert not signed_orbit(P, ())  # the empty seed immediately gives a conflict
    return depth, len(colors)


def check_short():
    counts = Counter(check_signed(dict(zip('ABC', t))) for t in SHORT_CASES)
    assert counts == {(2, 2): 1, (3, 4): 3, (5, 16): 2, (5, 64): 1}
    print('Short-table signed tests by depth and orbit size', sorted(counts.items()))


def check_physical():
    longer = {'ABAB': ('01110', '00100', 4), 'BABA': ('01011', '00001', 4),
              'AAAAAA': ('010', '000', 3), 'BBB': ('01', '00', 3)}
    tables, orbits, paired = set(), set(), set()
    steps, bounds, depths = [], [], Counter()
    reversals = longest = 0
    for _, rules in representatives():
        assert rules not in tables
        tables.add(rules)
        P = dict(zip('ABC', rules))
        connected(P)
        label, route = canonical(rules)
        if route == 'growth':
            orbits.add(rules)
            result = pump(P)
            if not result:
                reversals += 1
                P = {i: w[::-1] for i, w in P.items()}
                result = pump(P)
            w, p, orbit = result
            replay_trail(partial(action, P), w, p, orbit)
            steps.append(len(orbit[0]))
            longest = max(longest, *(len(v) for v, _ in orbit[0]))
        elif route == 'pair growth':
            paired.add(rules)
            assert (label, route) == ('I', 'pair growth')
            for names in permutations('ABC'):
                tr = str.maketrans('ABC', ''.join(names))
                renamed = {k.translate(tr): v.translate(tr) for k, v in P.items()}
                assert clock_decide.decide(renamed) == ('I', 'irreducible')
            F = partial(action, P)
            seed = physical_copies(P)
            assert len(seed[1]) <= 3
            replay_copies(F, seed)
            ac, ca, r = longer[P['C']]
            replay_copies(F, ('B', ac if P['B'] == 'AC' else ca, r, r))
        elif route == 'even relations':
            assert label == 'I'
            bounds.append(closure(P))
            depths[check_signed(P)] += 1
    assert (len(tables), len(orbits), len(paired)) == (238, 88, 8)
    assert paired == {('B', b, c) for b in ('AC', 'CA') for c in longer}
    assert orbits.isdisjoint(paired)
    assert (reversals, sum(steps), max(steps), longest) == (12, 685, 28, 47)
    assert (len(bounds), min(bounds), max(bounds)) == (13, 7, 33)
    assert depths == {(2, 2): 7, (4, 8): 1, (5, 16): 3, (5, 64): 2}
    print('Physical orbits, reversals, steps, longest orbit and longest tail',
          len(orbits), reversals, sum(steps), max(steps), longest)
    print('Additional physical tables with two copy certificates each', len(paired))
    print('Signed tests by depth and orbit size', sorted(depths.items()))
    print('Sizes of the closed sets for these tables', sorted(bounds))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run with assertions enabled')
    check_tokens()
    check_physical()
    check_short()
