"""Compare the local compiler with raw sweeps and breadth-first distances."""
from collections import Counter
from itertools import combinations, product

from check_maximal import up_to
from check_periods import distances, prefix
from clock_decide import classify
from local_actions import compile_actions, masks, permutation
from maximal import LABELS, largest, powers, shortest
from primitive import analyze, local_laws, section
from verify_spectra import next_word


def close(P, law, words):
    """Simultaneously close all residual words with their predicted triples."""
    queue = []
    for (a, x, y), w in words.items():
        assert len(w) % 2 == a
        queue.extend([(next_word(P, w, 0), x), (next_word(P, w, 1), y)])
    seen = set()
    for w, q in queue:
        if (w, q) in seen:
            continue
        assert len(seen) < 16384 and len(w) % 2 == q[0]
        seen.add((w, q))
        for bit in (0, 1):
            queue.append((next_word(P, w, bit), section(q, bit, *law)))
    return len(seen)


def verify(P):
    law, bounded, words = compile_actions(P)
    tokens, laws = local_laws(P)
    assert law in laws
    assert all(set(P[i]) <= bounded for i in bounded)
    marked = any(tokens[i][1] for i in bounded)
    assert len(words) in (1, 2, 8, 32, 128)
    assert (len(words) == 128) == marked
    assert (len(words) == 1) == (not bounded)
    assert max(map(len, words.values())) <= (9 if marked else 5)
    dist = distances(P, 3, bounded)
    assert len(dist) == len(words)
    for key, w in words.items():
        expected = permutation(key)
        assert dist[expected] == len(w)
        assert expected == tuple(prefix(P, w, 3, x) for x in range(8))
    close(P, law, words)
    xor = masks(words)
    available = {i: tokens[i] for i in P if i in bounded}
    assert xor == shortest(available)
    if available:
        common_length(available, {m: len(w) for m, w in xor.items()})
    if any(k and r for s, k, r in laws):
        assert analyze(P) == (bounded, {m: len(w) for m, w in xor.items()})
    if len(P) <= 3:
        label = classify(P)
        if len(xor) == 8:
            assert label == LABELS[law[1:]]
            assert largest(P) == max(map(len, xor.values()))
        elif len(xor) == 4:
            assert label == ('III' if '010' in xor else 'IV')
        else:
            assert label == ('II' if len(xor) == 2 else 'I')
    return len(words), len(xor)


def common_length(tokens, costs):
    """Use one common token length, independently of the interleaved program."""
    levels = [set(row) for row in powers(tokens)]
    H = levels[4]
    U = {q for q in H if q[1] == 0}
    assert levels[5] == H and set.union(*levels) == H
    assert levels[1] & U and (0, 0, 0) in levels[2]
    d = next(i for i, row in enumerate(levels) if U <= row)
    assert all(U <= row for row in levels[d:])
    assert len(costs) == 2 * len(U) and max(costs.values()) == 2*d+1
    for a, _, c in U:
        tail = str(a) + str(c)
        even, odd = (next(i for i in range(bit, 6, 2) if (a, 0, c) in levels[i])
                     for bit in (0, 1))
        assert costs['0'+tail] == 2*min(even, odd)
        assert costs['1'+tail] == 2*max(even, odd)-1
    return d


def abstract_sets():
    """All subsets allowed by the character argument, including unrealized ones."""
    group = list(product((0, 1), repeat=3))
    cases = Counter()
    for n in range(1, len(group)+1):
        for T in combinations(group, n):
            if any(b for a, b, c in T):
                if len({(a, b) for a, b, c in T}) < 3:
                    continue
            elif n < 3 and (0, 0, 0) not in T:
                continue
            tokens = dict(zip('ABCDEFGH', T))
            costs = {bits: len(w) for bits, w in shortest(tokens).items()}
            cases[common_length(tokens, costs)] += 1
    assert cases == Counter({0: 1, 1: 19, 2: 154, 3: 16, 4: 8})
    print('First common lengths for 198 abstract generator sets', sorted(cases.items()))


def small():
    sizes = Counter()
    for n in (1, 2, 3):
        alphabet = 'ABC'[:n]
        for rows in product(up_to(alphabet, 3), repeat=n):
            P = dict(zip(alphabet, rows))
            if local_laws(P)[1]:
                sizes[verify(P)] += 1
    assert sum(sizes.values()) == 3717
    print('Optimal actions and translations under a common law', sorted(sizes.items()))
    print('Checked', sum(k*v for (k, _), v in sizes.items()), 'actions through their full closures')


def larger():
    for P in [
        dict(A='BB', B='CCE', C='AAE', E=''),
        dict(A='B', B='CCE', C='AAAAE', E='', Z='ZZZZ', D='BBZZ'),
        dict(A='B', B='CCE', C='AAAAE', E='', Z='ZZZZ', D='BB'),
        dict(E='', B='EC', C='E', D='EC', F='E', Z='ZZZZ'),
        dict(E='', B='E', C='BB', D='EE'),
        dict(E='AA', A='BEB', B='A', D='AA'),
    ]:
        verify(P)
    for P in [dict(E='', A='B', B='C', C='A'*8+'E'), dict(A='A')]:
        try:
            compile_actions(P)
        except ValueError:
            continue
        raise AssertionError(P)
    print('Larger alphabets, duplicate tokens, unbounded letters and rejection passed')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run with assertions enabled')
    abstract_sets()
    small()
    larger()
