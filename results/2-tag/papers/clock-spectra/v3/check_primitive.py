"""Independent checks for the finite decision method in ClockSpectra.md §9."""
from collections import Counter
from itertools import product

from clock_decide import classify
from primitive import IDENTITY, analyze, expand, graph, parameters
from verify_spectra import forms, next_word


def histories(n):
    for k in range(n+1):
        yield from product((0, 1), repeat=k)


def close(P, bounded):
    words = list(bounded)
    seen = set(words)
    for w in words:
        assert len(seen) < 4096  # failure to close is an error, never an exclusion
        for x in (0, 1):
            u = next_word(P, w, x)
            if u not in seen:
                seen.add(u)
                words.append(u)
    return len(seen)


def check_recursion(P, depth=5):
    """Compare decorated counts with raw sweeps on every short input."""
    states, rows = expand(P, *parameters(P))
    assert len(states) <= 8*len(P)
    for xs in histories(depth):
        lengths = {s: len(P[s[0]]) for s in states}
        for x in reversed(xs):
            lengths = {s: sum(lengths[t] for t in rows[x][s]) for s in states}
        for i, v in P.items():
            for x in xs:
                v = next_word(P, v, x)
            assert len(v) == lengths[i, IDENTITY]


def all_states(P, bounded):
    """Build all 8|P| states from the two-bit outputs of actual prefix blocks.

    Compare the pruned lists with this expansion. Then use transitive closure
    on the entire graph as an independent alternative to backward searches
    through the pruned graph.
    """
    tokens, sigma = parameters(P)
    states = [(i, q) for i in P for q in product((0, 1), repeat=3)]
    rows = ({}, {})
    for s in states:
        i, (a, b, c) = s
        for x in (0, 1):
            y = c ^ (x & b)
            z = y ^ a ^ (sigma & b)
            row = []
            prefix = ''
            for j in P[i][x ^ a::2]:
                left = z ^ (len(next_word(P, prefix, y)) & 1)
                right = z ^ (len(next_word(P, prefix, 1-y)) & 1)
                row.append((j, (y ^ (len(prefix) & 1), left ^ right, left)))
                prefix += P[j]
            rows[x][s] = tuple(row)
    reduced, lists = expand(P, tokens, sigma)
    for x in (0, 1):
        assert lists[x] == {s: rows[x][s] for s in reduced}
    edges, splits = graph(P, states, rows)
    nodes = set(edges)
    for children in edges.values():
        nodes.update(children)
    reach = {u: {u} | edges.get(u, set()) for u in nodes}
    for mid in nodes:
        for goals in reach.values():
            if mid in goals:
                goals.update(reach[mid])
    growing = {u for u, v in splits if u in reach[v]}
    bad = {i for (_, (i, q)), goals in reach.items() if q == IDENTITY and growing & goals}
    assert bounded == P.keys() - bad


def small():
    counts = Counter()
    for n in (1, 2, 3):
        alphabet = 'ABC'[:n]
        words = [''.join(v) for j in range(4) for v in product(alphabet, repeat=j)]
        for rows in product(words, repeat=n):
            P = dict(zip(alphabet, rows))
            try:
                parameters(P)
            except ValueError:
                counts[n, 'outside'] += 1
                continue
            bounded, result = analyze(P)
            expected = {'000': 0, '100': 1} if bounded else {'000': 0}
            assert result == expected
            label = 'II' if bounded else 'I'
            assert classify(P) == label
            counts[n, label] += 1
            close(P, bounded)
            check_recursion(P, 3)
            all_states(P, bounded)
    assert counts == {(1, 'II'): 2, (1, 'outside'): 2,
                      (2, 'II'): 25, (2, 'outside'): 200,
                      (3, 'II'): 1000, (3, 'I'): 24, (3, 'outside'): 62976}
    assert sum(counts.values()) == 64229
    print('Primitive-law comparison at cap three', sorted(counts.items()))


def length_check(P, marked):
    bounded, result = analyze(P)
    all_states(P, bounded)
    assert bounded == P.keys()
    expected = {'000': 0, '100': 1}
    for a in (0, 1):
        for pair in ('01', '10', '11'):
            expected[str(a)+pair] = a + 2 + 2*int(marked and pair == '01')
    assert result == expected
    return result


def extensions():
    base = dict(E='', A='B', B='CCE', C='AAAAE')
    a = length_check(dict(base, D='BB'), 0)
    b = length_check(base, 1)
    # D has the right two-bit signature, but becomes unusable through Z.
    for w, expected in [('BB', a), ('BBZZ', b)]:
        P = dict(base, D=w, Z='ZZZZ')
        checked, result = analyze(P)
        assert result == expected
        assert checked == set(base) | (set('D') if w == 'BB' else set())
        check_recursion(P, 7)
        all_states(P, checked)
        close(P, checked)
    # With erasure, a transient split can die, grow linearly or double.
    for P, expected in [
        (dict(E='', A='AABE', B='EEEE'), set('EAB')),
        (dict(E='', A='EABB', B='BE'), set('EAB')),
        (dict(E='', A='AEBE', B='BB'), set('EB')),
        (dict(E='', A='ABAE', B='EEEE'), set('EB')),
        (dict(E='', A='AEAE'), set('E')),
        (dict(A='AAAA'), set()),
        (dict(A='AA', B='BBBB', C='AB'), set('A')),
    ]:
        checked, result = analyze(P)
        assert checked == expected, (P, checked, expected)
        assert classify(P) == ('II' if expected else 'I')
        check_recursion(P, 6)
        all_states(P, checked)
        close(P, checked)
    # Two equal child occurrences still count as a branch.
    P = {'A': 'AAAA'}
    arcs, splits = graph(P, *expand(P, *parameters(P)))
    assert any(v == u and v in arcs[u] for u, v in splits)
    print('Checked erasure, multiplicity, linear growth and both costs on larger alphabets')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run with assertions enabled')
    small()
    extensions()
    counts = Counter()
    for P, mark in forms():
        length_check(P, mark)
        counts[mark] += 1
    assert counts == {0: 5600, 1: 6720}
    print('All 12,320 ordered four-letter forms through cap seven passed')
    print('Full-state expansion and transitive closure agree with pruning and backward reachability')
