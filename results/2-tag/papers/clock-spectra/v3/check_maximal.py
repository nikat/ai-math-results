"""Cross-check the direct eight-mask test and its optimal programs (S1 §12)."""
from collections import Counter
from itertools import combinations, product
import argparse
import json
from pathlib import Path

from check_alternating import canonical, forms
from check_periods import distances
from clock_decide import classify
from maximal import LABELS, cycle, largest, maximal, programs
from primitive import IDENTITY, expand, local_laws, multiply, section
from verify_spectra import next_word


def up_to(alphabet, cap):
    return [''.join(w) for j in range(cap+1) for w in product(alphabet, repeat=j)]


def verify_word(P, w, bits, label):
    """Directly close the physical program together with its remaining phase."""
    agenda = [(w, 0)]
    seen = set(agenda)
    for u, j in agenda:
        assert len(u) % 2 == (int(bits[j]) if j < 3 else 0)
        k = j+1 if j < 2 else {'V': 3, 'VI': 2, 'VII': 1}[label]
        for x in (0, 1):
            child = next_word(P, u, x), k
            if child not in seen:
                assert len(seen) < 4096
                seen.add(child)
                agenda.append(child)


def verify_cycle(P, label):
    result = cycle(P)
    assert bool(result) == (label == 'VII'), P
    if result:
        w, v = result
        assert w in P.values() and len(w) % 2 and not len(v) % 2
        for bit in (0, 1):
            assert next_word(P, w, bit) == v and next_word(P, v, bit) == w


def verify(P, result):
    label, words = result
    assert len(words) == 8
    # The first three bits give a lower bound using just the physical letters.
    dist = distances(P, 3, P)
    for bits, w in words.items():
        translation = tuple(x ^ int(bits[::-1], 2) for x in range(8))
        assert dist[translation] == len(w), (P, bits, w)
        verify_word(P, w, bits, label)
    worst = max(map(len, words.values()))
    assert worst <= (7 if label == 'VII' else 9)
    expected = largest(P)
    assert worst == expected, (P, label, worst, expected)
    return worst


def small():
    totals, law_totals = Counter(), Counter()
    for n in (1, 2, 3):
        alphabet = 'ABC'[:n]
        for rows in product(up_to(alphabet, 3), repeat=n):
            P = dict(zip(alphabet, rows))
            q, laws = local_laws(P)
            # Direct section signatures use physical words and no group law.
            def sig(w):
                left, right = (len(next_word(P, w, x)) % 2 for x in (0, 1))
                return len(w) % 2, left ^ right, left
            assert q == {i: sig(w) for i, w in P.items()}
            expected = set(product((0, 1), repeat=3))
            for i, w in P.items():
                for x in (0, 1):
                    a, b, c = sig(next_word(P, w, x))
                    expected = {(s, k, r) for s, k, r in expected
                                if not b and c == (k*a ^ r*q[i][0] ^ s*q[i][1])}
            assert laws == expected
            law_totals[n, bool(laws)] += 1
            result = programs(P)
            label = classify(P)
            verify_cycle(P, label)
            assert (result[0] if result else None) == (label if label in LABELS.values() else None), P
            if result:
                totals[label, verify(P, result)] += 1
            else:
                assert largest(P) is None
    assert sum(law_totals.values()) == 64229
    assert sum(totals.values()) == 504
    print('Direct two-section checks and classifier comparison on 64,229 tables', sorted(totals.items()))


def candidates(cap):
    """All separating triples up to renaming via independent stripe equations."""
    alphabet = 'ABC'
    rows = up_to(alphabet, cap)
    for triple in combinations(product((0, 1), repeat=3), 3):
        marked = any(b for a, b, c in triple)
        if len({(a, b if marked else c) for a, b, c in triple}) != 3:
            continue
        tokens = dict(zip(alphabet, triple))
        def action(u):
            value = IDENTITY
            for i in u:
                value = multiply(value, tokens[i])
            return value
        index = {}
        for w in rows:
            key = (len(w) % 2, action(w[::2]), action(w[1::2]))
            index.setdefault(key, []).append(w)
        for kappa, rho in LABELS:
            for sigma in range(1+int(marked)):
                law = sigma, kappa, rho
                possible = [index.get((q[0], section(q, 0, *law), section(q, 1, *law)), ())
                            for q in triple]
                for rules in product(*possible):
                    yield dict(zip(alphabet, rules)), tokens, law


def grouped(cap):
    """The distinct signatures fix the names. Each representative has six orders."""
    totals = {k: Counter() for k in range(3, cap+1)}
    alternating = set()
    prices = Counter()
    count = 0
    for P, tokens, law in candidates(cap):
        count += 1
        result = programs(P)
        label = classify(P)
        verify_cycle(P, label)
        assert (result[0] if result else None) == (label if label in LABELS.values() else None), P
        if result:
            assert label == LABELS[law[1:]]
            assert local_laws(P)[0] == tokens
            worst = verify(P, result)
            prices[label, worst] += 6
            if label == "VII":
                alternating.add(canonical(P))
            for k in totals:
                if max(map(len, P.values())) <= k:
                    totals[k][label] += 6
    assert alternating == {canonical(P) for P, _ in forms(cap)}
    for k, hist in totals.items():
        census = json.loads(Path(__file__).with_name(f'ps_census{k}.txt').read_text())['classes']
        assert hist == {label: census[label] for label in LABELS.values()}, (k, hist)
    print('Grouped comparison through cap', cap, 'checked', count, 'representatives')
    print('Worst minimum by class and number of ordered tables at cap', cap, sorted(prices.items()))


def boundary():
    for P, label, cost in [
            (dict(A='', B='AC', C='A'), 'V', 9),
            (dict(A='AA', B='AC', C='A'), 'V', 9),
            (dict(A='', B='AC', C='ACC'), 'VI', 9),
            (dict(A='BB', B='CAC', C='B'), 'VII', 7),
            (dict(A='', B='ACCCC', C='B'), 'VII', 7)]:
        outcome = programs(P)
        assert outcome[0] == label and verify(P, outcome) == cost
    for P in [{}, {'A': 'B'}, {'A': 1}, {'AA': ''}, dict(A='', B='', C='', D='')]:
        try:
            maximal(P)
        except ValueError:
            continue
        raise AssertionError(P)
    P = dict(A='', B='A'*100000+'AC', C='A')
    assert maximal(P) == maximal(dict(A='', B='AC', C='A'))
    q, laws = local_laws(P)
    for law in laws:
        states, clipped = expand(P, q, *law, clip=True)
        assert len(states) <= 24
        assert all(len(row) <= 48 for rows in clipped for row in rows.values())
    assert cycle(dict(A='A'*100001, B='B', C='C')) is None
    verify_cycle(dict(E='', A='BBE', B='AA'+'E'*100000), 'VII')
    print('Sharp examples, invalid input and long-row clipping passed')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run with assertions enabled')
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--cap', type=int, choices=(3, 4, 5, 6), default=5)
    args = cli.parse_args()
    small()
    grouped(args.cap)
    boundary()
