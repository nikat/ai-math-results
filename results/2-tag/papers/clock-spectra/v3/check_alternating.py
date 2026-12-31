"""Generate the three forms of class VII and compare their exact prices."""
from itertools import combinations, permutations, product
from collections import Counter
from pathlib import Path
import json

from clock_decide import classify
from maximal import cycle, maximal

PRICES = {
    'unmarked': (0, 2, 2, 4, 1, 3, 3, 5),
    'marked': (0, 4, 2, 6, 1, 5, 3, 7),
    'nonerasing': (0, 2, 2, 4, 5, 3, 7, 5),
}


def counts(cap):
    """Counts of ordered tables at a cap, evaluated in closed form."""
    if cap < 1:
        return {key: 0 for key in PRICES}
    h, e = (cap-1)//2, cap//2
    f1 = h*(h+1)*(h+2)//3
    f2 = (h-1)*h*(h+1)*(h+2)*(2*h+1)//40
    return {'unmarked': f1*e*(e+1)*(2*e+1),
            'marked': 6*f2*(h+1)**2,
            'nonerasing': 6*int(cap >= 3)}


def stripe_rows(n, letter, copies):
    for a, b in product(combinations(range(0, n, 2), copies),
                        combinations(range(1, n, 2), copies)):
        yield ''.join(letter if i in a+b else 'E' for i in range(n))


def forms(cap):
    if cap >= 3:
        yield dict(E='AA', A='BEB', B='A'), 'nonerasing'
    for k in range(1, cap+1, 2):
        for x in stripe_rows(k, 'B', 1):
            for j in range(2, cap+1, 2):
                for y in stripe_rows(j, 'A', 1):
                    yield dict(E='', A=x, B=y), 'unmarked'
        for x in stripe_rows(k, 'B', 2):
            for j in range(1, cap+1, 2):
                for m in range(j):
                    yield dict(E='', A=x, B='E'*m+'A'+'E'*(j-m-1)), 'marked'


def canonical(P):
    """Use lexical order alone, without token triples, to identify renamings."""
    return min(tuple(P[i].translate(str.maketrans(''.join(order), 'ABC')) for i in order)
               for order in permutations(P))


def check(cap=10):
    totals = Counter()
    by_cap = Counter()
    seen = set()
    for P, pattern in forms(cap):
        key = canonical(P)
        assert key not in seen
        seen.add(key)
        totals[pattern] += 6
        by_cap[max(map(len, P.values())), pattern] += 6
        assert classify(P) == 'VII', P
        expected = {'unmarked': P['B'], 'marked': 2*P['B'], 'nonerasing': 'AA'}
        assert cycle(P) == (P['A'], expected[pattern]), P
        label, price = maximal(P)
        assert label == 'VII'
        assert tuple(price[k] for k in sorted(price)) == PRICES[pattern]
    for k in range(cap+1):
        expected = counts(k)
        for name in PRICES:
            assert sum(by_cap[j, name] for j in range(k+1)) == expected[name]
        if 3 <= k <= 6:
            recorded = json.loads(Path(__file__).with_name(f'ps_census{k}.txt').read_text())
            assert sum(expected.values()) == recorded['classes']['VII']
    print('Class VII through cap', cap, 'checked', len(seen), 'distinct forms')
    print('At cap', cap, 'by type of ordered table', dict(totals))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run with assertions enabled')
    check()
