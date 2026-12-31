"""Finite parts of the proof for arbitrary lengths. Run with assertions enabled."""
from collections import Counter
from itertools import product, permutations

from eraser import TYPES, SUFFIX, coupled, profile, step, upper, proves, decide
from recognizer import pads, horizon
from sandwich import witness


def profiles():
    def rows(i, j):
        # Place each index in an ordered stripe and choose the flip independently.
        # Interleaving the stripes with erasers realizes every such row.
        for w in sorted(set(permutations('A'*i + 'B'*j))):
            for k in range(len(w)+1):
                for bit in (0, 1):
                    yield bit, ''.join(w[:k]), ''.join(w[k:])

    for mat in TYPES:
        i, j, k, l = mat
        for p, q in product(rows(i, j), rows(k, l)):
            yield mat, (p, q)


def physical(row):
    r, u, v = row
    n = max(len(u), len(v))
    w = ''.join(a+b for a, b in zip(u.ljust(n, 'E'), v.ljust(n, 'E')))
    return w + 'E'*r


def check_growth():
    rows = ((0, 'AB', 'B'), (1, '', 'A'))

    def apply(w, bits):
        out = ''
        for i in bits:
            w, j = step(rows, w, int(i))
            out += str(j)
        return w, out

    assert apply('A', '011') == ('AAB', '000')
    pair = 'AB', '000'
    trail = []
    for _ in range(12):
        assert pair[0]
        trail.append(pair)
        pair = apply(*pair)
    assert pair == trail[5] == ('ABBA', '110')
    print('Growth certificate', trail, 'returns to index 5')


def check_profiles():
    counts, routes = Counter(), Counter()
    examples = set()
    for mat, rows in profiles():
        k, reason = coupled(rows)
        counts[mat, k] += 1
        routes[reason] += 1
        x, y = map(physical, rows)
        assert profile(x, y) == rows
        p = dict(A=x, B=y, E='')
        assert decide(p)[0] == decide(dict(B=y, A=x, E=''))[0] == k
        if k == 'II':
            continue
        masks = upper(rows)
        assert masks == SUFFIX[k]
        # An independent bound on the cost of spanning all suffixes.
        short = {0: ''}
        for w in ('A', 'B', 'AA', 'AB', 'BA', 'BB', 'AABAAABAB'):
            for v in sorted(masks - set(short)):
                v5 = v | ((v & 4) << 2)
                if not proves(rows, w, v5):
                    continue
                for u, a in list(short.items()):
                    short.setdefault(u ^ v, a + w)
        assert set(short) == masks
        for v, w in short.items():
            assert len(w) <= 9
            initial = ''.join(c*2 for c in w)
            assert witness(p, initial, 4096) == 2*v
            if len(w) == 9:
                examples.add(rows)
    assert sum(counts.values()) == 388
    assert routes == {'four-bit exclusion': 247, 'affine': 8, 'closed products': 79,
                      'constant tail': 10, 'doubling': 38, 'alternating powers': 2,
                      'three-bit growth': 4}
    assert len(examples) == 2
    for mat in TYPES:
        print(mat, {k: counts[mat, k] for k in SUFFIX})
    print('Proof routes', dict(sorted(routes.items())))


def check_low_cost():
    for x, y in product(pads('B'), pads('AA')):
        p = dict(A=x, B=y, E='')
        u, v = horizon(p)
        if not u:
            continue
        for w, mask in [(u, 2), (v, 4), (u+v if v else None, 6)]:
            if w:
                assert len(w) <= 5
                assert witness(p, ''.join(c*2 for c in w), 2000) == mask


def check_long_examples():
    for n in range(3, 70):
        m = n-3
        x = 'E'*(m % 2) + 'B'*m + 'AA' + 'E'*(1-m % 2)
        p = dict(A=x, B='EBE', E='')
        assert len(x) == n and decide(p)[0] == 'IV'
        assert witness(p, 'B'*(2*m)+'AAE', 10000) == 31
    print('Reflection examples checked through length 69')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run with assertions enabled')
    check_growth()
    check_profiles()
    check_low_cost()
    check_long_examples()
