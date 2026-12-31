"""Independent checks of D1 and the section arguments in E, Sections 4, 5, 7."""
from itertools import product
from pathlib import Path
import re

from irr_classify import action, canonical, representatives, symmetric

ALPHABET = 'ABC'
DETERMINISTIC = {
    ('BB', 'C', 'AAC'): (1, 1, 1),
    ('B', 'CC', 'AAB'): (1, 1, 1),
    ('B', 'CC', 'ACA'): (2, 1, 2),
    ('B', 'ACA', 'AAAA'): (4, 2, 1),
    ('B', 'C', 'AAAABB'): (2, 2, 1),
    ('B', 'C', 'ABAABA'): (2, 2, 1),
    ('B', 'C', 'BAAAAB'): (2, 2, 1),
}
SINGLE = {
    ('B', 'BC', 'CAA'): ((1, 1, 1), (0, -1, 1), 5),
    ('B', 'AC', 'BAAB'): ((2, 2, 1), (1, 0, -1), 1),
    ('B', 'C', 'BAAC'): ((1, 1, 1), (0, -1, 1), 3),
    ('C', 'AC', 'BBA'): ((1, 1, 1), (1, 0, -1), -4),
}


def counts(w):
    return tuple(w.count(i) for i in ALPHABET)


def apply(N, x):
    # N is given by columns, one per production.
    return tuple(sum(t*a for t, a in zip(line, x)) for line in zip(*N))


def cross(x, y):
    return tuple(x[j-2]*y[j-1] - x[j-1]*y[j-2] for j in range(3))


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def det(x, y, z):
    return dot(x, cross(y, z))


def balanced(words, f):
    odd = set()
    for w in words:
        diff = tuple(x-y for x, y in zip(counts(w[::2]), counts(w[1::2])))
        if len(w) % 2:
            odd.add(f(diff))
        else:
            assert f(diff) == f((0, 0, 0))
    assert len(odd) <= 1


def check_counts():
    routes = {'stationary counts': 0, 'count lattice': 0}
    for _, rules in representatives():
        label, route = canonical(rules)
        if route not in routes:
            continue
        assert label == 'I'
        routes[route] += 1
        rows = symmetric(rules)
        N = tuple(map(counts, rows))
        t = 2 - sum(col[i] for i, col in enumerate(N))
        if route == 'stationary counts':
            d, s = 2, DETERMINISTIC[rows]
            assert t in (1, 2)
            P = dict(zip(ALPHABET, rows))
            blocks = [''.join(P[i] for i in row[bit::2]) for bit in range(2) for row in rows]
            balanced(blocks, lambda x: x)
            if rows in (('BB', 'C', 'AAC'), ('B', 'CC', 'AAB')):
                balanced(rows, lambda x: x)
        else:
            d = 1
            s, u, volume = SINGLE[rows]
            assert det(s, u, apply(N, u)) == volume != 0
            f = cross(s, u)
            balanced(rows, lambda x: dot(f, x))
        assert apply(N, s) == tuple(2*k for k in s)
        assert det(*N) == 2*d
        # Each column of N² + t N + d I lies on the stationary line.
        for j, col in enumerate(N):
            q = tuple(a+t*b+d*(i == j) for i, (a, b) in enumerate(zip(apply(N, col), col)))
            assert cross(q, s) == (0, 0, 0)
    assert routes == {'stationary counts': 10, 'count lattice': 8}
    print('Section statistics on the irreducible tables', routes)


DEPTH = {1: (4, 2, 5, 1), 2: (2, 5, 4, 1)}


def check_depth():
    """Read D1's sharpness witnesses and evaluate them by direct sweeps."""
    source = Path(__file__).with_name('TraceOdd.md').read_text()
    samples = re.findall(r'(?m)^\| \$N_([12])\$ \| ([ABC]+) \| ([ABC]+) \| ([ABC]+) \| (\d+) \|$', source)
    cases = set()
    for matrix, a, b, w, h in samples:
        i, d = int(matrix), int(h)+1
        assert counts(a)[:2] == (1, i) and counts(b)[:2] == (3-i, 0)
        assert 'C' in a+b and len(w) % 2
        row, repeated = (b, 'A') if i == 1 else (a, 'B')
        assert row[::2].count(repeated) != 1
        j = 2*(len(a)%2) + len(b)%2
        assert DEPTH[i][j] == d
        cases.add((i, j))
        table = dict(A=a, B=b, C='C')
        block = ''.join(table[t] for t in w)
        inputs = [''.join(t) for t in product('01', repeat=d)]
        outputs = [action(table, block, x)[1] for x in inputs]
        assert all(x[:-1] == y[:-1] for x, y in zip(inputs, outputs))
        assert outputs != inputs
    assert len(cases) == len(samples) == 8

    print('D1 checked eight sharp depth witnesses')


P = dict(A='AB', B='C', C='BAAB')
FIVE = 'CBABA'
ROTATIONS = {FIVE[k:]+FIVE[:k] for k in range(5)}


def color(p, q):
    x, y, z = map(int, p)
    u, v, w = map(int, q)
    assert x != u
    return x ^ (y & v) ^ z ^ w


def trim(w):
    """Read from right to left, deleting any complete front rotation."""
    tail = ''
    for a in w[::-1]:
        tail = a + tail
        if tail[:5] in ROTATIONS:
            tail = tail[5:]
    return tail


def children(w):
    raw = ''.join(P[a] for a in w)
    assert len(raw) % 2 == 0
    return raw[::2], raw[1::2]


def positive_word():
    source = Path(__file__).with_name('irr_proof.md').read_text()
    m = re.search(r'~~~text\n([ABC\n]+)\n~~~', source)
    return ''.join(m[1].splitlines())


def check_positive():
    for w in P.values():
        for x, y, v, z, t in product('01', repeat=5):
            p, q = x+y+z, str(1-int(x))+v+t
            assert color(action(P, w, p)[1], action(P, w, q)[1]) == color(p, q)
    for w in ROTATIONS:
        assert set(children(w)) <= ROTATIONS
    word = positive_word()
    assert len(word) == 156 and counts(word) == (24, 72, 60)
    levels = [[word]]
    for _ in range(3):
        levels.append([trim(t) for w in levels[-1] for t in children(w)])
    lengths = [list(map(len, level)) for level in levels]
    assert lengths == [[156], [0, 105], [0, 0, 25, 25], [0]*8]
    # Cross-check without reducing at intermediate levels.
    raw = [word]
    for _ in range(3):
        raw = [t for w in raw for t in children(w)]
    assert all(not trim(w) for w in raw)
    shorter = FIVE*31
    pulse = ''.join(a+b for a, b in zip(word, shorter)) + word[-1]
    assert pulse[::2] == word and pulse[1::2] == shorter and len(pulse) == 311
    for j in (0, 1):
        assert action(P, pulse, str(j))[0] == ''.join(P[i] for i in pulse[j::2])
    print('Three-level invariant, rotations and the positive identity', lengths)
    print('Pulse length', len(pulse))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run with assertions enabled')
    check_counts()
    check_depth()
    check_positive()
