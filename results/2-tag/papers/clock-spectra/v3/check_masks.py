"""Compare the shift test with the seven explicit mask families."""
from itertools import product
from math import lcm
from clock_decide import classify, contains

# (class, table, free leading bits, size of free repeating block)
# A block size of zero means a constant zero tail.
CASES = [
    ('I', dict(A='A'), 0, 0),
    ('II', dict(C=''), 1, 0),
    ('III', dict(B='C', C=''), 2, 0),
    ('IV', dict(A='AAC', C=''), 1, 1),
    ('V', dict(A='B', B='C', C=''), 3, 0),
    ('VI', dict(A='AAC', B='C', C=''), 2, 1),
    ('VII', dict(A='BBC', B='AA', C=''), 1, 2),
]


def words(k):
    for letters in product('01', repeat=k):
        yield ''.join(letters)


def sample(u, v, length):
    return (u + v * (length // len(v) + 1))[:length]


def check():
    total = 0
    for label, table, a, b in CASES:
        assert classify(table) == label
        for i, j in product(range(5), range(1, 6)):
            length = max(i, a) + lcm(j, b or 1)
            allowed = {sample(u, v or '0', length) for u in words(a) for v in words(b)}
            for prefix, period in product(words(i), words(j)):
                expected = sample(prefix, period, length) in allowed
                assert contains(table, prefix, period) == expected, (label, prefix, period)
                total += 1
    assert not contains(dict(A='A'), '0' * 10000 + '1', '0')
    for prefix, period in [('', ''), ('2', '1'), ('0', 'x'), (1, '1'), ('0', None)]:
        try:
            contains(dict(A='A'), prefix, period)
        except (TypeError, ValueError):
            continue
        raise AssertionError((prefix, period))
    print('Finite encodings compared', total)
    print('Delayed discrepancy and invalid encodings passed')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run with assertions enabled')
    check()
