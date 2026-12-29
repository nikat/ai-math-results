"""Optional regression against full enumeration on small residue sets."""
from collections import Counter
from fractions import Fraction
from random import Random

from periodic import periodic as exhaustive
from periodic_fast import periodic as sift


def sample(n, rng):
    swaps = [rng.randrange(2) for _ in range(n)]

    def image(i):
        v = 0
        m = 1
        while m < n:
            v |= (i & m) ^ (swaps[m + i % m] * m)
            m *= 2
        return v

    denominator = rng.choice([1, 1, 1, 3, 5, 7])
    return [image(i)-i + Fraction(n*rng.randint(-5, 3), denominator)
            for i in range(n)]


def check():
    if not __debug__:
        raise RuntimeError('run with assertions enabled')
    rng = Random(449)
    for n in (1, 2, 4, 8):
        result = Counter()
        for _ in range(300):
            a = sample(n, rng)
            b = sample(n, rng)
            if sum(a) >= 0:
                a = [v - 6*n for v in a]
            actors = {'A': a, 'B': b, 'C': [1]}
            answer = sift(actors)
            assert answer == exhaustive(actors), actors
            result[answer] += 1
        print(n, dict(sorted(result.items())))


if __name__ == '__main__':
    check()
