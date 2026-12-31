"""Growth certificates for physical words and for words of production indices.

An action F(w,p) returns the residual word and the complete output bit string.
A search cutoff only discards a candidate. It never proves boundedness.
"""
from itertools import product


def copies(F, w, p, m, n):
    """A single copy expands, and a pair expands while resetting the input."""
    return (bool(w) and m >= 2 and n >= 3 and F(w, p)[0] == w*m
            and F(w*2, p) == (w*n, p))


def trail(F, w, p, steps, *, tail=None, max_length=None):
    """Return a nonempty full-pair orbit and its repeat index, or None."""
    u, q = F(w, p)
    if not u.startswith(w):
        return None
    v = u[len(w):]
    if tail is not None and v != tail:
        return None
    seen = {}
    while v and (max_length is None or len(v) <= max_length):
        pair = v, q
        if pair in seen:
            return tuple(seen), seen[pair]
        if len(seen) >= steps:
            return None
        seen[pair] = len(seen)
        v, q = F(v, q)
    return None


def physical_trail(F, words):
    """Search through seven input bits, in chronological order."""
    for d in range(1, 8):
        for bits in map(''.join, product('01', repeat=d)):
            for w in words:
                orbit = trail(F, w, bits, 50, max_length=49)
                if orbit:
                    return w, bits, orbit
    return None


def physical_copies(P):
    """Candidates for the eight remaining physical growth cases."""
    w = P['B']
    if P['A'] != 'B' or w not in ('AC', 'CA'):
        return None
    finish = {'ABAB': ('1', 4), 'BABA': ('0', 4), 'AAAAAA': ('00', 3), 'BBB': ('0', 3)}
    if P['C'] not in finish:
        return None
    bits, n = finish[P['C']]
    return w, str(w.index('C')) + bits, 2, n


def token_seeds():
    for x, y in ('01', '10'):
        yield 'A', x*2, 2, 3
        yield 'AA', x*2, 2, 4
        for w in ('AB', 'BA'):
            yield w, x, 2, 4
        for w in ('A', 'AB', 'BA'):
            yield w, x*3+y, 2, 4


def token_growth(F):
    """The two productive letters have to be mutually dependent."""
    for seed in token_seeds():
        if copies(F, *seed):
            return ('alternating powers' if seed[3] == 3 else 'doubling'), seed
    for x, y in product('01', repeat=2):
        p = x + y + str(1 - int(y))
        orbit = trail(F, 'A', p, 12, tail='B')
        if orbit:
            return 'three-bit growth', (p, orbit)
    return None
