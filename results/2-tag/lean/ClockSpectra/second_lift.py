"""Reconstruct the explicit second lift and compare all digits to Second.lean.
Capital letters denote positive generators. Lowercase denotes inverse.
This optional discovery script is independent of the Lean verification.
"""
from pathlib import Path
from math import gcd
import re


def reduce_word(w):
    out = []
    for c in w:
        if out and out[-1] == c.swapcase():
            out.pop()
        else:
            out.append(c)
    return ''.join(out)


def inverse(w):
    return w[::-1].swapcase()


def power(w, n):
    return (w if n >= 0 else inverse(w)) * abs(n)


def ad(g, w):
    return reduce_word(g + w + inverse(g))


def commutator(g, w):
    return reduce_word(ad(g, w) + inverse(w))


def section(w, bit):
    pairs = {'A': ('A', 'B'), 'B': ('abab', '')}
    out = ''
    for c in w:
        flip = int(c.upper() == 'B')
        if c.isupper():
            out += pairs[c][bit]
        else:
            out += inverse(pairs[c.upper()][bit ^ flip])
        bit ^= flip
    return reduce_word(out)


def lift(w):
    subst = {'A': 'A', 'B': 'bAB'}
    return reduce_word(''.join((subst[c] if c.isupper() else inverse(subst[c.upper()]) for c in w)))


def charges(w):
    a = b = c = 0
    for x in w:
        i = int(x == 'A') - int(x == 'a')
        j = int(x == 'B') - int(x == 'b')
        c += a * j - b * i
        a, b = (a + i, b + j)
    return (a, b, c)


red = reduce_word
D = 'BA'
K = D * 2
R = commutator('B', K)
J = inverse(K) + 'b' + inverse(D)
W = K + 'bb' + K
V = ad('B', W)
V0 = ad(lift(inverse(J)), V)


def bd(z):
    return red(z.replace('A', 'bD').replace('a', 'dB'))


def ab(z):
    return red(z.replace('D', 'BA').replace('d', 'ab'))


def split(w):
    """Record conjugates of B squared while reducing modulo the two squares."""
    out = []
    p = ''
    for x in bd(w):
        if x.upper() == 'D':
            p = p[:-1] if p.endswith('D') else p + 'D'
        elif p.endswith('B'):
            p = p[:-1]
            if x == 'B':
                out.append((p, 1))
        else:
            if x == 'b':
                out.append((p, -1))
            p += 'B'
    assert not p
    return out


def rel(p, sg, side=0):
    u = ab(p)
    return ad(u, power([V, W][u.upper().count('B') % 2 ^ side], -sg))


def vanish(w, d):
    """Prove triviality by reducing all sections at depth d to the empty word."""
    assert w.upper().count('B') % 2 == 0
    if not d:
        assert not w, w[:200]
    else:
        vanish(section(w, 0), d - 1)
        vanish(section(w, 1), d - 1)


def build(ans, a):
    out = []
    for z, e in ans:
        y = ad(lift(z) if a else z, power(V0 if a else R, e))
        for c in y:
            if out and out[-1] == c.swapcase():
                out.pop()
            else:
                out.append(c)
    return ''.join(out)


def decompose(w):
    """Each stack frame holds a product of conjugates of R followed by a power of K."""
    stack = [('', 0, [])]
    for x in bd(w):
        c, k, rels = stack[-1]
        if not c or (c != x.swapcase() and x + c not in ('DD', 'dd')):
            stack.append((x, 0, []))
            continue
        stack.pop()
        add = [(red(ab(c) + z), s) for z, s in rels]
        if c.upper() == 'B':
            sign = 1 if c == 'B' else -1
            for i in range(abs(k)):
                z = power(K, i if k > 0 else -i - 1) + ('b' if sign < 0 else '')
                add.append((red(z), sign if k > 0 else -sign))
        if c + x == 'DD':
            k += 1
        if c + x == 'dd':
            k -= 1
        c0, k0, r0 = stack[-1]
        r0.extend(((red(power(K, k0) + z), s) for z, s in add))
        stack[-1] = (c0, k0 + k, r0)
    assert len(stack) == 1 and (not stack[0][1])
    return stack[0][2]


def joined(a, b):
    """Change a conjugator using corrections supported on the opposite half."""
    y = red(inverse(a) + b)
    if bd(y).upper().count('B') % 2:
        y += 'B'
    opposite = 1 ^ (red(inverse(a) + b).upper().count('B') % 2)
    z = red(''.join(rel(p, e, opposite) for p, e in split(y)))
    return red(a + inverse(z) + inverse(a) + b)


def check():
    H = 'AAB'
    prefix = ''
    mm = []
    for k, m in [(0, 0), (-2, -2), (-1, -2), (-3, -4)]:
        mm.append(red(lift(prefix + power('B', m)) + lift(inverse(J))))
        prefix += ad(power('B', k), K)
    a, b, c, d = mm
    c = joined(b, c)
    terms = [a, b, c, d, joined(d, H + a), H + b, H + c, joined(a, H + d)]
    signs = [1, 1, -1, -1] * 2
    t2 = red(''.join(ad(x, power(V, s)) for x, s in zip(terms, signs)))
    assert len(t2) == 1014 and charges(t2) == (0, 0, -96)
    vanish(t2, 2)
    ans = decompose(t2)
    assert build(ans, False) == t2
    assert len(ans) == 334 and sum((e for _, e in ans)) == 24
    u = build(ans, True)
    vanish(u, 3)
    assert section(u, 0) == t2 and not section(u, 1)
    assert [len(section(t2, bit)) for bit in (0, 1)] == [34, 38]
    assert len(u) == 13808 and charges(u)[:2] == (96, 48)
    n = sum((1 if x.isupper() else 4 for x in u))
    assert n == 34304 and gcd(n, 5) == 1
    src = Path(__file__).with_name('Second.lean').read_text()
    raw = src.split('def digits : List Nat := [', 1)[1].split(']', 1)[0]
    chunks = [int(x) for x in re.findall('[0-9]+', raw)]
    replay = ''.join(('AaBb'[(z >> 2 * i) % 4] for z in chunks for i in range(32)))
    assert replay[:len(u)] == u and len(chunks) == 432
    assert all(0 <= z < 4**32 for z in chunks) and chunks[-1] < 4**16
    print(f'{len(t2)} corrected, {len(ans)} conjugates, {len(u)} signed, {n} positive')
if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without optimization so assertions are checked')
    check()
