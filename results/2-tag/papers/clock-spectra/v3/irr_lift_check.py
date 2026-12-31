"""Check the first lift and compute the consequences of the optional LiftHistory.md §7.3."""
from collections import Counter
from math import gcd
from sandwich import group_images, witness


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
    return (w if n >= 0 else inverse(w))*abs(n)


def ad(g, w):
    return reduce_word(g + w + inverse(g))


def commutator(g, w):
    return reduce_word(ad(g, w) + inverse(w))


def section(w, bit):
    # C is replaced by (BA)^-2. Lowercase letters denote inverses.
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
    return reduce_word(''.join(subst[c] if c.isupper() else inverse(subst[c.upper()])
                               for c in w))


def charges(w):
    a = b = c = 0
    for x in w:
        i = int(x == 'A') - int(x == 'a')
        j = int(x == 'B') - int(x == 'b')
        c += a*j - b*i
        a, b = a+i, b+j
    return a, b, c


def center(g):
    # Left action convention for the dihedral quotient only.
    n = 0
    for x in g[::-1]:
        if x in 'Bb':
            n = -n
        else:
            n += 1 if x == 'a' else -1
    return n


def check():
    if not __debug__:
        raise RuntimeError('run with assertions enabled')
    P = dict(A='AB', B='C', C='BAAB')
    assert group_images(P, 4, 40000) == {0, 8}
    five = 'CBABA'
    for i in range(5):
        product = five[i:] + five[:i]
        assert witness(P, ''.join(P[k] for k in product), 100) == 0

    D = 'BA'
    K = D*2
    R = commutator('B', K)
    J = inverse(K) + 'b' + inverse(D)
    W = K + 'bb' + K
    V = ad('B', W)
    assert (section(W, 0), section(W, 1)) == ('', ad('b' + inverse(D), R))
    assert (section(V, 0), section(V, 1)) == (ad(J, R), '')
    assert all(section(lift(x), 0) == x for x in 'AB')
    correction = lift(inverse(J))
    assert center(correction) == 1
    V0 = ad(correction, V)
    assert (section(V0, 0), section(V0, 1)) == (R, '')
    lift_vector = charges(V0)[:2]
    relator_area = charges(R)[2]
    assert lift_vector == charges(V)[:2] == charges(W)[:2] == (4, 2)
    assert charges(R)[:2] == (0, 0) and relator_area == -4

    prefix = ''
    w = g = ''
    centers = Counter()
    for k, m, sign in [(0, 0, 1), (-2, -2, 1), (-1, -2, -1), (-3, -4, -1)]:
        u = prefix + power('B', m)
        v = lift(u) + correction
        assert center(v) == m+1
        centers[center(v)] -= sign
        w += ad(u, power(R, sign))
        g += ad(v, power(V, sign))
        prefix += ad(power('B', k), K)
    w, g = reduce_word(w), reduce_word(g)
    assert w == commutator(V, W)
    assert (section(g, 0), section(g, 1)) == (w, '')
    assert charges(g) == (0, 0, -48)
    assert {i: v for i, v in centers.items() if v} == {-3: 1, 1: -1}
    H = 'AAB'
    for n in (-3, 1):
        assert center(H + power('a', n)) == -2-n
    doubled = charges(g + ad(H, g))
    assert doubled == (0, 0, -96)
    print('Checked first lift length', len(g))
    print('Checked first lift charges', charges(g))
    print('Checked doubled charges', doubled)

    # Section 7.3 proves existence of the area-preserving correction.
    # Neither the correction in N nor a word for the second lift is built here.
    multiplicity, remainder = divmod(doubled[2], relator_area)
    assert remainder == 0
    exponents = tuple(multiplicity * e for e in lift_vector)
    residue = sum(exponents) % len(five)
    assert gcd(residue, len(five)) == 1
    # Preserve the old output label from the second edition.
    print('Deductions using irr_proof.md Section 7.3')
    print('Signed multiplicity', multiplicity)
    print('Second lift exponent sums', exponents)
    print('Positive length residue modulo', len(five), '=', residue)


if __name__ == '__main__':
    check()
