"""Formal tests for KModule.md and a separate classifier regression."""
from argparse import ArgumentParser
from math import gcd
from irr_lift_check import reduce_word as red, inverse, power, ad, commutator, charges


def shift(n):
    return power('B', n)


def verify(m, k):
    # The free basis here is U,T, denoted by A,B. Area is unchanged by
    # replacing U by h=U T^(-m), a determinant-one basis change.
    a = (1+m-k)//2
    b = m-a
    assert k == 1-a+b and m == a+b
    h = 'A'+shift(-m)
    R = commutator(shift(k), h)
    D = red(h+shift(k)+h+shift(-k))
    B = ad(h+shift(k), D)
    Y = commutator(shift(k), D)
    assert Y == red(R+ad(h+shift(k), R))

    def sections(w):
        rows = {'A': ('A', shift(a)+'a'+shift(b)), 'B': ('', 'B')}
        out = []
        for bit in range(2):
            start = bit
            path = []
            for c in w:
                flip = int(c.upper() == 'B')
                child = rows[c.upper()][bit if c.isupper() else bit ^ flip]
                path.append(child if c.isupper() else inverse(child))
                bit ^= flip
            assert bit == start
            out.append(red(''.join(path)))
        return tuple(out)

    def L(w):
        return red(''.join(c*2 if c.upper() == 'B' else c for c in w))

    assert sections(D) == ('', ad(shift(a)+'a', R))
    assert sections(B) == (R, '')
    assert sections(Y)[0] == ''
    Yhat = red(B + ad(L(h+shift(k)), B))
    assert sections(Yhat) == (Y, '')
    for i in range(-2,3):
        w = shift(m*i) + (h if i % 2 == 0 else '')
        u = ad(w, D)
        assert sections(u)[1] == ''
        f = commutator(L(u), Yhat)
        assert sections(f) == (commutator(u, Y), '')
        assert charges(f) == (0, 0, 16*m)
        # The lift of [T^k, f] replaces U by B L(U) and T by L(T),
        # then appends L(f)^(-1). Compute the area without word inflation.
        aa, bb, cc = charges(f)
        assert aa == bb == 0
        x, y, _ = charges(B+'A')
        assert x*2*cc - 2*cc == 64*m
        if abs(k) <= 6 and abs(m) <= 3:
            A = red(B+'A')
            phi = {'A': A, 'a': inverse(A), 'B': 'BB', 'b': 'bb'}
            delta = red(''.join(phi[c] for c in f)+inverse(L(f)))
            assert sections(delta) == (commutator(shift(k), f), '')
            assert charges(delta) == (0, 0, 64*m)


def formal_checks():
    pairs = 0
    for m in range(-11, 12, 2):
        for k in range(-16, 17, 2):
            if k:
                verify(m, k)
                pairs += 1
    assert pairs == 192
    print('Formal section and area checks for parameter pairs', pairs)


def classifier_regression():
    # Compare the implementation with its stated gcd rule on K=0 profiles.
    # This does not establish the sufficiency of that rule.
    from clock_decide import classify

    profiles = difficult = 0
    for p in range(0, 26):
        for q in range(p+1, 32, 2):
            for a in range(1, p+2, 2):
                for b in range(-q-1, q+2, 2):
                    if b == a or (3*b-a+2*(p-q)) % 4:
                        continue
                    gap = (a-3*b-2*(p-q))//4
                    i = max(0, -gap, -b-gap)
                    j = i+gap
                    if i+a>p+1 or j>q+1 or j+b>q+1:
                        continue
                    x, y = ['C']*(p+2), ['C']*(q+2)
                    x[i], x[i+a] = 'A', 'B'
                    y[j], y[j+b] = 'A', 'B'
                    P = dict(A=''.join(x), B=''.join(y), C='C')
                    expected = 'II' if gcd(p+1,q+1)==1 else 'I'
                    assert classify(P) == expected
                    assert classify({u:v[::-1] for u,v in P.items()}) == expected
                    k = abs(b-a)//2
                    n = k//gcd(k,2*(p-q))
                    if expected == 'II' and gcd(n,p+q+2)>1:
                        difficult += 1
                    profiles += 1
    assert (profiles, difficult) == (6078, 560)
    print('Classifier regression on profiles and their reversals', profiles)
    print('Of these, coprime counts with shared odd factors in the auxiliary period', difficult)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('assertions required')
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('test', choices=['formal', 'regression', 'both'],
                        default='both', nargs='?')
    test = parser.parse_args().test
    if test in ('formal', 'both'):
        formal_checks()
    if test in ('regression', 'both'):
        classifier_regression()
