"""Critical source pairs over one copying sink. Complemented bit convention."""
from fractions import Fraction
from math import gcd
from periodic_fast import periodic


def residue(x, n):
    x = Fraction(x)
    return (x.numerator * pow(x.denominator, -1, n)) % n


def unpack(p, actors):
    """Lift the offsets of U through T^-z E(U) T^(z+L)."""
    L, z = p
    n = 2 * len(actors)
    return tuple(L + (2*actors[((i-z)//2) % len(actors)] if i%2 == z else 0)
                 for i in range(n))


def double_pair(x, y, raw=False):
    """A emits two B, B emits two A, with arbitrary copies of C."""
    rows = x, y
    p, q = x.count('C'), y.count('C')
    split = [w[::2].count(k) == 1 for w, k in zip(rows, 'BA')]
    if split[0] != split[1]:
        return 'I'
    if all(split):
        actors = {'A': (-Fraction(p+2*q, 3),), 'B': (-Fraction(q+2*p, 3),), 'C': (1,)}
        return actors if raw else periodic(actors)
    levels = []
    rules = []
    for w, k in zip(rows, 'BA'):
        a, m, b = map(len, w.split(k))
        z = 1 - a % 2
        rules.append((len(w), z, (a+z)//2, m//2, b//2))
    if all(15*(rules[i][3]+1) == 4*(rules[i][0]-1) + rules[1-i][0]-1 for i in (0, 1)):
        return 'I'
    while True:
        levels.append([(L, z) for L, z, *_ in rules])
        data = []
        for i, (L, z, l, m, u) in enumerate(rules):
            K, t = rules[1-i][:2]
            data.append((l-t, m+K, u+K+t-(z+L)//2))
        if data[0][1] % 2 != data[1][1] % 2:
            return 'I'
        if data[0][1] % 2:
            a, b = map(sum, data)
            offsets = [(-Fraction(a + 2*b, 3),), (-Fraction(b + 2*a, 3),)]
            break
        rules = []
        for l, d, u in data:
            z = l % 2
            rules.append((l+d+u, z, (z+l)//2, d//2, u//2))
    for level in reversed(levels):
        offsets = [unpack(row, values) for row, values in zip(level, offsets)]
    actors = {'A': offsets[0], 'B': offsets[1], 'C': (1,)}
    return actors if raw else periodic(actors)


def equal_pair(x, y, raw=False):
    """Each row contains one A, one B and some number of C."""
    rows = x, y
    split = [w.index('A') % 2 != w.index('B') % 2 for w in rows]
    if split[0] != split[1]:
        return 'I'
    if all(split):
        if len(x) != len(y):
            if (len(x) - len(y)) % 2 == 0:
                return 'I'
            return split_distinct(x, y)
        a = 2-len(x)
        actors = {'A': (a,), 'B': (a,), 'C': (1,)}
        return actors if raw else periodic(actors)
    levels = []
    rules, order = [], []
    for w in rows:
        j = int(w.index('A') > w.index('B'))
        order.append(j)
        a = w.index('AB'[j])
        b = len(w) - 1 - w.index('BA'[j])
        m = len(w)-2-a-b
        z = 1 - a % 2
        rules.append((len(w), z, (a+z)//2, m//2, b//2))
    seen = set()
    while True:
        levels.append([(L, z) for L, z, *_ in rules])
        data = []
        for j, (L, z, l, m, u) in zip(order, rules):
            K, t = rules[j][:2]
            J, s = rules[1-j][:2]
            data.append((l-t, m+K+t-s, u+J+s-(z+L)//2))
        if data[0][1] % 2 != data[1][1] % 2:
            return 'I'
        marker = tuple((l, 3*d - 2*sum((l,d,u))) for l,d,u in data)
        if marker in seen:
            return 'I'
        seen.add(marker)
        if data[0][1] % 2:
            assert sum(data[0]) == sum(data[1])
            offsets = [(-sum(data[0]),)] * 2
            break
        rules = []
        for l, d, u in data:
            z = l % 2
            rules.append((l+d+u, z, (z+l)//2, d//2, u//2))
    for level in reversed(levels):
        offsets = [unpack(row, values) for row, values in zip(level, offsets)]
    actors = {'A': offsets[0], 'B': offsets[1], 'C': (1,)}
    return actors if raw else periodic(actors)


def valuation(n):
    return (abs(n.numerator) & -abs(n.numerator)).bit_length()-1


def slope_data(x, y):
    p, q = len(x)-2, len(y)-2
    i = x.index('A')
    a = x.index('B') - i
    j = y.index('A')
    b = y.index('B') - j
    # Solve all equations except B's active B stripe by imposing
    # the two active A stripes and A's active B stripe.
    lam = 1 + Fraction(2*(p-q), a + 2*(j-i))
    return lam, b-a


def split_distinct(x, y):
    lam, gap = slope_data(x, y)
    if not gap:
        return 'IV' if lam == -1 else 'I'
    depth = 1 + valuation(gap)
    if lam == -1 or depth != valuation(lam+1)+1:
        return 'I'
    i, j = x.index('A'), y.index('A')
    D = x.index('B') - i + 2*(j-i)
    K = 2*(D + len(x) - len(y)) + 3*gap
    if K:
        return 'I'
    if gcd(len(x)-1, len(y)-1) != 1:
        return 'I'
    return 'II'  # Inverse pair, by the central relator calculation in KModule.md.
