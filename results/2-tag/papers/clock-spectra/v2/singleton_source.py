"""A nonclosed critical singleton after pruning and removing closed critical cases."""
from itertools import permutations
from fractions import Fraction
from periodic_fast import periodic


def rows(w):
    return w[1::2], w[::2]  # labels after complementing all bits


def atom(w, k=1):
    """A occurs twice. C adds 1, B adds k. Return offsets or a decision."""
    def count(v):
        return v.count('C') + k*v.count('B')

    r = len(w) % 2
    parts = rows(w)
    if parts[0].count('A') == 1:
        left, right = zip(*(tuple(map(count, v.split('A'))) for v in parts))
        lam = Fraction((-1)**r + 2*(right[1]-right[0]), 1+2*(left[0]-left[1]))
        if lam == -1:
            return 'IV'
        if lam != 1:
            return 'I'
        return [-count(w)]

    z = int('A' in parts[1])
    l, m, u = map(count, parts[z].split('A'))
    v = count(parts[1-z])
    a, b = 2*l-z, 2*u+(z ^ r)
    d, e = m-a-b, l+u+v
    if not d:
        return 'I'  # Unbounded source
    levels = [e]
    while d % 2 == 0:
        d //= 2
        e = 2*e+d
        levels.append(e)
    displacement = [-d-2*e]
    for e in reversed(levels):
        displacement = [j for x in displacement for j in (2*x, 2*e)]
    h = len(displacement)
    result = [displacement[(i-a) % h]-a-b for i in range(h)]
    assert sum(result) == -h*count(w)
    return result


def parent(w, offsets):
    """An upstream token without self-copies above the A,C pair."""
    result = []
    for x in range(2*len(offsets)):
        n = x//2
        for k in rows(w)[x % 2]:
            n += 1 if k == 'C' else offsets[n % len(offsets)]
        result.append(2*n+((x % 2) ^ (len(w) % 2))-x)
    return result


def decide(table):
    """Return None if there is no singleton critical source or intermediate."""
    for a, b, c in permutations(table):
        if table[a].count(a) != 2 or a in table[b]+table[c]:
            continue
        tr = str.maketrans(a+b+c, 'ABC')
        x, y, z = (table[j].translate(tr) for j in (a, b, c))
        if y.count('B') == 2:
            continue
        if z.count('C') == 2:
            # B is the common lower singleton. Rename B,C.
            if y != 'B':
                continue
            swap = str.maketrans('BC', 'CB')
            x, y = x.translate(swap), z.translate(swap)
            u, v = atom(x), atom(y.translate(str.maketrans('B', 'A')))
            if isinstance(u, str) or isinstance(v, str):
                return 'I'
            return periodic({'A': u, 'B': v, 'C': [1]})
        det = y.count('B')*z.count('C') - y.count('C')*z.count('B')
        if det % 2:
            return 'I'
        if 'C' in y and 'B' in z:
            return 'I'
        if z != 'C':
            continue
        assert set(y) == {'C'}
        u = atom(x, len(y))
        if isinstance(u, str):
            return u
        return periodic({'A': u, 'B': [len(y)], 'C': [1]})

    # A feeds C and is itself fed by B.
    for a, b, c in permutations(table):
        if table[a].count(a) != 2 or table[c] != c or b in table[a]:
            continue
        tr = str.maketrans(a+b+c, 'ABC')
        x, y = table[a].translate(tr), table[b].translate(tr)
        if 'A' not in y:
            continue
        if 'B' in y:
            return 'I'
        u = atom(x)
        if isinstance(u, str):
            return 'I'
        return periodic({'A': u, 'B': parent(y, u), 'C': [1]})
    return None
