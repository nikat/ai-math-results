"""Decide periodic-displacement cases by binary tree pivots and integer lattices."""
from collections import deque
from fractions import Fraction
from math import lcm


def _subtract(v, q, w, i):
    if q:
        for j in range(i, len(v)):
            v[j] -= q*w[j]


def _insert(basis, vector):
    """Add an integer row, including signed length. Report a strict enlargement."""
    v = list(vector)
    changed = False
    for i in range(len(v)):
        if not v[i]:
            continue
        if i not in basis:
            basis[i] = v if v[i] > 0 else [-x for x in v]
            return True
        w = basis[i]
        q, r = divmod(v[i], w[i])
        _subtract(v, q, w, i)
        if not r:
            continue
        changed = True
        # Euclidean row operations retain the integer span, including the tail.
        while v[i]:
            _subtract(w, w[i] // v[i], v, i)
            w, v = v, w
        for j in range(i+1, len(w)):
            if w[j] and j in basis:
                _subtract(w, w[j] // basis[j][j], basis[j], j)
        basis[i] = w
    return changed


def _contains_offsets(basis, vector):
    """Membership after projecting away the last (length) column."""
    v = list(vector)
    for i in range(len(v)):
        if v[i]:
            if i not in basis:
                return False
            q, r = divmod(v[i], basis[i][i])
            if r:
                return False
            _subtract(v, q, basis[i], i)
    return True


def _pivot(p):
    """First swap in breadth-first order, within each depth low-bit first."""
    m = 1
    while m < len(p):
        for i in range(m):
            if p[i] & m:
                return m+i
        m *= 2
    return None


def _compose(first, second):
    p, v, a = first
    q, w, b = second
    return (tuple(q[i] for i in p), tuple(x+w[i] for i, x in zip(p, v)), a+b)


def _sift(pivots, element):
    while True:
        i = _pivot(element[0])
        if i not in pivots:
            return i, element
        element = _compose(element, pivots[i])


def _kernel(generators):
    """Return lifted pivots and an integer basis for all permutation relations."""
    pivots = {}
    todo = deque(generators)
    basis = {}
    orbit = deque()
    while todo:
        i, f = _sift(pivots, todo.popleft())
        if i is None:
            row = f[1] + (f[2],)
            if _insert(basis, row):
                orbit.append(row)
            continue
        pivots[i] = f
        for j, g in pivots.items():
            todo.append(_compose(f, g) if i <= j else _compose(g, f))

    # Conjugation permutes the displacement coordinates and fixes length.
    while orbit:
        row = orbit.popleft()
        for p, _, _ in generators:
            v = tuple(row[i] for i in p) + (row[-1],)
            if _insert(basis, v):
                orbit.append(v)
    return pivots, basis


def _generators(actors):
    periods = [tuple(map(Fraction, a)) for a in actors.values()]
    if not periods or any(not a or len(a) & (len(a)-1) for a in periods):
        raise ValueError('nonempty power-of-two periods required')
    if not any(all(x == 1 for x in a) for a in periods) or not any(sum(a) < 0 for a in periods):
        raise ValueError('expected ordinary addition by one and a negative-mean actor')
    den = lcm(*(x.denominator for a in periods for x in a))
    if den % 2 == 0:
        raise ValueError('expected odd denominators')
    size = max(4, max(map(len, periods)))
    inv = pow(den, -1, size)
    generators = []
    for a in periods:
        row = tuple(int(a[i % len(a)] * den) for i in range(size))
        p = tuple((i + off*inv) % size for i, off in enumerate(row))
        if len(set(p)) != size:
            raise ValueError('residue action must be a permutation')
        # The first k output bits must depend only on the first k input bits.
        m = 2
        while m < size:
            if any((p[i] - p[i % m]) % m for i in range(m, size)):
                raise ValueError('residue action must preserve binary prefixes')
            m *= 2
        generators.append((p, row, 1))
    return generators, size, den


def periodic(actors):
    """Classify bounded three-letter production tokens in complement coordinates."""
    generators, size, den = _generators(actors)
    pivots, basis = _kernel(generators)
    if size not in basis or basis[size][-1] != 1:
        return 'I'

    def has(mask):
        p = tuple(i ^ mask for i in range(size))
        row = tuple((j-i)*den for i, j in enumerate(p))
        i, residual = _sift(pivots, (p, row, 0))
        return i is None and _contains_offsets(basis, residual[1])

    if not has(1):
        return 'II'
    return 'V' if has(2) else 'III'
