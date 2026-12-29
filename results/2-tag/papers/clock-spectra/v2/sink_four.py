"""Closed decision for B with four A and A with one B, above C -> C."""
from fractions import Fraction

from periodic_fast import periodic


def _start(x, y):
    """Two-level sections of U = h_B T^-1. Lists store shifts around U tokens."""
    a, b = y.count('C') + 3, x.count('C')
    rows = []
    for j in range(4):
        z, s = j % 2, j//2
        strip = y[1-z::2]
        shifts = [0]
        for token in strip:
            w = x if token == 'A' else 'C'
            for k in w[1-s::2]:
                if k == 'C':
                    shifts[-1] += 1
                else:
                    # Replace S by U T.
                    shifts.append(1)
            s ^= len(w) % 2
        after = (z ^ (len(y) % 2)) + 2*s
        shifts[-1] += (after-1)//4
        rows.append(shifts)
    return a, b, rows


def _descend(a, b, rows, z):
    child = []
    for j in range(4):
        y, x = j % 2, j//2
        i = z + 2*y
        shifts = rows[i][:]
        # Unpack every old U as T^(-z) E(V) T^(a+z).
        shifts[0] -= z
        shifts[-1] += z
        for k in range(1, len(shifts)):
            shifts[k] += a
        shifts[-1] += (y + 4*b)//2 - (i + a + 8*b)//4
        out = [0]
        for k, d in enumerate(shifts):
            out[-1] += (x+d)//2
            x = (x+d) % 2
            if k+1 < len(shifts) and x == 0:
                out.append(0)
        child.append(out)
    return 4*b, a, child


def _lift(z, base, values):
    return tuple(base + (2*values[(j-z)//2] if j % 2 == z else 0)
                 for j in range(2*len(values)))


def four_pair(x, y, raw=False):
    """Canonical rules x contains just one B, y exactly four A, others C."""
    if len(y) % 2:
        return 'I'
    a, b, rows = _start(x, y)
    path = []
    while True:
        k = [len(v)-1 for v in rows]
        q = [k[0]+k[2], k[1]+k[3]]
        assert sum(k) == 4
        assert all(sum(v) == (j+a+2*b*q[j%2])//4 for j, v in enumerate(rows))
        if k == [1, 1, 1, 1]:
            values = (-Fraction(a+4*b, 3),)
            break
        if any(d % 2 for d in k) or q[0] == 2:
            return 'I'
        if 4 in k and all(15*d == a+8*b for d in rows[k.index(4)][1:-1]):
            return 'I'
        z = q.index(4)
        path.append((z, a))
        a, b, rows = _descend(a, b, rows, z)
    for z, base in reversed(path):
        values = _lift(z, base, values)
    # S = U T. R applies U on the odd suffix input to the occurrence of B.
    p, m = x.index('B'), len(values)
    offsets = {
        'A': tuple(len(x) + (2*values[((j+p)//2) % m] if (j+p) % 2 else 0)
                   for j in range(2*m)),
        'B': tuple(1+v for v in values),
        'C': (1,),
    }
    return offsets if raw else periodic(offsets)
