"""Local bases for Dual Coloring, direct ranked-convolution variant.

Python 3.10+. No dependencies. Use solve(n, edges, k) with ORIGINAL graph
edges on range(n). The default generator uses fresh randomness. The CLI
reads n m k, then m pairs of zero-based endpoints from standard input.
This reference implementation uses exponential memory.
"""
from collections import deque
from functools import lru_cache
from random import SystemRandom
import sys


def bits(mask):
    while mask:
        lo = mask & -mask
        yield lo.bit_length()-1
        mask ^= lo


def rem(a, b):
    while a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length() - b.bit_length())
    return a


@lru_cache(maxsize=4)
def modulus(d):
    # A reducible monic degree-d polynomial has a factor of degree <= d/2.
    # Candidates have constant one, so only odd factors need testing.
    for p in range((1 << d) + 1, 2 << d, 2):
        if all(rem(p, f) for f in range(3, 2 << (d//2), 2)):
            return p
    raise ArithmeticError("no irreducible polynomial")


class Field:
    def __init__(self, k):
        d = (128 * (k+1) - 1).bit_length()
        self.q = 1 << d
        self.p = modulus(d)

    def mul(self, a, b):
        x = 0
        while b:
            if b & 1:
                x ^= a
            b >>= 1
            a <<= 1
            if a & self.q:
                a ^= self.p
        return x

    def inv(self, a):
        if a == 0:
            raise ZeroDivisionError
        v = 1
        for b in bin(self.q-2)[2:]:
            v = self.mul(v, v)
            if b == '1':
                v = self.mul(v, a)
        return v


def kernel(H, k):
    """H is an adjacency bitmask list for the complement. Return bool or (H', t)."""
    n = len(H)
    if k <= 0:
        return True
    if k >= n:
        return False
    full = (1 << n)-1
    U = full
    gain = 0
    for u in range(n):
        if (U >> u) & 1 and H[u] & U:
            right = H[u] & U
            U ^= (1 << u) | (right & -right)
            gain += 1
            if gain >= k:
                return True
    endpoints = list(bits(full ^ U))
    # Use adjacency on the small side only. U is independent.
    adj = {u: [v for v in endpoints if H[u] & (1 << v)] for u in bits(U)}
    mate = {}
    while True:
        I = {u for u in adj if u not in mate}
        queue = deque(sorted(I))
        prev = {}
        finish = None
        while queue and finish is None:
            u = queue.popleft()
            for v in adj[u]:
                if v in prev or mate.get(u) == v:
                    continue
                prev[v] = u
                if v not in mate:
                    finish = v
                    break
                w = mate[v]
                if w not in I:
                    I.add(w)
                    queue.append(w)
        if finish is None:
            break
        v = finish
        while v is not None:
            u = prev[v]
            nxt = mate.get(u)
            mate[u] = v
            mate[v] = u
            v = nxt
    J = set(prev)
    t = k - len(J)
    keep = full ^ sum(1 << v for v in I | J)
    while 0 < t < keep.bit_count():
        drop = next((v for v in bits(keep) if (H[v] & keep).bit_count() >= t), None)
        if drop is None:
            V = list(bits(keep))
            return [sum(1 << j for j, u in enumerate(V) if H[v] & (1 << u))
                    for v in V], t
        keep ^= 1 << drop
        t -= 1
    return t <= 0


def ranked(f, d):
    a = [[0]*(d+1) for _ in range(1 << d)]
    for S, v in enumerate(f):
        a[S][S.bit_count()] = v
    zeta(a, d)
    return a


def zeta(a, d):
    # Its own inverse in characteristic two.
    for j in range(d):
        b = 1 << j
        for S in range(1 << d):
            if S & b:
                hi, lo = a[S], a[S ^ b]
                for i in range(d+1):
                    hi[i] ^= lo[i]


def product(f, g, F):
    """Product modulo squared generators using fast subset convolution."""
    d = len(f).bit_length()-1
    a, b = ranked(f, d), ranked(g, d)
    for S, (x, y) in enumerate(zip(a, b)):
        out = [0]*(d+1)
        for i, u in enumerate(x):
            if u:
                for j in range(d+1-i):
                    if y[j]:
                        out[i+j] ^= F.mul(u, y[j])
        a[S] = out
    zeta(a, d)
    return [r[S.bit_count()] for S, r in enumerate(a)]


def vandermonde(N, t, F):
    out = []
    for v in range(N):
        row = [1]
        for _ in range(1, t):
            row.append(F.mul(row[-1], v))
        out.append(row)
    return out


def elimination(columns, F):
    """Row operations (kind, target, source, factor, reverse factor)."""
    rows = [list(row) for row in zip(*columns)]
    ops = []
    for j in range(len(columns)):
        p = next(i for i in range(j, len(rows)) if rows[i][j])
        if p != j:
            rows[p], rows[j] = rows[j], rows[p]
            ops.append(('swap', j, p, 1, 1))
        v = rows[j][j]
        if v != 1:
            u = F.inv(v)
            rows[j] = [F.mul(u, x) for x in rows[j]]
            ops.append(('scale', j, j, u, v))
        for i, row in enumerate(rows):
            if i != j and row[j]:
                u = row[j]
                rows[i] = [x ^ F.mul(u, y) for x, y in zip(row, rows[j])]
                ops.append(('add', i, j, u, u))
    return ops


def transform(f, ops, F, inverse=False):
    """A row addition i += c*j maps e_j to e_j+c*e_i."""
    f = f.copy()
    for kind, i, j, c, back in (reversed(ops) if inverse else ops):
        a, b = 1 << i, 1 << j
        if kind == 'scale':
            for S in range(len(f)):
                if S & a:
                    f[S] = F.mul(back if inverse else c, f[S])
        else:
            for S in range(len(f)):
                if S & b and not S & a:
                    T = S ^ a ^ b
                    if kind == 'swap':
                        f[S], f[T] = f[T], f[S]
                    else:
                        f[T] ^= F.mul(c, f[S])
    return f


def pos(i, s):
    """Insert a zero bit at i."""
    low = s & ((1 << i)-1)
    return low | ((s ^ low) << 1)


def apply(f, i, c, F):
    f = f.copy()
    at = [pos(i, s) | (1 << i) for s in range(len(c))]
    values = product(c, [f[j] for j in at], F)
    for j, v in zip(at, values):
        f[j] = v
    return f


def substitute(f, multipliers, F):
    """Simultaneous substitution e_i -> e_i * multipliers[i]."""
    b = list(multipliers)
    saved = []
    for i in range(len(b)):
        c = [b[i][pos(i, s)] for s in range(len(f)//2)]
        if c[0] != 1:
            raise ValueError("a substitution needs constant one")
        saved.append(c)
        for j in range(i+1, len(b)):
            b[j] = apply(b[j], i, c, F)
    for i in reversed(range(len(b))):
        f = apply(f, i, saved[i], F)
    return f


def root_product(H, t, y, F, sub=substitute):
    """Full table in global coordinates. Requires <= t earlier neighbors."""
    L = vandermonde(len(H), t, F)
    roots = []
    unit = [1] + [0]*((1 << t)-1)
    total = unit
    for v, neighbors in enumerate(H):
        U = list(bits(neighbors & ((1 << v)-1)))
        m = len(U)
        if m == 0:
            roots.append(unit)
            continue
        if m > t:
            raise ValueError("degree reduction required")
        ops = elimination([L[u] for u in U], F)
        copies = [transform(roots[u], ops, F) for u in U]
        adj = [sum(1 << j for j, w in enumerate(U) if H[u] & (1 << w))
               for u in U]
        f = unit.copy()
        for S in range(1, 1 << m):
            bit = S & -S
            i = bit.bit_length()-1
            rest = S ^ bit
            if not (rest & ~adj[i]):
                f[S] = F.mul(y[v, U[i]], f[rest])
        h = transform(sub(f, copies, F), ops, F, inverse=True)
        roots.append(h)
        total = product(total, h, F)
    return total


def tags(H, F, rng):
    return {(v, u): rng.randrange(F.q) for v, row in enumerate(H)
            for u in bits(row & ((1 << v)-1))}


def solve(n, edges, k, rng=None):
    """One-sided Monte Carlo decision on the original simple graph."""
    if n < 0:
        raise ValueError("negative vertex count")
    H = [((1 << n)-1) ^ (1 << u) for u in range(n)]
    for u, v in edges:
        if not (0 <= u < n and 0 <= v < n and u != v):
            raise ValueError("expected a loop-free graph on range(n)")
        H[u] &= ~(1 << v)
        H[v] &= ~(1 << u)
    reduced = kernel(H, k)
    if isinstance(reduced, bool):
        return reduced
    H, t = reduced
    F = Field(k)
    y = tags(H, F, rng if rng is not None else SystemRandom())
    return bool(root_product(H, t, y, F)[-1])


def main():
    it = iter(map(int, sys.stdin.read().split()))
    n, m, k = next(it), next(it), next(it)
    edges = [(next(it), next(it)) for _ in range(m)]
    print("YES" if solve(n, edges, k) else "NO")


if __name__ == "__main__":
    main()
