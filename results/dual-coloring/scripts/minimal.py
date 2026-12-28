"""Dual Coloring with the degree rule alone. Python 3.10+, standard library.

Read n m k followed by m original edges on vertices 0 through n-1.
Only the direct algebra routines are shared with local_bases.py.
The RAM proof permits product tables. Here field arithmetic is on demand.
"""
from collections import deque
from random import SystemRandom
import sys

from local_bases import Field, elimination, product, substitute, transform, vandermonde


def peel(n, edges, k):
    """Return a trivial answer, or (complement matrix, current target)."""
    if k <= 0:
        return True
    if k >= n:
        return False
    H = [bytearray([1])*n for _ in range(n)]
    for i in range(n):
        H[i][i] = 0
    for u, v in edges:
        if not (0 <= u < n and 0 <= v < n and u != v):
            raise ValueError("expected a simple graph on range(n)")
        H[u][v] = H[v][u] = 0
    r = n-k
    degree = [n-1-sum(row) for row in H]  # degree in the original graph
    queue = deque(v for v in range(n) if degree[v] < r)
    alive = bytearray([1])*n
    t = k
    while queue:
        v = queue.popleft()
        alive[v] = 0
        t -= 1
        if not t:
            return True
        for u, edge in enumerate(H[v]):
            if alive[u] and not edge:
                degree[u] -= 1
                if degree[u] == r-1:
                    queue.append(u)
    V = [v for v in range(n) if alive[v]]
    return [bytearray(H[v][u] for u in V) for v in V], t


def evaluate(H, t, field, tag):
    """Return the top coefficient. H is a loop-free complement matrix."""
    N = len(H)
    if field.q < N:
        raise ValueError("need one distinct field element per remaining vertex")
    labels = vandermonde(N, t, field)
    unit = [1] + [0]*((1 << t)-1)
    roots = []
    total = unit
    for v in range(N):
        U = [u for u in range(v) if H[v][u]]
        m = len(U)
        if m >= t:
            raise ValueError("apply the degree reduction first")
        if m == 0:
            roots.append(unit)
            continue
        weights = [tag(v, u) for u in U]
        ops = elimination([labels[u] for u in U], field)
        pending = [transform(roots[u], ops, field) for u in U]
        adj = [sum(1 << j for j, w in enumerate(U) if H[u][w]) for u in U]
        f = unit.copy()
        for mask in range(1, 1 << m):
            bit = mask & -mask
            i, rest = bit.bit_length()-1, mask ^ bit
            if not rest & ~adj[i]:
                f[mask] = field.mul(weights[i], f[rest])
        local = substitute(f, pending, field)
        h = transform(local, ops, field, inverse=True)
        roots.append(h)
        total = product(total, h, field)
    return total[-1]


def solve(n, edges, k, rng=None):
    """One run. The default uses fresh independent edge tags."""
    if n < 0:
        raise ValueError("negative vertex count")
    result = peel(n, edges, k)
    if isinstance(result, bool):
        return result
    H, t = result
    # No size kernel: the remaining order need not be O(k).
    field = Field(n)
    rng = SystemRandom() if rng is None else rng
    d = field.q.bit_length()-1
    return bool(evaluate(H, t, field, lambda v, u: rng.getrandbits(d)))


def main():
    it = iter(map(int, sys.stdin.read().split()))
    n, m, k = next(it), next(it), next(it)
    edges = [(next(it), next(it)) for _ in range(m)]
    print("YES" if solve(n, edges, k) else "NO")


if __name__ == "__main__":
    main()
