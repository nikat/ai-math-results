"""Small-instance tests of the free-root recurrence. Python 3.10+, no dependencies.

The graph here is H, the complement of the input graph. This is a reference
implementation of the algebraic search, with no kernel or runtime tuning.
The fixed test field is intended only for the small sizes in this script.
"""
from functools import lru_cache
from itertools import combinations
from random import Random

SEED = 209972048
DELTA = 256


def prod8(x, y):
    result = 0
    while y:
        if y & 1:
            result ^= x
        x = (x << 1) ^ (0x11B if x & 128 else 0)
        y >>= 1
    return result


B = [bytes(prod8(x, y) for y in range(256)) for x in range(256)]


def mul(x, y):
    # delta^2 = delta + 0x20 over GF(256).
    a, b, c, d = x & 255, x >> 8, y & 255, y >> 8
    low = B[a][c]
    return (low ^ B[32][B[b][d]]) | ((B[a ^ b][c ^ d] ^ low) << 8)


@lru_cache(None)
def invsquare(x):
    assert x
    ans = 1
    for b in bin(65533)[2:]:
        ans = mul(ans, ans)
        if b == "1":
            ans = mul(ans, x)
    assert mul(ans, mul(x, x)) == 1
    return ans


def bits(mask):
    while mask:
        b = mask & -mask
        mask ^= b
        yield b


def subsets(mask):
    sub = mask
    while sub:
        yield sub
        sub = (sub - 1) & mask
    yield 0


def graph(n, code):
    H = {1 << i: 0 for i in range(n)}
    for i, (u, v) in enumerate(combinations(H, 2)):
        if (code >> i) & 1:
            H[u] |= v
            H[v] |= u
    return H


def clique(H, S):
    return all((S ^ x) & ~H[x] == 0 for x in bits(S))


def oracle(H, A):
    """Best total gain for each projected gain, via set partitions."""
    best = {}

    def visit(rest, parts):
        if not rest:
            g = len(H) - A.bit_count() - sum(bool(C & ~A) for C in parts)
            best[g] = max(best.get(g, -1), len(H)-len(parts))
            return
        v = rest & -rest
        visit(rest ^ v, parts + [v])
        for i, C in enumerate(parts):
            if not C & ~H[v]:
                parts[i] |= v
                visit(rest ^ v, parts)
                parts[i] = C

    visit(sum(H), [])
    return best


def trial(H, A, k, g, rng):
    """One evaluation for specified A,k,g. Terms use the same weights across masks."""
    s = A.bit_count() - k + g
    if s < 0:
        return False
    R = sum(H) ^ A
    roots = list(bits(R))
    extra = list(range(-s, 0))
    c = {}
    for i in roots + extra:
        weights = {x: rng.randrange(256) for x in bits(A)}
        f = {0: 1}
        for S in sorted(subsets(A)):
            if S:
                x = S & -S
                f[S] = f[S ^ x] ^ B[weights[x]][f[S & H[x]]]
            c[i, S] = 1 ^ (DELTA * (f[S] ^ 1))

    alpha = {(v, j): rng.randrange(65536) for v in roots for j in bits((1 << g)-1)}
    y = {(v, u): rng.randrange(65536) for u, v in combinations(roots, 2)}
    opts = {v: [] for v in roots}
    for v in roots:
        for Q in subsets(R & (v-1) & H[v]):
            if Q.bit_count() > g or not clique(H, Q):
                continue
            N, w = A & H[v], 1
            for u in bits(Q):
                N &= H[u]
                w = mul(w, y[v, u])
            opts[v].append((list(bits(Q)), N, w))

    def conv(a, b):
        out = [0]*(g+1)
        for i, x in enumerate(a):
            if x:
                for j in range(g+1-i):
                    if b[j]:
                        out[i+j] ^= mul(x, b[j])
        return out

    ans = 0
    for X in subsets(A):
        free = 1
        for i in extra:
            free = mul(free, c[i, X])
        for M in subsets((1 << g)-1):
            total = [free] + [0]*g
            paid = {}
            for v in roots:
                hv = [0]*(g+1)
                for Q, N, w in opts[v]:
                    p = [mul(w, c[v, X & N])] + [0]*g
                    for u in Q:
                        p = conv(p, paid[u])
                    for i, val in enumerate(p):
                        hv[i] ^= val
                total = conv(total, hv)
                scalar = 0
                for j in bits(M):
                    scalar ^= alpha[v, j]
                scalar = mul(scalar, invsquare(hv[0]))
                paid[v] = [0]+[mul(scalar, z) for z in hv[:-1]]
            ans ^= total[g]
    return bool(ans)


def main():
    trace, value = 0, 32
    for _ in range(8):
        trace ^= value
        value = B[value][value]
    assert trace == 1
    rng = Random(SEED)
    decisions = positives = misses = graphs = splits = 0

    def check(H, A, best, k, g):
        nonlocal decisions, positives, misses
        want = best.get(g, -1) >= k
        decisions += 1
        positives += want
        for _ in range(4):
            got = trial(H, A, k, g, rng)
            if got or not want:
                break
            misses += 1
        if got != want:
            raise AssertionError((H, A, k, g, want, got))

    for n in range(5):
        for code in range(1 << (n*(n-1)//2)):
            H = graph(n, code)
            graphs += 1
            for A in subsets(sum(H)):
                splits += 1
                best = oracle(H, A)
                for g in range(n - A.bit_count() + 1):
                    for k in range(g, min(n, g+A.bit_count())+1):
                        check(H, A, best, k, g)
    print("Exhaustive graphs, splits, tests:", graphs, splits, decisions, flush=True)
    for n in range(5, 10):
        for i in range(60):
            code = sum((rng.random() < (i % 11)/10) << j for j in range(n*(n-1)//2))
            H = graph(n, code)
            A = rng.randrange(1 << n)
            best = oracle(H, A)
            g = rng.randrange(n - A.bit_count() + 1)
            k = max(g, best.get(g, g))
            check(H, A, best, k, g)
            if k < g + A.bit_count():
                check(H, A, best, k+1, g)
    print("Seeded graphs:", 300, "seed:", SEED)
    print("Total tests, positives, misses before retries:", decisions, positives, misses)
    print("All comparisons passed.")


if __name__ == "__main__":
    main()
