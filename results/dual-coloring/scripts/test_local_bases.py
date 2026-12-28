"""Independent partition and substitution oracles for the local-basis solver."""
from itertools import combinations
from random import Random
from local_bases import (Field, bits, kernel, root_product, solve, substitute,
                         product, tags)

SEED = 2812261511


def require(ok, *data):
    if not ok:
        raise AssertionError(data)


def plain_mul(f, g, F):
    result = [0]*len(f)
    for i, a in enumerate(f):
        if a:
            for j, b in enumerate(g):
                if b and not (i & j):
                    result[i | j] ^= F.mul(a, b)
    return result


def direct(f, b, F):
    answer = [0]*len(f)
    for S, a in enumerate(f):
        term = [0]*len(f)
        term[S] = a
        for i in bits(S & ((1 << len(b))-1)):
            term = plain_mul(term, b[i], F)
        for i, x in enumerate(term):
            answer[i] ^= x
    return answer


def partitions(H):
    """Insert each new vertex in every compatible block or start a new one."""
    groups = []

    def visit(v):
        if v == len(H):
            yield tuple(groups)
            return
        for j, C in enumerate(groups):
            if C & ~H[v] == 0:
                groups[j] |= 1 << v
                yield from visit(v+1)
                groups[j] = C
        groups.append(1 << v)
        yield from visit(v+1)
        groups.pop()
    return list(visit(0))


def coefficient(parts, N, t, y, F):
    """Star monomials times closed-form Vandermonde determinants."""
    result = 0
    for pi in parts:
        if N-len(pi) != t:
            continue
        x = 1
        paid = []
        for C in pi:
            v = C.bit_length()-1
            for u in bits(C ^ (1 << v)):
                x = F.mul(x, y[v, u])
                for w in paid:
                    x = F.mul(x, u ^ w)
                paid.append(u)
        result ^= x
    return result


def build(n, code):
    H, edges = [0]*n, []
    for j, (u, v) in enumerate(combinations(range(n), 2)):
        if (code >> j) & 1:
            H[u] |= 1 << v
            H[v] |= 1 << u
        else:
            edges.append((u, v))
    return H, edges


def thresholds():
    for k, exponent in ((1024, 3), (1511, 5)):
        require(2 * k**exponent * 40**k < 41**k)
        require(40 * (k+1)**5 < 41 * k**5)
    print("Integer thresholds verified.")


def run(other=None):
    rng = Random(SEED)
    F = Field(10)
    thresholds()
    for sample in range(144):
        t = 1 + sample % 8
        m = rng.randrange(1, t+1)
        def table():
            return [rng.randrange(F.q) for _ in range(1 << t)]
        f = table()
        b = [[1] + table()[1:] for _ in range(m)]
        require(plain_mul(f, b[0], F) == product(f, b[0], F), "product", sample)
        ref = direct(f, b, F)
        require(ref == substitute(f, b, F), "substitution", sample)
        if other is not None:
            require(ref == other(f, b, F), "lift", sample)
    print("144 random dense substitution and product checks passed.", flush=True)
    cases = decisions = zeros = reduced_queries = algebra = 0
    maximum_local_size = 0

    def check(n, code, full):
        nonlocal cases, decisions, zeros, reduced_queries, algebra, maximum_local_size
        H, edges = build(n, code)
        parts = partitions(H)
        opt = n-min(map(len, parts))
        cases += 1
        for k in range(n+1):
            want = (k <= opt)
            z = kernel(H, k)
            if isinstance(z, bool):
                require(z == want, "kernel", H, k)
            else:
                J, b = z
                require(0 < b <= k and len(J) < 4*k)
                require(max(row.bit_count() for row in J) < b)
                require((len(J)-min(map(len, partitions(J))) >= b) == want,
                        "reduced oracle", H, k)
                reduced_queries += 1
            decisions += 1
            for _ in range(5):
                got = solve(n, edges, k, rng)
                if got or not want:
                    break
                zeros += 1
            require(got == want, "solve", H, k)
        if n < 2:
            return
        m = max((z & ((1 << v)-1)).bit_count() for v, z in enumerate(H))
        maximum_local_size = max(m, maximum_local_size)
        low = max(m, 1)
        # Bypass kernel reductions as well: this forces substantial local maps.
        ranks = range(low, n) if full else [rng.randrange(low, n)]
        y = tags(H, F, rng)
        for t in ranks:
            ref = coefficient(parts, n, t, y, F)
            table = root_product(H, t, y, F)
            require(ref == table[-1], "top coefficient", n, code, t, ref, table[-1])
            if other is not None:
                require(root_product(H, t, y, F, other) == table, "lifted table", H, t)
            algebra += 1

    for n in range(6):
        for code in range(1 << (n*(n-1)//2)):
            check(n, code, True)
    print("Exhaustive graphs, decisions, coefficient tests:",
          cases, decisions, algebra, flush=True)
    for n in range(6, 10):
        for i in range(35):
            code = sum((rng.random() < (i%11)/10) << j for j in range(n*(n-1)//2))
            check(n, code, False)
    print("Total graphs, decisions, coefficient tests:",
          cases, decisions, algebra)
    print("Reduced search queries, retries, largest local size:",
          reduced_queries, zeros, maximum_local_size)
    print("All comparisons passed. Seed:", SEED)


if __name__ == "__main__":
    run()
