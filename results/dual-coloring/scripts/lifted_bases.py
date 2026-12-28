"""Lifted local substitutions with binary additive transforms (Python 3.10+).

Optional speed variant in the local-bases note. Favor the direct version
for small examples. The asymptotic bound concerns field operations.
"""
from functools import lru_cache
from local_bases import ranked, zeta


class AdditiveProduct:
    """Multiply modulo z^(t+1), via cosets of binary vector subspaces."""
    def __init__(self, t, field):
        self.field = field
        self.t = t
        self.levels = (2*t).bit_length()
        if (1 << self.levels) > field.q:
            raise ValueError("not enough field elements")
        # polynomials for W_i = span(1,2,...,2^(i-1)) over the binary field
        self.s = [{1: 1}]
        self.offset = []
        self.recip = []
        for i in range(self.levels):
            delta = self.value(i, 1 << i)
            self.offset.append(delta)
            self.recip.append(field.inv(delta))
            out = {}
            for p, a in self.s[i].items():
                out[2*p] = out.get(2*p, 0) ^ field.mul(a, a)
                out[p] = out.get(p, 0) ^ field.mul(a, delta)
            self.s.append(out)

    def value(self, level, a):
        value = 0
        for j in range(level+1):
            value ^= self.field.mul(self.s[level][1 << j], a)
            a = self.field.mul(a, a)
        return value

    def __call__(self, a, b):
        size = 1 << self.levels
        if len(a) > self.t+1 or len(b) > self.t+1:
            raise ValueError("input degree too high")
        f = a + [0]*(size-len(a))
        g = b + [0]*(size-len(b))
        return self.descend(f, g, self.levels, 0)[:self.t+1]

    def descend(self, f, g, level, base):
        mul = self.field.mul
        if level == 0:
            return [mul(f[0], g[0])]
        i = level-1
        m = 1 << i
        low = [(p, a) for p, a in self.s[i].items() if p < m and a]
        shift = self.value(i, base)

        def reduce_poly(poly, c):
            # Remainder modulo s_i(z) + c, using sparsity and monicity.
            r = poly.copy()
            for j in reversed(range(m)):
                x = r[m+j]
                if x:
                    for p, a in low:
                        r[p+j] ^= mul(a, x)
                    r[j] ^= mul(c, x)
            return r[:m]

        def child(u, c):
            return self.descend(reduce_poly(f, c), reduce_poly(g, c), i, u)

        left = child(base, shift)
        right = child(base ^ m, shift ^ self.offset[i])
        # Interpolate from the two remainders by the Chinese remainder theorem.
        ans = left + [0]*m
        for j in range(m):
            x = mul(self.recip[i], left[j] ^ right[j])
            ans[m+j] ^= x
            if x:
                for p, a in low:
                    ans[p+j] ^= mul(a, x)
                ans[j] ^= mul(shift, x)
        return ans


@lru_cache(maxsize=4)
def multiplier(t, F):
    return AdditiveProduct(t, F)


def lifted(f, multipliers, F):
    """One simultaneous substitution, with only one final projection."""
    t = len(f).bit_length()-1
    times = multiplier(t, F)
    tables = [ranked(b, t) for b in multipliers]

    def update(P, i):
        bit = 1 << i
        for M in range(1 << t):
            if M & bit:
                a, b = P[M ^ bit], P[M]
                diff = [x ^ y for x, y in zip(a, b)]
                if not any(diff):
                    continue
                z = times(tables[i][M ^ bit], diff)
                P[M] = [x ^ y for x, y in zip(a, z)]

    for i in range(len(tables)):
        for j in range(i+1, len(tables)):
            update(tables[j], i)
    P = ranked(f, t)
    for i in reversed(range(len(tables))):
        update(P, i)
    zeta(P, t)
    return [p[M.bit_count()] for M, p in enumerate(P)]
