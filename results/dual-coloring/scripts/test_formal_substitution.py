"""Check the actual ranked-subset implementation over a formal coefficient ring.

Python 3.10+. No evaluation points are sampled. Every coefficient of f and
every nonconstant coefficient of each unit is a distinct indeterminate.
The algorithms here prioritize reliable small checks over efficiency.
"""
from local_bases import substitute


class Poly:
    """F2-polynomial represented by the set of odd-multiplicity monomials.

    A monomial is a sorted tuple of variable indices, retaining repetitions.
    All objects are immutable in use. The empty tuple denotes the constant.
    """
    def __init__(self, terms):
        self.terms = frozenset(terms)

    def __eq__(self, other):
        return self.terms == normalize(other)

    def __bool__(self):
        return bool(self.terms)

    def __xor__(self, other):
        return Poly(self.terms ^ normalize(other))

    __rxor__ = __xor__

    @staticmethod
    def mul(a, b):
        terms = set()
        for u in normalize(a):
            for v in normalize(b):
                monomial = tuple(sorted(u+v))
                if monomial in terms:
                    terms.remove(monomial)
                else:
                    terms.add(monomial)
        return Poly(terms)


def normalize(x):
    if isinstance(x, Poly):
        return x.terms
    if x == 0:
        return frozenset()
    if x == 1:
        return frozenset([()])
    raise TypeError(x)


def oracle(d):
    """Independently expand f_S times e_S times the chosen b_i, i in S."""
    n = 1 << d
    out = [set() for _ in range(n)]

    def rec(rest, used, tags):
        if not rest:
            # A monomial includes the original S and the choices for every i.
            if tags in out[used]:
                raise AssertionError("a direct expansion repeated a monomial")
            out[used].add(tags)
            return
        bit = rest & -rest
        i = bit.bit_length()-1
        rec(rest ^ bit, used, tags)
        for mask in range(1, n):
            if not (mask & used):
                rec(rest ^ bit, used | mask, tags + ((i+1)*n+mask,))

    for S in range(n):
        rec(S, S, (S,))
    return out


def main():
    count = terms = 0
    for d in range(7):
        n = 1 << d
        f = [Poly([(s,)]) for s in range(n)]
        units = [[1]+[Poly([((i+1)*n+s,)]) for s in range(1, n)] for i in range(d)]
        got = substitute(f, units, Poly)
        want = oracle(d)
        for mask in range(n):
            if normalize(got[mask]) != want[mask]:
                raise AssertionError(("substitution", d, mask))
            count += 1
            terms += len(want[mask])
    print("Formal substitutions, ranks 0..6. Entries:", count, "terms:", terms)


if __name__ == "__main__":
    main()
