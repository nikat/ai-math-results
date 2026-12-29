"""Expand the finite evaluation into exact signed terms before rounding.

Run each of base, adaptive, merges, first in its own process. Only the
last line is used by the Lean input generator. This uses the iteration
order of the original evaluation.
"""
from fractions import Fraction as F
import sys

if len(sys.argv) != 2 or not __debug__:
    raise SystemExit("Pass one of base adaptive merges first")
tag = sys.argv[1]
sys.argv[:] = [sys.argv[0], ".", tag]
import audit_numbers as checks


class Terms:
    def __init__(self, terms):
        self.terms = list(terms)

    def __add__(self, other):
        rhs = other.terms if isinstance(other, Terms) else [other]
        return Terms(self.terms + rhs)

    __radd__ = __add__

    def __neg__(self):
        return Terms(-t for t in self.terms)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return (-self) + other

    def __mul__(self, factor):
        assert isinstance(factor, (int, F))
        return Terms(t * factor for t in self.terms)

    __rmul__ = __mul__

    def __truediv__(self, factor):
        return self * (F(1) / factor)


cost, integers = checks.cost, checks.integers
checks.cost = lambda state, w: Terms([cost(state, w)])
checks.integers = lambda c, x, y: integers(sum(c.terms), x, y)
data = getattr(checks, tag)()[0].terms
assert all(isinstance(x, (int, F)) for x in data)
values = [x * 10**32 // 1 for x in data if x]
assert sum(values) // 10**13 == checks.CHECKS[tag][0]
assert (sum(values) + len(values)) // 10**13 == checks.CHECKS[tag][0]
print("CHARGES", tag, len(values), *values)
