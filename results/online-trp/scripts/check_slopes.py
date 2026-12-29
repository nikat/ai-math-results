"""Exact certificate for the continuous phase argument. Only standard Python 3.
Upper and lower bounds use rational arithmetic throughout. Do not run with -O.
"""
from fractions import Fraction as Q
from math import factorial

if not __debug__:
    raise RuntimeError("Use Python without -O")
one,half=Q(1),Q(1,2)

def exp_bounds(x,n=12):
    assert 0<=x<1
    lo=sum(x**j/factorial(j) for j in range(n+1))
    return lo, lo+x**(n+1)/factorial(n+1)/(1-x/(n+2))

def log_bounds(x,n=16):
    assert x>=1
    u=(x-1)/(x+1)
    lo=2*sum(u**(2*j+1)/(2*j+1) for j in range(n))
    return lo, lo+2*u**(2*n+1)/((2*n+1)*(1-u*u))

B, V, s, c, q = map(Q, ('2.376866', '.0326', '.55966', '.5729339', '.788'))
a = V/(2*s)
z0 = 1-2*V/B
slopes = [B, B] + [Q(t, 10**10) for t in (
    22987499233, 22809325215, 22630596935, 22451312668,
    22271470684, 22091069250, 21910106624, 21728581061)]
nodes = [c, q] + [z0 + (1-z0)*i/8 for i in range(9)]
lower = [Q(t, 10**12) for t in (
    972944332137, 976944007484, 980898473817, 984807949214,
    988672649181, 992492786697, 996268572231, 1000000213776)]


def debt_upper(z):
    v = max(0, B*(z-z0)/(2*(B-V)))
    return 2*(B-V)*((B+a)*s*(exp_bounds(v/s)[1]-1)-B*v)


def verify():
    e, f = exp_bounds((c-half)/s), exp_bounds((c-s)/s)
    lo = (B+a)*e[0]-B+1-f[1]
    hi = (B+a)*e[1]-B+1-f[0]
    left = B*(2*c-1)+V-2*(c-s)*(1-lo)
    right = B*(2*c-1)+V-2*(c-s)*(1-hi)
    assert Q('.340015435095') <= lo <= hi <= Q('.340015435100')
    assert Q('.361787076082') <= left <= right <= Q('.361787076083')
    gap = B*c-1-right
    for i, (x, y, p) in enumerate(zip(nodes, nodes[1:], slopes)):
        assert 0 < p <= B
        low, high = log_bounds(y/x)
        lo += p/2*low
        hi += p/2*high
        left += p*(y-x)
        right += p*(y-x)
        gap = min(gap, B*y-1-right-debt_upper(y))
        if y == q:
            assert hi <= Q('.718801996444') and left >= Q('.872970376924')
            assert (B-V)*(2*q*hi-left) <= B*Q('.27')
        if i >= 2:
            assert lo >= lower[i-2]
    assert gap > Q(3, 10**8)
    assert lo > Q('1.0000002')
    print("All endpoint bounds and all eight rows of Table 1 hold.")
    print("Minimum endpoint slack exceeds 3e-8. Total mass exceeds 1.0000002.")


if __name__ == '__main__':
    verify()
