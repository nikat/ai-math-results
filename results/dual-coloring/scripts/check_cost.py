"""Exact finite bound for the free-root algorithm. Python 3.10+, standard library.

Only displayed base-2 logarithms use floats. All decisions are integer comparisons.
The arithmetic bound excludes kernelization and finding a packing.
"""
from math import log2

SCALE = 16
MAX_H = 80
FIELD_FACTOR = 128
TABLE = [(1024, 127), (4096, 261), (8192, 376), (12288, 466),
         (16384, 543), (32768, 785)]


def require(test, info):
    if not test:
        raise ArithmeticError(info)


def propagate(K, M):
    """Derive a contradiction from all scaled losses >= M.

    s / SCALE lower bounds sum_{j>h} (K/k) p_j and x / SCALE
    lower bounds (K/k) p_h. To raise x, compare an upper bound for
    the residual clique count raised to SCALE against an integer power.
    """
    s = 0
    for h in range(MAX_H, 0, -1):
        x = 0
        while True:
            b = K*SCALE - s - h*x
            if b <= 0:
                return h, s, x
            # C = (1+5K/2)*(1+2*(b/SCALE)/h)^h
            num = (2+5*K) * (SCALE*h + 2*b)**h
            den = 2 * (SCALE*h)**h
            # bits is the smallest integer with C^SCALE <= 2^bits.
            num, den = num**SCALE, den**SCALE
            bits = num.bit_length() - den.bit_length()
            if num > den << bits:
                bits += 1
            require(num <= den << bits, "rounding")
            y = SCALE*M - bits
            if y <= x:
                break
            x = y
        s += x
    raise ArithmeticError(("no contradiction", K, M, s))


def main():
    require(2**30 * 100000**29 < 204838**29, "fixed threshold")
    require(204838*20 < 41*100000, "base comparison")
    # Maximum independent set branching.
    a, b = 1325, 1000
    require(a**5 > a**4*b + b**5 and a**4 > a*b**3 + b**4, "MIS")
    require(a**5*20**2 < b**5*41**2, "MIS rate")
    print("K      loss   log2(field bound)   log2(2.05^K)   contradiction h")
    for K, M in TABLE:
        h, s, x = propagate(K, M)
        require(s+h*x >= K*SCALE, "budget contradiction")
        factor = FIELD_FACTOR*(K+1)**2
        finite = factor << (K+M)
        below = finite * 20**K < 41**K
        require(below == (K >= 16384), ("threshold comparison", K))
        print(f"{K:5}  {M:5}   {K+M+log2(factor):16.5f}   {K*log2(2.05):12.5f}   {h:3}")
    print("All integer comparisons passed.")


if __name__ == "__main__":
    main()
