"""Independent rational checks for the one-interval proof in Section 5.

The polynomial identity is checked coefficient by coefficient. The logarithm
bounds use an odd-power series, independent of the Lean exp comparisons.
"""
from fractions import Fraction as Q
from math import comb, factorial

if not __debug__:
    raise RuntimeError("Run without -O")


def exp_bounds(x, n):
    assert 0 <= x <= 1 and n > 0
    lo = sum(x**j / factorial(j) for j in range(n))
    return lo, lo + (n+1)*x**n / (n*factorial(n))


def log_bounds(x, n=16):
    assert x >= 1
    u = (x-1)/(x+1)
    lo = 2*sum(u**(2*j+1)/(2*j+1) for j in range(n))
    return lo, lo + 2*u**(2*n+1)/((2*n+1)*(1-u*u))


def verify():
    B, V, s, c, q = map(Q, ("2.3768656", ".03257", ".55966", ".572960842", ".788"))
    half, a, d = Q(1, 2), V/(2*s), 2*V/B
    z0, h = 1-d, 1-(1+V)/B
    lam = B/(2*(B-V)*s)
    assert B+1 == Q("3.3768656") and half < s < h < c < q < z0 < 1
    assert 0 < lam*d < Q(1, 40) and half+s*lam*d < s
    assert 2*(B-V)*s*lam == B and V+B*z0 == B-V
    assert 0 < a == V-2*(s-half)*a and B > 2 and B*s > 1

    assert B*Q("1.27") > 3 and 2*(B-V) >= B*(1+h)
    assert 2*s < min(2-2/B, 1+h)
    assert B*Q("1.27")/(B-V)-half < q

    # Initial interval and the constant slope through q and z0.
    e, f = exp_bounds((c-half)/s, 10), exp_bounds((c-s)/s, 8)
    low, high = (B+a)*e[0]-B+1-f[1], (B+a)*e[1]-B+1-f[0]
    left = B*(2*c-1)+V-2*(c-s)*(1-low)
    right = B*(2*c-1)+V-2*(c-s)*(1-high)
    assert Q(".340067497910") <= low <= high <= Q(".340067497918")
    assert Q(".361850915110") <= left <= right <= Q(".361850915113")
    # Propagate just the printed decimal endpoints.
    low, high = Q(".340067497910"), Q(".340067497918")
    left, right = Q(".361850915110"), Q(".361850915113")
    assert B*c-1-right > Q("0.00000000038")
    u, v = Q(".31868071405"), Q(".52914951689")
    assert q/c <= exp_bounds(u, 12)[0] and exp_bounds(v, 12)[1] <= z0/c
    assert log_bounds(q/c)[1] < u and log_bounds(z0/c)[0] > v
    assert high+B/2*u <= Q(".718798111225") < Q(".721")
    assert left+B*(q-c) >= Q(".872970092413") > Q(".871")
    assert q > B*Q("1.27")/(B-V)-half and Q("1.27")*B > 3
    assert (B-V)*(2*q*Q(".721")-Q(".871")) <= B*Q(".27")
    base = Q(".96892613987")
    assert low+B/2*v >= base

    # Expand P(d-w) - kappa*(d-w)*w^3 in w = 1-z.
    beta, gamma, delta = (B+a)*lam/2, (B+a)*lam**2/6, Q(503, 12000)*(B+a)*lam**3
    # The fifth-order bound e^x <= P_4(x) + x^5/100 for x <= 1
    # gives x^4 (1/24+1/4000) for the terms beyond P_3 if x <= 1/40.
    assert Q(1, 24)+Q(1, 4000) == Q(503, 12000)
    P = [0, 1-a, -beta, -gamma, -delta]
    kappa = sum(i*P[i]*(-z0)**(i-1) for i in range(1, 5))/(1+3*z0)
    S = [(-1)**i * sum(P[j]*comb(j, i)*d**(j-i) for j in range(i, 5))
         for i in range(5)]
    S[3] -= kappa*d
    S[4] += kappa
    assert sum(x*d**i for i, x in enumerate(S)) == 0
    p = 1-a-2*beta*d-3*gamma*d**2-4*delta*d**3
    r = p+2*beta+6*gamma*d+12*delta*d**2
    t = 4*(kappa-delta)
    # -S'(w) = (1-w)(p+r*w+t*w^2) identically, including both endpoints.
    assert [-i*S[i] for i in range(1, 5)] == [p, r-p, t-r, -t]
    assert Q(".620") < kappa < Q(".621") and Q(".910") < p < Q(".911")
    assert Q("3.14") < r < Q("3.15") and Q("2.18") < t < Q("2.19")
    assert p+r*d+t*d**2 < Q(".911")+Q("3.15")*d+Q("2.19")*d**2 < 1

    # Integrate in both orientations. No approximation is used on the tail.
    gain = B/2*(p*d + r*d**2/2 + t*d**3/3)
    assert gain == B/2*((p+r*d+t*d**2)*d - (r+2*t*d)*d**2/2 + t*d**3/3)
    assert base+gain > Q("1.00000000041") > 1
    print("The endpoint and q bounds hold. The slack from the cut onward exceeds 3.8e-10.")
    print("The quartic identity and density bounds hold. Total mass exceeds 1.00000000041.")


if __name__ == "__main__":
    verify()
