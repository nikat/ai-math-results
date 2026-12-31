#!/usr/bin/env python3
"""Reproduce the quota proof and the exact height-50 sum using Python 3.11+.

No log, Lean project or experimental implementation is needed.
Use --height 64 to check a further height as well as the paper's table.
"""

from argparse import ArgumentParser
from collections import defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from math import comb
from pathlib import Path
import re

from check_inventory import boundary, runs, small_shuffles
from check_prices import average, change, directed, expose, high, profiles, unknown


def size(h):
    return (2 << h) - 1


def cut(row, p):
    """Proportional sample in a fixed order, including the empty case."""
    d = sum(row)
    assert 0 <= p <= d
    result = []
    s = old = 0
    for n in row:
        s += n
        new = p * s // d if d else 0
        result.append(new - old)
        old = new
    return tuple(result)


def rectangular(a, b):
    p = sum(a)
    assert p == sum(b)
    return [[x * y // p if p else 0 for y in b] for x in a]


def triangular(a):
    r = sum(a)
    return [[x * y // (r * (1 + (i == j))) if r and i <= j else 0
             for j, y in enumerate(a)] for i, x in enumerate(a)]


def histograms(n):
    return [(i, j, n - i - j) for i in range(n + 1) for j in range(n - i + 1)]


def quotas():
    """Check incidence, sample errors and fair orientation, also on odd pools."""
    tests = 0
    for n in (*range(13), 10**25 + 13):
        rows = histograms(n) if n <= 12 else [(n, 0, 0), (1, n - 3, 2)]
        for a in rows:
            for p in (range(n + 1) if n <= 12 else (0, 1, n // 2, n - 1, n)):
                u = cut(a, p)
                assert sum(u) == p
                assert all(0 <= x <= y and abs(n*x - p*y) < max(n, 1)
                           for x, y in zip(u, a, strict=True))
            t = triangular(a)
            # Each off-diagonal pair contributes half to each ordering.
            used = [sum(t[i][j] + t[j][i] for j in range(3)) for i in range(3)]
            assert all(0 <= x - y <= 3 for x, y in zip(a, used, strict=True))
            assert sum(used) % 2 == 0 and (n - sum(used)) % 2 == n % 2
            for i, j in product(range(3), repeat=2):
                assert 0 <= a[i]*a[j] - n*(t[i][j] + t[j][i]) < max(1, n*(1+(i == j)))
            for b in rows:
                g = rectangular(a, b)
                for mat, row in ((g, a), (zip(*g, strict=True), b)):
                    assert all(0 <= x - sum(y) < 3 for x, y in zip(row, mat, strict=True))
                assert 0 <= n - sum(map(sum, g)) < 9
                tests += 1
    # All four sampled copies become ordinary spares on this small input.
    assert sum(map(sum, rectangular((1, 1), (1, 1)))) == 0
    print(f"Quota checks passed for {tests} rectangular tables, plus cuts and triangles.")


def tagged_allocations():
    """Spend actual copies in three upper pools when their words overlap."""
    def batch(role, counts):
        return [[(role, i, j) for j in range(n)] for i, n in enumerate(counts)]

    def split(pool, p):
        counts = cut(tuple(map(len, pool)), p)
        return ([row[:n] for row, n in zip(pool, counts, strict=True)],
                [row[n:] for row, n in zip(pool, counts, strict=True)])

    def allocate(rows, cols=None):
        a = list(map(len, rows))
        if cols is None:
            # Both ends of a diagonal job come from the same list.
            cols, table = rows, triangular(a)
        else:
            table = rectangular(a, list(map(len, cols)))
        return [(rows[i].pop(), cols[j].pop())
                for i, row in enumerate(table) for j, n in enumerate(row)
                for _ in range(n)]

    def copies(*pools):
        return {x for pool in pools for row in pool for x in row}

    tests = 0
    for a, b, c, d, e, f, z in product(range(3), repeat=7):
        # U words 0 and 1 may have either active role. Word 2 is score nine.
        # Right candidates have D words 3 and 4. The retired pool may repeat all.
        left = batch("left", [a, b, z])
        right = batch("right", [0, 0, 0, c, d])
        keep = batch("keep", [e, f])
        retired = batch("retired", [1+(a+b+c+d+e+f+z+1) % 2, 1, 1, 1, 1])
        original = copies(left, right, keep, retired)
        n = len(original)
        assert n % 2 == 0
        p = min(a+b, c+d)
        r, unsampled = split(left[:2], p)
        s, unused = split(right, p)
        unsampled.append(left[2])
        planned = (copies(r, s), copies(unsampled), copies(keep))
        jobs = (allocate(r, s), allocate(unsampled), allocate(keep))
        used = []
        for pool, pairs in zip(planned, jobs, strict=True):
            assert all(x in pool and y in pool for x, y in pairs)
            used.extend(x for pair in pairs for x in pair)
        assert all(x[0] == "left" and x[1] < 2 and y[0] == "right" for x, y in jobs[0])
        assert len(used) == len(set(used))
        spare = copies(r, s, unsampled, unused, keep, retired)
        assert len(spare) % 2 == 0 and spare == original - set(used)
        assert copies(retired) <= spare and n == 2*sum(map(len, jobs)) + len(spare)
        tests += 1
    print(f"All copies accounted for in {tests} role-labelled upper allocations.")


def product_changes():
    """Test the uniform estimates even where a sample or remainder disappears."""
    def distance(a, b):
        return sum(abs(x-y) for x, y in zip(a, b, strict=True))

    def outer(a, b, scale):
        return tuple(F(x*y, scale) if scale else F() for x in a for y in b)

    def ideal(row):
        a, b = row[:2], row[2:]
        m, n = sum(a), sum(b)
        p = min(m, n)
        u, v = outer(a, (p,), m), outer(b, (p,), n)
        rest = tuple(x-y for x, y in zip(row, u+v, strict=True))
        # Ordered version of the ordinary pool, before forgetting orientation.
        return u+v, outer(u, v, p), rest, outer(rest, rest, 2*sum(rest))

    rows = {x: ideal(x) for x in product((0, 1, 2**90+3), repeat=4)}
    tests = 0
    for a, b in combinations(rows, 2):
        e = distance(a, b)
        sample, chosen, rest, ordinary = (distance(x, y) for x, y in
                                          zip(rows[a], rows[b], strict=True))
        assert sample <= 4*e and chosen <= 3*e
        assert rest <= 5*e and 2*ordinary <= 5*rest
        assert chosen+ordinary <= 18*e
        tests += 1
    print(f"The product bounds hold for {tests} histogram changes, including empty classes.")


def finite_block():
    """Check the error budget in the optional note finite-block.md."""
    k, h = 336, 335
    n, small, last = 2**(k-9), 2**79, 2**139
    seven = comb(3, 2)+2**2+2
    a = comb(seven+1, 2)+seven**2+4*seven
    assert (seven, a) == (9, 162) and h == k-1
    assert 4*a**8*5**7 < small
    # In an active height-seven word, guards can occur only through height
    # four and pending children only through height five. Count both U roles.
    b = comb(a+1, 2)+3*a**2+seven**2*a
    c = comb(b+1, 2)+b**2+a**2*b
    d = comb(c+1, 2)+c**2
    e = 2*comb(d+1, 2)+d**2
    assert b == 105057 and e < last
    u = F(1, 2**124)
    assert F(small*small, n) <= u and F(small, n) <= u*u
    assert F(last*last, n) == F(1, 2**49) and F(last, n) == F(1, 2**188)
    # Lipschitz constants and rounding losses per output position.
    for change, loss in ((1+F(3, 2), 2+8),
                         (100+101+F(303, 2), 98),
                         (3+5*F(5, 2), 2+5+3+3)):
        assert 2*change <= 705 < 2**10 and 2*loss <= 196 < 2**10
    error = u
    for j in range(3, 7):
        pairs = 2**10*(error+u)
        error = pairs+u
        assert pairs <= error and error+u <= 2**(1+11*(j-2))*u
    assert error+u <= 2**45*u == F(1, 2**79)
    error = 2**10*(error+u)+F(1, 2**94)
    assert error <= F(1, 2**69)+F(1, 2**94) < F(1, 2**68)
    assert 2*(3+5*F(5, 2)) <= 36 and 2*(2+5+3+3) <= 28
    assert 36*F(1, 2**68)+28*F(last*last, n) < F(1, 2**44)
    assert max(2*19+10, 1+2*17, 37+11+1+11) < 2**7
    # S_h is below the limit, so only the inventory and joins need slack.
    assert 6*2**3*F(1, 2**68)+F(35, 512)*F(1, 2**44) < F(1, 2**47)
    budget = F(1, 2**47)+F(2*(k+2), 2**k)
    c = F("1.518976305915")
    assert budget < F(131993, 10**19) == c-F("1.5189763059149868007")
    assert budget < F("1.518977")-F("1.518976305944523")
    assert (2-c)*2**(k+1) < 2**k
    extra = Path(__file__).with_name("supplement.tex")
    if extra.is_file():
        tex = extra.read_text()
        assert f"k={k}" in tex and "c=1.518976305915" in tex
        assert f"2^{{{k}}}" in tex and str(b) in tex
        assert "1.5189763059149868007" in tex and "131993" in tex
    print(f"Finite-block arithmetic passed for {k} levels, including the joins.")


def survival(m):
    """Count slots preceding all remaining keys of the touched child."""
    # After removing the winner, there are m-1 touched and m untouched keys.
    # With j initial untouched keys, the first j+1 gaps precede the touched side.
    shuffles = comb(2*m - 1, m)
    weights = runs(m)
    assert sum(w for _, w in weights) == shuffles
    flag = sum((j+1)*w for j, w in weights)
    total = (2*m + 1) * shuffles
    right = F(shuffles, total)
    reserved = F(flag, total)
    keep = 1 - right - reserved
    assert right == F(1, 2*m + 1)
    assert reserved == (1 - right) / m
    assert keep == (1 - right) * F(m - 1, m)
    return right, reserved, keep


B63, P5, (X, Y, Z, T), LEFT, RIGHT = boundary()
W = {5: T-X-Z}
Q = {6: Y}
for k in (6, 7, 8):
    Q[k+1] = W[k-1]/size(k)
    W[k] = W[k-1]*(1-F(1, size(k)))*(1-F(1, size(k-1)))
TRIANGLE = {(i, j): LEFT[i]*RIGHT[j] for i, j in product(range(2), repeat=2) if i <= j}
ACCEPT = sum(TRIANGLE.values())


def supplies():
    assert F(64, 9765) > F(2, 315)
    assert (F(64, 9765) - F(2, 315)) / (1 - F(4, 315)) == F(2, 9641)
    assert 0 < Y < X and X + Z < T < 1
    assert sum(LEFT) < 1 and sum(RIGHT) < 1
    assert ACCEPT == F(1301797033157684841537750837907339,
                       2049845159027873211124861787701248)
    # The accepted joint law does not factor into its conditional marginals.
    assert LEFT[1] * RIGHT[0] > 0 and sum(LEFT)*sum(RIGHT) != ACCEPT
    available = X
    for k in (6, 7, 8):
        assert 0 < Q[k] < available
        r, reserved, keep = survival(size(k-1))
        assert W[k-1] * reserved / 2 == W[k-1] / size(k)
        print(f"Height {k} left surplus {available-Q[k]}, right share {Q[k]}")
        available = (available - Q[k] + (Z if k == 6 else 0)) * (1 - r)
        assert W[k] == W[k-1] * keep and Q[k+1] == W[k-1] * r
    assert Q[8] == W[5] * F(126, 127) * F(62, 63) / 255


@cache
def navigation(d):
    """Constant and last-letter coefficient in the affine price."""
    if d == 0:
        return F(0), F(0)
    a, b = navigation(d - 1)
    p = F(1, size(5 + d))
    return 2*a + d + p*b, (1-p)*(1+b)


@cache
def direct(d, word):
    """Route both children together and count actual direction and root tests."""
    if not d:
        return F(0)
    n = size(5+d)

    def run(t, direction, u, v, cost):
        if t > len(word):
            return cost + direct(d-1, u) + direct(d-1, v)
        if direction is None:
            return sum(run(t, i, u, v, cost+1) for i in (0, 1)) / 2
        p = F(1) if t and word[t-1] == "H" else F(1, n)
        result = F(0)
        for letter, mass in (("H", p), ("L", 1-p)):
            if mass:
                high = letter == "H"
                result += mass * run(t+1, direction if high else None,
                                     u + letter*(direction == 0), v + letter*(direction == 1),
                                     cost + (high and t > 0))
        return result

    return run(0, None, "", "", 0)


def check_navigation():
    for d in range(1, 65):
        h = 5 + d
        a, b = navigation(d)
        assert 0 <= b == d - F(2**(d+1)-d-2, size(h)) <= d
        assert d <= a - 2*navigation(d-1)[0] <= d+1
        assert a - 2*navigation(d-1)[0] == (
            d - F(2**d-d-1, size(h-1)) + F(2**(d+1)-d-3, size(h)))
        if d <= 4:
            for length in range(5):
                for letters in product("HL", repeat=length):
                    word = "".join(letters)
                    assert direct(d, word) == a + d*length + b*word.endswith("H")
    print("Joint child routing agrees with the affine recurrence and the closed sum.")


def extended(j, height):
    """Check Section 6.2 in the other order by adding one ancestor at a time.

    For fixed j let q_h = 1+(z-1)*size(j)/size(h), r_h = 1/size(h).
    Unwinding the polynomial identities gives the following formulas.
    P is the product of q_h over the ancestors.
    E sums (r_h/2) times the product of (q_l-r_l)/2 for l<h and
    the product of q_l for l>h. The column d keeps the former product.
    T sums (2**(j-h)-size(j)/size(h)) times the product of q_l for l<h.
    """
    p, e, t, d = [F(1)], [F()], [F()], [F(1)]
    for h in range(j+1, height+1):
        r, s = F(1, size(h)), F(size(j), size(h))

        def times_q(row):
            return [(1-s)*a+s*b for a, b in zip(row+[0], [0]+row, strict=True)]

        t = [b+(F(1, 2**(h-j))-s)*a for a, b in zip(p, t, strict=True)] + [F()]
        e = [a+r*b/2 for a, b in zip(times_q(e), d+[0], strict=True)]
        d = [(a-r*b)/2 for a, b in zip(times_q(d), d+[0], strict=True)]
        p = times_q(p)
    return p, e, t


def route(height):
    """Expand the three polynomial substitutions by the binomial theorem."""
    result = {height: ([F(1)], [F()], [F()])}
    p, e, t, den = [1], [0], [0], 1
    for j in range(height, 5, -1):
        n, m = size(j), size(j-1)
        d = len(p)
        P, E, T = ([0]*(d+1) for _ in range(3))
        tail = den
        # Coefficient of Binomial(b, m/n) in each new vector. Multiply
        # by 2*n first, then give every binomial row denominator n^d.
        for b in range(d+1):
            pp = 2*n*p[b-1] if b else 0
            ee = n*e[b-1] if b else 0
            if b < d:
                ee += p[b]-e[b]
            tt = (n*t[b-1] if b else 0) + tail
            for i in range(b+1):
                w = comb(b, i)*m**i*(n-m)**(b-i)*n**(d-b)
                P[i] += pp*w
                E[i] += ee*w
                T[i] += tt*w
            if b < d:
                tail -= p[b]
        den *= 2*n**(d+1)
        p, e, t = P, E, T
        assert sum(p) == den
        assert all(a >= b >= 0 and c >= b for a, b, c in zip(p, e, t, strict=True))
        length = sum(i*v for i, v in enumerate(p)) + sum(t)
        assert (den-length)*2**d == den
        if j <= 9:
            result[j-1] = tuple([F(x, den) for x in row] for row in (p, e, t))
            assert result[j-1] == extended(j-1, height)
    return result


def explicit_words(height):
    """Enumerate short word laws directly, retaining the actual direction."""
    layers = {height: {"": F(1)}}
    for k in range(height, 5, -1):
        out = defaultdict(F)
        for word, mass in layers[k].items():
            current = {(True, ""): mass/2, (False, ""): mass/2}
            for letter in "L"+word:
                new = defaultdict(F)
                high_prob = F(1, size(k)) if letter == "L" else F(1)
                for (side, sent), p in current.items():
                    new[side, sent+"H"*side] += p*high_prob
                    if high_prob < 1:
                        for after in (False, True):
                            new[after, sent+"L"*side] += p*(1-high_prob)/2
                current = new
            for (_, sent), p in current.items():
                out[sent] += p
        layers[k-1] = out
    return layers


def count_letters(words):
    length = max(map(len, words))+1
    p, e, t = ([F()]*length for _ in range(3))
    for w, weight in words.items():
        j = w.count("L")
        p[j] += weight
        if w.endswith("H"):
            e[j] += weight
        for i, s in enumerate(w.split("L")):
            t[i] += weight*len(s)
    return p, e, t


def routing_tests():
    for height in range(6, 14):
        laws = explicit_words(height)
        for k, columns in route(height).items():
            assert count_letters(laws[k]) == columns
    print("Binomial routing agrees with full word enumeration through height 13.")


def mean_increments(words, values):
    """Expected price above completion. Allow subprobabilities in the Lean audit."""
    p, e, t = words
    assert len(values) >= len(p)-1
    tail = sum(p)
    value = F()
    for (x, y, z), q, u, v in zip(values, p, e, t):
        tail -= q
        value += tail*x + u*y + (v-u)*z
    assert t[-1] == e[-1] == 0
    return value


def first_price(words, values):
    p, e, _ = words
    return sum(p)-p[0]+e[0]+mean_increments(words, values)


def inputs(depth):
    empty, lists, mass = profiles(depth)
    assert mass["Base"] == 1 and mass["After"] == mass["Before"] == P5
    assert (mass["X"], mass["Y"], mass["Z"], mass["T"]) == (X, Y, Z, T)
    assert mass["Exposed"] == X and mass["W"] == W[5]
    assert tuple(mass[s]/W[5] for s in ("L0", "L1", "R0", "R1")) == LEFT + RIGHT
    assert empty["Before"] == empty["After"]
    assert expose(lists["X"]) == lists["Exposed"]
    # Two ways of conditioning on the continuing pool.
    assert lists["W"] == average((T/W[5], lists["T"]), (-X/W[5], lists["X"]),
                                 (-Z/W[5], lists["Z"]))
    return empty, lists


def contributions(height, prices, routes, ordinary=None):
    """Eight entries in the manuscript order. No histogram sampling is used."""
    empty, values = prices
    g = routes[5]
    base_words = ordinary or g
    base = (B63 + sum(base_words[0])*empty["Base"] + mean_increments(base_words, values["Base"]))/64
    base += navigation(height-5)[0]/2**(height+1)
    switch = average((1, values["After"]), (-1, values["Before"]))
    rows = [base, P5/64*first_price(g, switch)]

    active = average(((X-Y)/(X-Y+Z), values["X"]), (Z/(X-Y+Z), values["Z"]))
    left, right, pool = values["Exposed"], values["Y"], values["W"]
    for k in (6, 7, 8):
        m, n = size(k-1), size(k)
        g = routes[k]
        formation = change(k, left, right)
        price = sum(g[0])*(1+formation[0][0]) + mean_increments(g, formation[1:])
        rows.append(Q[k]*price/2**(k+1))
        if k == 6:
            price = sum(p*first_price(g, change(k, values["L"+str(i)], values["R"+str(j)]))
                        for (i, j), p in TRIANGLE.items())
        else:
            price = first_price(g, change(k, expose(pool), high(pool)))
        rows.append(W[k-1]*price/(n*2**(k+1)))
        if k < 8:
            r = F(1, n)
            filtered = average((F(m, m-1), pool[1:]), (F(-1, m-1), high(pool)[:-1]))
            active = unknown(active[1:], active[:-1], r)
            left = expose(active)
            right = directed(high(pool)[:-1], pool[:-1], r)
            pool = unknown(filtered, pool[:-1], r)
    return rows


def bounds(height, prices):
    rows = contributions(height, prices, route(height))
    print(f"Both directions of the routing calculation agree at height {height}.")
    return (rows, sum(rows)+F(height-4, 2**(height+1)),
            sum(rows)+F(height+10, 2**(height+1)))


def check_paper(prices):
    # Uniform tail. Drop the acceptance factor at height six for an upper bound.
    extra = P5*12
    for k in (6, 7, 8):
        allowance = 2*k+1
        extra += Q[k]*allowance + W[k-1]/size(k)*(allowance+1)
    assert extra == F(1052254005751234385083, 1825746267337822265625) < 1
    rows, lo, hi = bounds(50, prices)
    floors = [r*10**19 // 1 for r in rows]
    paper = Path(__file__).with_name("main.tex").read_text(encoding="utf-8")
    ratios = {F(int(a), int(b)) for a, b in re.findall(r"\\frac\{(\d+)\}\s*\{(\d+)\}", paper)}
    assert {B63, X, Y, Z, T, P5, ACCEPT} <= ratios
    for a, b in (LEFT, RIGHT):
        assert a.denominator == b.denominator
        assert f"&{a.denominator}&{a.numerator}&{b.numerator}" in paper
    table = paper.split(r"\label{eq:rows}")[1].split(r"\end{array}")[0]
    assert floors == [int(x) for x in re.findall(r"&\s*(-?\d{10,})", table)]
    left = 46*10**19//2**51
    right = -(-(60*10**19)//2**51)
    a = sum(floors)
    low, high_endpoint = a+left, a+8+right
    assert a == 15189763059148584030 and (left, right) == (204281, 266454)
    assert all(str(x) in paper for x in (a, left, right, low, high_endpoint))
    extra = Path(__file__).with_name("supplement.tex")
    if extra.is_file():
        tex = extra.read_text()
        assert all(str(x) in tex for x in (low, high_endpoint))
    assert F("1.518976305912613") <= F(low, 10**19) <= lo <= hi <= F(high_endpoint, 10**19)
    assert F(high_endpoint, 10**19) <= F("1.518976305944523")
    assert F("1.518977") - F("1.518976305944523") == F("0.000000694055477")
    assert (F("1.519609879019649")-F("1.518976305944523"))*10**6 == F("633.573075126")
    assert (F("1.519609879019654")-F("1.518976305912613"))*10**6 == F("633.573107041")
    # Keep all earlier decimal checks above. Also certify the new interval,
    # slope and savings by exact subtraction at the adverse endpoints.
    lower, upper = F("1.5189763059147676622"), F("1.5189763059149868007")
    assert lower <= F(low, 10**19) <= F(high_endpoint, 10**19) <= upper
    assert F("1.518976305915") - upper == F(131993, 10**19)
    assert F("633.573104662") < (F("1.519609879019649")-upper)*10**6
    assert (F("1.519609879019654")-lower)*10**6 < F("633.573104887")
    for value in ("1.5189763059147676622", "1.5189763059149868007",
                  "1.518976305915", "633.573104662", "633.573104887"):
        assert value in paper
    print("Floors of the eight terms in units of 10^-19", *floors)
    print(f"{low} <= 10^19 rho <= {high_endpoint} using the paper's outward rounding.")
    return rows, lo, hi


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--height", type=int, default=50, help="final height, at least 50")
    k = cli.parse_args().height
    if k < 50:
        cli.error("--height must be at least 50 to reproduce the manuscript table")
    quotas()
    tagged_allocations()
    product_changes()
    finite_block()
    small_shuffles()
    supplies()
    check_navigation()
    routing_tests()
    data = inputs(k-5)
    table, low, high_endpoint = check_paper(data)
    if k != 50:
        more, below, above = bounds(k, data)
        assert low <= below <= above <= high_endpoint
        low, high_endpoint = below, above
    print(f"Height {k} without intermediate rounding")
    interval = low*10**22//1, -(-high_endpoint*10**22//1)
    if k == 64:
        assert interval == (15189763059148819488260, 15189763059148819492056)
    print(f"{interval[0]} <= 10^22 rho <= {interval[1]}")
