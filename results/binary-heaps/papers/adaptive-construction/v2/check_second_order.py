#!/usr/bin/env python3
"""Rational checks for second-order.md using only the Python standard library.

The path test computes distances by forward and backward propagation.
The small-tree test instead enumerates the two joint child words. The last
test checks the supporting lines in (8) at both ends of every linear piece.
None of these finite tests is used to infer an asymptotic estimate.
"""

from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from math import comb
from pathlib import Path

B = 512
ZERO = F()
ONE = F(1)


def bias():
    """Check (2), including disappearing denominators."""
    count = 0
    for d in range(1, 7):
        for a, b in product(range(d+1), repeat=2):
            u, v = F(a, d), F(b, d)
            for den in range(0, 10):
                for x, y in product(range(den+1), repeat=2):
                    lhs = F(x*y, den) if den else ZERO
                    r = (x-u*den)*(y-v*den)/den if den else ZERO
                    q = F(y, den) if den else ZERO
                    assert d*(q-v) == y-b-q*(den-d)
                    assert abs(r) <= den
                    assert d*abs(r) <= abs(x-u*den)*(abs(y-b)+abs(den-d))
                    assert lhs == v*x+u*y-u*v*den+r
                    count += 1
    print(count, "ratios with their centered remainders.")


def children(n):
    """Count actual array positions on the two sides of a heap root."""
    level = 1 << (n.bit_length()-1)
    half = level//2
    left = half-1+min(half, n+1-level)
    return left, n-1-left


def g(x):
    return (1+x*x)/(1+x)


def p(x):
    return 2*x/(1+x)


def path(n):
    """Return the perfect sides in order, and the bounded residual size."""
    k = (n+1).bit_length()-1
    m = n
    sides = []
    for j in range(k, 9, -1):
        x = F(m+1, 1 << j)-1
        assert x == F(n+1, 1 << j) % 1
        a, b = children(m)
        digit = int(a == (1 << j)-1)
        side, rest = (a, b) if digit else (b, a)
        d = j-10+digit
        assert side == B*(1 << d)-1 and digit == int(2*x)
        assert 2*x-digit == F(rest+1, 1 << (j-1))-1
        alpha = F(side, m-1)
        ideal = F(side+1, m+1)
        assert F(1, 4) <= alpha <= F(3, 4)
        assert abs(alpha-ideal) <= F(1, m+1)
        assert p(x) == ideal*digit+(1-ideal)*p(2*x-digit)
        sides.append((m, x, d, digit, alpha))
        m = rest
    assert B-1 <= m <= 2*B-2
    assert m + B*sum(1 << d for _, _, d, _, _ in sides) == n
    return sides, m


@cache
def UV(d):
    if d == 0:
        return ZERO, ZERO
    a, b = UV(d-1)
    r = F(1, B*(1 << d)-1)
    u, v = 2*a+d+r*b, (1-r)*(1+b)
    assert 0 <= v <= d and v == d-r*((2 << d)-d-2)
    return u, v


def distances(n, depth_cost=False):
    """Compute the total work strictly above the terminal subtrees."""
    sides, m = path(n)
    s = len(sides)
    visits = ends_high = high_count = square = ZERO
    base = last = forward = side_visits = ZERO
    residual = ZERO
    for i, (v, x, d, digit, a) in enumerate(sides):
        j = s-i-1
        total = 1+visits
        y = 2*x-digit
        ideal = (1+digit)/(2*(1+x))
        change = total*(a-ideal)*(digit-p(y))
        step = total+d*a*total-(d+2)
        assert (step+g(x)-visits*(j+1+p(x))+x
                + (1-a)*total*(j+p(y))-y == change)
        assert abs(change) <= F(4, 1024*(1 << j))
        residual += change
        out = F(1, v)+(1-F(1, v))*ends_high
        high_total = (1-F(1, v))*high_count+total/v
        square_total = 1+2*visits+square
        assert high_count <= F(1, 1 << (j+2))
        assert a*high_total <= F(1, 1 << d) and a*square_total <= 21
        square, high_count = (1-a)*square_total, (1-a)*high_total
        assert high_count <= F(1, 1 << (j+1)) and square <= 21
        if depth_cost:
            u, b = UV(d)
            base += u
            last += (1-F(1, v))*ends_high+b*a*out
        forward += total+d*a*total
        side_visits += a*total
        visits, ends_high = (1-a)*total, (1-a)*out
        assert visits <= 3 and ends_high <= visits
    assert side_visits+visits == s
    if not sides:
        return ZERO

    prob = error = back = digital = cost = ZERO
    for i in reversed(range(s)):
        v, x, d, digit, a = sides[i]
        prob = a*digit+(1-a)*prob
        difference = prob-p(x)
        error += abs(difference)
        back += s-i+prob
        digital += g(x)
        cost += d+2-(s-i+prob)+difference
    assert error <= 4*(1+F(1, B))
    assert forward == back
    x_end = F(m+1, B)-1
    assert cost == digital+sides[0][1]-x_end
    charge = forward-sum(d+2 for _, _, d, _, _ in sides)
    balance = charge+digital+sides[0][1]
    assert balance == residual+x_end-visits*p(x_end)
    assert abs(balance) <= 3-F(1, 1 << s)
    tail = sum(g(F(n+1, 1 << j) % 1) for j in range(1, 10))
    assert abs(charge+digital+tail) <= 12
    assert 20*digital >= 17*s-2 and digital <= s
    if depth_cost:
        h = s+1
        ref = (UV(h)[0]+h+2)/(1 << h)
        slots = sum(1 << d for _, _, d, _, _ in sides)
        assert slots <= (1 << h)
        for _, _, d, _, _ in sides:
            assert abs(UV(d)[0]-(1 << d)*ref+d+2) <= F(3, 4)**d
        assert abs(base+forward+last-slots*ref+digital+tail) <= 24
        assert 8+h == (n+1).bit_length()-1
        assert max(abs(h+2-t) for t in (8+h-4, 8+h+10)) == 16
    return base+forward+last


def paths():
    """Vary all digits and include both endpoints of the residual range."""
    count = 0
    for s in range(10):
        for pattern in range(1 << s):
            for r in (0, 1, 173, B-1):
                distances(B*((1 << s)+pattern)+r-1)
                count += 1
    for k in (26, 50, 64, 100):
        for n in ((1 << k)-1, (2 << k)-2, (4 << k)//3-1):
            distances(n)
            count += 1
    print(count, "complete trees checked in both directions along the path.")


def place(counts, sizes):
    """Fill columns by proportional floors and assign the spares."""
    n = sum(counts)
    assert sum(sizes) == n
    table = [[x*y//n for x in counts] for y in sizes]
    rest = [x-sum(col) for x, col in zip(counts, zip(*table), strict=True)]
    assert min(rest) >= 0
    for y, row in zip(sizes, table, strict=True):
        gap = y-sum(row)
        assert 0 <= gap < len(counts)
        for j, x in enumerate(rest):
            used = min(gap, x)
            row[j] += used
            gap -= used
            rest[j] -= used
        assert gap == 0
        assert sum(abs(n*b-y*x) for b, x in zip(row, counts, strict=True)) < 2*n*len(counts)
    assert not any(rest)
    return table


def assignments():
    count = 0
    for s in range(1, 6):
        for bits in product((0, 1), repeat=s):
            sizes = [1 << (s-i-1+b) for i, b in enumerate(bits)]
            n = sum(sizes)
            for a in range(n+1):
                for b in range(n+1-a):
                    counts = (a, b, n-a-b)
                    rows = place(counts, sizes)
                    assert tuple(map(sum, zip(*rows))) == counts
                    count += 1
    print(count, "placements of three terminal types by the floor rule.")


@cache
def joint(a, b, word):
    """Enumerate both child words and count local comparisons on the fly."""
    v = 1+a+b
    alpha = F(a, a+b)
    current = {(None, "", ""): ONE}
    tests = ZERO
    for i, char in enumerate("L"+word):
        nxt = defaultdict(F)
        high = ONE if char == "H" else F(1, v)
        for (direction, left, right), mass in current.items():
            if direction is None:
                tests += mass
                choices = ((True, alpha), (False, 1-alpha))
            else:
                choices = ((direction, ONE),)
            if i:
                tests += mass*high
            for side, q in choices:
                for emit, weight in (("H", high), ("L", 1-high)):
                    if not weight:
                        continue
                    record = side if emit == "H" else None
                    lnext = left+emit if side else left
                    rnext = right if side else right+emit
                    nxt[record, lnext, rnext] += mass*q*weight
        current = nxt
    ends = word.endswith("H")
    assert tests == 1+len(word)+(1-F(1, v))*ends
    outcomes = [(x, y, z) for (_, x, y), z in current.items()]
    assert sum(z for x, y, z in outcomes) == 1
    for j, share in enumerate((alpha, 1-alpha)):
        assert sum(len(t[j])*t[2] for t in outcomes) == share*(1+len(word))
        assert sum(t[j].count("H")*t[2] for t in outcomes) == (
            share*((1-F(1, v))*word.count("H")+F(1+len(word), v)))
        assert sum(len(t[j])**2*t[2] for t in outcomes) <= share*(1+len(word))**2
        assert sum(t[2] for t in outcomes if t[j].endswith("H")) == (
            share*(F(1, v)+(1-F(1, v))*ends))
    return tests, outcomes


@cache
def shuffles(a, b):
    """Descending order of two sorted child lists, labelled by child."""
    return tuple("".join("A" if i in s else "B" for i in range(a+b))
                 for s in combinations(range(a+b), a))


def exact_routes():
    """Use actual ranks and insertion slots. No assumed direction redraws.

    Knowing the rank of each low insertion within the touched child
    reveals at least as much as its comparison transcript. Condition on
    those ranks as well as the side and the emitted letter. Check the
    remaining global shuffles, then compare to the joint word law.
    """
    histories = checks = 0
    for a, b in ((1, 1), (1, 2), (3, 1), (2, 3), (3, 2), (3, 4)):
        v = a+b+1
        rows = shuffles(a, b)
        orders = {d: {row for row in rows if row.startswith(d)} for d in ("", "A", "B")}
        # Each recursive step adds one input. The first one is a vacant fill.
        def extend(word, prior):
            nonlocal histories, checks
            choices = ("L",) if not word else ("L", "H")
            for char in choices:
                post = Counter()
                for (row, history, paid), multiplicity in prior.items():
                    side = row[0]
                    memo = history and history[-1][1] == "H"
                    assert not memo or history[-1][0] == side
                    for slot in (range(v) if char == "L" else (0,)):
                        if slot:
                            # Move the old maximum up and insert below it.
                            local_rank = row[1:slot].count(side)
                            new = row[1:slot]+side+row[slot:]
                            event = (side, "L", local_rank)
                        else:
                            new = row
                            event = (side, "H", 0)
                        fee = int(not memo)+int(bool(word) and not slot)
                        post[new, history+(event,), paid+fee] += multiplicity
                by_record = defaultdict(Counter)
                compact = Counter()
                total = sum(post.values())
                fee = 0
                for (row, history, paid), count in post.items():
                    by_record[history, paid][row] += count
                    left = "".join(e for side, e, _ in history if side == "A")
                    right = "".join(e for side, e, _ in history if side == "B")
                    compact[left, right] += count
                    fee += paid*count
                for (hist, _), data in by_record.items():
                    direction = hist[-1][0] if hist[-1][1] == "H" else ""
                    assert data.keys() == orders[direction]
                    assert len(set(data.values())) == 1
                    histories += 1
                longer = word+char
                tests, law = joint(a, b, longer[1:])
                law_by_pair = defaultdict(F)
                for left, right, p in law:
                    law_by_pair[left, right] += p
                assert F(fee, total) == tests
                assert {k: F(t, total) for k, t in compact.items()} == law_by_pair
                checks += 1
                if len(longer) < 4:
                    extend(longer, post)

        extend("", Counter((row, (), 0) for row in rows))
    print(checks, "joint word laws from ranks and slots,", histories,
          "conditional records with uniform shuffles.")


@cache
def explicit_work(v, word):
    if v < 2*B-1:
        return ZERO
    a, b = children(v)
    fee, law = joint(a, b, word)
    return fee+sum(mass*(explicit_work(a, x)+explicit_work(b, y))
                   for x, y, mass in law)


def compare_work():
    # These include both forms of unequal split and a full tree.
    for a, b in ((511, 511), (741, 511), (1023, 512), (1023, 982)):
        for length in range(6):
            for letters in product("LH", repeat=length):
                joint(a, b, "".join(letters))
    count = 0
    for s in range(1, 5):
        for bits in range(1 << s):
            for r in (0, 213, B-1):
                n = B*((1 << s)+bits)+r-1
                assert distances(n, depth_cost=True) == explicit_work(n, "")
                count += 1
    print(count, "costs above the terminals agree with joint word enumeration.")


@cache
def aggregate(d, word, z=0):
    """Terminal prices with flags and high-low interactions. All have L <= 4."""
    if d == 0:
        if z == 1:
            return F(2*word.count("H")+bool(word)+2*word.endswith("L"))
        if z == 2:
            return F(len(word)+word.count("LL")+word.endswith("HH"))
        assert z == 0
        return F(2+bool(word)+word.count("HL")-word.endswith("H")+word.count("L") % 3)
    a = B*(1 << (d-1))-1
    _, law = joint(a, a, word)
    return sum(weight*(aggregate(d-1, x, z)+aggregate(d-1, y, z))
               for x, y, weight in law)


def delta(d, t):
    return aggregate(d, "L"*(t+1))-aggregate(d, "L"*t)


def differences():
    # Work from a finite triangle of words with room for one extra ancestor.
    # At every depth only the previous row and one more entry are needed.
    cap, bound, count = 7, 4, 0
    previous = None
    for d in range(cap):
        xs = [delta(d, t) for t in range(cap+1-d)]
        assert all(abs(x) <= bound for x in xs)
        # Adjacent slopes give both the terminal estimate and the faster tail.
        diff = [abs(y-x) for x, y in zip(xs, xs[1:])]
        for t, a in enumerate(diff):
            assert a <= F(bound, 1 << d)*(2+F(14*d+8*t, 256))
        spread = max(abs(b-xs[0])/i for i, b in enumerate(xs) if i)
        assert spread <= 2*bound*F(3, 4)**d
        if previous is not None:
            r = F(1, B*(1 << d)-1)
            for t, x in enumerate(xs):
                mean = sum(comb(t+1, j)*old[j] for j in range(t+2))/(2 << t)
                assert abs(x-mean) <= 2*bound*(t+2)*r
                if t < len(diff):
                    averaged = sum(comb(t+1, j)*old_diff[j] for j in range(t+2))/(2 << t)
                    assert diff[t] <= averaged/2 + 2*bound*(2*t+5)*r
                count += 1
                if t:
                    p1 = F(t+1, 2 << t)
                    scale = F(t+2, 2)-2*p1
                    assert p1 <= F(1, 2) and scale <= F(3*t, 4)
                    assert abs(mean-(old[0]+old[1])/2) <= scale*previous
            assert spread <= 3*previous/4+10*bound*r
            assert abs(xs[0]-old[0]) <= previous/2+4*bound*r
            factor = F(bound, 1 << (d-1))
            assert abs(xs[0]-old[0]) <= factor*(1 + F(7*(d-1)+2, 256))
            increment = aggregate(d, "")-2*aggregate(d-1, "")
            assert abs(increment-old[0]) <= 2*bound*r
            if d >= 2:
                assert abs(increment-earlier_increment) <= 2*factor*(1 + F(7*(d-2)+4, 256))
            earlier_increment = increment
            center = aggregate(d, "L")/(1 << d)
            earlier = aggregate(d-1, "L")/(1 << (d-1))
            assert abs(center-earlier) <= 3*bound*F(3, 4)**(d-1)/(1 << d)
        assert spread <= bound*(3*F(3, 4)**d-F(1, 1 << d))
        previous, old, old_diff = spread, xs, diff
    print(count, "binomial comparisons with a nonlinear terminal price.")


def finite_tests():
    """Condition on the inventory and integrate the routed words exactly."""
    checked, words = 0, 0
    q, L = F(3, 4), 4
    for s in range(1, 5):
        u = s+1
        slope = [aggregate(u, "L", z)-aggregate(u, "", z) for z in range(3)]
        c = [aggregate(u, "L", z)/(1 << u) for z in range(3)]
        assert max(map(abs, slope)) <= L
        for bits in range(1 << s):
            n = B*((1 << s)+bits)+173-1
            sides, _ = path(n)
            capacities = [1 << d for _, _, d, _, _ in sides]
            total = sum(capacities)
            counts = (total//5, total//2, total-total//5-total//2)
            table = place(counts, capacities)
            charges = ZERO
            later = {"": ONE}
            for (v, _, d, _, _), row in zip(sides, table, strict=True):
                a = B*(1 << d)-1
                incoming, rest = defaultdict(F), defaultdict(F)
                for w, p0 in later.items():
                    _, law = joint(a, v-1-a, w)
                    for left, right, wgt in law:
                        incoming[left] += p0*wgt
                        rest[right] += p0*wgt
                assert sum(incoming.values()) == sum(rest.values()) == 1
                later = rest
                mean = sum(len(w)*t for w, t in incoming.items())
                assert mean <= 3 and sum(len(w)**2*t for w, t in incoming.items()) <= 21
                assert sum(t for w, t in incoming.items() if "H" in w) <= F(1, 1 << d)
                for z, number in enumerate(row):
                    bill = ZERO
                    for w, t in incoming.items():
                        cost = aggregate(d, w, z)
                        gap = cost - (1 << d)*c[z] - slope[z]*(len(w)-1)
                        penalty = 2*L*len(w)*("H" in w)
                        assert abs(gap) <= (15+6*len(w)**2)*L*q**d+penalty
                        words += 1
                        bill += t*cost
                    assert abs(bill-(1 << d)*c[z]-slope[z]*(mean-1)) <= 163*L*q**d
                    charges += number*bill/(1 << d)
            base = sum(counts[z]*c[z] for z in range(3))
            budget = 3*L+4*(163+4*len(counts))*L
            assert abs(charges-base) <= budget
            ordinary = explicit_work(n, "")
            digital = sum(g(F(n+1, 1 << j) % 1) for j in range(1, 9+s+1))
            anchor = (UV(u)[0]+u+2)/(1 << u)
            spread = ordinary+charges+digital-total*anchor-base
            assert abs(spread) <= 24+budget
            test = total*UV(u)[0]+sum(counts[z]*aggregate(u, "", z) for z in range(3))
            shift = total*anchor+base-test/(1 << u)
            for tail in (u+4, u+18):
                assert abs(shift-total*F(tail, 1 << u)) <= L+16
            checked += 1
    print(checked, "finite comparisons to one reference height,", words,
          "word and type prices.")


def branch(x):
    """Coefficients of h on the interior of a linearity interval."""
    if x < F(1, 3):
        return F(1, 6), F(1, 60)-F(1, 18)
    if x < F(1, 2):
        return -F(1, 6), F(1, 60)+F(1, 18)
    if x < F(2, 3):
        return F(1, 24), -F(1, 36)
    return -F(1, 6), F(1, 9)


def certificate():
    """Verify all eight tangent pieces, including both limits at each break."""
    knots = [ZERO, F(1, 6), F(1, 4), F(1, 3), F(1, 2),
             F(2, 3), F(3, 4), F(5, 6), ONE]
    points = [F(1, 6)]*2+[F(1, 3)]*2+[F(2, 3)]*2+[F(3, 4)]*2
    slopes, minima = [], []
    for lo, hi, c in zip(knots[:-1], knots[1:], points, strict=True):
        mid = (lo+hi)/2
        bit = int(2*mid)
        a, b = branch(mid)
        m, t = branch(2*mid-bit)
        slopes.append(1-2/(1+c)**2+a-2*m)
        extrema = []
        for x in (lo, mid, hi):
            tangent = g(c)+(x-c)*(1-2/(1+c)**2)
            # Clearing 1+x gives a quadratic. Three distinct points suffice.
            assert (1+x)*(g(x)-tangent) == 2*(x-c)**2/(1+c)**2
            # The difference below is affine, so it suffices to check the ends.
            slack = tangent-F(17, 20)+a*x+b-m*(2*x-bit)-t
            assert slack >= (F(1, 315) if mid < F(1, 4) or mid >= F(3, 4) else 0)
            extrema.append(slack)
            assert -F(1, 18) <= a*x+b <= F(1, 60)
        minima.append(min(extrema))
    src = Path(__file__).with_name("supplement.tex")
    if src.is_file():
        tex = src.read_text()
        for i in range(0, 8, 2):
            row = [f"[{knots[i]},{knots[i+2]})", points[i], knots[i+1],
                   slopes[i], slopes[i+1], min(minima[i:i+2])]
            assert "&".join(map(str, row)) in tex
    assert g(0*ONE) == 1 and g(F(1, 3))+g(F(2, 3)) == F(17, 10)
    for k in range(1, 100):
        q = (4 << k)//3
        for i in range(k):
            y = F(1+i % 2, 3)
            x = F(q, 1 << (k-i)) % 1
            assert 0 <= y-x < F(1, 1 << (k-i))
    print("Eight supporting lines, the two equality orbits and their dyadic truncations.")


def changes():
    """Check (9), using integer bits independently of the dyadic orbit."""
    def p(x):
        if not x:
            return ZERO
        if x < F(1, 3):
            return F(1, 60)
        if x < F(1, 2):
            return F(1, 60)+(x-F(1, 3))/4
        if x < F(2, 3):
            return (F(2, 3)-x)/10
        return (x-F(2, 3))/8

    def q(x):
        return x-x*x/2 if x < F(1, 2) else (1-x)/2+F(1, 16)

    # On each piece g plus an affine function is convex. The values
    # exactly at a break can differ from the one-sided limits.
    knots = [ZERO, F(1, 6), F(1, 4), F(1, 3), F(1, 2),
             F(2, 3), F(3, 4), F(5, 6), ONE]
    for i, (lo, hi) in enumerate(zip(knots[:-1], knots[1:], strict=True)):
        a = (2*lo+hi)/3
        b = (lo+2*hi)/3
        u = p(a)-p((2*a) % 1)
        v = p(b)-p((2*b) % 1)
        bound = 1-F(3, 20)*(2 <= i <= 5)
        assert max(g(lo)+2*u-v, g(hi)+2*v-u) <= bound
        last = g(hi)+2*v-u
        if hi == F(3, 4):
            assert last == F(17, 20)-F(17, 3360)
        assert g(lo)+p(lo)-p((2*lo) % 1) <= bound

    totals = [ZERO]
    tested = 0
    for k in range(1, 15):
        row = []
        for j in range(1 << k):
            x = F(j, 1 << k)
            y = (2*x) % 1
            diff = int(2*x) != int(2*y)
            assert g(x)+p(x)-p(y) <= 1-F(3, 20)*diff
            assert 1-g(x) <= q(y)-q(x)+F(diff, 2)
            value = g(x)+totals[j % len(totals)]
            row.append(value)
            # Compare adjacent bits, including the trailing zero.
            f = ((j ^ (j << 1)) & ((1 << k)-1)).bit_count()
            assert F(3*f, 20) <= k-value <= F(f, 2)
            assert F(k-f, 315)-F(1, 18) <= value-F(17*k, 20) <= F(3*(k-f), 20)
            tested += 1
        totals = row
        alternating = sum(1 << j for j in range(0, k, 2))
        assert F(17*k, 20)-F(1, 18) <= row[alternating] <= F(17*k, 20)
    print(f"Both bit-change estimates passed on {tested} binary strings.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable the assertions.")
    bias()
    paths()
    assignments()
    exact_routes()
    compare_work()
    differences()
    finite_tests()
    certificate()
    changes()
