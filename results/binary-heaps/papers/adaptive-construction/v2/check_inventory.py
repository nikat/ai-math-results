#!/usr/bin/env python3
"""Derive the input laws for the upper passes directly from the local rules.

Use normalized words through height four. At height five, keep the two
factors of each product component separate until the filters have run.
This file uses only the Python standard library.
"""

from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import permutations, product
from math import comb

if not __debug__:
    raise SystemExit("Run without -O. These checks require assertions.")

TYPES = ("Ddu", "Ddd", "Uuu", "Uud", "Udd")
SCORES = ("Uuu", "Qdu", "Uud", "Qdd", "Udd")


def node(t, a, b):
    return t + (b+a if t == "U" and a < b else a+b)


def children(w):
    i = (len(w)+1)//2
    return w[1:i], w[i:]


def directions(w):
    a, b = children(w)
    if w[0] == "D" or a == b:
        return [(1, a, b)]
    assert w[0] == "U"
    return [(F(1, 2), a, b), (F(1, 2), b, a)]


def pure(w, cost=0):
    return F(cost), {w: F(1)}


def mix(rows, fee=0):
    """A kernel is a mean fee and a normalized output histogram."""
    out = defaultdict(F)
    total = F(fee)
    for p, (c, law) in rows:
        total += p*c
        for w, v in law.items():
            out[w] += p*v
    assert sum(out.values()) == 1 and min(out.values()) >= 0
    return total, {k: v for k, v in out.items() if v}


def follow(kernel, step, fee=0):
    c, law = kernel
    return mix(((p, step(s)) for s, p in law.items()), c + fee)


def lift(kernel, change, fee=0):
    return follow(kernel, lambda w: pure(change(w)), fee)


def regular(w, sibling):
    if w[0] in "gG":
        # G records a free root over a directed skeleton.
        return "Q" + ("d" if w == "g" else "D"+w[1:]) + sibling
    return node("U", w, sibling)


@cache
def visit(w, high, delay=True):
    if w in ("u", "d"):
        if delay and w == "u":
            return pure("u", 2) if high else pure("g", F(3, 2))
        if high:
            return pure("d", 2 + (w == "u"))
        return F(4, 3)+(w == "u"), {"u": F(2, 3), "d": F(1, 3)}
    t, n, m = w[0], 2*len(w)+1, len(w)
    a, b = children(w)
    if t in "UD":
        def send(x, y):
            h = lift(visit(x, True, delay), lambda z: "D"+z+y, 1)
            if high:
                return h
            l = lift(visit(x, False, delay), lambda z: regular(z, y))
            return mix([(F(1, n), h), (F(n-1, n), l)])
        return mix(((p, send(x, y)) for p, x, y in directions(w)), int(t == "U"))
    if t == "Q":
        if high:
            return lift(visit(a, True, n >= 31), lambda z: "Q"+z+b, 1)
        return follow(fill(a, n >= 31),
                      lambda z: mix([(F(1, 2), pure("G"+z+b)),
                                     (F(1, 2), pure("G"+b+z))]), 1+F(1, 2*m))
    assert t in "AB"
    i = int(t == "B")
    h = visit(a, True, delay)
    keep = lambda z: t+z+b
    if high:
        return lift(h, keep, 1+i)
    l = visit(a, False, delay)
    if i:
        d = lift(l, lambda z: "D"+b+z)
    else:
        d = lift(open_low(l, h, m), lambda z: "D"+z+b)
    return mix([(F(n-2, n), d), (F(2, n), lift(h, keep, F(1, 2)+i))])


def open_low(l, h, m):
    return mix([(F(m, m-1), l), (F(-1, m-1), h)])


def fill(w, delay=True):
    c, out = visit(w, False, delay)
    assert all(s[0] not in "Gg" for s in out)
    return c - F(1, 2*len(w)+1), out


def small_shuffles():
    """Check four low kernels directly on seven distinct ranks.

    Omit a dominant root. Use a directed pair p > q and a sibling b > r,s.
    The seventh rank is x, the new key. The rank a can play either the free
    key of a pending child or the winner over the other five old keys.
    """
    total, costs = Counter(), Counter()
    counts = defaultdict(Counter)
    free, orders = defaultdict(Counter), defaultdict(Counter)

    def record(mark, out, fee):
        total[mark] += 1
        counts[mark][out] += 1
        costs[mark] += fee

    for a, p, q, b, r, s, x in permutations(range(7)):
        if not (p > q and b > max(r, s)):
            continue
        filled = max(p, x)
        win = filled > b
        # Q sets a aside. The two comparisons are x against p and the
        # filled root against b. A successful x also meets the old root.
        out = ("Gdu" if win else "Gud") if x > p else "Guu"
        record("Qdu", out, 2 + (x > max(p, b)))
        free[x > p, win][a] += 1

        if a < max(p, b):
            continue
        # Ordinary directed visit. The low return with x > p has exactly
        # the high mark d in the touched child. Preserve physical identity.
        out = "Ddu" if x > a else "Uud" if x > p else "Uuu"
        record("Ddu", out, 1 + (x > p) + (x > a))
        if x < a:
            labels = tuple(sorted((p, q, x)))
            orders[x > p][labels, x > q, r > s] += 1

        if r < s:
            continue
        # Both children are directed. On p < b exchange the roots alone,
        # so the open side has maximum r, and the sibling has maximum b.
        i = int(p < b)
        start = "Bdd" if i else "Add"
        head = r if i else p
        if x < head:
            out, price = ("Ddu" if i else "Dud"), 1
        elif x < b:
            assert i
            out, price = "Ddd", 2
        else:
            out, price = start, 2+i+(x > a)
        record(start, out, price)

    # Given the fill transcript the direction is fair, and even after the
    # direction is known the free key has all seven ranks equally often.
    assert len(free) == 4
    for high in (False, True):
        slots = free[high, False]
        assert slots == free[high, True] and len(slots) == 7 and len(set(slots.values())) == 1
        # After an ordinary low emission all 20 shuffles and all admissible
        # internal orders occur once, including after conditioning on d.
        shuffles = orders[high]
        assert len(shuffles) == 20*2*(1 if high else 2) and set(shuffles.values()) == {1}
    assert total == {"Qdu": 840, "Ddu": 140, "Add": 28, "Bdd": 42}
    for mark, n in total.items():
        law = {out: F(count, n) for out, count in counts[mark].items()}
        assert (F(costs[mark], n), law) == visit(mark, False, False)
    print("All 7! orders give the four low kernels and conditional shuffle laws.")


def code(w):
    i, j = map(TYPES.index, children(w))
    return 25+5*i+j if w[0] == "D" else 5*min(i, j)+max(i, j)


def runs(m):
    """Initial run of untouched keys after deleting the winner in two m-blocks."""
    return tuple((j, comb(2*m-2-j, m-j)) for j in range(m+1))


@cache
def early_saving():
    # On t > u and x < t, project out the partner fifteen. Of the 14 slots
    # below t, precisely j are below b but above the six keys under t.
    weights = runs(7)
    total = sum(n for _, n in weights)
    gain = F(sum(j*n for j, n in weights), 14*total)
    assert total == comb(13, 6) and gain == F(1, 7)-F(1, 14)
    # One comparison is lost when x beats t, the old maximum of all 29.
    saved = F(14, 29)*(F(29, 30)*gain-F(1, 30))
    assert saved == F(1, 58)
    return saved


def held(partner):
    """A held pair, its partner, and both insertions, on the 31-key scale."""
    group = "DUuuUuu"
    h, l = visit(group, True, False), visit(group, False, False)
    # For t > u charge ordinary order, then remove the unconditional saving.
    rows = [(F(14, 30), lift(open_low(l, h, 15), lambda z: "D"+z+partner)),
            (F(14, 29*30), lift(h, lambda z: "A"+z+partner, -1))]
    # For u > t combine the two directed returns into L.
    def insert(p, chosen, other, delay):
        rows.append((p*F(15, 30), lift(visit(chosen, False, delay), lambda z: "D"+other+z)))
        rows.append((p*F(15, 29*30), lift(visit(chosen, True, delay), lambda z: "B"+z+other)))
    expose = code(partner) != 18 and partner[0] == "U"
    if code(partner) == 18:
        insert(1, group, partner, True)
    else:
        for p, a, b in directions(partner):
            j = TYPES.index(a)
            v = "D"+a+b
            if j == 2:
                insert(p, group, v, True)
            else:
                insert(p, v, group, j == 3)
    return follow(mix(rows, 1+F(15, 29)*expose-early_saving()), fill)


def marks(law):
    return tuple(sum((p for s, p in law.items() if s[0] == t), F()) for t in "UDQAB")


def lower():
    c, triple = fill("u", False)
    seven, law = mix((p*q, fill(node("U", a, b), False))
                     for a, p in triple.items() for b, q in triple.items())
    assert c == 2 and seven + 2*c == F(149, 21)
    assert [law[w]*21 for w in TYPES] == [2, 1, 8, 8, 2]
    mixed = min(4*law[TYPES[0]], 4*law[TYPES[3]], F(999*8, 21000))
    count = {(0, 3): mixed}
    for i, w in enumerate(TYPES):
        count[i, i] = (4*law[w] - mixed*(i in (0, 3)))/2
    assert [v*21000 for v in count.values()] == [7992, 4, 2000, 16000, 12004, 4000]
    demand = count.pop((2, 2))
    assert demand == F(16, 21) < 1
    fee, ready = 4*(seven+2*c)+2, defaultdict(F)
    for (i, j), mass in count.items():
        for a, b in ((i, j), (j, i)):
            c, fifteen = fill("D"+TYPES[a]+TYPES[b], False)
            fee += mass*c/2
            for s, p in fifteen.items():
                ready[s] += mass*p/2
    assert fee == F(304, 9) and sum(ready.values()) == F(26, 21)
    assert {code(s): p for s, p in ready.items() if code(s) in (13, 18)} == {
        13: F(9998, 39375), 18: F(3667, 13125)}
    rows = []
    for w in sorted(ready, key=lambda s: (code(s) == 13, code(s) == 18, code(s))):
        take = min(demand, ready[w])
        if take:
            rows.append((take, held(w)))
            demand -= take
            ready[w] -= take
    rest = {code(s): (s, p) for s, p in ready.items() if p}
    assert not demand and set(rest) == {13, 18}
    (a, x), (b, y) = rest[13], rest[18]
    assert (x, y) == (F(9998, 39375), F(8752, 39375))
    rows.extend([(y, fill(node("U", a, b))), ((x-y)/2, fill(node("U", a, a)))])
    cost, law = mix(rows, fee)
    assert cost == F(8679843293, 212388750)
    assert marks(law) == (F(614, 651), F(77, 1395), 0, F(32, 40455), F(16, 18879))
    return cost, law


def right(w):
    return w.startswith(("DDDd", "ADDd", "BDDd"))


def score(w):
    if len(w) == 3:
        return SCORES.index(w) if w in SCORES else 10
    if w[0] != "U":
        return 10
    return min(10, sum(score(t) for t in children(w)))


def signature(w):
    """Tests on one 31-key draw, including possible later exposures."""
    five = sum((p for p, a, _ in directions(w) if score(a) <= 7), F()) if w[0] in "UD" else 0
    left = (int(w[0] == "U" and w[1] == w[8] == "U"),
            int(w[0] == "U" and (w[1] != "U" or w[8] != "U")))
    hi = visit(w, True)[1]
    lost = tuple(sum((p for s, p in hi.items() if s.startswith(t)), F())
                 for t in ("DDDu", "DDDd"))
    return right(w), score(w), five, left + lost


def summarize(law):
    out = defaultdict(F)
    for w, p in law.items():
        out[signature(w)] += p
    return out


def boundary():
    """Mix only after taking products within each formation component."""
    cost, law = lower()
    def group(predicate):
        mass = sum(p for w, p in law.items() if predicate(w))
        return mass, {w: p/mass for w, p in law.items() if predicate(w)}
    x, left = group(lambda w: w.startswith("DUUuuUuu"))
    y, other = group(right)
    assert (x, y) == (F(64, 9765), F(2, 315))
    assert left.keys().isdisjoint(other)
    residual = {w: (p-y*left.get(w, 0))/(1-2*y) for w, p in law.items() if w not in other}
    assert sum(residual.values()) == 1 and sum(residual[w] for w in left) == F(2, 9641)

    # A designated left win gives only D or guarded marks.
    guarded, states = mix((p*q*r, fill(t+(a+b if t == "A" else b+a)))
                          for a, p in left.items() for b, q in other.items()
                          for t, r in (("A", F(30, 61)), ("B", F(31, 61))))
    assert all(w[0] in "DAB" and not w.startswith("DDDD") for w in states)
    mass = tuple(y*p for p in marks(states))
    fee = 2*cost + 1 + y*(1+guarded)
    X = Y = Z = T = first = F()
    classes = [F() for _ in range(4)]
    # Ordinary pairs oriented by the comparison, then a designated right win.
    for weight, touched, untouched in ((1-2*y, residual, residual), (y, other, left)):
        h, high = mix((p, visit(w, True)) for w, p in touched.items())
        l, low = mix((p, visit(w, False)) for w, p in touched.items())
        assert all(w[0] != "G" for w in low)
        fee += weight*(h+62*l)/63
        mass = (mass[0]+weight*62/63, mass[1]+weight/63, *mass[2:])
        Y += weight/63 * sum(p for w, p in high.items() if w.startswith("DDD"))
        for ((r, s, u, a), p), ((t, d, v, b), q) in product(
                summarize(low).items(), summarize(untouched).items()):
            amount = weight*62/63 * p*q
            if r or t:
                first += amount*(r*v+t*u)/2
                continue
            T += amount
            if s+d <= 9:
                X += amount*(s+d <= 8)
                Z += amount*(s+d == 9)
                continue
            for j in range(4):
                classes[j] += amount*(a[j]+b[j])/2
    assert mass == (F(19406, 19845), F(29, 1323), 0, F(8, 80703), F(124, 1210545))
    assert fee == F(10169638651601, 116601423750)
    assert first == F(5277102221, 1482773748750)
    assert (X, Y, Z, T) == (F(2176245913784, 141846978515625), F(379, 29295),
                            F(15877277258732, 1390100389453125), F(198292, 205065))
    a, b, c, d = (p/(T-X-Z) for p in classes)
    assert (a, b) == (F(4948879257710299, 6534914496743424),
                      F(1338738927314375, 6534914496743424))
    assert (c, d) == (F(135655896545568499, 313675895843684352),
                      F(100268871614816837, 313675895843684352))
    return fee, first, (X, Y, Z, T), (a, b), (c, d)


if __name__ == "__main__":
    small_shuffles()
    fee, first, masses, left, right_classes = boundary()
    print("Formation cost per 63-key output", fee)
    print("X, Y, Z, T", *masses)
    print("First-visit selection at height five", first)
    print("Left and right classes at height six", *left, *right_classes)
