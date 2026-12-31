"""Exact visit prices for the second edition, from the kernels of Sections 3–4.

Each 63-key source is a mixture of products of 31-key laws. At height four
we tabulate single-state observations, then apply the low transition to
those columns. Larger blocks require only the three price increments.
There are no data files or floating-point operations in this calculation.
"""

from collections import defaultdict
from fractions import Fraction as F
from functools import cache
from math import comb, lcm

from check_inventory import children, directions, fill, lower, mix, open_low, right, score, visit


def normalized(weights):
    mass = sum(weights.values())
    return mass, tuple(sorted((w, p/mass) for w, p in weights.items() if p))


def split(law, classify):
    parts = defaultdict(dict)
    for w, p in law:
        parts[classify(w)][w] = p
    for tag, part in parts.items():
        yield tag, *normalized(part)


def select(law, test):
    return normalized({w: p for w, p in law if test(w)})


def moved(law, high):
    return mix((p, visit(w, high)) for w, p in law)[1]


def successful(law):
    """Winning 31-key side after the height-five exposure and filter."""
    out = defaultdict(F)
    for w, p in law:
        if w[0] in "UD":
            for q, a, b in directions(w):
                if score(a) <= 7:
                    out["D"+a+b] += p*q
    return normalized(out)


def sources():
    """Child laws of the base, two height-five controls, and ten upper sources.

    In a B component the open group is the second physical child. Store
    that physical order here, as in the equations for E_1 in the paper.
    """
    _, raw = lower()
    law = tuple(raw.items())
    x, left = select(law, lambda w: w.startswith("DUUuuUuu"))
    y, other = select(law, right)
    chosen = dict(left)
    mass, residual = normalized({w: p-y*chosen.get(w, 0) for w, p in law if not right(w)})
    assert mass == 1-2*y and x > y
    groups = defaultdict(list)

    def add(label, p, t, a, b):
        if p:
            assert a and b and p > 0
            groups[label].append((p, t, a, b))

    # A guarded left win. The interior of the right open side is conditioned
    # in the B case. The two directed branches there combine into one low.
    a, b = left, other
    ha, hb = moved(a, True), moved(b, True)
    la, lb = moved(a, False), moved(b, False)
    ka = open_low((0, la), (0, ha), 31)[1]
    p0, p1 = y*F(30, 61), y*F(31, 61)
    add("Base", p0*61/63, "D", tuple(ka.items()), b)
    add("Base", p1*61/63, "D", a, tuple(lb.items()))
    add("Base", p0*2/63, "A", tuple(ha.items()), b)
    add("Base", p1*2/63, "B", a, tuple(hb.items()))

    def left_class(w):
        return 2 if w[0] != "U" else int(w[1] != "U" or w[8] != "U")

    def right_class(w):
        return 0 if w.startswith("DDDu") else 1 if w.startswith("DDDd") else 2

    # Ordinary pairs oriented by the comparison, then a designated right win.
    for weight, a, b in ((mass, residual, residual), (y, other, left)):
        hi = tuple(moved(a, True).items())
        lo = tuple(moved(a, False).items())
        add("Base", weight/63, "D", hi, b)
        add("Base", weight*62/63, "U", lo, b)
        q, v = select(hi, lambda w: w.startswith("DDD"))
        add("Y", weight*q/63, "D", v, b)
        for win, lose in ((lo, b), (b, lo)):
            r = weight*31/63
            q, w = successful(win)
            h, v = select(lose, right)
            add("Before", r*q*h, "D", w, v)
            add("After", r*q*h*F(30, 61), "A", w, v)
            add("After", r*q*h*F(31, 61), "B", w, v)
            q, w = select(win, lambda s: not right(s))
            h, v = select(lose, lambda s: not right(s))
            add("T", r*q*h, "U", w, v)
            for i, g, first in split(w, score):
                for name, test in (("X", lambda j: i+j <= 8), ("Z", lambda j: i+j == 9),
                                   ("W", lambda j: i+j > 9)):
                    f, second = select(v, lambda s: test(score(s)))
                    amount = r*q*h*g*f
                    if not amount:
                        continue
                    add(name, amount, "U", first, second)
                    if name == "X":
                        add("Exposed", amount, "D", first, second)
                    if name == "W":
                        for j, rate, side in split(first, left_class):
                            if j < 2:
                                add("L"+str(j), amount*rate, "D", side, second)
                        for j, rate, side in split(tuple(moved(first, True).items()), right_class):
                            if j < 2:
                                add("R"+str(j), amount*rate, "D", side, second)
    return groups


@cache
def finish(w):
    """Completion of a regular 31-key state or one of its descendants."""
    if len(w) == 1:
        return F()
    a, b = children(w)
    if w[0] != "Q":
        return finish(a) + finish(b)
    c, out = fill(a, len(w) >= 15)
    return c + sum(p*finish(z) for z, p in out.items()) + finish(b)


@cache
def high_pair(w):
    c, out = visit(w, True)
    return (c + sum(p*finish(z) for z, p in out.items()) - finish(w),
            sum(p*visit(z, True)[0] for z, p in out.items()))


@cache
def clear(w):
    """Vacant fill and completion, and the two high increments after the fill."""
    assert w.startswith("D")
    c, out = fill(w)
    return (c + sum(p*finish(z) for z, p in out.items()),
            sum(p*high_pair(z)[0] for z, p in out.items()),
            sum(p*high_pair(z)[1] for z, p in out.items()))


def initial_columns(w):
    """The triple plus the probability of G and two terms for its adjustment."""
    y, z = high_pair(w)
    c, out = visit(w, False)
    x = c - finish(w)
    a = b = F()
    pending = w.startswith("Q")
    for s, p in out.items():
        assert s.startswith("G") == pending
        if pending:
            k = "D"+s[1:]
            f, u, v = clear(k)
            x += p*f
            a += p*(high_pair(k)[1]-1-u/2)
            b += p*(high_pair(k)[1]-v/2)
        else:
            x += p*finish(s)
    return x, y, z, F(pending), a, b


def dot(row, table):
    """Integer sparse matrix product for six columns."""
    a = b = c = e = f = g = 0
    for j, w in row:
        r, s, t, x, y, z = table[j]
        a += r*w
        b += s*w
        c += t*w
        e += x*w
        f += y*w
        g += z*w
    return a, b, c, e, f, g


def audit_high_visits(names):
    """Verify the erasure identity for every reachable 31-key table row.

    Compare output laws too, including G returns, so the suffix is arbitrary.
    """
    for w in names:
        c, out = visit(w, False)
        h, after = visit(w, True)
        assert all(visit(s, True)[1] == {s: 1} for s in after)
        cost, law = mix((p, visit(s, False)) for s, p in after.items())
        assert out == law and h+cost == c+high_pair(w)[1]
    print("Verified high-visit erasure on every row of the 31-key transition.")


def audit_pending(names):
    """Direct two-child checks of the Q correction, with full final refill."""
    pending = [w for w in names if w.startswith("Q")]
    for w in (pending[0], pending[len(pending)//2], pending[-1]):
        for g in visit(w, False)[1]:
            skeleton = "D"+g[1:]
            for initial in ("U", "D"):
                sibling = next(s for s in names if s.startswith(initial))
                state = "Q"+skeleton+sibling
                c, out = visit(state, False)
                direct = mix(((p, fill("D"+t[1:])) for t, p in out.items()), c)
                fee, cleared = fill(skeleton)
                prepaid = mix(((p, visit("U"+s+sibling, False)) for s, p in cleared.items()),
                              fee+F(1, 62)-F(1, 63))
                assert direct == prepaid
                y, z = high_pair(state)
                assert y == z == 1+high_pair(skeleton)[1]
    print("Pending examples agree in both price and normalized output law.")


def single_block(laws, depth):
    """Iterate the 31-key low visit with immediate settlement of a G."""
    names, ids = [], {}

    def index(w):
        if w not in ids:
            ids[w] = len(names)
            names.append(w)
        return ids[w]

    def encode(items, d):
        return [(key, p.numerator*(d//p.denominator)) for key, p in items]

    samples = {}
    for law in laws:
        d = lcm(*(p.denominator for _, p in law))
        samples[law] = d, encode(((index(w), p) for w, p in law), d)

    # The loop traverses a growing list until it is closed under both steps.
    # For a G return the intermediate state describes its directed skeleton.
    rows, d = [], 1
    for w in names:
        out = visit(w, False)[1]
        links = [(index("D"+s[1:] if s.startswith("G") else s), p) for s, p in out.items()]
        d = lcm(d, *(p.denominator for _, p in links))
        rows.append(links)
    rows = [encode(row, d) for row in rows]
    assert all(sum(p for _, p in row) == d for row in rows)
    audit_high_visits(names)
    audit_pending(names)
    obs = [initial_columns(w) for w in names]
    scale = lcm(*(p.denominator for values in obs for p in values))
    data = [tuple(p.numerator*(scale//p.denominator) for p in v) for v in obs]
    del obs
    print(f"Low transition on {len(rows)} states with {sum(map(len, rows))} entries.", flush=True)
    computed = defaultdict(list)
    for i in range(depth):
        for law, (denom, sample) in samples.items():
            values = tuple(F(v, scale*denom) for v in dot(sample, data))
            computed[law].append(values)
        if i+1 < depth:
            # A Q makes two low steps. The second starts at a directed
            # skeleton, so it cannot emit another G. The one-test saving
            # on a vacant fill was already counted in initial_columns.
            tmp = [dot(row, data) for row in rows]
            data = [dot(row, tmp) if w[0] == "Q" else tuple(n*d for n in a)
                    for w, row, a in zip(names, rows, tmp, strict=True)]
            scale *= d*d
    return {law: tuple(values) for law, values in computed.items()}


def linear(*terms):
    """A linear combination of vectors of the same length."""
    return tuple(sum(p*x for (p, _), x in zip(terms, column, strict=True))
                 for column in zip(*(v for _, v in terms), strict=True))


def average(*terms):
    """Combine price lists entrywise, through their common length."""
    return tuple(linear(*[(p, v[i]) for p, v in terms])
                 for i in range(min(len(v) for _, v in terms)))


def add(a, b):
    return tuple(x+y for x, y in zip(a, b, strict=True))


def scale(p, a):
    return tuple(p*x for x in a)


def steady(a):
    x, y, z = a[:3]
    # A preceding H leaves the output of a low call unchanged, including G.
    return x-y+z, z, z, *a[3:]


def high(v):
    return (steady(v[0]),) + v[1:]


def expose(v):
    return (add(v[0], (-1, -1, 0)),) + v[1:]


def d0(a, r):
    x, y, z = a[:3]
    return (1-r)*x+r*(1+y), 1+y, 1+z


def adjustment(a, b):
    """Replace U by Q on the 63-key pending event, before the next letter."""
    if len(a) == 3:
        return 0, 0, 0
    g, u, v = a[3:]
    return g/(62*63), u-g*b[1]/2, v-g*b[2]/2


def u0(a, b, r):
    return add((1, 1, 0), scale(F(1, 2), add(d0(a, r), d0(b, r))))


def u1(a, b, next_a, next_b, r):
    up = add(steady(d0(a, r)), steady(d0(b, r)))
    down = add(add(u0(next_a, b, r), u0(a, next_b, r)),
               add(adjustment(a, b), adjustment(b, a)))
    return add(scale(r/2, up), scale((1-r)/2, down))


def integers(rows):
    """Clear denominators in a finite list of rational vectors."""
    d = lcm(*(v.denominator for row in rows for v in row))
    return d, [tuple(v.numerator*(d//v.denominator) for v in row) for row in rows]


@cache
def unknown(a, b, r):
    """Price a U using the recursion for i >= 1
    U_(i+1)(a,b) = r U_i(a,b) + (1-r)/2 (U_i(La,b) + U_i(a,Lb)).
    After the first low, choose how many of the next lows shift one
    child, then how many of those shifts fall on side a.
    """
    depth = min(len(a), len(b))
    if not depth:
        return ()
    out = [u0(a[0], b[0], r)]
    m, n = (r.denominator-1)//2, r.denominator
    assert r == F(1, 2*m+1)
    # For fixed s the shifts j and s-j have the same weights. Thus all
    # terms involving just one side can use index j on both sides.
    d, diag = integers([u1(a[j], b[j], a[j+1], b[j+1], r) for j in range(depth-1)])
    pending = len(a[0]) == 6
    assert pending == (len(b[0]) == 6)
    if pending:
        # Only the Q adjustment has mixed terms. Its coefficient on
        # g_a y_b + g_b y_a (and likewise z) is -(1-r)/4.
        e, ca = integers([v[1:4] for v in a[:depth-1]])
        f, cb = integers([v[1:4] for v in b[:depth-1]])
        p = (1-r)/(4*e*f)
        den = lcm(d, p.denominator)
        q = p.numerator*(den//p.denominator)
    else:
        den = d
    work = []
    for s in range(depth-1):
        weights = [comb(s, j) for j in range(s+1)]
        x, y, z = scale(den//d, linear(*zip(weights, diag[:s+1], strict=True)))
        if pending:
            # Combine j and k = s-j. Replacing the two diagonal
            # products by the crossed ones adds a product of differences.
            for j in range((s+1)//2):
                k = s-j
                ga = q*weights[j]*(ca[j][2]-ca[k][2])
                gb = q*weights[j]*(cb[j][2]-cb[k][2])
                y += ga*(cb[j][0]-cb[k][0]) + gb*(ca[j][0]-ca[k][0])
                z += ga*(cb[j][1]-cb[k][1]) + gb*(ca[j][1]-ca[k][1])
        if s <= 4:
            # Direct evaluation at all short pairs, including odd s.
            both = [u1(a[j], b[s-j], a[j+1], b[s-j+1], r) for j in range(s+1)]
            assert (x, y, z) == scale(den, linear(*zip(weights, both, strict=True)))
        work.append(scale(m**s, (x, y, z)))
        num = linear(*zip(weights, work, strict=True))
        out.append(tuple(F(t, den*n**s) for t in num))
    return tuple(out)


def recurrence(start, p, following, extra=(0, 0, 0)):
    out = [start]
    for i, v in enumerate(following):
        a = out[-1] if i else steady(start)
        b = v if i else add(v, extra)
        out.append(add(scale(p, a), scale(1-p, b)))
    return tuple(out)


def directed(a, b, r):
    return recurrence(d0(a[0], r), r, unknown(a[1:], b, r), adjustment(a[0], b[0]))


def guard(a, b, r, side):
    m = (r.denominator-1)//2
    opened = (a, b)[side]
    x, y, z = opened[0][:3]
    d = x if side else (m*x-y)/(m-1)
    start = (1-2*r)*d+2*r*(y+F(1, 2)+side), y+1+side, z+1+side
    if side:
        following = directed(a[:-1], b[1:], r)
    else:
        loss = average((F(m, m-1), a[1:]), (F(-1, m-1), high(a)[:-1]))
        following = directed(loss, b[:-1], r)
    return recurrence(start, 2*r, following)


@cache
def change(k, a, b):
    """The price difference on an accepted test, excluding the test itself."""
    m = 2**k-1
    r = F(1, 2*m+1)
    return average((F(m-1, 2*m-1), guard(a, b, r, 0)),
                   (F(m, 2*m-1), guard(a, b, r, 1)), (-1, directed(a, b, r)))


def profiles(depth):
    """Return the empty-word charges, increment lists and population masses."""
    groups = sources()
    laws = dict.fromkeys(x for rows in groups.values() for _, _, a, b in rows for x in (a, b))
    data = single_block(laws, depth)
    done, empty, lists, masses = {}, {}, {}, {}
    r = F(1, 63)
    for name, components in groups.items():
        parts = []
        empty[name] = F()
        masses[name] = sum(p for p, *_ in components)
        for p, t, a, b in components:
            key = (t, a, b)
            if key not in done:
                x, y = data[a], data[b]
                if t == "D":
                    done[key] = directed(x, y, r)
                elif t == "U":
                    done[key] = unknown(x, y, r)
                else:
                    assert t in "AB"
                    done[key] = guard(x, y, r, int(t == "B"))
            parts.append((p/masses[name], done[key]))
            empty[name] += p*sum(q*finish(w) for law in (a, b) for w, q in law)/masses[name]
        lists[name] = average(*parts)
        assert len(lists[name]) == depth
    return empty, lists, masses


def quote(empty, values, word):
    """Evaluate one explicit word from its low counts and last letter."""
    total = empty
    i = 0
    for j, c in enumerate(word):
        x, y, z = values[i]
        if c == "H":
            total += y if j == len(word)-1 else z
        else:
            assert c == "L"
            total += x
            i += 1
    return total
