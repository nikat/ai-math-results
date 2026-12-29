"""Decide the bounded XOR spectrum on up to three letters with an eraser."""
from functools import lru_cache
import json
import sys

from recognizer import classify, reduce_table
from sandwich import compose, shift, window

# Masks for the suffix space, low bit first. Every eraser gives the free first bit.
SUFFIX = {
    'II': {0}, 'III': {0, 1}, 'IV': {0, 15},
    'V': {0, 1, 2, 3}, 'VI': {0, 1, 14, 15}, 'VII': {0, 5, 10, 15},
}
TYPES = ((1, 1, 1, 1), (1, 1, 2, 0), (1, 2, 1, 0),
         (0, 1, 4, 0), (0, 2, 2, 0))


def profile(x, y):
    """Canonical rule strings use A and B for the two indices and E for erasure."""
    def row(w):
        return (len(w) % 2, w[::2].replace('E', ''), w[1::2].replace('E', ''))
    return row(x), row(y)


def step(rows, w, bit):
    """Process one input through the product indexed by w. Return section and output."""
    out = []
    for k in w:
        r, left, right = rows[k == 'B']
        out.append(right if bit else left)
        bit ^= r
    return ''.join(out), bit


def upper(rows):
    """All four-bit translations in the generated group that can continue forever."""
    h = {'A': (0,), 'B': (0,)}
    for n in range(4):
        unit = tuple(range(1 << n))

        def action(w):
            f = unit
            for k in w:
                f = compose(f, h[k])
            return f

        h = {k: tuple(i for a, b in zip(action(l), action(u))
                      for i in (2*a + r, 2*b + 1-r))
             for k, (r, l, u) in zip('AB', rows)}
    unit = tuple(range(16))
    queue = [unit]
    seen = {unit}
    for f in queue:
        for g in h.values():
            z = compose(f, g)
            if z not in seen:
                seen.add(z)
                queue.append(z)
    masks = {v for v in unit if tuple(k ^ v for k in unit) in seen}
    while True:
        viable = {v for v in masks if v//2 in masks or v//2+8 in masks}
        if viable == masks:
            return masks
        masks = viable


def proves(rows, w, v):
    """Check a candidate action by closing pairs. A cutoff gives no conclusion."""
    queue = [(w, v)]
    seen = set(queue)
    for z, u in queue:
        if len(z) > 100 or len(seen) > 256:
            return False
        for i in range(2):
            a, b = step(rows, z, i)
            if (b ^ i) != (u & 1):
                return False
            item = (a, shift(u))
            if item not in seen:
                seen.add(item)
                queue.append(item)
    return True


def preserves_tail(rows):
    """Test all reachable sections on a constant ray, including compound sections."""
    states = ['A', 'B']
    seen = set(states)
    for z in states:
        if len(z) > 100 or len(states) > 256:
            return False
        for c in (0, 1):
            y, _ = step(rows, z, c)
            if y not in seen:
                seen.add(y)
                states.append(y)
    for c in (0, 1):
        good = True
        for z in states:
            orbit = {}
            bits = []
            while z not in orbit:
                orbit[z] = len(bits)
                z, bit = step(rows, z, c)
                bits.append(bit)
            if any(b != c for b in bits[orbit[z]:]):
                good = False
                break
        if good:
            return True
    return False


def growing(rows):
    """Match the explicit growth proofs in Eraser.md, including their symmetries."""
    (r, l, u), (t, v, z) = rows
    a, b = sorted([l, u]), sorted([v, z])
    if (r, t) == (0, 1) and a == ['', 'BB'] and b in (['', 'AA'], ['A', 'A']):
        return 'double pair'
    if (r, t) == (1, 0) and b == ['', 'AA'] and a in (['', 'BB'], ['B', 'B']):
        return 'double pair'
    if a == ['', 'B']:
        if (r, t) == (1, 0) and b == ['', 'AAAA']:
            return 'four copies'
        if (r, t) == (0, 1) and b in (['', 'AAAA'], ['AA', 'AA']):
            return 'four copies'
    if (r, t) == (1, 1):
        if a == ['', 'AB'] or a == ['', 'BA']:
            if a == b and bool(l) != bool(v):
                return 'identical pairs'
            if b == ['', 'AA'] and bool(l) != bool(v):
                return 'mixed pairs'
        if a == ['A', 'B'] and b == ['', 'AA'] and ((l == 'B') == bool(v)):
            return 'alternating powers'
    if (r, t) == (0, 1) and b == ['', 'A']:
        if a in (['', 'ABB'], ['', 'BBA']):
            return 'two blocks'
        if (l, u, v, z) in (('AB', 'B', '', 'A'), ('B', 'AB', 'A', ''),
                             ('BA', 'B', 'A', ''), ('B', 'BA', '', 'A')):
            return 'three-bit growth'
    return None


@lru_cache(maxsize=None)
def coupled(rows):
    """Exact answer and proof route for an irreducible critical profile."""
    masks = upper(rows)
    if masks == {0}:
        return 'II', 'four-bit exclusion'
    p, q = rows
    if p[0] != q[0] and sorted(p[1:]) == sorted(q[1:]) == ['A', 'B']:
        return 'II', 'affine'
    reason = growing(rows)
    if reason:
        return 'II', reason
    if masks == {0, 15} and preserves_tail(rows):
        return 'II', 'constant tail'
    label = next(k for k in SUFFIX if SUFFIX[k] == masks)
    attained = {0}
    for w in ('A', 'B', 'AA', 'AB', 'BA', 'BB', 'AABAAABAB'):
        # Recover the first five bits of a possible translation on zero input.
        z = w
        v = 0
        for j in range(5):
            z, bit = step(rows, z, 0)
            v |= bit << j
        if (v & 15) in attained or (v & 15) not in masks:
            continue
        if window(shift(v), 4) in masks and proves(rows, w, v):
            attained |= {x ^ (v & 15) for x in attained}
        if attained == masks:
            return label, 'closed products'
    raise AssertionError((rows, masks, attained))


def isolated(w, k):
    """Spectrum on a single index and the eraser."""
    if not len(w) % 2 or w.count(k) == 1:
        return 'II'
    if w.count(k) == 0 or w[::2].count(k) != 1:
        return 'III'
    return 'IV'


def triangular(x, y):
    """Canonical A feeds B. B never produces A. At least one diagonal is two."""
    r, t = len(x) % 2, len(y) % 2
    n, b = x.count('A'), y.count('B')
    m_total = x.count('B')
    if not m_total:
        spaces = {isolated(x, 'A'), isolated(y, 'B')} - {'II'}
        return 'VI' if len(spaces) == 2 else next(iter(spaces), 'II')
    stripes = [x[j::2].replace('E', '') for j in (0, 1)]
    if b == 2:
        split = y[::2].count('B') == 1
        if not t and not split:
            return 'II'  # Unbounded B, hence unbounded A.
        low = isolated(y, 'B')
        if n == 1:
            return low
        if not t:
            return 'III' if r else 'II'
        c, d = (len(w) % 2 for w in stripes)
        if split:
            return 'IV' if c == d == r else 'VI'
        return 'V' if c or d else 'III'

    # A is critical. If B copies itself once, c is its active stripe.
    c = y.index('B') % 2 if b else 0
    if b and t:
        # Conjugate by bitwise complement if necessary, so h_B adds one.
        if c == 0:
            stripes.reverse()
    if stripes[0].count('A') == 1:
        left = [w.index('A') for w in stripes]
        right = [len(w) - i - 1 for w, i in zip(stripes, left)]
        if b and t:
            num = (-1)**r + 2 * (right[1] - right[0])
            den = 1 + 2 * (left[0] - left[1])
            return 'IV' if num == -den else 'II'
        if b:
            return 'IV' if r and left[c] == right[c ^ r] == 0 else 'II'
        if not t:
            return 'IV' if r else 'II'
        if m_total % 2:
            return 'III'
        return 'VI' if (left[0] + right[0] + r) % 2 else 'III'

    z = int('A' in stripes[1])
    l, m, u = map(len, stripes[z].split('A'))
    v = len(stripes[1-z])
    if b and t:
        d = m - (2*l - z) - (2*u + (z ^ r))
        e = l + u + v
        return 'III' if d % 2 and abs(d + 3*e) == 1 else 'II'
    if b:
        return 'III' if r and l + u + v == 0 else 'II'
    if not t:
        return 'III' if r else 'II'
    if m % 2 == r and (l + m + u) % 2 == 0:
        return 'III'  # A unbounded, B supplies the pulse.
    if m_total % 2 == 0:
        return 'V' if v % 2 else 'III'
    return 'V' if m % 2 == r else 'VI'


def decide(table):
    """Return (class, proof route). Keys must be single characters."""
    if not isinstance(table, dict) or '' not in table.values():
        raise ValueError('expected a table with an eraser')
    early = classify(table)
    if early != '?':
        return early, 'structural'
    p, _ = reduce_table(table)
    e = next(k for k in p if not p[k])
    a, b = [k for k in p if k != e]
    if a in p[b] and (b not in p[a] or p[a].count(a) < p[b].count(b)
                      or (p[a].count(a) == p[b].count(b) and
                          p[a].count(b) > p[b].count(a))):
        a, b = b, a
    trans = str.maketrans(a + b + e, 'ABE')
    x, y = p[a].translate(trans), p[b].translate(trans)
    if 'A' in y:
        return coupled(profile(x, y))
    return triangular(x, y), 'triangular'


if __name__ == '__main__':
    print(decide(json.loads(sys.argv[1])))
