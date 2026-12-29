"""Closed critical components of size one or two, after expectation pruning."""
from itertools import permutations

from eraser import decide as eraser_decide


def _accumulates(table, c, start):
    """The projected token graph from start is known to be finite."""
    queue = [start]
    seen = {start}
    arcs = {}
    emits = []
    for w in queue:
        arcs[w] = []
        for x in (0, 1):
            # Each omitted c token is the even-length block cc, with zero flip.
            stripe = ''.join(table[k] for k in w)[x::2]
            child = stripe.replace(c, '')
            if child not in seen:
                seen.add(child)
                queue.append(child)
            arcs[w].append(child)
            if c in stripe:
                emits.append((w, child))

    # A positive edge contributes unboundedly iff its endpoint can return.
    for source, end in emits:
        pending, visited = [end], {end}
        for z in pending:
            if z == source:
                return True
            for child in arcs[z]:
                if child not in visited:
                    pending.append(child)
                    visited.add(child)
    return False


def _double_sink(table, c):
    projected = dict(table)
    projected[c] = ''
    k = eraser_decide(projected)[0]
    if k == 'II':
        return k
    if k == 'III' and any(set(w) == {c} and len(w) % 2 for w in table.values()):
        return k
    # Every active index must now be bounded after projection.
    kept = {a: w for a, w in projected.items()
            if a == c or not _accumulates(table, c, a)}
    assert all(set(w) <= kept.keys() for w in kept.values())
    return eraser_decide(kept)[0]


def closed(table):
    """Return a spectrum, or None when no proper critical component is closed.

    Precondition: three letters, no empty rule, already expectation-pruned.
    """
    for c in table:
        if table[c] == c+c:
            return _double_sink(table, c)
    for a, b, c in permutations(table):
        x, y, w = table[a], table[b], table[c]
        if c in x+y or b not in x or a not in y:
            continue
        if len(x) == len(y) == 2:
            return 'III' if c not in w and len(w) % 2 else 'II'
        if x == b and y == a*4:
            extra = c not in w and any(w[i::2].count(a) % 2 for i in (0, 1))
            return 'V' if extra else 'III'
        if y == a and x.count(a) == 1 and x.count(b) == 2:
            if c in w or len(w) % 2:
                return 'I'
            stride = 2 if x == b+a+b else 1
            equal = all(w[i::2*stride].count(b) == w[i+stride::2*stride].count(b)
                        for i in range(stride))
            return 'II' if equal else 'I'
    return None
