"""Direct recognition and optimal programs for the eight-mask classes.

The class and the first three bits specify an infinite mask uniquely.
A table in I–IV gives None. See ClockSpectra.md §12.
"""
from primitive import IDENTITY, bounded_letters, local_laws, multiply, validate_table

LABELS = {(0, 0): 'V', (1, 0): 'VI', (0, 1): 'VII'}


def interleave(longer, shorter):
    return ''.join(x+y for x, y in zip(longer, shorter)) + longer[len(shorter):]


def powers(tokens):
    """Represent each attainable signature at exact index lengths 0 through 5."""
    current = {IDENTITY: ''}
    yield current
    for _ in range(5):
        following = {}
        for q, w in current.items():
            for i, p in tokens.items():
                following.setdefault(multiply(q, p), w+i)
        yield following
        current = following


def shortest(tokens):
    words = {}
    levels = list(powers(tokens))
    for current, following in zip(levels, levels[1:]):
        for q, w in current.items():
            a, b, c = q
            if b:
                continue
            pair = str(a) + str(c)
            words.setdefault('0'+pair, interleave(w, w))
            if q in following:
                words.setdefault('1'+pair, interleave(following[q], w))
    return words


def recognize(P):
    """Return (class, token signatures) for V, VI or VII, or None."""
    if len(P) > 3:
        raise ValueError('expected at most three letters')
    tokens, laws = local_laws(P)
    if len(tokens) < 3:
        return None
    marked = any(b for a, b, c in tokens.values())
    if len({(a, b if marked else c) for a, b, c in tokens.values()}) < 3:
        return None
    for law in sorted(laws):
        _, kappa, rho = law
        if (kappa, rho) in LABELS:
            if bounded_letters(P, tokens, *law) != P.keys():
                return None
            return LABELS[kappa, rho], tokens
    return None


def programs(P):
    """Return (class, optimal words by three-bit prefix) for V, VI or VII."""
    result = recognize(P)
    if result is None:
        return None
    label, tokens = result
    return label, shortest(tokens)


def maximal(P):
    """Return the label and eight minimum lengths, or None for I–IV."""
    result = programs(P)
    if result is None:
        return None
    label, words = result
    return label, {prefix: len(w) for prefix, w in words.items()}


def largest(P):
    """Largest minimum in a maximal class, or None outside V, VI, VII."""
    result = recognize(P)
    if result is None:
        return None
    _, tokens = result
    marks = {a for a, b, _ in tokens.values() if b}
    return 9 if marks == {0} else 7 if marks == {1} else 5


def cycle(P):
    """Return an actual odd/even cycle precisely for class VII (S1 §13)."""
    if len(P) > 3:
        raise ValueError('expected at most three letters')
    validate_table(P)
    cap = max(map(len, P.values()))

    def sweep(w, bit, limit):
        # A successful form has v = P_B, P_B P_B or AA, so |v| <= 2*cap.
        if sum(len(P[w[j]]) for j in range(bit, len(w), 2)) > limit:
            return None
        return ''.join(P[w[j]] for j in range(bit, len(w), 2))

    for w in P.values():
        if len(w) % 2:
            v = sweep(w, 0, 2*cap)
            if (v and not len(v) % 2 and sweep(w, 1, len(v)) == v and
                    all(sweep(v, bit, len(w)) == w for bit in (0, 1))):
                return w, v
    return None
