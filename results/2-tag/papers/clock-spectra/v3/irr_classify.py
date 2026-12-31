"""Recognition for critical irreducible three-letter tables. Standard library only."""
from collections import Counter
from functools import lru_cache
from itertools import permutations, product

from growth import copies, physical_copies, physical_trail
from recognizer import obstruction
from sandwich import classes, compose, group_images, witness

WEIGHTS = ((1, 1, 2), (1, 2, 2), (1, 2, 3), (1, 2, 4), (2, 3, 4))


def representatives():
    for weights in WEIGHTS:
        def rows(d):
            return [v for v in product(*(range(2*d//a+1) for a in weights))
                    if sum(a*b for a, b in zip(v, weights)) == 2*d]

        for M in product(*(rows(d) for d in weights)):
            if not all(i == j or M[i][j] or any(M[i][k]*M[k][j] for k in range(3))
                       for i, j in product(range(3), repeat=2)):
                continue
            multisets = (''.join(c*r for c, r in zip('ABC', row)) for row in M)
            choices = [sorted({''.join(p) for p in permutations(v)}) for v in multisets]
            for rules in product(*choices):
                if len(set(weights)) == 2:
                    pair = 'AB' if weights[0] == weights[1] else 'BC'
                    swap = str.maketrans(pair, pair[::-1])
                    swapped = tuple(rules['ABC'.index(c)].translate(swap)
                                    for c in 'ABC'.translate(swap))
                    if swapped < rules:
                        continue
                yield weights, rules


def action(P, w, bits):
    out = ''
    for bit in bits:
        out += str(int(bit) ^ (len(w) % 2))
        w = ''.join(P[k] for k in w[int(bit)::2])
    return w, out


def pump(P):
    return physical_trail(lambda w, p: action(P, w, p), ('A', 'B', 'C', *P.values()))


# Each question mark ranges independently over both bits, in input order.
PREFIX_SEEDS = (
    ('0',), ('?0',), ('', '?0'), ('0?0',), ('0?00',),
    ('??0?',), ('?', '??0?'), ('?10', '?01', '??0?'),
)


def expand(seed):
    return tuple(sorted(''.join(p) for s in seed for p in
                        product(*('01' if x == '?' else x for x in s))))


def signed_orbit(P, start):
    """Try to color the prefix orbit. Any failure is inconclusive."""
    queue = [start]
    color = {start: 0}
    for S in queue:
        for w in P.values():
            edges = [action(P, w, p) for p in S]
            T = tuple(sorted(q for _, q in edges))
            b = color[S] ^ 1 ^ (sum(len(v) for v, _ in edges) % 2)
            if T in color:
                if b != color[T]:
                    return None
            else:
                if len(queue) == 64:
                    return None
                color[T] = b
                queue.append(T)
    return color


def signed_certificate(P):
    for seed in PREFIX_SEEDS:
        S = expand(seed)
        orbit = signed_orbit(P, S)
        if orbit:
            return S, orbit
    return None


def even_relations(P, n=5):
    """Try to separate the identity from every odd product on n bits."""
    unit = tuple(range(1 << n))
    generators = [(tuple(int(action(P, w, format(x, f'0{n}b')[::-1])[1][::-1], 2)
                         for x in unit), 1) for w in P.values()]

    def mul(a, b):
        return compose(a[0], b[0]), a[1] ^ b[1]

    def key(f):
        # First swapped sibling pair in breadth-first order, low bit first.
        for level in range(n):
            m = 1 << level
            for v in range(m):
                if f[0][v] & m:
                    return m+v
        return None

    pivots = {}
    queue = generators[:]
    for f in queue:
        i = key(f)
        while i in pivots:
            f = mul(f, pivots[i])
            i = key(f)
        if i is None:
            if f[1]:
                return False
            continue
        pivots[i] = f
        for j, g in pivots.items():
            queue.append(mul(f, g) if i <= j else mul(g, f))
    return True


def constant_tail(P):
    states = list(P.values())
    for z in states:
        if len(states) > 60 or len(z) > 60:
            return False
        for bit in '01':
            v, _ = action(P, z, bit)
            if v not in states:
                states.append(v)
    for c in '01':
        test = set(states)
        for _ in states:
            test = {action(P, z, c)[0] for z in test}
        if all(len(z) % 2 == 0 for z in test):
            return True
    return False


def certify_positive(P):
    masks = group_images(P, 4, 40000)
    if masks is None:
        return None
    while True:
        keep = {v for v in masks if (v >> 1) in masks or (8 + (v >> 1)) in masks}
        if keep == masks:
            break
        masks = keep
    if masks == {0, 15} and constant_tail(P):
        masks = {0}
    targets = {2*v+i for v in masks for i in (0, 1)}
    label = next((k for k, s in classes.items() if s == targets), None)
    if not label:
        return None
    lower = {0}
    for n in range(1, 6):
        for w in map(''.join, product('ABC', repeat=n)):
            v = witness(P, w, 500)
            if v is None:
                continue
            lower |= {a ^ v for a in lower}
            if lower == targets:
                return label
    return None


def symmetric(rules):
    return min(rules, tuple(w[::-1] for w in rules))


@lru_cache(maxsize=None)
def canonical(rules):
    if all(len(w) == 2 for w in rules):
        return 'II', 'uniform'
    P = dict(zip('ABC', rules))
    if obstruction(P):
        return 'I', 'parity'
    if pump(P) or pump({k: w[::-1] for k, w in P.items()}):
        return 'I', 'growth'
    seed = physical_copies(P)
    if seed and copies(lambda w, p: action(P, w, p), *seed):
        return 'I', 'pair growth'
    if signed_certificate(P):
        return 'I', 'even relations'
    form = symmetric(rules)
    if form in {
        ('BB', 'C', 'AAC'), ('B', 'CC', 'AAB'), ('B', 'CC', 'ACA'),
        ('B', 'ACA', 'AAAA'), ('B', 'C', 'AAAABB'), ('B', 'C', 'ABAABA'),
        ('B', 'C', 'BAAAAB'),
    }:
        return 'I', 'stationary counts'
    if form in {
        ('B', 'BC', 'CAA'), ('B', 'AC', 'BAAB'), ('B', 'C', 'BAAC'),
        ('C', 'AC', 'BBA'),
    }:
        return 'I', 'count lattice'
    if form == ('AB', 'C', 'BAAB'):
        return 'II', 'two lifts'
    result = certify_positive(P)
    if result:
        return result, 'bounded witnesses'
    raise AssertionError(rules)


def decide(table):
    """For an irreducible critical table on three letters only."""
    for letters in permutations(sorted(table)):
        code = str.maketrans(''.join(letters), 'ABC')
        rules = tuple(table[k].translate(code) for k in letters)
        if all(len(w) == 2 for w in rules):
            return 'II', 'uniform'
        for weights in WEIGHTS:
            if all(sum(a*w.count(k) for k, a in zip('ABC', weights)) == 2*d
                   for d, w in zip(weights, rules)):
                if len(set(weights)) == 2:
                    pair = "AB" if weights[0] == weights[1] else "BC"
                    swap = str.maketrans(pair, pair[::-1])
                    other = tuple(rules["ABC".index(c)].translate(swap) for c in "ABC".translate(swap))
                    rules = min(rules, other)
                return canonical(rules)
    raise ValueError('expected a critical irreducible table')


def check():
    counts, routes = Counter(), Counter()
    for weights, rules in representatives():
        result, reason = canonical(rules)
        counts[weights, result] += 1
        routes[reason] += 1
        P = dict(zip('ABC', rules))
        for letters in permutations('ABC'):
            name = str.maketrans('ABC', ''.join(letters))
            renamed = {k.translate(name): w.translate(name) for k, w in P.items()}
            assert decide(renamed)[0] == result
    for weights in WEIGHTS:
        print(weights, {k: counts[weights, k] for k in classes})
    print(dict(sorted(routes.items())))
    assert sum(routes.values()) == 238
    assert len({rules for _, rules in representatives()}) == 238
    assert routes == {'parity': 82, 'growth': 88, 'pair growth': 8, 'even relations': 13,
                      'stationary counts': 10, 'count lattice': 8, 'bounded witnesses': 27,
                      'two lifts': 2}


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run with assertions enabled')
    check()
