"""Exact bounded tokens and minimum mask lengths under the primitive section law.

Inputs are tables keyed by single characters, of any finite positive size.
The output keys are three initial mask bits. The suffix starting at bit one
continues by u[j+2] = u[j] XOR u[j+1]. See ClockSpectra.md, Sections 8 and 9.
"""
from collections import defaultdict
from itertools import product

from walks import witnesses

IDENTITY = (0, 0, 0)


def signature(P, w):
    """The first two flips use only the parities of the selected rows."""
    parity = [0, 0]
    for k, j in enumerate(w):
        parity[k % 2] ^= len(P[j]) % 2
    return len(w) % 2, parity[0] ^ parity[1], parity[0]


def multiply(p, q):
    a, b, c = p
    d, e, f = q
    return a ^ d, b ^ e, c ^ f ^ (a & e)


def section(sig, x, sigma, kappa=1, rho=1):
    a, b, c = sig
    y = c ^ (x & b)
    return y, 0, (kappa & y) ^ (rho & a) ^ (sigma & b)


def validate_table(P):
    if not P or not all(isinstance(i, str) and len(i) == 1 and
                        isinstance(w, str) and all(j in P for j in w) for i, w in P.items()):
        raise ValueError('expected a nonempty closed table with single-character keys')


def local_laws(P):
    """Check all eight laws by scanning each rule, without expanding it."""
    validate_table(P)
    tokens = {i: signature(P, w) for i, w in P.items()}
    laws = set(product((0, 1), repeat=3))
    for i, w in P.items():
        sides = [IDENTITY, IDENTITY]
        for k, j in enumerate(w):
            sides[k % 2] = multiply(sides[k % 2], tokens[j])
        for x, side in enumerate(sides):
            laws = {law for law in laws if section(tokens[i], x, *law) == side}
    return tokens, laws


def parameters(P):
    tokens, laws = local_laws(P)
    for sigma in (0, 1):
        if (sigma, 1, 1) in laws:
            return tokens, sigma
    raise ValueError('the primitive section law fails')


def expand(P, tokens, sigma, kappa=1, rho=1, *, clip=False):
    """Decorate each token by the action of the block preceding it.

    For either graph test, two copies of any state suffice. Every
    occurrence still updates the prefix action, including omitted copies.
    """
    states = [(i, IDENTITY) for i in P]
    known = set(states)
    rows = ({}, {})
    for s in states:
        i, q = s
        for x in (0, 1):
            before = section(q, x, sigma, kappa, rho)
            row = []
            counts = defaultdict(int)
            for k in range(x ^ q[0], len(P[i]), 2):
                j = P[i][k]
                t = j, before
                if t not in known:
                    known.add(t)
                    states.append(t)
                if not clip or counts[t] < 2:
                    row.append(t)
                    counts[t] += 1
                before = multiply(before, tokens[j])
            rows[x][s] = tuple(row)
    return states, rows


def graph(P, states, rows):
    """Enumerate supports backwards. Edges point from parent to live child."""
    terminal = frozenset(s for s in states if P[s[0]])
    return support_graph(states, rows, terminal)


def support_graph(states, rows, terminal, *, limit=None):
    """Return None as soon as more than limit supports are required."""
    supports = [terminal]
    seen = {terminal}
    edges = defaultdict(set)
    splits = set()
    for T in supports:
        for row in rows:
            live = {s: [v for v in children if v in T] for s, children in row.items()}
            S = frozenset(s for s in states if live[s])
            if S not in seen:
                if limit is not None and len(seen) == limit:
                    return None
                seen.add(S)
                supports.append(S)
            for s in S:
                u = S, s
                for t in live[s]:
                    v = T, t
                    edges[u].add(v)
                    if len(live[s]) >= 2:  # multiplicity matters, even when t repeats
                        splits.add((u, v))
    return edges, splits


def backward_reach(parents, targets):
    queue = list(targets)
    seen = set(queue)
    for v in queue:
        for u in parents.get(v, ()):
            if u not in seen:
                seen.add(u)
                queue.append(u)
    return seen


def divergent(edges, splits):
    """Find all ancestors of a directed cycle containing a split."""
    parents = defaultdict(set)
    for u, children in edges.items():
        for v in children:
            parents[v].add(u)
    # For a split u -> v it suffices to test whether v can return to u.
    hubs = {u for u, _ in splits}
    cycles = set()
    for u in hubs:
        if u not in cycles:
            back = backward_reach(parents, [u])
            if any(v in back and (u, v) in splits for v in edges[u]):
                cycles.update(back)
    return cycles


def bounded_letters(P, tokens, sigma, kappa=1, rho=1):
    states, rows = expand(P, tokens, sigma, kappa, rho, clip=True)
    terminal = frozenset(s for s in states if P[s[0]])
    graph_data = support_graph(states, rows, terminal, limit=len(states))
    if graph_data is not None:
        bad = {s for _, s in divergent(*graph_data)}
    else:
        bad = witnesses(states, rows, terminal)
    return {i for i in P if (i, IDENTITY) not in bad}


def analyze(P):
    """Return the bounded letters and the minimum length for each mask."""
    tokens, sigma = parameters(P)
    bounded = bounded_letters(P, tokens, sigma)
    lengths = {'000': 0}
    if bounded:
        lengths['100'] = 1
    values = {tokens[i] for i in bounded}
    if values - {IDENTITY}:
        direct = (0, 0, 1) in values
        for tail, d in [('01', 1 if direct else 2), ('10', 1), ('11', 1)]:
            for a in (0, 1):
                lengths[str(a) + tail] = a + 2*d
    return bounded, lengths
