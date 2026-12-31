"""Optimal programs under a quadratic section law, any finite alphabet.

The key (a, x, y) consists of the first flip and the two section triples,
indexed by the first *input* bit. Coefficients are in the order σ, κ, ρ.
See ClockSpectra.md §§9 and 12.
"""
from maximal import interleave, powers
from primitive import bounded_letters, local_laws


def compile_actions(P):
    """Return the chosen law, bounded letters and all shortest representatives."""
    tokens, laws = local_laws(P)
    if not laws:
        raise ValueError('no common quadratic section law')
    law = min(laws)
    bounded = bounded_letters(P, tokens, *law)
    levels = list(powers({i: tokens[i] for i in P if i in bounded}))
    words = {}
    for j in range(5):
        for a in (0, 1):
            for x, u in levels[j+a].items():
                for y, v in levels[j].items():
                    words.setdefault((a, x, y), interleave(u, v))
    return law, bounded, words


def masks(words):
    """Restrict the action dictionary to XOR masks, indexed by the first three bits."""
    return {f'{a}{x[0]}{x[2]}': w for (a, x, y), w in words.items() if x == y and not x[1]}


def permutation(key):
    """Images of 0 through 7 read with the first input bit least significant."""
    a, left, right = key
    result = []
    for i in range(8):
        x, y, z = i & 1, (i >> 1) & 1, i >> 2
        b, h, c = right if x else left
        result.append((x ^ a) + 2*(y ^ b) + 4*(z ^ c ^ (h & y)))
    return tuple(result)
