"""Optional checks of the local weight identities and constructive examples.
The proof of the seven spaces works for all rule lengths without a census.
"""
from itertools import product


def check(P, w, start, repeat):
    """Close the word/phase pairs under both inputs, with no time horizon."""
    todo = [(w, 0)]
    seen = set()
    stream = start + repeat
    for u, t in todo:
        if (u, t) in seen:
            continue
        assert len(seen) < 4096, 'failed to find a finite certificate'
        assert len(u) % 2 == int(stream[t]), (u, t)
        seen.add((u, t))
        for x in range(2):
            v = ''.join(P[i] for i in u[x::2])
            todo.append((v, t+1 if t+1 < len(stream) else len(start)))
    return len(seen)


def family(P, basis):
    masks = set()
    for bits in product([0, 1], repeat=len(basis)):
        w = ''.join(x[0] for b, x in zip(bits, basis) if b)
        z = ''.join(str(sum(int((s+r*8)[i])*b for b, (_, s, r) in zip(bits, basis)) % 2)
                    for i in range(8))
        check(P, w, z[:4], z[4:6])
        masks.add(z)
    assert len(masks) == 2**len(basis)
    print(P, len(masks), sorted(masks))
    return masks


def witnesses():
    pulse = 'C', '1', '0'
    delay = 'BB', '01', '0'
    ones = 'AAC', '', '1'
    F = family(dict(C=''), [pulse])
    G = family(dict(C='', B='C'), [pulse, delay])
    H = family(dict(C='', A='AAC'), [pulse, ones])
    I = family(dict(C='', B='C', A='B'), [pulse, delay, ('AAAA', '001', '0')])
    J = family(dict(C='', B='C', A='AAC'), [pulse, delay, ones])
    K = family(dict(C='', B='AA', A='BBC'), [pulse, ('AA', '', '01'), ('BBC', '', '10')])
    assert [len(F), len(G | H), len(I | J | K)] == [2, 6, 16]
    print('Union sizes 2, 6, 16')


def local_weights():
    states = list(product(range(2), repeat=3))

    def mul(g, h):
        a, b, c = g
        r, s, t = h
        return a ^ r, b ^ s, c ^ t ^ (a*s)

    def weight(g):
        a, b, c = g
        return 1 if b else 2*int(bool(a or c))

    def label(g):
        a, b, c = g
        return (0, 1) if b else (a, c)

    def rotate(pair):
        a, c = pair
        return c, a ^ c

    for g, h in product(states, repeat=2):
        assert weight(mul(g, h)) <= weight(g) + weight(h)
        # At equality either one translation or two equal-first-flip marks remain.
        if g[1] and h[1] and g[0] == h[0] and weight(mul(g, h)) == 2:
            assert label(mul(g, h)) == label(g) == label(h) == (0, 1)
    for g, sigma in product(states, range(2)):
        a, b, c = g
        children = [(y, 0, y ^ a ^ (sigma*b)) for y in (c, c ^ b)]
        lower = sum(map(weight, children))
        assert lower >= 2*weight(g)
        if lower == 2*weight(g) and weight(g):
            assert not b or a == sigma
            positive = [label(h) for h in children if weight(h)]
            assert positive == [rotate(label(g))] * (2-b)
    print('Two-bit action checked on 64 products and 16 primitive section laws')


def next_word(P, w, x):
    return ''.join(P[j] for j in w[x::2])


def signature(P, w):
    left = len(next_word(P, w, 0)) % 2
    right = len(next_word(P, w, 1)) % 2
    return len(w) % 2, left ^ right, left


def normal(P, marked):
    """Read the two-bit signatures from the actual production blocks."""
    labels = dict(E='00', A='01', B='11', C='10')
    for i, w in P.items():
        a, b, c = signature(P, w)
        assert b == (i == 'A' and marked)
        assert labels[i] == ('01' if b else str(a) + str(c))
        for x in (0, 1):
            y = c ^ (b*x)
            assert signature(P, next_word(P, w, x)) == (y, 0, y ^ a ^ (marked*b))
    # These three physical blocks really cycle, including all eraser padding.
    cycle = [P['A'] * (1+marked), P['B'], P['C']]
    for v, w in zip(cycle, cycle[1:] + cycle[:1]):
        assert all(next_word(P, v, x) == w for x in (0, 1))


def padded(letter, parity, l, r, cap=7):
    """All placements of E for the given original parity and stripe counts."""
    for size in range(parity, cap+1, 2):
        for w in product('E' + letter, repeat=size):
            if w[::2].count(letter) == l and w[1::2].count(letter) == r:
                yield ''.join(w)


def forms():
    for marked in (0, 1):
        A = list(padded('B', 1, 0, 1)) + list(padded('B', 1, 1, 0)) if marked else list(padded('B', 0, 1, 1))
        B = list(padded('C', 1, 1, 1))
        C = list(padded('A', 1, 1+marked, 1+marked))
        assert (len(A), len(B), len(C)) == ((16, 20, 21) if marked else (14, 20, 20))
        for a, b, c in product(A, B, C):
            yield dict(E='', A=a, B=b, C=c), marked


def three_cycle():
    counts = [0, 0]
    for P, marked in forms():
        normal(P, marked)
        counts[marked] += 1
    assert counts == [5600, 6720]
    print('Four-letter normal forms with all eraser placements through cap seven', counts)

    for marked in (0, 1):
        P = dict(E='', A='B' if marked else 'BB', B='CCE', C='AAAAE' if marked else 'AAE')
        tokens = {'000': '', '011': 'BC' if marked else 'A', '110': 'B', '101': 'C'}
        opt = {}
        for suffix, v in tokens.items():
            for bit in ('0', '1'):
                word = ''.join(i+i for i in v) + 'E'*int(bit)
                check(P, word, bit, suffix)
                opt[bit + suffix[:2]] = len(word)
        # Three flips already distinguish the eight targets. Every word that
        # is shorter than an optimum must fail on one of these histories.
        minimum = {}
        for n in range(6):
            for letters in product(P, repeat=n):
                histories = {''.join(letters)}
                mask = ''
                for _ in range(3):
                    flips = {str(len(w) % 2) for w in histories}
                    if len(flips) != 1:
                        break
                    mask += flips.pop()
                    histories = {next_word(P, w, x) for w in histories for x in (0, 1)}
                else:
                    minimum.setdefault(mask, n)
        assert minimum == opt
        print('Eight period-three costs for', P, sorted(opt.items()))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run with assertions enabled')
    local_weights()
    witnesses()
    three_cycle()
