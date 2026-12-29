"""Check pair-source formulas on short inputs. Finite tests only."""
from itertools import product
from ps_pair import double_pair, equal_pair, slope_data, valuation, residue
from fractions import Fraction


def words(core, limit):
    for gaps in product(range(limit+1), repeat=len(core)+1):
        if sum(gaps) <= limit:
            yield 'C'*gaps[0] + ''.join(c + 'C'*g for c, g in zip(core, gaps[1:]))


def verify(p, actors):
    n = max(map(len, actors.values()))
    for z, w in p.items():
        for i in range(2*n):
            y = Fraction(i)
            for k in w:
                d = actors[k]
                if residue(y, 2):
                    y += 2*d[residue((y-1)/2, len(d))]-1
                else:
                    y += 1
            assert y-i == actors[z][i % len(actors[z])], (p, actors, z, i, y-i)


def act(p, w, x, depth):
    out = 0
    for t in range(depth):
        b = (x >> t) & 1
        out |= (b ^ (len(w) % 2)) << t
        w = ''.join(p[k] for k in w[1-b::2])
    return out


def verify_split(p):
    lam, gap = slope_data(p['A'], p['B'])
    d = 1+valuation(gap) if gap else 6
    for z in 'AB':
        slope = lam + ((1 << d) if gap and z == 'B' else 0)
        x0 = act(p, p[z], 0, d+1)
        for i in range(1 << (d+1)):
            assert act(p, p[z], i, d+1) == residue(x0+slope*i, 1 << (d+1)), (p,z,i,d,lam,gap)


def run():
    for a, b, classify in (('BB','AA',double_pair), ('AB','AB',equal_pair),
                           ('AB','BA',equal_pair), ('BA','AB',equal_pair), ('BA','BA',equal_pair)):
        counts = {}
        for x, y in product(words(a, 4), words(b, 4)):
            if 'C' not in x+y:
                continue
            p = dict(A=x, B=y, C='C')
            actors = classify(x, y, raw=True)
            if isinstance(actors, dict):
                verify(p, actors)
                key = 'periodic'
            else:
                key = actors
            if a in ('AB','BA') and ((len(x)-len(y)) % 2
                    and (x.index('A')-x.index('B')) % 2
                    and (y.index('A')-y.index('B')) % 2):
                verify_split(p)
            counts[key] = counts.get(key, 0)+1
        print(a, b, counts)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('assertions required')
    run()
